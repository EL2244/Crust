import Flurry.Proof.SetupBase
/-! # Each ciphertext is made once, so it may be drawn ahead -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
  {Q α β γ τ : Type} {R : Q → Type}

/-- A value that one marked call alone reads may be drawn at the start or at that call. -/
theorem worth_ahead {l : PMF γ} {Lc : γ → Kernel R τ} {L : Kernel R τ} {mark bad : Q → Bool} (fin : α → τ → ℝ≥0∞)
    (off : ∀ c x s, mark x = false → Lc c x s = L x s)
    (hit : ∀ x s F, mark x → bad x = false → mean l (fun c => mean (Lc c x s) F) = mean (L x s) F) (p : Prog Q R α) :
    (∀ c s, Law.Calls mark p 0 → worth (Lc c) fin p s = worth L fin p s) ∧
    ∀ s, Law.Calls mark p 1 → Law.Calls bad p 0 → mean l (fun c => worth (Lc c) fin p s) = worth L fin p s := by
  induction p with
  | ret a => simp [mean_const]
  | draw q k ih =>
    refine ⟨fun c s h => ?_, fun s h h' => ?_⟩ <;> simp only [worth_draw]
    · exact mean_congr _ fun b hb => (ih b).1 c s (h b hb)
    · rw [mean_comm]; exact mean_congr _ fun b hb => (ih b).2 s (h b hb) (h' b hb)
  | ask x k ih =>
    refine ⟨fun c s h => ?_, fun s h h' => ?_⟩ <;> simp only [worth_ask]
    · have m : mark x = false := by have := h.1; cases e : mark x <;> simp_all
      rw [off c x s m]; exact congrArg _ (funext fun r => (ih _).1 c _ (by simpa using h.2 r.1))
    · have b : bad x = false := by have := h'.1; cases e : bad x <;> simp_all
      cases m : mark x with
      | false =>
        simp only [off _ x s m]; rw [mean_comm]
        exact congrArg _ (funext fun r => (ih _).2 _ (by simpa [m] using h.2 r.1) (by simpa using h'.2 r.1))
      | true =>
        rw [← hit x s _ m b]
        exact congrArg _ (funext fun c => congrArg _ (funext fun r => (ih _).1 c _ (by simpa [m] using h.2 r.1)))

variable {o : Call G ⊕ Ext G K → Bool} {tot : Prop}
/-- The act makes at most k marked calls and keeps the list's name. If tot holds, it never refuses. -/
structure Spent (o : Call G ⊕ Ext G K → Bool) (tot : Prop) (k : ℕ) (p : Act (Desk G I K) (Below G I K) α) : Prop where
  out : ∀ d n, k ≤ n → Law.Spends o (p.run d) n fun r m => r.2.h = d.h ∧ n ≤ m + k ∧ (tot → r.1 ≠ none)
namespace Spent
theorem bind {p : Act (Desk G I K) (Below G I K) α} {f : α → Act (Desk G I K) (Below G I K) β} {a b : ℕ} (h : Spent o tot a p)
    (hf : ∀ x, Spent o tot b (f x)) : Spent o tot (a + b) (p >>= f) := ⟨fun d n l => by
  rw [act_run_bind]
  refine Law.spends_bind.2 ((h.1 d n (by omega)).imp ?_)
  rintro ⟨_ | x, d'⟩ m ⟨e1, e2, e3⟩
  · exact ⟨e1, by omega, fun t => (e3 t rfl).elim⟩
  · exact ((hf x).1 d' m (by omega)).imp fun r j e => ⟨e.1.trans e1, by omega, e.2.2⟩⟩
theorem seq {p : Act (Desk G I K) (Below G I K) α} {f : α → Act (Desk G I K) (Below G I K) β} (h : Spent o tot 0 p)
    (hf : ∀ x, Spent o tot 0 (f x)) : Spent o tot 0 (p >>= f) := h.bind hf
theorem pure (a : α) : Spent (I := I) o tot 0 (Pure.pure a) := ⟨fun _ _ _ => ⟨rfl, le_rfl, fun _ => by simp⟩⟩
theorem need (a : Option α) : Spent (I := I) o False 0 (need a) := ⟨fun _ _ _ => ⟨rfl, le_rfl, False.elim⟩⟩
theorem get : Spent (I := I) o tot 0 get := ⟨fun _ _ _ => ⟨rfl, le_rfl, fun _ => by simp⟩⟩
theorem modify {e : Desk G I K → Desk G I K} (h : ∀ d, (e d).h = d.h) : Spent o tot 0 (modify e) :=
  ⟨fun d _ _ => ⟨h d, le_rfl, fun _ => by simp⟩⟩
theorem up {p : Prog _ (Below G I K) α} {k : ℕ} (h : Law.Calls o p k) : Spent o tot k (up p) := ⟨fun _ _ l =>
  Law.spends_map.2 (Law.spends_of_calls h l fun _ _ e => ⟨rfl, by omega, fun _ => by simp⟩)⟩
theorem mono {p : Act (Desk G I K) (Below G I K) α} {a b : ℕ} (h : Spent o tot a p) (l : a ≤ b) : Spent o tot b p :=
  ⟨fun d n u => (h.1 d n (l.trans u)).imp fun _ _ e => ⟨e.1, by omega, e.2.2⟩⟩
theorem ite (c : Prop) {_ : Decidable c} {p q : Act (Desk G I K) (Below G I K) α} {k : ℕ} (h : Spent o tot k p)
    (h' : Spent o tot k q) : Spent o tot k (if c then p else q) := by split_ifs <;> assumption
theorem each {n : ℕ} {f : Fin n → Act (Desk G I K) (Below G I K) α} {k : Fin n → ℕ} (h : ∀ i, Spent o tot (k i) (f i)) :
    Spent o tot (∑ i, k i) (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => pure _
theorem each0 {n : ℕ} {f : Fin n → Act (Desk G I K) (Below G I K) α} (h : ∀ i, Spent o tot 0 (f i)) :
    Spent o tot 0 (Common.each n f) := (each h).mono (by simp)
theorem call (x) : Spent (I := I) o tot (o x).toNat (Flurry.up (call x)) := up ⟨le_rfl, fun _ => trivial⟩
variable (ho : ∀ x, o x → ∃ n i j k, x = .inr (.encaps n i j k))
include ho
theorem quiet {x} (h : ∀ n i j k, x ≠ .inr (.encaps n i j k)) : Spent (I := I) o tot 0 (Flurry.up (Common.call x)) :=
  (call x).mono (by cases e : o x; exacts [le_rfl, by obtain ⟨n, i, j, k, e⟩ := ho x e; exact (h n i j k e).elim])
theorem below (x : Call G) : Spent (I := I) o False 0 (below x) := (quiet ho (by simp)).seq fun _ => need _
theorem signs (i m) : Spent (I := I) o tot 0 (signs i m) :=
  seq (modify (by exact fun _ => rfl)) fun _ => quiet ho (x := .inr (.sign i m)) (by simp)
theorem passes (i m s) : Spent (I := I) o False 0 (passes i m s) := by
  refine get.seq fun d => seq (up ?_) fun _ => (need _).seq fun _ => modify (by exact fun _ => rfl)
  generalize I.verify (d.vk i) m s = p
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih =>
    refine ⟨?_, fun r => Law.calls_mono (ih (Option.getD r 0)) (Nat.zero_le _)⟩
    cases e : o (.inl (.h y)); exacts [le_rfl, by obtain ⟨_, i, j, k, e⟩ := ho _ e; cases e]
end Spent
variable (ho : ∀ x, o x → ∃ n i j k, x = .inr (.encaps n i j k)) (S : Strings G K) (strict : Prop) (ek : Party G → K.EK)
  (own : Party G → PairKey) {N : ℕ}
  (hN : ∀ n (ek' : Party G → K.EK), ∑ i, ∑ j, (o (.inr (.encaps n i j (if j ∈ G.C then ek' j else ek j)))).toNat ≤ N)
include ho hN
theorem spends_host (x : Move G I K) (d : Desk G I K) {n : ℕ} (l : d.h = none → N ≤ n) :
    Law.Spends o ((host S strict ek own x).run d) n fun r m => r.2.h = none → N ≤ m := by
  have calm {α} {p : Act (Desk G I K) (Below G I K) α} (h : Spent o False 0 p) :
      Law.Spends o (p.run d) n fun r m => r.2.h = none → N ≤ m :=
    (h.1 d n (Nat.zero_le _)).imp fun _ _ e u => (l (e.1 ▸ u)).trans (by omega)
  cases x with
  | core x => exact calm (.seq .get fun _ => .seq (.need _) fun _ => .below ho _)
  | join j c =>
    exact calm (.seq .get fun _ => .seq (.need _) fun _ => .seq (.need _) fun _ =>
      .seq (.each0 fun _ => .ite _ (.passes ho _ _ _) (.pure _)) fun _ => .seq (.need _) fun _ =>
      .seq (.each0 fun _ => .ite _ (.pure _) (.ite _ (.pure _) (.ite _ (.pure _) (.quiet ho (by simp))))) fun _ =>
      .seq (.below ho _) fun _ => .modify (by exact fun _ => rfl))
  | vouch κ =>
    exact calm (.seq .get fun _ => .seq (.need _) fun _ => .seq (.below ho _) fun _ => .seq (.below ho _) fun _ =>
      .seq (.need _) fun _ => .signs ho _ _)
  | other i m => exact calm (.seq .get fun _ => .seq (.need _) fun _ => .signs ho _ _)
  | list h vk' ek' =>
    simp only [host, act_run_bind, get_run, test_run, pure_bind]
    split_ifs with c
    · have cell (i j : Party G) : Spent (α := Option ((K.CT × PairKey) × Option I.Sig)) o True
          (o (.inr (.encaps h i j (if j ∈ G.C then ek' j else ek j)))).toNat
          (if i ∉ G.C ∧ i < j then do
            let c ← ext (I := I) (.encaps h i j (if j ∈ G.C then ek' j else ek j)); pure (some (c, ← signs i (S.pair h (i, j, c.1))))
          else pure none) :=
        .ite _ (Spent.bind (b := 0) (.call _) fun _ => .seq (.signs ho _ _) fun _ => .pure _) ((Spent.pure _).mono (Nat.zero_le _))
      have row (i : Party G) := Spent.each (cell i)
      have := (Spent.each row).1 d n ((hN h ek').trans (l c.1))
      refine Law.spends_bind.2 (this.imp ?_)
      rintro ⟨_ | v, d'⟩ m e; exacts [(e.2.2 trivial rfl).elim, fun u => by cases u]
    · exact l
theorem calls_front (vk) (𝒜 : Adversary G I K w) (a) : Law.Calls o (front S strict ek own vk 𝒜 a) N := by
  have all (p : Prog (Move G I K) Move.Reply (Output G I w)) (d : Desk G I K) (n : ℕ) (l : d.h = none → N ≤ n) :
      Law.Spends o (p.serve (fun x => (host S strict ek own x).run) d) n fun _ _ => True := by
    induction p generalizing d n with
    | ret => trivial
    | draw q k ih => exact fun b _ => ih b d n l
    | ask x k ih => exact Law.spends_bind.2 ((spends_host ho S strict ek own hN x d l).imp fun r m e => ih _ _ m e)
  refine Law.calls_bind.2 ((all _ _ N fun _ => le_rfl).imp fun r m _ => Law.calls_bind.2 ?_)
  exact ((Spent.seq (tot := False) .get fun _ => .seq (.need _) fun _ => .seq (.need _) fun _ =>
    .seq (.each0 fun _ => .ite _ (.passes ho _ _ _) (.pure _)) fun _ => .pure _ :
      Spent o False 0 (certified S r.1)).1 r.2 m (Nat.zero_le _)).imp fun _ _ _ => trivial
end Flurry.Setup
