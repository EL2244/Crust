import MoulinHelped.Proof.RealXAbove
import MoulinHelped.Proof.RealXSafe
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count
open Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

section
variable {Q Q' Q'' Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
theorem spends_widen {o : Q → Bool} {p : Prog Q R α} {k n : ℕ} {P P' : α → ℕ → Prop} (h : Law.Spends o p k P) (l : k ≤ n)
    (i : ∀ a m, P a m → P' a (m + (n - k))) : Law.Spends o p n P' := by
  induction p generalizing k n with
  | ret a =>
    have := i a k h
    rwa [show k + (n - k) = n by omega] at this
  | draw q f ih => exact fun b hb => ih b (h b hb) l i
  | ask x f ih =>
    refine ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega) fun a m hm => ?_⟩
    have := i a m hm
    have h1 := h.1
    rwa [show m + (n - k) = m + (n - (o x).toNat - (k - (o x).toNat)) by omega] at this
theorem spends_right_all {c : Q'' → Bool} {p : Prog (Q'' ⊕ Z₀) (Two R'' V₀) β} {n : ℕ} {P : β → ℕ → Prop} {Z₁ : Type}
    {V₁ : Z₁ → Type} (h : Law.Spends (Sum.elim c fun _ => true) p n P) :
    Law.Spends (Sum.elim c fun _ => true) (right (Z₀ := Z₁) (V₀ := V₁) p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with g | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_serve_inv {I' α' I'' α'' : Type} (L' : Layer I' R' α' I'' R'' α'') (c : Q'' → Bool) (w : Q' → ℕ) (w₀ : Z₀ → ℕ)
    (h₀ : ∀ z, 1 ≤ w₀ z) (J : L'.σ → Prop)
    (hw : ∀ y t, J t → Law.Spends (Sum.elim c fun _ => true) (L'.host y t) (w y) fun r _ => J r.2) :
    ∀ {f : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {n : ℕ} {P : β → Prop} (t : L'.σ), J t →
      WSpends (Sum.elim w w₀) f n (fun a _ => P a) →
      Law.Spends (Sum.elim c fun _ => true) (f.serve (L'.inner V₀) t) n fun r _ => P r.1 ∧ J r.2 := by
  intro f
  induction f with
  | ret a => intro n P t ht h; exact ⟨h, ht⟩
  | draw p k ih => intro n P t ht h; exact fun b hb => ih b t ht (h b hb)
  | ask y k ih =>
    intro n P t ht h
    obtain ⟨h1, h2⟩ := h
    rcases y with y | z
    · show Law.Spends _ ((right (L'.host y t)).bind fun r => (k r.1).serve (L'.inner V₀) r.2) n _
      rw [Law.spends_bind]
      exact spends_widen (spends_right_all (hw y t ht)) h1 fun r m hr =>
        spends_mono (ih r.1 r.2 hr (h2 r.1)) (Nat.le_add_left _ _)
    · have hz := h₀ z
      simp only [Sum.elim_inr] at h1
      refine ⟨by simp; omega, fun v => ?_⟩
      have := spends_mono (ih v t ht (h2 v)) (show n - w₀ z ≤ n - 1 by omega)
      simpa [Prog.bind] using this
end

variable (k : Kit G) (last : α → State G → X Bool)
def Calm (z : GameState G) : Prop := z.1.Oks ∧ z.2.Tame
theorem spends_via_side {Q' Z : Type} {R' : Q' → Type} {V : Z → Type} (c : Q' → Bool) {p : Prog Z V β} {n : ℕ}
    {P : β → ℕ → Prop} (h : Law.Spends (fun _ => true) p n P) :
    Law.Spends (Sum.elim c fun _ => true) (p.via fun y => (.ask (.inr y) .ret : Prog (Q' ⊕ Z) (Two R' V) (V y))) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem counts_given (v : Vals) (c : Ora → Bool) : ({ realHooks with wideMask := fun _ => pure v } : Hooks G X).Counts c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := trivial
  before _ _ _ hs := hs
  pad a f x s hs := Fast.Top.spends_padded c a f x s hs
theorem counts_bared (c : Ora → Bool) : (bared : Hooks G X).Counts c 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact calls_true h
  leaves p P h := h
  wide _ := Law.calls_map.2 (calls_sample _)
  before _ _ _ hs := hs
  pad a f x s hs := by
    show State.Tame (ite _ _ _ : Vals × State G).2
    split <;> exact ⟨hs.runs, hs.waits⟩
theorem core_marks (y : StepCall G ⊕ SecretCall G) (t : (core last).σ) (ht : Calm t) :
    Law.Spends (Sum.elim Sec.isOra fun _ => true) ((core last).host y t) 1024 fun r _ => Calm r.2 := by
  rcases y with b | x
  · obtain ⟨w, s⟩ := t
    refine spends_via_side _ ?_
    rcases b with (x | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, v⟩ | ⟨c, r, v⟩)
    · exact spends_host (counts_real _) (fun _ _ _ => pure 0) (F := 0) (fun _ _ _ _ => trivial) (Nat.zero_le _) x (w, s) ht
    · dsimp only [StepCall.answer]
      split
      · rename_i a hr
        have ha : a.transcript.task.Ok := ht.1 a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
        split
        · rename_i y hy
          exact Law.spends_map.2 (spends_mono (spends_wsettle (mode_counts (counts_given v _) (fun _ _ _ => pure 0)
            (F := 0) (fun _ _ _ _ => trivial)) w c _ y s ht.1 ha ht.2) (Nat.zero_le _))
        · exact ⟨oks_set ht.1 c _ ha, ht.2⟩
      · exact ht
    · dsimp only [StepCall.answer]
      split
      · rename_i a hr
        have hrun := ht.2.runs a (List.mem_iff_getElem?.2 ⟨c, hr⟩)
        split
        · rename_i y hy
          have hs' : State.Tame { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
            ⟨calm_set ht.2.runs c _ fun k hk => (by cases hk), ht.2.waits⟩
          cases y with
          | inl x => exact ⟨ht.1, hs'⟩
          | inr q =>
            obtain ⟨kk, hk, l, rfl⟩ := take_gives_inr hy
            exact Law.spends_map.2 ((spends_settle (counts_real _) c _
              { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } 1024 hs'
              (hrun kk hk r l)).imp fun _ _ h => ⟨ht.1, h⟩)
        · exact ht
      · exact ht
    · exact Law.spends_map.2 ((spends_answer (counts_bared _) (.fastSign c ts msg v) s ht.2).imp fun _ _ h => ⟨ht.1, h⟩)
    · exact Law.spends_map.2 ((spends_answer (counts_bared _) (.fastNext c r v) s ht.2).imp fun _ _ h => ⟨ht.1, h⟩)
  · exact ⟨(Bool.toNat_le _).trans (by norm_num), fun _ => ht⟩

theorem lowC_marks (y : Vault G) (t : (lowC last).σ) (ht : Calm t.2) :
    Law.Spends (Sum.elim Sec.isOra fun _ => true) ((lowC last).host y t) (1024 * Count.weight y) fun r _ => Calm r.2.2 := by
  refine Law.spends_map.2 ((spends_serve_inv (core last) Sec.isOra (fun _ => 1024) (fun _ => 0) (fun z => z.elim) Calm
    (core_marks last) t.2 ht (P := fun _ => True) ?_).imp fun r _ h => h.2)
  exact wspends_map _ (wspends_via (fun _ => 1024) (wspends_of_calls 1024 (vault_calls false y)))

theorem above_marks (hk : k.Ok) (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) 1024) :
    (above k last).Steps isOra (Sum.elim Sec.isOra fun _ => true) (fun s => Count.Inv s.1 ∧ Calm s.2.2) (2 ^ 39) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun a s _ => ?_⟩
  · exact ⟨(fun _ m => nomatch m), calm_init⟩
  · refine (spends_serve_inv (lowC last) Sec.isOra (fun y => 1024 * Count.weight y) (fun _ => 0) (fun z => z.elim)
      (fun t => Calm t.2) (fun y t ht => lowC_marks last y t ht) s.2 i.2 (P := fun a => Count.Inv a.2)
      (wspends_via _ ((answer_costs hk.1 x o s.1 i.1).weigh _ 1024 1024 (2 ^ 26) (fun v o => ?_) (fun v _ e => ?_)
        (fun v l e h => ?_) (show 1 * 1024 + 6000 * 1024 + 7 * 2 ^ 26 ≤ 2 ^ 39 by norm_num)))).imp fun r _ h => ⟨h.1, h.2⟩
    · cases v <;> first | exact le_rfl | cases o
    · cases v <;> first | exact le_rfl | cases e
    · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
      cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega
  · exact Law.calls_mono (calls_right_all (calls_right_all (calls_via_side Sec.isOra (hl a s.2.2.2)))) (by norm_num)

theorem spends_both {Q : Type} {R : Q → Type} {c c' : Q → Bool} {p : Prog Q R β} {n n' : ℕ} {P : β → ℕ → Prop} {P' : β → Prop}
    (h : Law.Spends c p n P) (h' : Law.Spends c' p n' fun a _ => P' a) : Law.Spends c p n fun a m => P a m ∧ P' a := by
  induction p generalizing n n' with
  | ret a => exact ⟨h, h'⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩

theorem above_steps : AboveSteps := by
  intro G k α last hk hl
  have mk := above_marks k last hk hl
  have mv := above_moves k last hk
  refine ⟨fun s => Count.Inv s.1 ∧ Calm s.2.2, mk, fun i => ?_, fun x s o i => ?_, fun a s i => mv.last a s i.1⟩
  · exact ⟨(fun _ m => nomatch m), calm_init⟩
  · exact (spends_both (mv.host x s o i.1) (mk.host x s o i)).imp fun _ _ h => ⟨h.1, h.2.2⟩
end MoulinHelped.ByteMove
