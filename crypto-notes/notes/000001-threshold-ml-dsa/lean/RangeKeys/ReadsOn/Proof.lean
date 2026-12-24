import RangeKeys.ReadsOn.Statement
import RangeKeys.Proof.HashedMessage
import ShortLived.ReadsOn.Proof
noncomputable section
namespace RangeKeys.ReadsOn
open Common Common.Hop Classical Hashed Hashed.Plain _root_.ReadsOn
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {w : ℕ}

theorem calls_onH {β : Type} {p : P β} {n : ℕ} (h : p.Calls (fun _ => true) n) : (Hashed.onH (B := B) (X := X) p).Calls (hash B X).isH n :=
  (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul _).le
theorem calls_host (h : Sized G w) (a sk) (x : Hashed.Move B X) (s) :
    ((Hashed.host a x s).via (Hashed.below sk)).Calls (hash B X).isH (if x.isHash then 1 else 2 + w) := by
  have sg (u j x pk terms o) : ((signs (fun y => Hashed.named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m)))
      u j x pk terms o).via (Hashed.below sk)).Calls (hash B X).isH (2 + w) := by
    simp only [signs, Hashed.named, Common.via_bind, Common.via_map, via_call]
    exact .bind_le (.call_zero rfl 0) (fun _ => .map (calls_onH (h.calls.2.1 ..))) (by omega)
  cases x with
  | hash | commit | draw | name => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  | «open» => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
  | turn κ S t =>
    simp only [Hashed.host, via_ite, Common.via_map, Hashed.Message.lots_left, Common.via_via (Lists.common _)]
    refine .ite (.map ((Prog.Calls.via (k := 1) (o := Lists.Message.watch) (fun z => ?_) (Lists.Message.turn_calls ..)).mono
      (by simp [Hashed.Move.isHash]))) trivial
    cases z <;> exact (Prog.Calls.call _).mono (one_mul _).ge
  | vouch κ i pk =>
    simp only [Hashed.host]; split
    · simp only [via_ite, Common.via_map]; exact .ite (.map (sg ..)) trivial
    · trivial
  | other => simp only [Hashed.host, via_ite, Common.via_map]; exact .ite (.map (sg ..)) trivial
  | sign i m =>
    simp only [Hashed.host, via_ite, Common.via_map, via_call]
    exact .ite (.map ((calls_onH (h.calls.2.1 ..)).mono (Nat.le_add_left ..))) trivial
theorem calls_mapM {α β : Type} {f : α → P β} {k : ℕ} (h : ∀ a, (f a).Calls (fun _ => true) k) (l : List α) :
    (l.mapM f).Calls (fun _ => true) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind_le (h a) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem calls_passes (h : Sized G w) (a pub) (f : Hashed.Forgery B) (d) :
    (Hashed.passes a pub f d).Calls (fun _ => true) (G.D * w + f.sigs.length * 4) := by
  refine .bind (.each fun i => ?_) fun _ => .bind (b := 0) (calls_mapM (fun _ => .accepts (k := 1) .call_one 55 _ _ _) _) fun _ => trivial
  cases f.L.1 (f.who i)
  exacts [trivial, h.calls.2.2 ..]
theorem leaves_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} {E : α → Prop} (l : Leaves E p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => E r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun x => ih x (l x) s
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (Hop.leaves_true _) fun r _ => ih r.1 (l r.1) r.2
theorem spends_and {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {E : α → ℕ → Prop} {F : α → Prop} {n : ℕ}
    (h : Law.Spends c p n E) (l : Leaves F p) : Law.Spends c p n fun a r => E a r ∧ F a := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun x hx => ih x (h x hx) (l x)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem calls_game (h : Sized G w) {𝒜 : Hashed.Adversary B X} {k n m : ℕ} (hA : Hashed.Asks 𝒜 n m) (hk : ∀ i, Law.Calls Hashed.Move.isHash (𝒜 i) k) :
    Law.Calls (hash B X).isH (Hashed.game 𝒜) (k + (B.n + n + G.D) * w + 2 * n + 4 * m) := by
  refine Hop.calls_le (n := 0) (calls_sample _) (fun a => calls_add (Prog.Calls.each fun _ => calls_onH h.calls.1).law (m := 1 * k + (2 + w) * n + (G.D * w + m * 4))
    fun ks => ?_) (le_of_eq (by ring))
  rw [Hop.via_serve]
  refine Law.calls_bind.2 (spends_weaken (spends_and (spends_serve (Inv := fun _ => True) (fun x s _ => spends_of (calls_host h a _ x s).law (leaves_true _))
    (hk _) (hA.1 _) trivial _) (leaves_serve (hA.2 _) _ _)) fun y r hy => ⟨Nat.zero_le _, fun d => Law.calls_map.2
      (Law.calls_mono (calls_onH (calls_passes h a _ y.1 d)).law ?_)⟩)
  have : y.1.sigs.length ≤ m := hy.2
  have := hy.1.2
  show _ ≤ r - 0
  omega
theorem step : Step := fun _ _ _ _ h _ _ _ _ hA hk => within_lazy _ (calls_game h hA hk) le_rfl
theorem lead_of (h : Plain.AtRows) : Lead := by
  intro G w s row hr size most repeats pre hU B X 𝒜 k n m t hA hk ht ht'
  have c : k + (B.n + n + (setting G).D) * w + 2 * n + 4 * m ≤ 12 * t := by
    have d : (setting G).D ≤ 44 := by have := s.size.2; show (G.N - 1) / 3 + 1 ≤ 44; omega
    have := Nat.mul_le_mul_right w d
    have a : (B.n + n + 2) * w ≤ B.added w n := by unfold Book.added; nlinarith [Nat.zero_le (B.n * w * n), Nat.zero_le (B.n * w)]
    have b (x : ℕ) : 4 * n ≤ (x + 4) * (n + 4) := by nlinarith
    have e (x y : ℕ) : 10 * m ≤ (x + 10 * m + 8) * (y + 2) := by nlinarith
    have b := b (((setting G).N + 4) * (setting G).Λ + 3 * (setting G).N)
    have e : 10 * m ≤ (Lists.bare (setting G)).extra 0 (Lists.sent (setting G) (n + 2)) m := e ..
    unfold Book.more at ht
    simp only [Nat.add_mul] at a this ⊢
    omega
  have c : ((k + (B.n + n + (setting G).D) * w + 2 * n + 4 * m : ℕ) : ℝ) / 2 ^ 425 ≤ 12 * t / 2 ^ 425 := by gcongr; exact_mod_cast c
  have u := step _ B X w ⟨s.size, s.calls⟩ 𝒜 k n m hA hk
  have v := h G w s row hr size most repeats pre hU 𝒜 k n m t hA hk ht ht'
  exact ⟨u.mono (add_le_add v.1 c), u.mono (add_le_add v.2 c)⟩
theorem counts (h : Sized G w) {𝒜 : Hashed.Adversary B X} {n m : ℕ} (hA : Hashed.Asks 𝒜 n m) : (parts B X).chance 𝒜 = Hashed.chance 𝒜 ∧
    (parts B X).Profile Hashed.Move.isHash (fun _ => false) (fun _ => 1) ∧ (parts B X).Own Hashed.Move.isHash (onSide (hash B X).isH) 𝒜 ((B.n + n + G.D) * w + 2 * n + 4 * m) := by
  have e : (parts B X).chance 𝒜 = Hashed.chance 𝒜 := by
    rw [parts, chance_on, Hashed.chance, ← KeyOnly.ReadsOn.lazy_decide]
    congr 3
    simp only [Hop.play, Hashed.game, _root_.map_bind, map_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left, Hop.via_serve,
      KeyOnly.ReadsOn.serve_const fun (c : (Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) x g => (Hashed.host c.1 x g).via (Hashed.below fun j => (c.2 j).2)]
    congr!
  refine ⟨e, ShortLived.ReadsOn.counts_moves (hash B X) (w := 2 + w) (t := G.D * w + m * 4) (k := B.n * w) (fun x hx => ?_)
    (fun a _ => Law.calls_map.2 (Prog.Calls.each fun _ => calls_onH h.calls.1).law)
    (fun x s hx => ((calls_host h _ _ x _).mono (by simp [hx])).map.law)
    (fun f s hf => ⟨Nat.zero_le _, fun d => Law.calls_map.2 (Law.calls_mono (calls_onH (calls_passes h _ _ f d)).law ?_)⟩) hA.1 hA.2 (le_of_eq (by ring))⟩
  · cases x with
    | hash y => exact ⟨.inl (.h y), id, fun _ => rfl⟩
    | commit c op => exact ⟨.inl (.g c op), id, fun _ => rfl⟩
    | draw c σ => exact ⟨.inl (.draw c σ), id, fun _ => rfl⟩
    | name y => exact ⟨.inr y, id, fun _ => rfl⟩
    | _ => cases hx
  · have : f.sigs.length ≤ m := hf
    show _ ≤ G.D * w + m * 4 - 0
    omega
theorem quantum_of (h : Plain.AtRowsQuantum) : Quantum := by
  refine (fun u => ⟨u, by
    intro G w s row hr size most repeats pre hU B X 𝒜 k d j n m t caps hA hd ht ℬ g
    have a := (u _ B X w ⟨s.size, s.calls⟩ ℬ _ n m hA ((meets _ _ _ _ _).2 𝒜 k d j caps)).2
    have b := h G w s row hr size most repeats pre hU 𝒜 k d j n m t caps hA hd ht
    exact ⟨fun e => a.mono (add_le_add (b.1 e) le_rfl), fun e => a.mono (add_le_add (b.2 e) le_rfl)⟩⟩) fun G B X w h 𝒜 v n m hA hv => ?_
  have c := counts h hA
  exact ⟨c.1, within_gains _ c.2.1 hv c.2.2 c.1.le⟩
end RangeKeys.ReadsOn
