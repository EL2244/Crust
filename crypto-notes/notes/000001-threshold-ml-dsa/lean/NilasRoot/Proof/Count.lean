import NilasRoot.Proof.Desk
/-! # Calls and moves of the two reductions -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
variable {Q Q' Z I I' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The program makes at most `n` calls that `c` marks, and each result meets `P`. -/
def Ends (all : Bool) (c : Q → Bool) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw p k, n, P => ∀ b, all ∨ b ∈ p.support → Ends all c (k b) n P
  | .ask x k, n, P => (c x).toNat ≤ n ∧ ∀ r, Ends all c (k r) (n - (c x).toNat) P
theorem within_iff {all : Bool} {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → Prop} :
    Within all c p n P ↔ Ends all c p n P := by
  induction p generalizing n with
  | ret a => cases all <;> simp [Within, Ends, Prog.Calls, Leaves, Law.Spends]
  | draw μ k ih => cases all <;> simp [Within, Ends, Prog.Calls, Leaves, Law.Spends, ← ih, forall_and]
  | ask x k ih => cases all <;> simp [Within, Ends, Prog.Calls, Leaves, Law.Spends, ← ih, forall_and, and_assoc]
variable {all : Bool}
section
variable {c : Q → Bool} {p : Prog Q R α} {a b : ℕ} {P : α → Prop}
theorem Ends.mono (h : Ends all c p a P) (l : a ≤ b) : Ends all c p b P := by
  induction p generalizing a b with
  | ret x => exact h
  | draw μ k ih => exact fun y hy => ih y (h y hy) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Ends.bind {f : α → Prog Q R β} {P' : β → Prop} (h : Ends all c p a P) (g : ∀ y, P y → Ends all c (f y) b P') :
    Ends all c (p >>= f) (a + b) P' := by
  induction p generalizing a with
  | ret x => exact (g x h).mono (by omega)
  | draw μ k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Ends.map {f : α → β} {P' : β → Prop} (h : Ends all c p a P) (g : ∀ y, P y → P' (f y)) : Ends all c (f <$> p) a P' :=
  h.bind (b := 0) g
theorem ends_of_calls (h : Law.Calls c p a) : Ends false c p a fun _ => True := by
  induction p generalizing a with
  | ret x => trivial
  | draw μ k ih => exact fun y hy => ih y (h y (by simpa using hy))
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Ends.calls (h : Ends all c p a P) : Law.Calls c p a := by
  induction p generalizing a with
  | ret x => trivial
  | draw μ k ih => exact fun y hy => ih y (h y (.inr hy))
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Ends.weak (h : Ends all c p a P) : Ends false c p a P := by
  induction p generalizing a with
  | ret x => exact h
  | draw μ k ih => exact fun y hy => ih y (h y (.inr (by simpa using hy)))
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem ends_of_all (h : p.Calls c a) (l : Leaves P p) : Ends true c p a P := within_iff.1 (show Within true c p a P from ⟨h, l⟩)
theorem Ends.onAll (h : Ends true c p a P) : p.Calls c a ∧ Leaves P p := within_iff.2 h
theorem ends_none (p : Prog Q R α) : Ends all (fun _ => false) p 0 fun _ => True := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun y _ => ih y
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- Each call costs below at most what it counts above. -/
theorem Ends.via {c' : Q' → Bool} {φ : (x : Q) → Prog Q' R' (R x)} (hp : Ends all c p a P)
    (h : ∀ x, Ends all c' (φ x) (c x).toNat fun _ => True) : Ends all c' (p.via φ) a P := by
  induction p generalizing a with
  | ret a => exact hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ((h x).bind fun r _ => ih r (hp.2 r)).mono (by have := hp.1; omega)
theorem calls_keeps (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (h : Ends all (Sum.elim c fun _ => false) p a P) (T : Tab V) : Ends all c (Prod.fst <$> p.serve (keeps ν) T) a P := by
  induction p generalizing a T with
  | ret x => exact h
  | draw μ k ih => exact fun y hy => ih y (h y hy) T
  | ask y k ih =>
    rcases y with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · show Ends all c (_ <$> (keeps ν (.inr z) T >>= _)) a P
      cases e : T z with
      | some v => simp only [keeps, e]; exact ih v (h.2 v) T
      | none => simp only [keeps, e]; exact fun v _ => ih v (h.2 v) _
end
/-- A call that `o` marks costs 1, and one that `o'` marks costs `w`. -/
theorem calls_run (L : Layer I R α I' R' β) {c : Q' → Bool} {o o' : Q → Bool} {w w' : ℕ} (Inv : L.σ → Prop)
    (first : ∀ i, Ends all (Sum.elim c fun _ => false) (L.first i) w' (Inv ·.2))
    (host : ∀ x s, Inv s → Ends all (Sum.elim c fun _ => false) (L.host x s) ((o x).toNat + w * (o' x).toNat) (Inv ·.2))
    {P : α → Prop} {P' : β → Prop} (last : ∀ a s, P a → Ends all (Sum.elim c fun _ => false) (L.last a s) 0 P') {A : I → Prog Q R α}
    {q N : ℕ} (hA : ∀ i, Ends all o (A i) q P ∧ Ends all o' (A i) N fun _ => True) (i : I') :
    Ends all c (L.run A i) (w' + (q + w * N)) P' := by
  have run (p : Prog Q R α) : ∀ s q N, Inv s → Ends all o p q P → Ends all o' p N (fun _ => True) →
      Ends all (Sum.elim c fun _ => false) (p.serve L.host s) (q + w * N) (P ·.1) := by
    induction p with
    | ret a => exact fun _ _ _ _ h _ => h
    | draw μ k ih => exact fun s q N i a b y hy => ih y s q N i (a y hy) (b y hy)
    | ask x k ih =>
      intro s q N i a b
      refine ((host x s i).bind fun r j => ih r.1 r.2 _ _ j (a.2 _) (b.2 _)).mono ?_
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le a.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le b.1
      simp only [Nat.add_sub_cancel_left, Nat.mul_add]; omega
  exact calls_keeps L.ν ((first i).bind fun y j => (run _ _ q N j (hA _).1 (hA _).2).bind fun r h => last _ _ h) _

variable {Y : Join}
theorem ends_above {S Z Z' : Oracles} {c : ((S.sum Z').Z ⊕ Q) ⊕ Z.Z → Bool} {o : (S.sum Z).Z → Bool}
    (hl : ∀ z, c (.inl (.inl (.inl z))) ≤ o (.inl z)) (hr : ∀ z, c (.inr z) ≤ o (.inr z)) {p : (S.sum Z).Code α} {n P}
    (hp : Ends all o p n P) : Ends all c (above (R := R) p) n P := hp.via <| by
  rintro (z | z)
  · exact ⟨Bool.toNat_le_toNat (hl z), fun _ => trivial⟩
  · exact ⟨Bool.toNat_le_toNat (hr z), fun _ => trivial⟩
/-- A step of the approvers costs at most `n`, if their tests cost `a` and a move of the root `r`. -/
theorem ends_desk {c : Q → Bool} (H : (y : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q) → σ → Prog Q R (Below Y y × σ))
    (g) (e : ∀ z t, H (.inl z) t = (·, t) <$> g z) {J : σ → Prop} {a : ℕ} {r : Y.root.Q → ℕ} {l : Y.leaf.Q → ℕ}
    (ha : ∀ i x k m, Ends all c ((approves i x k m).via g) a fun _ => True)
    (hr : ∀ x t, J t → Ends all c (H (.inr (.inl x)) t) (r x) (J ·.2)) (hl : ∀ x t, J t → Ends all c (H (.inr (.inr x)) t) (l x) (J ·.2))
    (x : Move Y) (u t) (j : J t) : Ends all c ((desk x u).serve H t)
      (match x with | .root x => r x | .leaf x => l x | .approve x _ => a + r x) (J ·.2) := by
  rcases x with x | x | ⟨x, k⟩
  · rw [desk_root]; split_ifs
    · exact (hr x t j).map fun _ h => h
    · exact j
  · exact desk_leaf H x u t ▸ (hl x t j).map fun _ h => h
  · rw [desk_approve H g e]
    cases Y.root.names x with
    | none => exact j
    | some m =>
      refine (ha _ x k m.2).bind ?_
      rintro (_ | f) -
      · exact j
      · exact (hr x t j).map fun _ h => h
theorem via_above (p : (Y.S.sum Y.Z₁).Code α) : p.via (fun z => above (Z' := Y.Z₀) (R := Y.root.R) (call z)) = above p :=
  congrArg p.via (funext fun _ => bind_ret _)

variable (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert)
/-- Marks on the calls of the game below, and none on private oracles. -/
abbrev below (c : Q → Bool) : Q ⊕ Z → Bool := Sum.elim c fun _ => false
section
variable {w₀ w₁ w : ℕ} {own : Bool} (ha : ∀ i x c m, Ends all (fun _ => true) (approves (Y := Y) i x c m) w fun _ => True)
include ha
theorem root_calls {J : Y.leaf.σ → Prop} (h : ∀ x s, J s → Ends all (own || ·.isLeft) (Y.leaf.host x s) w₁ (J ·.2)) (x s) (j : J s.2) :
    Ends all (Sum.elim Sum.isLeft fun _ => own) ((toRoot Y out).host (.inr x) s) (w₁ + w) (J ·.2.2) := by
  refine Ends.mono (Ends.map (ends_desk playLeaf _ (fun _ _ => rfl) (J := J) (a := w) (r := fun _ => 0) (l := fun _ => w₁)
    (fun i x k m => ?_) (fun x t j => ⟨le_rfl, fun _ => j⟩) (fun x t j => ?_) x s.1 s.2 j) fun _ h => h) ?_
  · rw [via_above]; exact ends_above (fun _ => le_rfl) (fun _ => Bool.le_true _) (ha i x k m)
  · exact ends_above (fun _ => by simp) (fun _ => by simp) (h x t j)
  · cases x <;> simp
theorem leaf_calls {J : Y.root.σ → Prop} (h : ∀ x s, J s → Ends all (own || ·.isLeft) (Y.root.host x s) w₀ (J ·.2)) (x s) (j : J s.2) :
    Ends all (Sum.elim Sum.isLeft fun _ => own) ((toLeaf Y out pick).host (.inr x) s) (w₀ + w) (J ·.2.2) := by
  refine Ends.mono (Ends.map (ends_desk playRoot (fun z => call (Sum.inl (Sum.inl z))) (fun _ _ => rfl) (J := J) (a := w)
    (r := fun _ => w₀) (l := fun _ => 0) (fun i x k m => ?_) (fun x t j => ?_) (fun x t j => ⟨le_rfl, fun _ => j⟩) x s.1 s.2 j)
    fun _ h => h) ?_
  · exact (ha i x k m).via fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact ends_above (fun _ => by simp) (fun _ => by simp) (h x t j)
  · cases x <;> simp [Nat.add_comm]
end
theorem silent {S Z Z' : Oracles} (p : Q → Bool) (k : (S.sum Z).Code α) :
    Ends all (below (Sum.elim (fun _ => false) p)) (above (Z' := Z') (R := R) k) 0 fun _ => True :=
  ends_above (fun _ => le_rfl) (fun _ => le_rfl) (ends_none k)
theorem root_moves (p x s) : Ends all (below (Sum.elim (fun _ => false) p)) ((toRoot Y out).host (.inr x) s)
    (Move.toRoot p (.inr x)).toNat fun _ => True := by
  refine Ends.mono (Ends.map (ends_desk playLeaf _ (fun _ _ => rfl) (J := fun _ => True) (a := 0) (r := fun x => (p x).toNat)
    (l := fun _ => 0) (fun i x k m => ?_) (fun x t j => ⟨le_rfl, fun _ => j⟩) (fun x t _ => silent p _) x s.1 s.2 trivial)
    fun _ h => h) ?_
  · rw [via_above]; exact silent p _
  · cases x <;> simp [Move.toRoot]
theorem leaf_moves (p x s) : Ends all (below (Sum.elim (fun _ => false) p)) ((toLeaf Y out pick).host (.inr x) s)
    (Move.toLeaf p (.inr x)).toNat fun _ => True := by
  refine Ends.mono (Ends.map (ends_desk playRoot (fun z => call (Sum.inl (Sum.inl z))) (fun _ _ => rfl) (J := fun _ => True)
    (a := 0) (r := fun _ => 0) (l := fun x => (p x).toNat) (fun i x k m => ?_) (fun x t _ => silent p _)
    (fun x t j => ⟨le_rfl, fun _ => j⟩) x s.1 s.2 trivial) fun _ h => h) ?_
  · exact (ends_none _).via fun _ => ⟨le_rfl, fun _ => trivial⟩
  · cases x <;> simp [Move.toLeaf]

theorem counts : Counts := by
  intro Y β out pick A all
  simp only [Join.Costs, Challenger.Works, within_iff]
  refine ⟨fun w₀ w₁ w q N ⟨⟨J₀, f₀, h₀⟩, ⟨J₁, f₁, h₁⟩, ha⟩ hA => ⟨fun i => ?_, fun i => ?_⟩, fun p n hA i => ?_, fun p n hA i => ?_⟩
  · refine Ends.mono (calls_run (toRoot Y out) (w := w₁ + w) (w' := w₁) (J₁ ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₁).map fun _ h => h) ?_ (P' := fun _ => True) (fun _ _ _ => trivial) hA i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    iterate 2 exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact (root_calls out ha h₁ x s j).mono (by simp)
  · refine Ends.mono (calls_run (toLeaf Y out pick) (w := w₀ + w) (w' := w₀) (J₀ ·.2)
      (fun _ => (ends_above (fun _ => le_rfl) (fun _ => le_rfl) f₀).map fun _ h => h) ?_ (P' := fun _ => True) (fun _ _ _ => trivial) hA i) (by nlinarith)
    rintro ((z | z | z) | x) s j
    · exact ⟨le_rfl, fun _ => j⟩
    · exact ⟨Nat.zero_le _, fun _ => j⟩
    · exact ⟨le_rfl, fun _ => j⟩
    · exact (leaf_calls out pick ha h₀ x s j).mono (by simp)
  · refine Ends.mono (calls_run (toRoot Y out) (w := 0) (w' := 0) (o' := Move.toRoot p) (fun _ => True)
      (fun _ => (silent p _).map fun _ h => h) ?_ (P' := fun _ => True) (fun _ _ _ => trivial) (fun i => ⟨hA i, hA i⟩) i) (by simp)
    rintro ((z | z | z) | x) s j
    iterate 3 exact ⟨le_rfl, fun _ => j⟩
    exact (root_moves out p x s).mono (by simp)
  · refine Ends.mono (calls_run (toLeaf Y out pick) (w := 0) (w' := 0) (o' := Move.toLeaf p) (fun _ => True)
      (fun _ => (silent p _).map fun _ h => h) ?_ (P' := fun _ => True) (fun _ _ _ => trivial) (fun i => ⟨hA i, hA i⟩) i) (by simp)
    rintro ((z | z | z) | x) s j
    iterate 3 exact ⟨le_rfl, fun _ => j⟩
    exact (leaf_moves out pick p x s).mono (by simp)
end NilasRoot
