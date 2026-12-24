import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
/-! # Weighted counts of calls, with a condition on the result -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the weights of the calls sum to at most n, and the result meets P. -/
def Pay (w : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw p k, n, P => ∀ b ∈ p.support, Pay w (k b) n P
  | .ask x k, n, P => w x ≤ n ∧ ∀ r, Pay w (k r) (n - w x) P
variable {w : Q → ℕ} {w' : Q' → ℕ} {n m : ℕ} {P P' : α → Prop} {T : β → Prop}
theorem Pay.mono {p : Prog Q R α} (h : Pay w p n P) (l : n ≤ m) (u : ∀ a, P a → P' a) : Pay w p m P' := by
  induction p generalizing n m with
  | ret a => exact u a h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Pay.up {p : Prog Q R α} (h : Pay w p n P) (l : n ≤ m) : Pay w p m P := h.mono l fun _ => id
theorem Pay.ret {a : α} (h : P a) : Pay w (pure a : Prog Q R α) n P := h
theorem Pay.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Pay w p n P) (h' : ∀ a, P a → Pay w (f a) m T) : Pay w (p >>= f) (n + m) T := by
  show Pay w (p.bind f) _ _
  induction p generalizing n with
  | ret a => exact (h' a h).up (Nat.le_add_left ..)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).up (by have := h.1; omega)⟩
theorem Pay.map {p : Prog Q R α} (f : α → β) (h : Pay w p n fun a => T (f a)) : Pay w (f <$> p) n T :=
  Pay.bind (m := 0) (f := fun a => pure (f a)) h fun _ => id
theorem Pay.ask (x : Q) (f : R x → α) (h : w x ≤ n) (u : ∀ r, P (f r)) : Pay w (.ask x fun y => .ret (f y)) n P := ⟨h, u⟩
theorem Pay.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Pay w (f j) n fun _ => True) : Pay w (Common.each k f) (k * n) fun _ => True := by
  induction k with
  | zero => trivial
  | succ k ih => exact ((h 0).bind fun _ _ => (ih fun j => h j.succ).bind (m := 0) fun _ _ => .ret trivial).up (by simp [Nat.succ_mul, Nat.add_comm])
theorem Pay.mapM {f : γ → Prog Q R α} (l : List γ) (h : ∀ j ∈ l, Pay w (f j) n fun _ => True) :
    Pay w (l.mapM f) (l.length * n) fun y => y.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a (.head _)).bind fun _ _ => (ih fun j m => h j (.tail _ m)).bind (m := 0) fun _ e => .ret (congrArg (· + 1) e)).up
      (by simp [Nat.succ_mul, Nat.add_comm])
theorem Pay.mapM' {f : γ → Prog Q R α} (l : List γ) {k} (hk : l.length ≤ k) (h : ∀ j ∈ l, Pay w (f j) n fun _ => True) :
    Pay w (l.mapM f) (k * n) fun y => y.length ≤ k := (Pay.mapM l h).mono (Nat.mul_le_mul_right _ hk) fun _ e => e ▸ hk
theorem Pay.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Pay w p n P) (u : ∀ x, Pay w' (r x) (w x) fun _ => True) :
    Pay w' (p.via r) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact (Pay.bind (p := r x) (u x) fun y _ => ih y (h.2 y)).up (Nat.add_sub_of_le h.1).le
theorem Pay.serve {p : Prog Q R α} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Pay w p n P) (u : ∀ x s, Pay w' (r x s) (w x) fun _ => True) (s) :
    Pay w' (p.serve r s) n fun y => P y.1 := by
  induction p generalizing n s with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact (Pay.bind (p := r x s) (u x s) fun y _ => ih y.1 (h.2 y.1) y.2).up (Nat.add_sub_of_le h.1).le
theorem Pay.free (p : Prog Q R α) : Pay (fun _ => 0) p 0 fun _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem Pay.ofCalls {c : Q → Bool} {p : Prog Q R α} {k} (h : Law.Calls c p n) (u : ∀ x, w x ≤ (c x).toNat * k) : Pay w p (n * k) fun _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨(u x).trans (Nat.mul_le_mul_right _ h.1), fun r => (ih r (h.2 r)).up (by have := u x; rw [Nat.sub_mul]; omega)⟩
theorem Pay.spends {c : Q → Bool} {p : Prog Q R α} {U : α → ℕ → Prop} (h : Pay (fun x => (c x).toNat) p n P) (l : n ≤ m)
    (u : ∀ a k, P a → m - n ≤ k → U a k) : Law.Spends c p m U := by
  induction p generalizing n m with
  | ret a => exact u a m h (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) l u
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a k y z => u a k y (by have := h.1; dsimp only at *; omega)⟩
theorem Pay.calls {c : Q → Bool} {p : Prog Q R α} (h : Pay (fun x => (c x).toNat) p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- A first step, a host that keeps a condition and pays k for each message and j for each call, and a last step. -/
theorem Pay.play {I : Type} {o : Q → Bool} {first : Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' β}
    {Inv : σ → Prop} {a k j z : ℕ} (h₁ : Pay w' first a fun y => Inv y.2) (h₂ : ∀ x s, Inv s → Pay w' (host x s) (if o x then j else k) fun y => Inv y.2)
    (h₃ : ∀ y s, Inv s → Pay w' (last y s) z fun _ => True) {A : I → Prog Q R α} {M q} (hM : Common.Sends o A M) (hq : j = 0 ∨ ∀ i, Law.Calls o (A i) q) :
    Pay w' (Hop.play first host last A) (a + (k * M + j * q + z)) fun _ => True := by
  refine h₁.bind fun y hy => Pay.bind (P := fun r => Inv r.2) ?_ fun r hr => h₃ _ _ hr
  replace hM := hM y.1; replace hq := hq.imp_right (· y.1)
  generalize A y.1 = p at hM hq; generalize y.2 = s at hy
  induction p generalizing M q s with
  | ret a => exact hy
  | draw d f ih => exact fun b hb => ih b (hM b hb) (hq.imp_right (· b hb)) s hy
  | ask x f ih =>
    refine (Pay.bind (p := host x s) (h₂ x s hy) fun r hr => ih r.1 (hM.2 r.1) (hq.imp_right (·.2 r.1)) r.2 hr).up ?_
    have := hM.1
    cases e : o x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_true, if_false] at this ⊢
    · obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      simp [Nat.mul_succ]; omega
    · rcases hq with rfl | hq
      · simp
      · have := hq.1; simp only [e, Bool.toNat_true] at this
        obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp [Nat.mul_succ]; omega

/-! ## Counts that are saved up -/
/-- On each path the weights of the calls sum to at most n, and the result meets U with what is left. -/
def Owe (w : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, U => U a n
  | .draw p k, n, U => ∀ b ∈ p.support, Owe w (k b) n U
  | .ask x k, n, U => w x ≤ n ∧ ∀ r, Owe w (k r) (n - w x) U
section
variable {U U' : α → ℕ → Prop} {W : β → ℕ → Prop}
theorem Owe.imp {p : Prog Q R α} (h : Owe w p n U) (u : ∀ a k, U a k → U' a k) : Owe w p n U' := by
  induction p generalizing n with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Owe.add {p : Prog Q R α} (h : Owe w p n U) (c : ℕ) : Owe w p (n + c) fun a k => ∃ j, U a j ∧ k = j + c := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem Owe.up {p : Prog Q R α} (h : Owe w p n U) (l : n ≤ m) (u : ∀ a j k, U a j → j + (m - n) = k → U' a k) : Owe w p m U' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (h.add d).imp fun a k ⟨j, v, e⟩ => u a j k v (by omega)
theorem Owe.bind {p : Prog Q R α} {g : α → Prog Q R β} (h : Owe w p n fun a k => Owe w (g a) k W) : Owe w (p >>= g) n W := by
  show Owe w (p.bind g) _ _
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Owe.map {p : Prog Q R α} (g : α → β) (h : Owe w p n fun a => W (g a)) : Owe w (g <$> p) n W := Owe.bind (g := fun a => pure (g a)) h
theorem Pay.owe {p : Prog Q R α} (h : Pay w p n P) (l : n ≤ m) (u : ∀ a k, P a → m - n ≤ k → U a k) : Owe w p m U := by
  induction p generalizing n m with
  | ret a => exact u a m h (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) l u
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a k y z => u a k y (by have := h.1; omega)⟩
theorem Owe.pay {p : Prog Q R α} (h : Owe w p n U) (u : ∀ a k, U a k → k ≤ n → P a) : Pay w p n P := by
  induction p generalizing n with
  | ret a => exact u a n h le_rfl
  | draw q f ih => exact fun b hb => ih b (h b hb) u
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) fun a k y z => u a k y (z.trans (Nat.sub_le ..))⟩
theorem Owe.rest {p : Prog Q R α} {g : α → Prog Q R β} (h : Owe w p n fun a k => Pay w (g a) k T) : Pay w (p >>= g) n T :=
  (Owe.bind (W := fun b _ => T b) (h.imp fun _ _ v => v.owe le_rfl fun _ _ y _ => y)).pay fun _ _ y _ => y
theorem Owe.spends {c : Q → Bool} {p : Prog Q R α} (h : Owe (fun x => (c x).toNat) p n U) : Law.Spends c p n U := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A host that pays for each call from the weight of the call and from what its state has saved. -/
theorem Owe.serve {p : Prog Q R α} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} {Has : σ → ℕ → Prop} (h : Owe w p n U)
    (u : ∀ x s m, Has s m → Owe w' (r x s) (m + w x) fun y k => Has y.2 k) {s} (hs : Has s m) :
    Owe w' (p.serve r s) (m + n) fun y k => ∃ j l, U y.1 j ∧ Has y.2 l ∧ k = l + j := by
  induction p generalizing n m s with
  | ret a => exact ⟨n, m, h, hs, rfl⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) hs
  | ask x k ih =>
    refine Owe.bind (p := r x s) ((u x s m hs).up (Nat.add_le_add_left h.1 _) fun y j l v e => ?_)
    have := ih y.1 (h.2 y.1) v
    rwa [show j + (n - w x) = l by have := h.1; omega] at this
theorem Owe.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Owe w p n U) (u : ∀ x, Pay w' (r x) (w x) fun _ => True)
    (up : ∀ a j k, U a j → j ≤ k → U a k) : Owe w' (p.via r) n U := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact Owe.bind (p := r x) ((u x).owe h.1 fun y _ _ l => ih y ((h.2 y).up l fun a j _ v e => up a j _ v (e ▸ Nat.le_add_right ..)))
theorem Owe.passOn {p : Prog Q R α} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Owe w p n U) (u : ∀ x s, Pay w' (r x s) (w x) fun _ => True)
    (up : ∀ a j k, U a j → j ≤ k → U a k) (s) : Owe w' (p.serve r s) n fun y => U y.1 := by
  have := h.serve (Has := fun _ _ => True) (fun x s m _ => (u x s).owe (Nat.le_add_left ..) fun _ _ _ _ => trivial) (s := s) (m := 0) trivial
  rw [Nat.zero_add] at this
  exact this.imp fun y k ⟨j, l, v, _, e⟩ => up _ j k v (by omega)
end
theorem Pay.both_calls {o : Q → Bool} {p : Prog Q R α} {j k q M : ℕ} (hM : Law.Calls (!o ·) p M) (hq : j = 0 ∨ Law.Calls o p q) :
    Pay (fun x => if o x then j else k) p (k * M + j * q) fun _ => True := by
  induction p generalizing M q with
  | ret a => trivial
  | draw d f ih => exact fun b hb => ih b (hM b hb) (hq.imp_right (· b hb))
  | ask x f ih =>
    have := hM.1
    have next r := ih r (hM.2 r) (hq.imp_right (·.2 r))
    cases e : o x <;> simp only [Pay, e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_true, if_false] at this next ⊢
    · obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      exact ⟨by rw [Nat.mul_succ]; omega, fun r => (next r).up (by simp [Nat.mul_succ]; omega)⟩
    · rcases hq with rfl | hq
      · exact ⟨Nat.zero_le _, fun r => (next r).up (by simp)⟩
      · have := hq.1; simp only [e, Bool.toNat_true] at this
        obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        exact ⟨by rw [Nat.mul_succ]; omega, fun r => (next r).up (by simp [Nat.mul_succ]; omega)⟩
theorem Pay.aside {Z : Type} {V : Z → Type} {w : Q ⊕ Z → ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} (ν) (h : Pay w p n P) :
    Pay (fun x => w (.inl x)) (aside ν p) n P := by
  refine Pay.map _ (h.serve (fun x s => ?_) _)
  rcases x with x | x
  · exact .ask x _ le_rfl fun _ => trivial
  · simp only [Common.keeps]; cases s x; exacts [fun _ _ => trivial, trivial]

section
variable {I I' I'' α' α'' Q'' : Type} {R'' : Q'' → Type}
/-- The first step pays v, an answer to a message k and the last step z, beside what the state has saved. -/
structure Saves (L : Common.Layer I R α I' R' α') (o : Q → Bool) (w : Q' ⊕ L.Z → ℕ) (Has : L.σ → ℕ → Prop) (v k z : ℕ) : Prop where
  first : ∀ i, Owe w (L.first i) v fun y m => Has y.2 m
  host : ∀ x s m, ¬ o x → Has s m → Owe w (L.host x s) (m + k) fun y m => Has y.2 m
  last : ∀ a s m, Has s m → Pay w (L.last a s) (m + z) fun _ => True
  up : ∀ s m m', Has s m → m ≤ m' → Has s m'
variable {L : Common.Layer I R α I' R' α'} {o : Q → Bool} {Has : L.σ → ℕ → Prop} {v k z j M q : ℕ} {A : I → Prog Q R α}
theorem Saves.own {c : Q' ⊕ L.Z → Bool} (h : Saves L o (fun x => (c x).toNat) Has v k z) (hM : Common.Sends o A M) (l : v + (k * M + z) ≤ n) :
    L.Own o c A n := by
  have (p : Prog Q R α) : ∀ M s m n, Law.Calls (!o ·) p M → Has s m → m + (k * M + z) ≤ n → L.Mine o c p s n := by
    induction p with
    | ret y => exact fun M s m n _ i l => Law.calls_mono (h.last y s m i).calls (by omega)
    | draw d f ih => exact fun M s m n v i l b hb => ih b M s m n (v b hb) i l
    | ask x f ih =>
      intro M s m n v i l
      rw [Layer.Mine]; split_ifs with w
      · exact fun r => ih r M s m n (by simpa [w] using v.2 r) i l
      have : 1 ≤ M := by simpa [w] using v.1
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [Nat.mul_succ] at l
      exact ((h.host x s m w i).up (by omega) fun y a b i' e => ih y.1 M y.2 a b (by simpa [w] using v.2 y.1) i' (by omega)).spends
  exact fun i => ((h.first i).up (by omega) fun y a b i' e => this _ M y.2 a b (hM y.1) i' (by omega)).spends
theorem Saves.serves {w : Q' ⊕ L.Z → ℕ} (h : Saves L o w Has v k z) (ora : ∀ x s, o x → Pay w (L.host x s) j fun y => y.2 = s) (x s m) (i : Has s m) :
    Owe w (L.host x s) (m + if o x then j else k) fun y m => Has y.2 m := by
  split_ifs with u
  exacts [(ora x s u).owe (Nat.le_add_left ..) fun y a e l => e ▸ h.up s m a i (by omega), h.host x s m u i]
theorem Saves.run {w : Q' ⊕ L.Z → ℕ} (h : Saves L o w Has v k z) (ora : ∀ x s, o x → Pay w (L.host x s) j fun y => y.2 = s)
    (hM : Common.Sends o A M) (hq : j = 0 ∨ ∀ i, Law.Calls o (A i) q) (i) :
    Pay (fun x => w (.inl x)) (L.run A i) (v + (k * M + j * q + z)) fun _ => True := by
  refine Pay.aside _ (Owe.rest ((h.first i).up (Nat.le_add_right ..) fun y a b i' e => Owe.rest ?_))
  refine (((Pay.both_calls (k := k) (hM y.1) (hq.imp_right (· y.1))).owe (U := fun _ _ => True) le_rfl fun _ _ _ _ => trivial).serve (h.serves ora) i').up (by omega)
    fun r _ _ ⟨_, l, _, u, _⟩ e => (h.last r.1 r.2 l u).up (by omega)
theorem Owe.right {Z₀ Z : Type} {V₀ : Z₀ → Type} {V : Z → Type} {w : Q ⊕ Z₀ ⊕ Z → ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} {U}
    (h : Owe (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) p n U) : Owe w (right (V₀ := V₀) p) n U := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The upper layer pays j for a call and k' for a message to the lower layer. -/
theorem Saves.comp {L' : Common.Layer I' R' α' I'' R'' α''} {o' : Q' → Bool} {w : Q'' ⊕ L.Z ⊕ L'.Z → ℕ} {Has' : L'.σ → ℕ → Prop} {v' k' z' : ℕ}
    (h : Saves L o (Sum.elim (fun x => if o' x then j else k') fun z => w (.inr (.inl z))) Has v k z)
    (h' : Saves L' o' (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) Has' v' k' z')
    (ora : ∀ x s, o' x → Pay (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) (L'.host x s) j fun y => y.2 = s) :
    Saves (L.comp L') o w (fun s m => ∃ a b, Has s.1 a ∧ Has' s.2 b ∧ b + a ≤ m) (v' + v) k (z + z') := by
  have low (x : Q' ⊕ L.Z) (s m) (i : Has' s m) : Owe w (L'.inner L.V x s) (m + Sum.elim (fun x => if o' x then j else k') (fun z => w (.inr (.inl z))) x)
      fun y m => Has' y.2 m := by
    rcases x with x | x
    exacts [(h'.serves ora x s m i).right, ⟨Nat.le_add_left .., fun _ => h'.up s m _ i (by simp)⟩]
  refine ⟨fun i => Owe.bind (Owe.right ((h'.first i).up (Nat.le_add_right ..) fun y a b i' e => Owe.map _ ?_)), fun x s m u ⟨a, b, i, i', l⟩ => Owe.map _ ?_,
    fun y s m ⟨a, b, i, i', l⟩ => Owe.rest ?_,
    fun s m m' ⟨a, b, i, i', l⟩ l' => ⟨a, b, i, i', l.trans l'⟩⟩
  · exact ((h.first y.1).serve low i').up (by omega) fun r _ _ ⟨c, d, u, u', _⟩ _ => ⟨c, d, u, u', by omega⟩
  · exact ((h.host x s.1 a u i).serve low i').up (by omega) fun r _ _ ⟨c, d, u, u', _⟩ _ => ⟨c, d, u, u', by omega⟩
  · exact (((h.last y s.1 a i).owe (U := fun _ _ => True) le_rfl fun _ _ _ _ => trivial).serve low i').up (by omega) fun r _ _ ⟨c, d, _, u', _⟩ _ =>
      (Owe.right ((h'.last r.1 r.2 d u').owe (U := fun _ _ => True) le_rfl fun _ _ _ _ => trivial)).pay (fun _ _ _ _ => trivial) |>.up (by omega)
end

/-! ## Values that calls name -/
/-- The set of named values after each path meets U. -/
def Lists (f : Q → Option β) : Prog Q R α → Finset β → (α → Finset β → Prop) → Prop
  | .ret a, S, U => U a S
  | .draw p k, S, U => ∀ b ∈ p.support, Lists f (k b) S U
  | .ask x k, S, U => ∀ r, Lists f (k r) ((f x).elim S (insert · S)) U
variable {f : Q → Option β} {S K : Finset β}
theorem Lists.few {p : Prog Q R α} (h : Lists f p S fun _ S => #S ≤ n) : Few f p S n := by
  induction p generalizing S with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Lists.bind {p : Prog Q R α} {g : α → Prog Q R γ} {U : α → Finset β → Prop} {U' : γ → Finset β → Prop} (h : Lists f p S U)
    (h' : ∀ a S, U a S → Lists f (g a) S U') : Lists f (p >>= g) S U' := by
  show Lists f (p.bind g) _ _
  induction p generalizing S with
  | ret a => exact h' a S h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Lists.mono {p : Prog Q R α} {U U' : α → Finset β → Prop} (h : Lists f p S U) (u : ∀ a S, U a S → U' a S) : Lists f p S U' := by
  induction p generalizing S with
  | ret a => exact u a S h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
/-- The weight of a call that names a value outside K. -/
def outside (f : Q → Option β) (K : Finset β) (x : Q) : ℕ := if ∀ y ∈ f x, y ∈ K then 0 else 1
theorem Pay.named {p : Prog Q R α} (h : Pay (outside f K) p 0 P) (l : S ⊆ K) : Lists f p S fun a S => P a ∧ S ⊆ K := by
  induction p generalizing S with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    refine fun r => ih r ((h.2 r).up (Nat.sub_le ..)) ?_
    have : ∀ y ∈ f x, y ∈ K := by_contra fun u => by have := h.1; rw [outside, if_neg u] at this; omega
    cases e : f x with
    | none => exact l
    | some y => exact insert_subset (this y e) l
/-- Each message names at most one new value. -/
theorem Lists.play {I : Type} {o : Q' → Bool} {first : Prog Q R (I × σ)} {host : (x : Q') → σ → Prog Q R (R' x × σ)} {last : α → σ → Prog Q R γ}
    {Inv : σ → Finset β → Prop} (h₁ : Pay (outside f ∅) first 0 fun y => Inv y.2 ∅)
    (h₂ : ∀ x s K S, Inv s K → S ⊆ K → Lists f (host x s) S fun y S => ∃ K', Inv y.2 K' ∧ S ⊆ K' ∧ #K' ≤ #K + (!o x).toNat)
    (h₃ : ∀ y s K, Pay (outside f K) (last y s) 0 fun _ => True) {A : I → Prog Q' R' α} {M} (hM : Common.Sends o A M) :
    Few f (Hop.play first host last A) ∅ M := by
  refine Lists.few ((h₁.named (Subset.refl _)).bind fun y S ⟨hy, hS⟩ => Lists.bind (U := fun r S => ∃ K, S ⊆ K ∧ #K ≤ M) ?_
    fun r S ⟨K, l, c⟩ => ((h₃ _ _ K).named l).mono fun _ _ u => (card_le_card u.2).trans c)
  have (p : Prog Q' R' α) : ∀ m s K S, Law.Calls (!o ·) p m → Inv s K → S ⊆ K → Lists f (p.serve host s) S fun _ S => ∃ K', S ⊆ K' ∧ #K' ≤ #K + m := by
    induction p with
    | ret a => exact fun m s K S _ _ l => ⟨K, l, Nat.le_add_right ..⟩
    | draw d g ih => exact fun m s K S c i l b hb => ih b m s K S (c b hb) i l
    | ask x g ih =>
      exact fun m s K S c i l => Lists.bind (p := host x s) (h₂ x s K S i l) fun r S ⟨K', i', l', k⟩ =>
        (ih r.1 _ r.2 K' S (c.2 r.1) i' l').mono fun _ _ ⟨K'', u, v⟩ => ⟨K'', u, by have := c.1; dsimp only at *; omega⟩
  simpa using this _ M _ ∅ S (hM y.1) hy hS
end MoulinMajority.Adaptive.Sealed.OnBytes
