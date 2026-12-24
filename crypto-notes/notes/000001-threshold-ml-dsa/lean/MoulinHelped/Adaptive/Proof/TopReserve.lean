import MoulinHelped.Adaptive.Proof.TopPlan
import Common.Hops.Proof.Reduction
import Moulin.Proof.Chain.TopJoin
/-! # Layers that keep a reserve of calls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Function Common Common.Hop Quantum Quantum.Lifting
open Common.Hop.Pass (spends_up)
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {Inv : L.σ → Prop} {φ φ' : L.σ → ℕ} {w₀ w : ℕ}

theorem Reserve.wrapped {data : L.σ → T} {fits : T → Prop} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {c}
    (u : Reserve L o c Inv φ w₀ w) (f : ∀ s, Inv s → fits (data s)) (i) {p : Prog Q R α} {s N n}
    (hs : Inv s) (hp : Law.Calls (!o ·) p N) (l : w * N + w₀ + φ s ≤ n) : (L.wrap fits ans data i).Own o c p s n := by
  induction p generalizing s N n with
  | ret a => exact ⟨f s hs, Law.calls_mono (u.last a s hs) (by omega)⟩
  | draw q k ih => exact fun b hb => ih b hs (hp b hb) l
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := hp
    by_cases hx : o x
    · exact (if_pos hx).mpr ⟨f s hs, fun r => ih r hs (by simpa [hx] using h2 r) l⟩
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Nat.mul_add] at l
      exact (if_neg hx).mpr (spends_up (u.host x s hx hs) (by omega) fun y j j' hy lj => ih y.1 (N := N) hy.1 (h2 y.1)
        (by have := hy.2; omega))
theorem Reserve.mine {c} (u : Reserve L o c Inv φ w₀ w) {p : Prog Q R α} {s N n}
    (hs : Inv s) (hp : Law.Calls (!o ·) p N) (l : w * N + w₀ + φ s ≤ n) : L.Mine o c p s n := by
  induction p generalizing s N n with
  | ret a => exact Law.calls_mono (u.last a s hs) (by omega)
  | draw q k ih => exact fun b hb => ih b hs (hp b hb) l
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := hp
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r hs (by simpa [hx] using h2 r) l
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Nat.mul_add] at l
      exact (if_neg hx).mpr (spends_up (u.host x s hx hs) (by omega) fun y j j' hy lj => ih y.1 (N := N) hy.1 (h2 y.1)
        (by have := hy.2; omega))
theorem Reserve.own {c} (u : Reserve L o c Inv φ w₀ w) (l : w₀ ≤ w) {A : I → Prog Q R α} {N} (h : Sends o A N) :
    L.Own o c A (w * (N + 2)) := fun i =>
  spends_up (u.first i) (by rw [Nat.mul_add]; omega) fun y j j' hy lj => u.mine hy.1 (h y.1) (by
    have := hy.2; rw [Nat.mul_add] at lj; omega)
theorem Reserve.counted {data : L.σ → T} {fits : T → Prop} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)}
    (u : Reserve L o (Sum.elim o' fun _ => true) Inv φ w₀ w) (l : w₀ ≤ w) (f : ∀ s, Inv s → fits (data s)) (i)
    {A : I → Prog Q R α} {N} (h : Sends o A N) : (L.wrap fits ans data i).Counted o o' A (w * (N + 2)) :=
  spends_up (u.first i) (by rw [Nat.mul_add]; omega) fun y j j' hy lj => u.wrapped f i hy.1 (h y.1) (by
    have := hy.2; rw [Nat.mul_add] at lj; omega)
theorem spends_fewer {β : Type} {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R β} {n n' : ℕ} {P : β → Prop} {ψ : β → ℕ}
    (h : Law.Spends c p n fun y r => P y ∧ ψ y ≤ r) (e : n ≤ n') : Law.Spends c' p n' fun y r => P y ∧ ψ y ≤ r := by
  induction p generalizing n n' with
  | ret a => exact ⟨h.1, h.2.trans e⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) e
  | ask x k ih =>
    have : (c' x).toNat ≤ (c x).toNat := by
      cases e : c' x
      · simp
      · simp [l x e]
    exact ⟨(this.trans h.1).trans e, fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem Reserve.below (u : Reserve L o (Sum.elim o' fun _ => true) Inv φ w₀ w) : Reserve L o (onBelow o') Inv φ w₀ w := by
  have l : ∀ x : Q' ⊕ L.Z, onBelow o' x → Sum.elim o' (fun _ => true) x = true := fun
    | .inl _, h => h
    | .inr _, _ => rfl
  exact ⟨fun i => spends_fewer l (u.first i) le_rfl, fun x s a b => spends_fewer l (u.host x s a b) le_rfl,
    fun a s b => Moulin.Proof.Chain.calls_mark l (u.last a s b)⟩
theorem Reserve.mono {c w₀' w'} (u : Reserve L o c Inv φ w₀ w) (l₀ : w₀ ≤ w₀') (l : w ≤ w') : Reserve L o c Inv φ w₀' w' :=
  ⟨fun i => spends_fewer (fun _ h => h) (u.first i) l₀, fun x s a b => spends_fewer (fun _ h => h) (u.host x s a b) (by omega),
    fun a s b => Law.calls_mono (u.last a s b) l₀⟩

section
variable {I'' Q'' α'' Z₀ β : Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {L' : Layer I' R' α' I'' R'' α''} {o'' : Q'' → Bool}
  {c' : ℕ → ℕ} {Inv' : L'.σ → Prop} {w' : ℕ}
open Common.Hop.Made (spends_right calls_of_spends)
/-- A program with counts of marked calls and of messages, served by the layer below. What is left of both counts stays. -/
theorem spends_within (pr : L'.Profile o' o'' c') (st : L'.Steps o' (Sum.elim o'' fun _ => true) Inv' w')
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P P' : β → ℕ → Prop} {a b N d : ℕ} {s : L'.σ}
    (u : Law.Spends (Sum.elim o' fun _ => true) p a P) (v : Law.Spends (onBelow (!o' ·)) p b P') (hs : Inv' s)
    (l : a * max 1 (c' 1) + b * w' + d ≤ N) : Law.Spends (Sum.elim o'' fun _ => true) (p.serve (L'.inner V₀) s) N
      fun r m => Inv' r.2 ∧ ∃ a b, P r.1 a ∧ P' r.1 b ∧ a * max 1 (c' 1) + b * w' + d ≤ m := by
  have one := le_max_left 1 (c' 1); have two := le_max_right 1 (c' 1)
  generalize max 1 (c' 1) = K at one two l ⊢
  induction p generalizing a b N s with
  | ret y => exact ⟨hs, a, b, u, v, l⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) (v y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | z
    · refine spends_right ?_
      have u1 := u.1; have u2 := u.2; have v1 := v.1; have v2 := v.2
      cases hx : o' x
      · simp only [Sum.elim_inl, hx, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' v1
        rw [Nat.add_mul] at l
        exact Made.spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r m hr lm => ih r.1 (u2 r.1) (v2 r.1) hr
          (by rw [Nat.add_sub_cancel]; omega)
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        obtain ⟨f, e, wf⟩ := pr x s hx
        rw [Nat.add_mul] at l
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (Pass.weigh_plain (wf 1)).calls (by omega) fun r m lm => ih r (u2 r) (v2 r) hs
          (by rw [Nat.add_sub_cancel]; omega)
    · have u1 : 1 ≤ a := u.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.add_mul] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) hs (show a * K + b * w' + d ≤ N - 1 by omega)⟩
/-- A layer with reserves over a layer whose steps are bounded one by one. -/
theorem Reserve.comp {m₀ m : ℕ} (pr : L'.Profile o' o'' c') (u : Reserve L o (Sum.elim o' fun _ => true) Inv φ w₀ w)
    (v : Reserve L o (onBelow (!o' ·)) Inv φ' m₀ m) (st : L'.Steps o' (Sum.elim o'' fun _ => true) Inv' w') :
    Reserve (L.comp L') o (Sum.elim o'' fun _ => true) (fun s => Inv s.1 ∧ Inv' s.2) (fun s => φ s.1 * max 1 (c' 1) + φ' s.1 * w')
      (w₀ * max 1 (c' 1) + (m₀ + 1) * w') (w * max 1 (c' 1) + m * w') := by
  have keep {s : L.σ} {a b d n : ℕ} (ha : φ s ≤ a) (hb : φ' s ≤ b) (l : a * max 1 (c' 1) + b * w' + d ≤ n) :
      φ s * max 1 (c' 1) + φ' s * w' ≤ n :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)).trans (by omega)
  refine ⟨fun i => Law.spends_bind.2 (spends_right (Made.spends_up (st.first i) (by rw [Nat.add_mul]; omega) fun y n hy l => ?_)),
    fun x s hx hs => ?_, fun a s hs => Law.calls_bind.2 ?_⟩
  · exact Law.spends_map.2 ((spends_within (d := 0) pr st (u.first y.1) (v.first y.1) hy
      (by rw [Nat.add_mul] at l; omega)).imp fun r _ ⟨h, _, _, ha, hb, l⟩ => ⟨⟨ha.1, h⟩, keep ha.2 hb.2 l⟩)
  · exact Law.spends_map.2 ((spends_within (d := 0) pr st (u.host x s.1 hx hs.1) (v.host x s.1 hx hs.1) hs.2
      (by simp only [Nat.add_mul]; omega)).imp fun r _ ⟨h, _, _, ha, hb, l⟩ => ⟨⟨ha.1, h⟩, keep ha.2 hb.2 l⟩)
  · exact (spends_within (d := w') pr st (Law.calls_iff.1 (u.last a s.1 hs.1)) (Law.calls_iff.1 (v.last a s.1 hs.1)) hs.2
      (by rw [Nat.add_mul]; omega)).imp fun r _ ⟨h, _, _, _, _, l⟩ =>
        calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (st.last r.1 r.2 h) (by omega))))
end
/-- A layer that forwards oracle calls and keeps a reserve is a reduction. -/
theorem Reserve.reduction [Nonempty α'] {data : L.σ → T} {fits : T → Prop} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {kinds c m}
    (r : L.Reads o o' data ans c) (s : Reserve L o (Sum.elim o' fun _ => true) Inv φ w₀ w) (le : w₀ ≤ w) (f : ∀ s, Inv s → fits (data s))
    (u : Uniform L.ν kinds) (sm : Small o R) (sm' : Small o' R') (fw : Forwards L o o') (l : 1 ≤ m) :
    Reduction L o o' L.run data fits ans kinds (c 1) w m := by
  have plain (t x) (hx : o x) := Made.weigh_plain (r.weigh t x 1 hx)
  refine ⟨fun _ => rfl, r.host, plain, u, sm, sm', fun A q d h N hN => ⟨fun hA => ⟨fun i => ?_, ?_⟩, fun code inj hA => ?_⟩⟩
  · have b := builds _ _ _ _ _ _ _ _ (L.wrap fits ans data i) A A.shadow _ _ 1 _ q d h (Made.ok_wrap r fits i) hA fun _ => .refl _
    rw [Nat.one_mul] at b
    exact ⟨b.1, b.2.1, s.counted le f i hN, b.2.2.2 _ (s.counted le f i hN)⟩
  · obtain ⟨M₁, h₁⟩ := sm'
    obtain ⟨M₂, h₂⟩ := Widen.small_of_uniform u
    have below : Codes o' R' (Widen.tiny (M₁ + M₂)) := fun y hy => Widen.tiny_injective (h₁ y hy) (by omega)
    have cells (z) : Injective (Widen.tiny (M₁ + M₂) (L.V z)) := Widen.tiny_injective (h₂ z rfl) (by omega)
    have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) (c 1) L.host := fun x t hx => ⟨_, plain _ x hx, r.host t x hx⟩
    refine ⟨Fin (M₁ + M₂ + 1), inferInstance, inferInstance, _, _, fun b => ⟨below, cells, .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A (ok' := (Law.Plain (Sum.elim o' fun _ => true) · (c 1))) b hp hA (fun _ u => u)
      (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) (s.own le hN)
    have v := unrolls _ _ (Fin (M₁ + M₂ + 1)) _ _ _ (Sum.elim o' fun _ => true) _
      (codes (fun y => Widen.tiny _ (R' y)) fun z => Widen.tiny _ (L.V z)) _ q d _
      (fun | .inl y, hy => below y hy | .inr z, _ => cells z) caps
    exact ⟨v.1, fun j => law j _ (v.2 j)⟩
  obtain ⟨M₁, h₁⟩ := sm'
  obtain ⟨M₂, h₂⟩ := Widen.small_of_uniform u
  let G := Fin (M₁ + M₂ + 1)
  let code' (β : Type) (b : β) : A.S.V × G := if ∃ x, o x ∧ R x = β then (code β b, 0) else (0, Widen.tiny (M₁ + M₂) β b)
  have keep (x) (hx : o x) : code' (R x) = fun b => (code (R x) b, 0) := funext fun _ => if_pos ⟨x, hx, rfl⟩
  have one {β : Type} {M : ℕ} (e : Nonempty (β ↪ Fin M)) (l : M ≤ M₁ + M₂) : Injective (code' β) := fun a b ab => by
    by_cases g : ∃ x, o x ∧ R x = β
    · simp only [code', if_pos g] at ab
      obtain ⟨x, hx, rfl⟩ := g
      exact inj x hx (Prod.mk.inj ab).1
    · simp only [code', if_neg g] at ab
      exact Widen.tiny_injective e l (Prod.mk.inj ab).2
  have below : Codes o' R' code' := fun y hy => one (h₁ y hy) (by omega)
  have cells (z) : Injective (code' (L.V z)) := one (h₂ z rfl) (by omega)
  let A' := Widen.padded G A
  have usual : A'.Usual o (fun x => code' (R x)) q d h := ⟨(Widen.usual_padded G hA).1, fun i =>
    ((Widen.usual_padded G hA).2 i).mono (fun g ⟨x, hx, e⟩ => ⟨x, hx, e.trans (congrArg (Prog.ask x) (funext fun r => congrArg Prog.ret (congrFun (keep x hx) r).symm))⟩) le_rfl le_rfl le_rfl⟩
  have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) (c 1) L.host := fun x t hx => ⟨_, plain _ x hx, r.host t x hx⟩
  have own : L.Own o (Sum.elim o' fun _ => true) A'.shadow (w * (N + 2)) :=
    Widen.shadow_padded G A ▸ s.own le hN
  rw [← Widen.shadow_padded G A]
  refine ⟨G, inferInstance, inferInstance, code', fun z => code' (L.V z), fun x hx b => congrFun (keep x hx) b,
    fun b => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), below, cells, .refl _, ?_⟩⟩
  obtain ⟨caps, law⟩ := core_meets L A' (ok' := Skip.Known (Sum.elim o' fun _ => true)
    (codes (fun y => code' (R' y)) fun z => code' (L.V z))) b hp usual (fun _ u => u.plain) (fun g t ⟨x, hx, e⟩ => by
      rw [e, Prog.serve]
      rcases fw x t hx with ⟨v, e⟩ | ⟨y, ty, hy, e⟩ <;> rw [e]
      · exact .inr ⟨_, rfl⟩
      · refine .inl ⟨y, hy, congrArg (Prog.ask y) (funext fun v => congrArg Prog.ret ?_)⟩
        have (β γ : Type) (p : β = γ) (v : β) : code' γ (cast p v) = code' β v := by subst p; rfl
        rcases y with y | z <;> exact this _ _ ty v) own
  have v := pads _ _ _ _ (Common.Hop.core L o' A' b _) _ _ _ q d _ caps
  exact ⟨fewer v.1 (Nat.le_mul_of_pos_left _ l) (Nat.le_mul_of_pos_left _ l), fun j => law j _ (v.2 j)⟩
end MoulinHelped.Adaptive
