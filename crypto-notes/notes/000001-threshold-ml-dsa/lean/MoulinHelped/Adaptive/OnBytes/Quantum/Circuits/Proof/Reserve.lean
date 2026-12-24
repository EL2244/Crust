import MoulinHelped.Adaptive.Proof.TopReserve
/-! # A layer with counted steps above a layer that keeps a reserve -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.OnBytes.Circuits
open Classical Function Common Common.Hop Quantum Quantum.Lifting
open Common.Hop.Pass (spends_up)
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {Inv : L.σ → Prop} {φ : L.σ → ℕ} {w₀ w : ℕ}
section
variable {I'' Q'' α'' Z₀ β : Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {L' : Layer I' R' α' I'' R'' α''} {o'' : Q'' → Bool}
  {c' : ℕ → ℕ} {Inv' : L'.σ → Prop} {ψ : L'.σ → ℕ} {w₀' w' : ℕ}
open Common.Hop.Made (spends_right calls_of_spends)
theorem spends_above (pr : L'.Profile o' o'' c') (st : Reserve L' o' (Sum.elim o'' fun _ => true) Inv' ψ w₀' w')
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P P' : β → ℕ → Prop} {a b N d : ℕ} {s : L'.σ}
    (u : Law.Spends (Sum.elim o' fun _ => true) p a P) (v : Law.Spends (onBelow (!o' ·)) p b P') (hs : Inv' s)
    (l : a * max 1 (c' 1) + b * w' + d + ψ s ≤ N) : Law.Spends (Sum.elim o'' fun _ => true) (p.serve (L'.inner V₀) s) N
      fun r m => Inv' r.2 ∧ ∃ a b, P r.1 a ∧ P' r.1 b ∧ a * max 1 (c' 1) + b * w' + d + ψ r.2 ≤ m := by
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
        exact spends_up (st.host x s (by simp [hx]) hs) (by omega) fun r j m hr lm => ih r.1 (u2 r.1) (v2 r.1) hr.1
          (by have := hr.2; rw [Nat.add_sub_cancel]; omega)
      · simp only [Sum.elim_inl, hx, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at u1 u2 v1 v2
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
        obtain ⟨f, e, wf⟩ := pr x s hx
        rw [Nat.add_mul] at l
        rw [e, Law.spends_map]
        exact Law.spends_of_calls (Pass.weigh_plain (wf 1)).calls (by omega) fun r m lm => ih r (u2 r) (v2 r) hs
          (show a * K + b * w' + d + ψ s ≤ m by omega)
    · have u1 : 1 ≤ a := u.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [Nat.add_mul] at l
      exact ⟨show 1 ≤ N by omega, fun r => ih r (u.2 r) (v.2 r) hs (show a * K + b * w' + d + ψ s ≤ N - 1 by omega)⟩
theorem reserve_below {m : ℕ} (pr : L'.Profile o' o'' c') (u : L.Steps o (Sum.elim o' fun _ => true) Inv w) (v : L.Steps o (onBelow (!o' ·)) Inv m)
    (st : Reserve L' o' (Sum.elim o'' fun _ => true) Inv' ψ w₀' w') (hl : ∀ a s, ∃ b, L.last a s = .ret b) :
    Reserve (L.comp L') o (Sum.elim o'' fun _ => true) (fun s => Inv s.1 ∧ Inv' s.2) (fun s => ψ s.2)
      (w * max 1 (c' 1) + m * w' + w₀') (w * max 1 (c' 1) + m * w') := by
  refine ⟨fun i => Law.spends_bind.2 (spends_right (spends_up (st.first i) (by omega) fun y j n hy l => ?_)),
    fun x s hx hs => ?_, fun a s hs => Law.calls_bind.2 ?_⟩
  · exact Law.spends_map.2 ((spends_above (d := 0) pr st (u.first y.1) (v.first y.1) hy.1
      (by have := hy.2; omega)).imp fun r _ ⟨h, _, _, ha, _, l⟩ => ⟨⟨ha, h⟩, (Nat.le_add_left ..).trans l⟩)
  · exact Law.spends_map.2 ((spends_above (d := 0) pr st (u.host x s.1 hx hs.1) (v.host x s.1 hx hs.1) hs.2
      (by omega)).imp fun r _ ⟨h, _, _, ha, _, l⟩ => ⟨⟨ha, h⟩, (Nat.le_add_left ..).trans l⟩)
  · obtain ⟨b, e⟩ := hl a s.1
    rw [e]
    exact calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (st.last b s.2 hs.2) (by omega))))
end
theorem _root_.MoulinHelped.Adaptive.Reserve.unrolled [Nonempty α'] {data : L.σ → T} {fits : T → Prop} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {kinds c m}
    (r : L.Reads o o' data ans c) (s : Reserve L o (Sum.elim o' fun _ => true) Inv φ w₀ w) (le : w₀ ≤ w) (f : ∀ s, Inv s → fits (data s))
    (u : Uniform L.ν kinds) (sm : Small o R) (sm' : Small o' R') (l : 2 * c 1 ≤ m) :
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
    fun b => ⟨_, List.mem_cons_self, below, cells, .refl _, ?_⟩⟩
  obtain ⟨caps, law⟩ := core_meets L A' (ok' := (Law.Plain (Sum.elim o' fun _ => true) · (c 1))) b hp usual
    (fun _ u => u.plain) (fun g t u => (Quantum.plain_served hp u.plain t).mono (one_mul _).le) own
  have v := unrolls _ _ (A.S.V × G) _ _ _ (Sum.elim o' fun _ => true) _ (codes (fun y => code' (R' y)) fun z => code' (L.V z)) _ q d _
    (fun | .inl y, hy => below y hy | .inr z, _ => cells z) caps
  exact ⟨fewer v.1 (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_right _ l), fun j => law j _ (v.2 j)⟩
end MoulinHelped.Adaptive.OnBytes.Circuits
