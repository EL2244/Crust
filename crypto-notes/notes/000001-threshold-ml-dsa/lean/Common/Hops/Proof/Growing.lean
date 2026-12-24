import Common.Hops.Statement.Growing
import Common.Hops.Proof.Reduction
/-! # `Growing` from the routine and the counts of a layer -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum Quantum.Lifting
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

theorem mine_of_own {L : Layer I R α I' R' α'} {o c fits ans} {data : L.σ → T} {i p s n}
    (u : (L.wrap fits ans data i).Own o c p s n) : L.Mine o c p s n := by
  induction p generalizing s n with
  | ret a => exact u.2
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (((if_pos hx).mp u).2 r)
    · exact (if_neg hx).mpr (Law.Spends.imp ((if_neg hx).mp u) fun r _ => ih r.1)
theorem grows_layer : Grows := by
  intro I Q α I' Q' α' T R R' L o o' data fits ans kinds c own m r s u sm sm' ways
  have mine (A N) (hN : Sends o A N) : L.Own o (Sum.elim o' fun _ => true) A (own N) :=
    fun i => Law.Spends.imp (s A N i hN) fun _ _ => mine_of_own
  have plain (t x) (hx : o x) := Made.weigh_plain (r.weigh t x 1 hx)
  refine ⟨fun _ => rfl, r.host, plain, u, sm, sm', fun A q d h N hN => ⟨fun hA => ⟨fun i => ?_, ?_⟩, fun code inj hA => ?_⟩⟩
  · have b := builds _ _ _ _ _ _ _ _ (L.wrap (fits N) ans data i) A A.shadow _ _ 1 _ q d h (Made.ok_wrap r _ i) hA fun _ => .refl _
    rw [Nat.one_mul] at b
    exact ⟨b.1, b.2.1, s _ N i hN, b.2.2.2 _ (s _ N i hN)⟩
  · obtain ⟨M₁, h₁⟩ := sm'
    obtain ⟨M₂, h₂⟩ := Widen.small_of_uniform u
    have below : Codes o' R' (Widen.tiny (M₁ + M₂)) := fun y hy => Widen.tiny_injective (h₁ y hy) (by omega)
    have cells (z) : Injective (Widen.tiny (M₁ + M₂) (L.V z)) := Widen.tiny_injective (h₂ z rfl) (by omega)
    have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) (c 1) L.host := fun x t hx => ⟨_, plain _ x hx, r.host t x hx⟩
    refine ⟨Fin (M₁ + M₂ + 1), inferInstance, inferInstance, _, _, fun b => ⟨below, cells, .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A (ok' := (Law.Plain (Sum.elim o' fun _ => true) · (c 1))) b hp hA (fun _ u => u)
      (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) (mine _ N hN)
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
  have above : Codes o R code' := fun x hx => keep x hx ▸ fun a b ab => inj x hx (Prod.mk.inj ab).1
  let A' := Widen.padded G A
  have usual : A'.Usual o (fun x => code' (R x)) q d h := ⟨(Widen.usual_padded G hA).1, fun i =>
    ((Widen.usual_padded G hA).2 i).mono (fun g ⟨x, hx, e⟩ => ⟨x, hx, e.trans (congrArg (Prog.ask x) (funext fun r => congrArg Prog.ret (congrFun (keep x hx) r).symm))⟩) le_rfl le_rfl le_rfl⟩
  have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) (c 1) L.host := fun x t hx => ⟨_, plain _ x hx, r.host t x hx⟩
  have own : L.Own o (Sum.elim o' fun _ => true) A'.shadow (own N) := Widen.shadow_padded G A ▸ mine _ N hN
  have run (g : Prog Q R A'.S.V) (t x) (hx : o x) (e : g = .ask x fun r => .ret (code' (R x) r)) :
      Prod.fst <$> g.serve L.host t = code' (R x) <$> ans (data t) x := by
    subst e
    show Prod.fst <$> (L.host x t).bind _ = _
    rw [r.host t x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
  have marked {side : ∀ z, L.V z → A.S.V × G} (i : ∀ z, Injective (side z)) :
      ∀ y, Sum.elim o' (fun _ => true) y = true → Injective (codes (fun y => code' (R' y)) side y)
    | .inl y, hy => below y hy
    | .inr z, _ => i z
  rw [← Widen.shadow_padded G A]
  rcases ways with l | ⟨add, two, l⟩ | ⟨fw, l⟩
  · refine ⟨G, inferInstance, inferInstance, code', fun z => code' (L.V z), fun x hx b => congrFun (keep x hx) b,
      fun b => ⟨_, List.mem_cons_self, below, cells, .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A' (ok' := (Law.Plain (Sum.elim o' fun _ => true) · (c 1))) b hp usual
      (fun _ u => u.plain) (fun g t u => (Quantum.plain_served hp u.plain t).mono (one_mul _).le) own
    have v := unrolls _ _ (A.S.V × G) _ _ _ _ _ _ _ q d _ (marked cells) caps
    exact ⟨fewer v.1 (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_right _ l), fun j => law j _ (v.2 j)⟩
  · obtain ⟨side, i, e'⟩ := add _ code'
    refine ⟨G, inferInstance, inferInstance, code', side, fun x hx b => congrFun (keep x hx) b,
      fun b => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below, fun z => i above z (cells z), .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A'
      (ok' := (Ends (Sum.elim o' fun _ => true) (codes (fun y => code' (R' y)) side) · (c 1))) b hp usual
      (fun _ u => u.plain) (fun g t ⟨x, hx, e⟩ => run g t x hx e ▸ e' (data t) x hx) own
    have v := Last.unrollsLast (core L o' A' b _) two (marked fun z => i above z (cells z)) caps
    exact ⟨fewer v.1 (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_right _ l), fun j => law j _ (v.2 j)⟩
  · refine ⟨G, inferInstance, inferInstance, code', fun z => code' (L.V z), fun x hx b => congrFun (keep x hx) b,
      fun b => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), below, cells, .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A' (ok' := Skip.Known (Sum.elim o' fun _ => true)
      (codes (fun y => code' (R' y)) fun z => code' (L.V z))) b hp usual (fun _ u => u.plain) (fun g t ⟨x, hx, e⟩ => by
        rw [e, Prog.serve]
        rcases fw x t hx with ⟨v, e⟩ | ⟨y, ty, hy, e⟩ <;> rw [e]
        · exact .inr ⟨_, rfl⟩
        · refine .inl ⟨y, hy, congrArg (Prog.ask y) (funext fun v => congrArg Prog.ret ?_)⟩
          have (β γ : Type) (p : β = γ) (v : β) : code' γ (cast p v) = code' β v := by subst p; rfl
          rcases y with y | z <;> exact this _ _ ty v) own
    have v := pads _ _ _ _ (core L o' A' b _) _ _ _ q d _ caps
    exact ⟨fewer v.1 (Nat.le_mul_of_pos_left _ l) (Nat.le_mul_of_pos_left _ l), fun j => law j _ (v.2 j)⟩
end Common.Hop
