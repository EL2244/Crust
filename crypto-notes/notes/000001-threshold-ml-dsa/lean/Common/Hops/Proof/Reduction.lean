import Common.Hops.Proof.Widen
import Common.Hops.Proof.SolverShape
/-! # `Reduction` from the shape of a layer -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum Quantum.Lifting
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

theorem Small.mono {o o₂ : Q → Bool} (h : Small o R) (i : ∀ x, o₂ x → o x) : Small o₂ R := h.imp fun _ u x hx => u x (i x hx)
theorem small_of_kinds {o : Q → Bool} (kinds : List Type) (fin : ∀ β ∈ kinds, Finite β) (h : ∀ x, o x → R x ∈ kinds) :
    Small o R := ⟨(kinds.map Nat.card).sum, fun x hx => by
  have := fin _ (h x hx); have := Fintype.ofFinite (R x)
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (h x hx))⟩
theorem small_const {o : Q → Bool} (Y : Type) [Finite Y] : Small o fun _ => Y :=
  small_of_kinds [Y] (by simpa) fun _ _ => List.mem_singleton_self _

/-- The cut circuit keeps the counts on all branches, and a circuit that acts as it does on tables acts as the layer's run. -/
theorem core_meets (L : Layer I R α I' R' α') {o o'} (A : Quantum.Attacker I Q R α) {ok k q d h n}
    {ok' : Prog (Q' ⊕ L.Z) (Two R' L.V) A.S.V → Prop} (b : α')
    (hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) k L.host) (c : A.Meets o ok q d h)
    (plain : ∀ f, ok f → Law.Plain o f 1) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve L.host s))
    (own : L.Own o (Sum.elim o' fun _ => true) A.shadow n) :
    (core L o' A b (n + k * h)).Meets (Sum.elim o' fun _ => true) ok' q d (n + k * h) ∧
      ∀ i p, SameOnTables (Sum.elim o' fun _ => true) ((core L o' A b (n + k * h)).shadow i) p →
        SameOnTables o' (L.run A.shadow i) (aside L.ν p) := by
  obtain ⟨w, same⟩ := through_within L A hp c plain hok own
  obtain ⟨m, cut⟩ := trims _ _ _ _ (A.through L) _ ok' q d _ b w
  exact ⟨m, fun i p u => same_trans (fun σ g s _ => same i σ g s)
    (same_aside _ (same_trans (fun σ g s _ => cut i σ g s) u))⟩
theorem fewer {B : Quantum.Attacker I Q R α} {o ok q d h q' d'} (u : B.Meets o ok q d h) (hq : q ≤ q') (hd : d ≤ d') :
    B.Meets o ok q' d' h := ⟨u.1, fun i => (u.2 i).mono (fun _ v => v) hq hd le_rfl⟩

theorem reduces_layer : Reduces := by
  intro I Q α I' Q' α' T R R' _ L o o' data fits ans kinds c Inv w m r s f u sm sm' ways
  have plain (t x) (hx : o x) := Made.weigh_plain (r.weigh t x 1 hx)
  refine ⟨fun _ => rfl, r.host, plain, u, sm, sm', fun A q d h N hN => ⟨fun hA => ⟨fun i => ?_, ?_⟩, fun code inj hA => ?_⟩⟩
  · exact ((Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).2.2 fits Inv w N i f s).2 A q d h hA hN
  · obtain ⟨M₁, h₁⟩ := sm'
    obtain ⟨M₂, h₂⟩ := Widen.small_of_uniform u
    have below : Codes o' R' (Widen.tiny (M₁ + M₂)) := fun y hy => Widen.tiny_injective (h₁ y hy) (by omega)
    have cells (z) : Injective (Widen.tiny (M₁ + M₂) (L.V z)) := Widen.tiny_injective (h₂ z rfl) (by omega)
    have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) (c 1) L.host := fun x t hx => ⟨_, plain _ x hx, r.host t x hx⟩
    refine ⟨Fin (M₁ + M₂ + 1), inferInstance, inferInstance, _, _, fun b => ⟨below, cells, .refl _, ?_⟩⟩
    obtain ⟨caps, law⟩ := core_meets L A (ok' := (Law.Plain (Sum.elim o' fun _ => true) · (c 1))) b hp hA (fun _ u => u)
      (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) ((Pass.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s)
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
  have own : L.Own o (Sum.elim o' fun _ => true) A'.shadow (w * (N + 2)) :=
    Widen.shadow_padded G A ▸ (Pass.owns _ _ _ _ _ _ _ _ L o _ _ N hN).1 Inv w s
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
theorem forwards_of_reads {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {ans c} (r : L.Reads o o' data ans c)
    (h : ∀ t x, o x → (∃ v, ans t x = .ret v) ∨ ∃ (y : Q' ⊕ L.Z) (e : Two R' L.V y = R x),
      Sum.elim o' (fun _ => true) y = true ∧ ans t x = .ask y fun v => .ret (cast e v)) : Forwards L o o' := fun x s hx => by
  rw [r.host s x hx]
  rcases h (data s) x hx with ⟨v, e⟩ | ⟨y, t, hy, e⟩ <;> rw [e]
  exacts [.inl ⟨v, rfl⟩, .inr ⟨y, t, hy, rfl⟩]
/-- The form for a layer whose shape is known, with the routine left unnamed. -/
theorem Shaped.reduction [Nonempty α'] {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w k m kinds} {adds : Prop}
    (h : Shaped L o o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (u : Uniform L.ν kinds) (sm : Small o R)
    (sm' : Small o' R') (hm : 2 * k ≤ m ∨ (adds ∧ 2 ≤ k ∧ 2 * k - 1 ≤ m) ∨ (Forwards L o o' ∧ 1 ≤ m)) :
    ∃ ans, Reduction L o o' F data fits ans kinds k w m := by
  obtain ⟨ans, Inv, r, s, f, a⟩ := h
  subst hc
  obtain rfl : F = L.run := funext hF
  exact ⟨ans, reduces_layer _ _ _ _ _ _ _ _ _ L o o' data fits ans kinds c Inv w m r s f u sm sm'
    (hm.imp_right (Or.imp_left fun g => ⟨a g.1, g.2⟩))⟩
end Common.Hop
