import Refine.GyreHelpedBatch.Proof.SoundRun
import Refine.GyreHelpedBatch.Proof.SoundTapes
import GyreHelped.Engine.Proof.Sigma
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Circuit.Degrees
/-! # One view at each echo, and a passed batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

variable {O : Oracles} {g : Geometry} {S α β : Type} {K : Plan g.κ S β} {f : Fq → S} {fα : α → β}

/-- Two running helpers of one skeleton at echoes of one stage, name and digest hold one view. -/
theorem view_eq {H : Bytes × List Bytes → Prop} (hH : ∀ x y, H x → H y → O.digest x.1 x.2 = O.digest y.1 y.2 → x = y)
    (ok : ∀ V, EchoOk (K.run V)) {w w' : Part g α} {y y' : Helper g} (hK : Skel w K f fα) (hK' : Skel w' K f fα)
    (h : Going O w K H y) (h' : Going O w' K H y') {s} (e : y.Echoes O w s) (e' : y'.Echoes O w' s) (hr : y'.rid = y.rid)
    (hd : y'.dg = y.dg) : y'.view = y.view := by
  obtain ⟨bs, c, a⟩ := h.walk
  obtain ⟨bs', c', a'⟩ := h'.walk
  obtain rfl := c.unique hH c' hd.symm
  obtain ⟨-, k, hn, hs⟩ := e
  obtain ⟨-, k', hn', hs'⟩ := e'
  have r : K.run y.view = .echo (k.map f fα) := by rw [hK.run (O := O), hn]; rfl
  have r' : K.run y'.view = .echo (k'.map f fα) := by rw [hK'.run (O := O), hn']; rfl
  rw [stg_map y f fα] at hs
  rw [stg_map y' f fα] at hs'
  rw [hr] at a'
  rcases le_total y.view.length y'.view.length with hl | hl
  · obtain ⟨m, hm⟩ := a.along a' hl
    exact (echo_unique hm r r' (hs.trans hs'.symm) (ok _)).symm
  · obtain ⟨m, hm⟩ := a'.along a hl
    exact echo_unique hm r' r (hs'.trans hs.symm) (ok _)

/-- A setting of the model with the geometry, the corrupt helpers and the count of groups. -/
@[reducible] def setupOf (g : Geometry) (Ch : Finset (Fin g.M)) (B : ℕ) : Setup :=
  { g with N := 1, T := 1, levels := [], settingA := false, Ch := Ch, Cs := ∅, runs := 1, procs := 1, groups := B, len := 2 ^ 60 }
theorem setupOf_ok {Ch : Finset (Fin g.M)} (hg : Valid g) (h : #Ch ≤ g.h) (B : ℕ) : (setupOf g Ch B).Ok :=
  ⟨hg.1, le_rfl, le_rfl, by show 1 ≤ 1024; omega, h, by show #(∅ : Finset (Fin 1)) < 1; simp, fun _ h => (by cases h),
    List.nodup_nil, fun h => (by cases h), le_rfl⟩

/-- **Runs of the specification on one circuit.** The helpers' circuits have one shape `c₀` on all tapes. -/
theorem passes_true {p : Setup} (hp : p.Ok) {αP αL β : Type} (T : Three p α αP αL) (one : T.One) (c : Fin p.M → (ℕ → Fq) → Circ p.κ Fq α)
    (hc : ∀ a, T.c a = c a (T.τ a)) (c₀ : Circ p.κ PUnit.{1} β) (u : α → β)
    (shape : ∀ a σ, (c a σ).map (0 : Fq →ₗ[Fq] PUnit.{1}) u = c₀) {P : (Fin p.M → α) → Prop}
    (hP : ∀ a W, T.onPolys.run W = .pass a → T.cL.run.2 = T.atLanes a → (∀ i < T.n, (polys T.τ i).natDegree ≤ p.D₀) →
      P fun b => T.atPoint b a) : PassesTrue (g := p.toGeometry) p.Ch T.n T.nC c T.τ T.τ' P := by
  refine ⟨T.bad, T.bad_card, fun O w l hw hA hC j hj hs hb => ?_⟩
  have plan (a) (ha : a ∉ p.Ch) (σ σ') : (w a).plan σ σ' = batch p.toGeometry (pubAt a) T.n T.nC σ σ' (c a σ) := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hw a ha
    unfold Part.plan
    rw [h1, h2, h3, h4]
    rfl
  have last (a) (ha : a ∉ p.Ch) : ((w a).after O (l a)).plan O (w a) = T.onPoint a :=
    (congrArg₂ (w a).plan (hw a ha).2.2.2.2.1 (hw a ha).2.2.2.2.2).trans ((plan a ha _ _).trans (by rw [← hc]))
  have hK (a) (ha : a ∉ p.Ch) : Skel (w a) (batch p.toGeometry 0 T.n T.nC 0 0 c₀) (0 : Fq →ₗ[Fq] PUnit.{1}) u := fun σ σ' => by
    rw [plan a ha, Check.natural, shape]
    congr 1 <;> exact Subsingleton.elim _ _
  have run (a) (ha : a ∉ p.Ch) {l₀} (h : l₀ <+: l a) := (after_inv (O := O) (hK a ha) (H := Hashed O p.Ch w l) l₀ fun l₁ b h₁ =>
    ⟨⟨a, ha, l₁, b, h₁.trans h, .inl rfl⟩, ⟨a, ha, l₁, b, h₁.trans h, .inr rfl⟩⟩).2
  obtain ⟨l₀, b, k, o, hl₀, hs₀, hn₀, hok, hv, hn⟩ := after_passed (hK j hj) (l j) hs
  have hl₀' : l₀ <+: l j := (List.prefix_append _ _).trans hl₀
  set W := ((w j).after O l₀).view with hW
  rw [node_plan, last j hj, hv] at hn
  obtain ⟨W', e, hE⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hn
  obtain rfl : W = W' := (List.append_inj' e rfl).1
  have h2 : 2 ≤ takesIn W := Outputs.batch_final_takes _ _ _ _ _ _ _ (.inl hE)
  have hKW : (batch p.toGeometry 0 T.n T.nC 0 0 c₀).run W = .echo (.pass (u o)) := by
    rw [← hK j hj (T.τ j) (T.τ' j), Plan.run_map, plan j hj, ← hc, hE]; rfl
  have all (a) (ha : a ∉ p.Ch) : (∀ V ps, V ++ [.listed ps] <+: W → Took (w a) (T.onPoint a) V ps) ∧
      (((w a).after O (l a)).view = W ∨ ((w a).after O (l a)).view = W ++ [.echoed]) ∧
      ((w a).after O (l a)).rid = ((w j).after O (l j)).rid := by
    obtain ⟨l₁, hl₁, e₁, r₁, d₁⟩ := hA j hj l₀ b _ hl₀ ⟨hs₀, k, hn₀, rfl⟩ hok a ha
    have R := run a ha hl₁ e₁.1
    have ev := view_eq (fun x y hx hy e => by_contra fun ne => hC ⟨x, y, hx, hy, ne, e⟩) (ever_batch _ _ _ _ _ _ _).run (hK j hj) (hK a ha)
      (run j hj hl₀' hs₀) R ⟨hs₀, k, hn₀, rfl⟩ e₁ r₁ d₁
    have F := after_far (hK a ha) hl₁ e₁.1
    obtain ⟨bs, hwalk⟩ := F.walk
    refine ⟨fun V ps hV => ?_, ?_, F.rid.trans (r₁.trans (after_far (hK j hj) hl₀' hs₀).rid.symm)⟩
    · rw [← last a ha, plan_stays F.rid F.got F.view R.takes (ev ▸ h2)]
      exact R.lists V ps (ev ▸ hV)
    · rw [ev] at hwalk
      exact hwalk.last hKW
  obtain ⟨x, hx, h⟩ := Three.Accepted.true one hp (W := W) (fun a ha V ps hV => by
    obtain ⟨v, k, L, h1, h2, h3⟩ := (all a ha).1 V ps hV
    exact ⟨v, k, L, h1, (hw a ha).1 ▸ h2, h3⟩) hj hn (hv ▸ hb)
  have hx' : T.onPolys.run (W ++ [.echoed]) = .pass x := by rw [Plan.run_concat, hx]; rfl
  refine ⟨fun a => T.atPoint a x, fun a ha => ⟨?_, (all a ha).2.2⟩, hP x _ hx' h.1 h.2⟩
  unfold Helper.Keeps
  rw [node_plan, last a ha, one.point_run hp ha]
  rcases (all a ha).2.1 with e | e <;> rw [e]
  · exact .inl (by rw [hx]; rfl)
  · exact .inr (by rw [hx']; rfl)

theorem shares_of {p : Setup} (hp : p.Ok) {d : ℕ} {P : Fq[X]} {v : Fin p.M → Fq} (hd : d < #p.honest) (h : P.natDegree ≤ d)
    (hv : ∀ c, v c = P.eval (helperPt c)) : Shares (g := p.toGeometry) p.Ch d v (toLanes p.κ P) := by
  have e : Lagrange.interpolate (univ \ p.Ch) helperPt v = P := honestPoly_eq hp (h.trans_lt hd) fun c _ => (hv c).symm
  exact ⟨e ▸ h, by rw [e]⟩

theorem sound_holds : Sound := by
  intro g hg Ch hCh B A τ τ'
  have hp := setupOf_ok hg hCh B
  let τP := polys (p := setupOf g Ch B) τ
  refine passes_true hp ⟨_, _, τ, τ', fun a => Circuit.groups (At g.κ (helperPt a)) B A (τ a), Circuit.groups (lanePoly g.κ) B A τP,
      Circuit.groups LinearMap.id B A (lanesThrough Ch τ), fun a o b => (o b).map (evalAt (helperPt a)), fun o b => (o b).map (toLanes g.κ)⟩
    ⟨fun a ha => ?_, ?_, ⟨_, _, Circuit.groups 0 B A 0, fun o b => (o b).map (highCoeffs (#(setupOf g Ch B).honest)), fun o b => (o b).map (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)), ?_⟩⟩
    _ (fun _ => rfl) (Circuit.groups 0 B A 0) (fun o b => (o b).map (0 : Fq →ₗ[Fq] PUnit.{1})) (fun a σ => ?_) fun a W ha hcl hd => ?_
  · rw [Circuit.natural, polys_eval hp τ ha]; rfl
  · rw [Circuit.natural, toLanes_comp_lanePoly (show g.κ ≤ q by have := hg.1.small; omega)]; rfl
  · rw [Circuit.natural, Circuit.natural, lanes_high hp, polys_high hp]; rfl
  · rw [Circuit.natural]; congr 1 <;> exact Subsingleton.elim _ _
  unfold TrueGroups
  intro clear b
  obtain ⟨d1, d2, d3, d4⟩ := Outputs.batch_results _ _ _ _ _ _ _ (Circuit.degrees g.κ B g.D₀ A τP
    (by have : g.D₀ = g.h + g.κ - 1 := rfl; omega) hd) ha b
  rw [show clear = fun b => (a b).map (toLanes g.κ) from hcl]
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun k => shares_of hp hp.D₀_lt_honest (d1 k) fun _ => rfl,
    fun k => shares_of hp hp.D₀_lt_honest (d2 k) fun _ => rfl, fun k => shares_of hp hp.D₀_lt_honest (d3 k) fun _ => rfl, fun k => ?_⟩
  have := shares_of hp (Outputs.m_lt_honest hp) (d4 k) fun c => Show.value_evalAt (helperPt c) ((a b).m k)
  rwa [← Show.value_toLanes] at this

/-- The results of a circuit on tapes of degree at most `k` vanish above `k`, if the circuit read above `k` is one on no values. -/
theorem pass_high {g : Geometry} {n nC k : ℕ} {αP β β₀ : Type} {τ τ' : ℕ → Fq[X]} {c : Circ g.κ Fq[X] αP} {c₀ : Circ g.κ PUnit.{1} β₀}
    {u : αP → β} {u₀ : β₀ → β} (e : c.map (highCoeffs k) u = c₀.map (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)) u₀) {V a}
    (h : (batch g (lanePoly g.κ) n nC τ τ' c).run V = .pass a) : ∃ a₀, u a = u₀ a₀ := by
  have e2 := congrArg (Circ.map (0 : (ℕ → Fq) →ₗ[Fq] PUnit.{1}) id) e
  rw [Circ.map_map, Circ.map_map] at e2
  exact Sigma.pass_of_forget Check.natural g n nC (pub' := (0 : (Fin g.κ → Fq) →ₗ[Fq] PUnit.{1})) 0 0 e2 h

theorem products_low {L} (sl : Key.Slots L) (N : ℕ) (K base) {τ : ℕ → Fq[X]} {h : ℕ} (hd : ∀ i < N * 256 * sl.d, (τ i).natDegree ≤ h) :
    (Key.products (lanePoly 1) sl N K base τ).Results fun x => ∀ i p c, (x i p c).natDegree ≤ h := fun o i p c => by
  show (List.getD (o.mapIdx fun u ou => kept (lanePoly 1) (τ u) ou) (Key.prodPlace sl.d i p c) 0).natDegree ≤ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases o[Key.prodPlace sl.d i p c]? with
  | none => simp
  | some ou =>
    refine (natDegree_add_le _ _).trans (max_le (hd _ ?_) ((lanePoly_natDegree_le ou).trans (Nat.zero_le _)))
    have h1 : i.val * 256 + p.val + 1 ≤ N * 256 := by have := i.2; have := p.2; omega
    exact (Nat.add_lt_add_left c.2 _).trans_le ((Nat.succ_mul _ _).symm.trans_le (Nat.mul_le_mul_right _ h1))

theorem soundKey_holds : SoundKey := by
  intro M h hg Ch hCh τ τ'
  have hp := setupOf_ok hg hCh 0
  have hq : toLanes 1 ∘ₗ lanePoly 1 = LinearMap.id := toLanes_comp_lanePoly (by unfold q; omega)
  let τP := polys (p := setupOf (Key.geo M h) Ch 0) τ
  have low {P : Fq[X]} (e : highCoeffs (h + 1) P = 0) (v) (hv : ∀ c, v c = P.eval (helperPt c)) :
      Shares (g := Key.geo M h) Ch h v (toLanes 1 P) :=
    shares_of hp hp.h_lt_honest (Nat.le_of_lt_succ (natDegree_lt_of_highCoeffs (Nat.succ_pos h) e)) hv
  refine ⟨passes_true hp ⟨_, _, τ, τ', fun a => Key.circuit (At 1 (helperPt a)) (τ a), Key.circuit (lanePoly 1) τP,
      Key.circuit LinearMap.id (lanesThrough (g := Key.geo M h) Ch τ), fun a => Option.map (Key.Out1.map (evalAt (helperPt a))),
      Option.map (Key.Out1.map (toLanes 1))⟩
    ⟨fun a ha => ?_, ?_, ⟨_, _, Key.circuit 0 0, Option.map (Key.Out1.map (highCoeffs (#(setupOf (Key.geo M h) Ch 0).honest))),
      Option.map (Key.Out1.map (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq))), ?_⟩⟩
    _ (fun _ => rfl) (Key.circuit 0 0) (Option.map (Key.Out1.map (0 : Fq →ₗ[Fq] PUnit.{1}))) (fun a σ => ?_) fun a W ha hcl hd => ?_,
    fun {L} sl N K base => ?_⟩
  · rw [← Key.natural.1, polys_eval hp τ ha]; rfl
  · rw [← Key.natural.1, hq]; rfl
  · rw [← Key.natural.1, ← Key.natural.1, lanes_high hp, polys_high hp]; rfl
  · rw [← Key.natural.1]; congr 1 <;> exact Subsingleton.elim _ _
  · obtain ⟨a₀, e⟩ := pass_high (k := h + 1) (c₀ := Key.circuit 0 0) (u := Option.map (Key.Out1.map (highCoeffs (h + 1))))
      (u₀ := Option.map (Key.Out1.map (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)))) (by
        rw [Key.circuit_reads (lanePoly 1) τP (Sigma.cut Key.tapeLen τP) fun i hi => by simp [Sigma.cut, hi], ← Key.natural.1,
          ← Key.natural.1, Sigma.high_lanePoly, Sigma.high_cut (k := h) (n := Key.tapeLen) (τ := τP) hd]; rfl) ha
    rw [show (Key.circuit LinearMap.id (lanesThrough (g := Key.geo M h) Ch τ)).run.2 = a.map (Key.Out1.map (toLanes 1)) from hcl]
    cases a with
    | none => exact fun _ _ => rfl
    | some x => cases a₀ with
      | none => cases e
      | some x₀ =>
        have e := Option.some.inj e
        exact ⟨fun c => x.map (evalAt (helperPt c)), fun _ _ => rfl, fun i => low (congrFun (congrArg Key.Out1.s1 e) i) _ fun _ => rfl,
          fun i => low (congrFun (congrArg Key.Out1.s2 e) i) _ fun _ => rfl, fun i => low (congrFun (congrArg Key.Out1.rho e) i) _ fun _ => rfl,
          fun i => low (congrFun (congrArg Key.Out1.coins e) i) _ fun _ => rfl⟩
  let KP := polys (p := setupOf (Key.geo M h) Ch 0) K
  let bP := polys (p := setupOf (Key.geo M h) Ch 0) base
  let cP (σ : ℕ → Fq[X]) := Key.products (lanePoly 1) sl N (fun i e c => KP (i, e, c)) (fun p c => bP (p, c)) σ
  refine passes_true hp ⟨_, _, τ, τ', fun a => Key.products (At 1 (helperPt a)) sl N (fun i e c => K a (i, e, c)) (fun p c => base a (p, c)) (τ a),
      cP τP, Key.products LinearMap.id sl N (fun i e c => toLanes 1 (KP (i, e, c))) (fun p c => toLanes 1 (bP (p, c))) (toLanes 1 ∘ τP),
      fun a x i p c => evalAt (helperPt a) (x i p c), fun x i p c => toLanes 1 (x i p c)⟩
    ⟨fun a ha => ?_, ?_, ⟨_, _, Key.products 0 sl N 0 0 0, fun x i p c => highCoeffs (#(setupOf (Key.geo M h) Ch 0).honest) (x i p c),
      fun x i p c => (0 : PUnit.{1} →ₗ[Fq] (ℕ → Fq)) (x i p c), ?_⟩⟩
    _ (fun _ => rfl) (Key.products 0 sl N 0 0 0) (fun x i p c => (0 : Fq →ₗ[Fq] PUnit.{1}) (x i p c)) (fun a σ => ?_) fun a W ha hcl hd i p c => ?_
  · rw [← Key.natural.2.1, polys_eval hp τ ha]
    congr 1
    · exact _root_.funext fun i => _root_.funext fun e => _root_.funext fun c => congrFun (polys_eval hp K ha) (i, e, c)
    · exact _root_.funext fun p => _root_.funext fun c => congrFun (polys_eval hp base ha) (p, c)
  · rw [← Key.natural.2.1, hq]
  · rw [← Key.natural.2.1, ← Key.natural.2.1, lanes_high hp, polys_high hp]
    congr 1
    · exact _root_.funext fun i => _root_.funext fun e => _root_.funext fun c => congrFun (polys_high hp K) (i, e, c)
    · exact _root_.funext fun p => _root_.funext fun c => congrFun (polys_high hp base) (p, c)
  · rw [← Key.natural.2.1]; congr 1 <;> exact Subsingleton.elim _ _
  · have hr := products_low sl N (fun i e c => KP (i, e, c)) (fun p c => bP (p, c)) (τ := τP) hd
    exact (congrFun (congrFun (congrFun hcl i) p) c).symm ▸
      shares_of hp hp.h_lt_honest (Outputs.batch_results _ _ _ _ _ _ _ hr ha i p c) fun _ => rfl
end Refine.GyreHelpedBatch
