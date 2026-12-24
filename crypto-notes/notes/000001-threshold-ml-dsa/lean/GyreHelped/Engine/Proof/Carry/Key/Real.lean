import GyreHelped.Engine.Proof.Carry.Key.Phases
import GyreHelped.Engine.Proof.Carry.Key.Sealed
import GyreHelped.Engine.Proof.Key.Generates
/-! # Batch 1 on the moved table gives the drawn key

Let the game's table reach the cell with no luck and be the simulator's table moved (`Moved`) by the change of batch 1's clear tape
that Generates gives for a drawn key (`Ctx`). Then the honest helpers' results of batch 1 differ by `Z_{C'}` times one gap, with no
gap in the coin's sharings (`Ctx.one`); read at 0 on the game's table they are the drawn key and seed (`Ctx.atZero`); the premises
of Hides hold on the simulator's table, so batch 1 sends the same (`Ctx.sends_one`); and each sealed list that an honest helper
accepts opens the drawn seed and its `t` (`Ctx.rho`, `Ctx.tee`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- Batch 1's clear tape in the cell, read at 0 through `J (h + 1)`. -/
def valOne (sl : Key.Slots L) (π : State p L) (r : Run p) (ω : Table p L) : Key.Tape :=
  fun i => through (p.J (p.h + 1)) 0 fun b => cellTape sl ω π r b 1 i
/-- The holders' keys as the helpers hold them in the share form, read at 0 through `J (h + 1)`, by coordinates. -/
def valKey (sl : Key.Slots L) (π : State p L) (r : Run p) (ω : Table p L) (i : Fin p.N) (e : Fin L.ℓ) (c : Fin sl.d) : Fq :=
  through (p.J (p.h + 1)) 0 fun b => (cellForms sl ω π r b).key i e c

/-- The game's table `ω₁` reaches the cell with no luck and is the simulator's table `ω₂` moved for the drawn key `k`. -/
structure Ctx (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (π : State p L) (r : Run p) (U₁ : List (Input 1))
    (pc : List Fq[X]) (δ : Ext Fq) (pf pr pt : List Fq[X]) (e₁ : Key.Tape) (eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
    (k : Gyre.Circuit.KeyDraw) (ω₂ ω₁ : Table p L) : Prop where
  ok : p.Ok
  reach : Reached H E sl ω₁ π
  holds : Holds E sl ω₁ π
  shape : CellShape π r U₁ pc δ pf pr pt
  moved : Moved sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK δ (twoView π r U₁ pc δ pf pr pt) ω₂ ω₁
  opened : (Key.circuit LinearMap.id (Key.clear (valOne sl π r ω₂ + e₁))).opened =
    (Key.circuit LinearMap.id (Key.clear (valOne sl π r ω₂))).opened
  drawn : (Key.circuit LinearMap.id (Key.clear (valOne sl π r ω₂ + e₁))).run.2 =
    (Key.circuit LinearMap.id (Key.clear (valOne sl π r ω₂))).run.2.map (Key.Out1.drawn k)
  coins : ∀ i < 16, Gyre.Circuit.nth e₁ (Key.coinPlace i) = 0

theorem nth_lt {n : ℕ} (τ : Fin n → Fq) {u : ℕ} (hu : u < n) : Gyre.Circuit.nth τ u = τ ⟨u, hu⟩ := by simp [Gyre.Circuit.nth, hu]
theorem through_fit (hp : p.Ok) {P : Fq[X]} (hP : P.natDegree ≤ p.h) {v : Fin p.M → Fq} (hv : ∀ b ∉ p.Ch, P.eval (helperPt b) = v b) :
    through (p.J (p.h + 1)) 0 v = P.eval 0 :=
  sum_helperWeight_of_fit (by have := (geo_ok hp).2.2.2; simp only at this; unfold q; omega)
    (Deal.degree_lt_of_natDegree_le hP (by rw [Key.card_Jh p hp]; omega)) (fun b hb => hv b (mem_J_honest hb)) 0
theorem exists_honest (hp : p.Ok) : ∃ a, a ∉ p.Ch := by
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #(p.J (p.h + 1)) by rw [Key.card_Jh p hp]; omega)
  exact ⟨a, mem_J_honest ha⟩
theorem valOne_moved (hp : p.Ok) {sl : Key.Slots L} {π : State p L} {r : Run p} {ω₂ ω₁ : Table p L} {e₁ : Key.Tape}
    (h : ∀ b ∉ p.Ch, ∀ u < Key.tapeLen, cellTape sl ω₁ π r b 1 u = cellTape sl ω₂ π r b 1 u + zAt p b * Gyre.Circuit.nth e₁ u) :
    valOne sl π r ω₁ = valOne sl π r ω₂ + e₁ := funext fun i =>
  Key.through_zeroOn hp fun b hb => by rw [h b (mem_J_honest hb) i i.2, nth_lt e₁ i.2]; rfl
theorem valKey_moved (hp : p.Ok) {sl : Key.Slots L} {π : State p L} {r : Run p} {ω₂ ω₁ : Table p L}
    {eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq}
    (h : ∀ b ∉ p.Ch, (cellForms sl ω₁ π r b).key = (cellForms sl ω₂ π r b).key + zAt p b • eK) (i e c) :
    valKey sl π r ω₁ i e c = valKey sl π r ω₂ i e c + eK i e c :=
  Key.through_zeroOn hp fun b hb => by rw [h b (mem_J_honest hb)]; rfl

namespace Ctx
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {π : State p L} {r : Run p} {U₁ : List (Input 1)}
  {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]} {e₁ : Key.Tape} {eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq}
  {k : Gyre.Circuit.KeyDraw} {ω₂ ω₁ : Table p L} (C : Ctx H E sl π r U₁ pc δ pf pr pt e₁ eK k ω₂ ω₁)
include C

/-- The results of batch 1 differ by `Z_{C'}` times the gap, which leaves the coin's sharings. -/
theorem one {b : Fin p.M} (hb : b ∉ p.Ch) :
    cellOne sl π r (U₁ ++ [.echoed]) ω₁ b =
      ⟨(cellOne sl π r (U₁ ++ [.echoed]) ω₂ b).s1 + zAt p b • (oneGap (U₁ ++ [.echoed]) e₁).s1,
        (cellOne sl π r (U₁ ++ [.echoed]) ω₂ b).s2 + zAt p b • (oneGap (U₁ ++ [.echoed]) e₁).s2,
        (cellOne sl π r (U₁ ++ [.echoed]) ω₂ b).rho + zAt p b • (oneGap (U₁ ++ [.echoed]) e₁).rho,
        (cellOne sl π r (U₁ ++ [.echoed]) ω₂ b).coins⟩ := by
  unfold cellOne oneGap
  rw [oneOut_congr _ _ (C.moved.tape₁ b hb), oneOut_add, oneOut_coins C.coins, smul_zero, add_zero]

theorem batch1Out_eq (ω : Table p L) {b : Fin p.M} (hb : b ∉ p.Ch) :
    batch1Out ω π b r = some (cellOne sl π r (U₁ ++ [.echoed]) ω b) :=
  batch1Out_self C.reach C.shape hb ω (cellBatch1_run C.shape ω b)

/-- Batch 1 is true on the game's table, on polynomials of degree at most `h` through the cell's tapes. -/
theorem batchTrue : ∃ T T' : ℕ → Fq[X], (∀ u < Key.tapeLen, (T u).natDegree ≤ p.h) ∧
    (∀ b ∉ p.Ch, ∀ u, (T u).eval (helperPt b) = cellTape sl ω₁ π r b 1 u) ∧
    Hide.programShown (U₁ ++ [.echoed]) = (Key.circuit LinearMap.id (toLanes 1 ∘ T)).opened ∧
    (batch (Key.geo p.M p.h) LinearMap.id Key.tapeLen Key.showLen (toLanes 1 ∘ T) (toLanes 1 ∘ T')
      (Key.circuit LinearMap.id (toLanes 1 ∘ T))).run (U₁ ++ [.echoed]) = .pass (Key.circuit LinearMap.id (toLanes 1 ∘ T)).run.2 := by
  obtain ⟨a, ha⟩ := exists_honest C.ok
  obtain ⟨y, R, hy, hv⟩ := C.shape.views a ha
  have pre : ∀ {b y R}, y.view = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: R) → π.keyProc (.inl b) r = some y →
      .dealt :: .taken :: (U₁ ++ [.echoed]) <+: y.view ∧ 3 ≤ takesIn (.dealt :: .taken :: (U₁ ++ [.echoed])) := fun {_ _ R} hv _ =>
    ⟨by rw [hv]; exact ⟨.listed pc :: .coin δ :: R, by simp⟩, by
      rw [takesIn_head, takesIn_append]; have := C.shape.takes; omega⟩
  obtain ⟨hW, h3⟩ := pre hv hy
  have hT := C.holds.true.2 y (keyProc_mem hy).1 a (keyProc_mem hy).2.1 ha _ hW (by
    rw [keyBatch1_cell C.reach hy ω₁ hW h3]
    show ((cellBatch1 sl ω₁ π r a).run (U₁ ++ [.echoed])).Passed
    rw [cellBatch1_run C.shape]; trivial)
  rw [(keyProc_mem hy).2.2] at hT
  obtain ⟨-, h2, h3', h4⟩ := hT
  refine ⟨_, _, h2, fun b hb u => ?_, programShown_of_true h4 fun V₀ o hV he => ?_, h4⟩
  · obtain ⟨y', R', hy', hv'⟩ := C.shape.views b hb
    obtain ⟨hW', h3'⟩ := pre hv' hy'
    rw [honestPoly_eval C.ok _ hb, keyTapes, hy', Option.map_some, Option.getD_some,
      held_cell C.reach hy' ω₁ List.prefix_rfl (k := 1) (by have := takesIn_mono hW'; omega)]
  · obtain ⟨v, k', e, rfl⟩ := h3' V₀ o hV he
    rw [← keyOn_toLanes Check.natural Key.natural, Plan.run_map, e]
    simp only [Plan.map, Plan.ShowTrue, List.map_map]
    exact List.map_congr_left fun y _ => (Show.value_toLanes 1 y).symm

theorem lanes {T : ℕ → Fq[X]} (h1 : ∀ u < Key.tapeLen, (T u).natDegree ≤ p.h)
    (h2 : ∀ b ∉ p.Ch, ∀ u, (T u).eval (helperPt b) = cellTape sl ω₁ π r b 1 u) :
    ∀ u < Key.tapeLen, toLanes 1 (T u) = Key.clear (valOne sl π r ω₂ + e₁) u := fun u hu => by
  funext s
  rw [← valOne_moved C.ok C.moved.tape₁, Key.clear, nth_lt _ hu, valOne, through_fit C.ok (h1 u hu) fun b hb => h2 b hb u,
    Maps.toLanes_apply, Subsingleton.elim s 0]
  simp [lanePt]

/-- Read at 0 on the game's table, batch 1's results are the drawn key and seed. -/
theorem atZero : (∀ i, through (p.J (p.h + 1)) 0 (fun b => (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b).s1 i) = modq k.key.1 i) ∧
    (∀ i, through (p.J (p.h + 1)) 0 (fun b => (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b).s2 i) = modq k.key.2 i) ∧
    ∀ i, through (p.J (p.h + 1)) 0 (fun b => (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b).rho i) = ((k.2.2 i).val : Fq) := by
  obtain ⟨T, T', h1, h2, -, h4⟩ := C.batchTrue
  obtain ⟨o₀, ho₀⟩ := C.shape.pass
  have hc : Key.circuit LinearMap.id (toLanes 1 ∘ T) = Key.circuit LinearMap.id (Key.clear (valOne sl π r ω₂ + e₁)) :=
    Key.counts.2.1 _ _ _ (C.lanes h1 h2)
  rw [batch1_pass ho₀, hc, C.drawn, oneOut_congr (τ := toLanes 1 ∘ T) _ _ (C.lanes h1 h2)] at h4
  obtain ⟨o, -, ho⟩ := Option.map_eq_some_iff.1 (Plan.pass.inj h4).symm
  have e : oneOut (U₁ ++ [.echoed]) laneZero (fun u => through (p.J (p.h + 1)) 0 fun b => cellTape sl ω₁ π r b 1 u) =
      (o.drawn k).map laneZero := by
    rw [ho, ← oneOut_map]
    refine oneOut_congr _ _ fun u hu => ?_
    rw [← valOne_moved C.ok C.moved.tape₁]
    exact (nth_lt (valOne sl π r ω₁) hu).symm
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (oneOut_through C.ok _ _ (fun o => o.s1 i) fun _ _ => rfl).trans (by rw [e]; rfl)
  · exact (oneOut_through C.ok _ _ (fun o => o.s2 i) fun _ _ => rfl).trans (by rw [e]; rfl)
  · exact (oneOut_through C.ok _ _ (fun o => o.rho i) fun _ _ => rfl).trans (by rw [e]; rfl)

/-- Batch 1 sends the same on both tables. -/
theorem sends_one {b : Fin p.M} (hb : b ∉ p.Ch) {W : List (Input 1)} (hW : W <+: U₁ ++ [.echoed]) :
    Hide.sends (cellBatch1 sl ω₂ π r b) (fun i => cellCover sl ω₂ π r b (1 + i)) W =
      Hide.sends (cellBatch1 sl ω₁ π r b) (fun i => cellCover sl ω₁ π r b (1 + i)) W := by
  obtain ⟨T, T', h1, h2, h3, -⟩ := C.batchTrue
  have hl := fun u => Deal.lift_holds p.M 1 p.C' (fun _ => Gyre.Circuit.nth e₁ u) (geo_ok C.ok).2.2.2 (by omega)
  let T₂ : ℕ → Fq[X] := fun u => if u < Key.tapeLen then T u - Deal.lift p.C' fun _ : Fin 1 => Gyre.Circuit.nth e₁ u else 0
  have l2 : ∀ u < Key.tapeLen, toLanes 1 (T₂ u) + Key.clear e₁ u = Key.clear (valOne sl π r ω₂ + e₁) u := fun u hu => by
    rw [← C.lanes h1 h2 u hu]
    funext s
    simp only [T₂, if_pos hu, map_sub, Pi.add_apply, Pi.sub_apply, Maps.toLanes_apply, (hl u).2.2 s, Key.clear]
    ring
  have l1 : ∀ u < Key.tapeLen, toLanes 1 (T₂ u) = Key.clear (valOne sl π r ω₂) u := fun u hu => by
    have := l2 u hu
    funext s
    have := congrFun this s
    simp only [Pi.add_apply, Key.clear, nth_lt _ hu] at this ⊢
    exact add_right_cancel this
  have c1 := Key.counts.2.1 LinearMap.id (fun u => toLanes 1 (T₂ u)) _ l1
  have c2 := Key.counts.2.1 LinearMap.id (fun u => toLanes 1 (T₂ u) + Key.clear e₁ u) _ l2
  refine C.moved.sends₁ T₂ (fun u => ?_) (fun a ha u hu => ?_) ?_ (by rw [c1, c2, C.opened]) b hb W hW
  · simp only [T₂]
    split_ifs with hu
    · exact (natDegree_sub_le _ _).trans (max_le (h1 u hu) ((hl u).1.trans (by rw [Key.card_C' p C.ok]; omega)))
    · simp
  · simp only [T₂, if_pos hu, eval_sub, h2 a ha, C.moved.tape₁ a ha u hu, Key.liftOne p C.ok, zAt]
    ring
  · rw [h3, c1, ← C.opened, Key.counts.2.1 LinearMap.id (toLanes 1 ∘ T) _ (C.lanes h1 h2)]

/-- The sealed list of `ρ` that an honest helper accepts opens the drawn seed. -/
theorem rho {b : Fin p.M} (hb : b ∉ p.Ch) {y : Proc p 1} (hy : π.keyProc (.inl b) r = some y) {pf' pr' : List Fq[X]}
    (hV : .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf', .sealed pr']) <+: y.view) :
    Key.rhoOf (Key.atZero 32 pr') = k.2.2 := by
  rw [sealed_atZero_fin C.ok C.reach hb hy (V := .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf']))
    (by simpa using hV) (fun a => (cellOne sl π r (U₁ ++ [.echoed]) ω₁ a).rho) fun a z w k' ha hz hV' e => ?_]
  · simp only [C.atZero.2.2]
    exact Key.generates.2.1 k
  obtain ⟨k'', e'⟩ := sealed_cell C.reach hz ω₁ hV' e
  rw [cellPlan_rest C.shape] at e'
  rcases rest_cases (by rw [e']; simp) with ⟨-, h⟩ | ⟨_, _, _, -, _, h⟩ | ⟨_, _, _, _, h, -⟩
  · exact absurd e' (h _ _)
  · rw [e'] at h
    rw [(Plan.sealed.inj h).1, List.map_map]
    exact List.map_id _
  · simp at h

/-- The sealed list of `t` that an honest helper accepts opens the image of the drawn key. -/
theorem tee {b : Fin p.M} (hb : b ∉ p.Ch) {y : Proc p 1} (hy : π.keyProc (.inl b) r = some y) {pf' pr' pt' : List Fq[X]}
    (hV : .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf', .sealed pr', .sealed pt']) <+: y.view) :
    Key.atZero (6 * 256) pt' = image (E k.2.2) k.key := by
  have hρ := C.rho hb hy (pf' := pf') (pr' := pr') (List.IsPrefix.trans ⟨[.sealed pt'], by simp⟩ hV)
  rw [sealed_atZero_fin C.ok C.reach hb hy
    (V := .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf', .sealed pr'])) (by simpa using hV)
    (fun a => (E k.2.2).app (cellOne sl π r (U₁ ++ [.echoed]) ω₁ a).s1 + (cellOne sl π r (U₁ ++ [.echoed]) ω₁ a).s2)
    fun a z w k' ha hz hV' e => ?_]
  · have h1 : (∑ a ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) a 0 • (cellOne sl π r (U₁ ++ [.echoed]) ω₁ a).s1) =
        modq k.key.1 := funext fun i => by rw [← C.atZero.1 i]; simp [through, Finset.sum_apply]
    funext i
    unfold Common.image
    rw [← h1, app_sum, Pi.add_apply, ← C.atZero.2.1 i]
    simp [through, Finset.sum_apply, app_smul, mul_add, Finset.sum_add_distrib]
  obtain ⟨k'', e'⟩ := sealed_cell C.reach hz ω₁ hV' e
  rw [cellPlan_rest C.shape] at e'
  rcases rest_cases (by rw [e']; simp) with ⟨-, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, _, h0, _, h⟩
  · exact absurd e' (h _ _)
  · simp at h
  · simp only [List.cons.injEq, Input.sealed.injEq, and_true] at h0
    rw [e', ← h0.2.2.2.2, hρ, Key.generates.2.2] at h
    rw [(Plan.sealed.inj h).1, List.map_map]
    exact List.map_id _
end Ctx
end GyreHelped.Engine.KeyLink
