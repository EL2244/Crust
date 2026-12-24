import Model.PF.BlockA
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat dtLaw eLaw condOn condPass flatW blockLaw noiseLaw

theorem fin4_nodup : (List.finRange 4).Nodup := List.nodup_finRange 4

theorem pubs_opened (E : Env) (k : Key) (tr : Y) (b : FB) : (pubs E k tr).opened b = b.isW := by simp only [pubs]
theorem pubs_unit (E : Env) (k : Key) (tr : Y) : (pubs E k tr).unit = .no := by simp only [pubs]

theorem res_law (E : Env) (k : FKey) (i : I0) (x : (Nat → Int) × (Nat → Nat)) (G : (Fin 4 → Option Unit) → Rat) :
    (prodF ((k.lit E).resLaw i x) (fun _ => none) (List.finRange 4)).E G = G fun j => if i.2.1 j then none else some () := by
  rw [prodF_congr (k' := fun j => Dist.pure (if i.2.1 j then none else some ())) _ fun j _ g => ?_, prodF_pure]
  · simp only [List.mem_finRange, if_true]
  · simp only [Lit.resLaw, FKey.lit]
    by_cases hv : i.2.1 j = true
    · simp only [hv, if_true]
    · simp only [hv, Bool.false_eq_true, if_false, E_map, E_pure]; exact E_one (dtLaw_mass _) _

section
variable (E : Env) (k : FKey) (i : I0) (x : Nat → Int)
noncomputable def pst (j : Fin 4) (y : Y) (c : Nat × Option (Nat → Int)) : Dist Entry :=
  if i.2.1 j then .pure .done else post1 E (k.key' E) i j y c
noncomputable def viaNoise (j : Fin 4) (En : Nat) : Dist Entry :=
  if i.2.1 j then .pure .done else (condPass (univ Y) E.pass).bind fun y =>
    (coreE (polys k.s) i.f (E.chal y) (fun n => x (2816 * j + n)) En).bind (post1 E (k.key' E) i j y)
theorem entry_eqv (hne : (univ Y).filter E.pass ≠ []) (j : Fin 4) :
    Eqv (noiseLaw.bind (viaNoise E k i x j)) ((condPass (univ Y) E.pass).bind fun y =>
      (core1 (polys k.s) i.f (E.chal y) fun n => x (2816 * j + n)).bind (pst E k i j y)) := fun g => by
  have hc : (condPass (univ Y) E.pass).mass = 1 := by unfold condPass; exact mass_unif hne
  unfold viaNoise pst
  cases i.2.1 j
  · simp only [Bool.false_eq_true, if_false, core1_eq, E_bind]; exact E_comm ..
  · simp only [if_true, E_bind, E_pure, E_one noiseLaw_mass, E_one (core1_mass _ _ _ _), E_one hc]
theorem four_eqv (tr : Y) (hne : (univ Y).filter E.pass ≠ []) (G : (Fin 4 → Entry) → Rat) :
    (draws noiseLaw 0 4).E (fun En => (prodF (fun j => viaNoise E k i x j (En j.val)) (fun _ => .done) (List.finRange 4)).E G)
      = (ysLaw E tr).E fun ys =>
        (prodF (fun j => core1 (polys k.s) i.f (E.chal (ofFin ys tr j)) fun n => x (2816 * j + n)) (fun _ => (0, none)) (List.range 4)).E
          fun c => (prodF (fun j => pst E k i j (ys j) (c j.val)) (fun _ => .done) (List.finRange 4)).E G := by
  rw [draws_fin noiseLaw 0 4 fun En => (prodF (fun j => viaNoise E k i x j (En j)) (fun _ => .done) (List.finRange 4)).E G,
    ← E_bind, ← prodF_bind _ (viaNoise E k i x) _ _ fin4_nodup, prodF_congr _ fun j _ => entry_eqv E k i x hne j,
    prodF_bind _ (fun j y => (core1 (polys k.s) i.f (E.chal y) fun n => x (2816 * j.val + n)).bind (pst E k i j y)) (fun _ => tr) _
      fin4_nodup, E_bind]
  refine E_congr _ fun ys => ?_
  rw [prodF_bind _ (fun j => pst E k i j (ys j)) (fun _ => (0, none)) _ fin4_nodup, E_bind, range_eq,
    prodF_reindex _ _ Fin.val (fun _ _ => Fin.ext) _
      fun c => (prodF (fun j => pst E k i j (ys j) (c j)) (fun _ => .done) (List.finRange 4)).E G]
  simp only [ofFin, Fin.is_lt, dite_true, Fin.eta]
end

theorem kit_dom {F : Rat} (hF : 1 ≤ F) (E : Env) (k : FKey) (tr : Y) (hne : (univ Y).filter E.pass ≠ [])
    (hS : ∀ f, 1 ≤ f → f ≤ 63 → ∀ X, Dom F ((eLaw f).map (liftView (E.xa k.rho) X)) flatView) (i : I0) :
    Dom (F ^ 4) ((k.att E).kitLaw (C := Y) (pubs E (k.key' E) tr) (List.finRange 4) i)
      (kitOf E (k.key' E) tr (coreLaw (polys k.s)) i) := by
  intro g hg
  have h0 : 0 ≤ F := Rat.le_trans zero_le_one' hF
  have hDH : ∀ G, ((k.att E).DH i).E G = blockLaw.E fun x => (draws noiseLaw 0 4).E fun En =>
      G (i, (x, En), fun j => if i.2.1 j then none else some ()) := fun G => by
    simp only [Lit.toAtt, E_bind, E_map, res_law]
    simp only [FKey.lit, E_bind, E_map]
  unfold Att.kitLaw kitOf coreLaw postAll
  simp only [E_bind, E_map]
  rw [hDH, E_comm (ysLaw E tr), ← E_mul_left]
  refine E_mono _ fun x => ?_
  have e := four_eqv E k i x tr hne fun e => g ((.res (i, fun j => if i.2.1 j then none else some ()), tr), e)
  unfold pst at e
  rw [← e, ← E_mul_left]
  refine E_mono _ fun En => ?_
  have d := prodF_dom (F := F) (k := fun j => (k.att E).cmp1 (pubs E (k.key' E) tr) (i, (x, En), fun j => if i.2.1 j then none else some ()) j
      (if (k.att E).void i j then .done else (.fresh : Stage (Nat → Int) Y FP0)) none)
    (k' := fun j => viaNoise E k i x j (En j.val)) (fun _ => .done) h0 (fun j => ?_) (List.finRange 4)
    (fun e => g ((.res (i, fun j => if i.2.1 j then none else some ()), tr), e)) fun _ => hg _
  · rw [List.length_finRange] at d
    rw [pubs_tr]
    exact d
  · have hv : (k.att E).void i j = i.2.1 j := by simp only [Lit.toAtt, FKey.lit]
    unfold viaNoise
    rw [hv]
    cases i.2.1 j
    · exact entry_dom hF E k tr hS (i, (x, En), _) j
    · exact (Dom.of_eqv fun g => by simp [Att.cmp1]).mono hF

theorem inRange_of_short {s : Nat → Int} (hs : Short s) : Sig.InRange 4 4 (polys s) := fun i hi j hj => by
  have e : Sig.part (4 : Int) 4 i = 4 := by unfold Sig.part; split <;> rfl
  unfold polys
  rw [e, Sig.NP.coeff_ofCoeffs _ hj]
  exact hs _ (by omega)

theorem condPass_supp {α : Type} {u : List α} {p : α → Bool} {y : α} (h : (condPass u p).Supp y) : p y = true := by
  unfold condPass at h
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨z, hz, e⟩ := List.mem_map.mp hw
  cases e
  exact (List.mem_filter.mp hz).2
theorem ys_passing {E : Env} {tr : Y} {ys : Fin 4 → Y} (h : (ysLaw E tr).Supp ys) (j : Nat) (hj : j < 4) :
    Passing (E.chal (ofFin ys tr j)) := by
  unfold ysLaw at h
  have := condPass_supp (prodF_supp h ⟨j, hj⟩ (List.mem_finRange _))
  simp only [ofFin, hj, dite_true]
  exact chal_passing E _ this

theorem block_hyps (H : Ana) (hH : H.Holds) (E : Env) (k : FKey) (tr : Y) (hs : Short k.s)
    (ht : Sig.KeyTest Sig.small 16 (polys k.s)) (hA : H.bad (E.xa k.rho) = false) (hne : (univ Y).filter E.pass ≠ []) :
    ∃ CC, SysClose (H.F₀ ^ 4 * H.δr) ((pubs E (k.key' E) tr).inner ((pubs E (k.key' E) tr).told ((k.att E).block id E.pass))) CC ∧
      SysRenyi H.b CC (simBlock H E (k.key' E) tr) ((H.F₀ ^ 4) ^ (H.b + 1) * H.Rr) := by
  obtain ⟨_, hδ, hR, _, hF, _⟩ := hH.pos
  have hF1 : 1 ≤ H.F₀ ^ 4 := one_le_pow hF _
  have hF0 : 0 ≤ H.F₀ ^ 4 := Rat.le_trans zero_le_one' hF1
  have hR0 : 0 ≤ H.Rr := Rat.le_trans zero_le_one' hR
  have hcut : ∀ (x : I0 × (Fin 4 → Y)), ∃ cut, (ysLaw E tr).Supp x.2 →
      Close H.δr (coreLaw (polys k.s) x.1.f fun j => E.chal (ofFin x.2 tr j)) cut ∧
      RenyiLe H.b cut (H.sim x.1.f fun j => E.chal (ofFin x.2 tr j)) H.Rr := fun x => by
    by_cases hx : (ysLaw E tr).Supp x.2
    · obtain ⟨cut, hc⟩ := hH.blk (polys k.s) (inRange_of_short hs) ht x.1.f (f_range _).1 (f_range _).2
        (fun j => E.chal (ofFin x.2 tr j)) (ys_passing hx)
      exact ⟨cut, fun _ => hc⟩
    · exact ⟨.zero, fun h => absurd h hx⟩
  obtain ⟨cut, hcut⟩ := Classical.axiomOfChoice hcut
  have hD : ∀ i, ∃ D, Close (H.F₀ ^ 4 * H.δr) ((k.att E).kitLaw (C := Y) (pubs E (k.key' E) tr) (List.finRange 4) i) D ∧
      Dom (H.F₀ ^ 4) D ((ysLaw E tr).bind fun ys => (cut (i, ys)).bind (postAll E (k.key' E) tr i ys)) := fun i =>
    domBad_split hF0 fun g hg => by
      have a := kit_dom hF E k tr hne (hH.smooth.2 _ hA) i g fun x => (hg x).1
      have b := Rat.mul_le_mul_of_nonneg_left (Close.mix (ysLaw E tr) hδ
        (fun ys hy => (hcut (i, ys) hy).1.kernel (postAll E (k.key' E) tr i ys)) g hg) hF0
      unfold kitOf at a
      rw [Rat.mul_add] at b
      exact Rat.le_trans a b
  obtain ⟨D, hD⟩ := Classical.axiomOfChoice hD
  refine ⟨kitSys (pubs E (k.key' E) tr) id E.pass D, fun α T => ?_, ?_⟩
  · refine (first_close (Rat.mul_nonneg hF0 hδ) (fun i => (hD i).1) α T).congr
      ((k.att E).kit_eqv (pubs E (k.key' E) tr) id E.pass fin4_nodup List.mem_finRange (pubs_opened _ _ _) (pubs_unit _ _ _)
        (fun h j => ?_) ?_ ?_ T).symm (Eqv.refl _)
    · unfold mass; rw [DY_eq]; exact dtLaw_mass _
    · rw [att_DV]; exact unifT_mass
    · rw [pubs_uY, pubs_pass]; exact hne
  · unfold simBlock
    apply first_renyi
    · have := mul_le_mul' (one_le_pow hF1 (H.b + 1)) hR zero_le_one' zero_le_one'
      simpa using this
    · exact fun i => RenyiLe.dom_left (hD i).2
        (RenyiLe.mix_supp _ hR0 fun ys hy => (hcut (i, ys) hy).2.kernel (postAll E (k.key' E) tr i ys)) hF0

end E2E.PF
