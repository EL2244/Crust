import Refine.MoulinHelped.Proof.Engine.CheckCalls
open Common MoulinMajority MoulinHelped
/-! # The coins and the last test of the check -/
noncomputable section
namespace Refine.Helped.Check
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (T : Tables) {role : Role} {ch : channel.Channel} {t : MoulinHelped.Task G} {l l' : Link G} {d : wire.Landed} {x : Cut G} {common : Bytes}

theorem listed_cut (hd : LandedIs role l d x common) {f : MoulinHelped.Field G} (hf : l.fields = [f]) (hl : isListed f) (ht : l'.task = l.task) (s u c)
    {j : Party G} (hj : j ∈ f.senders l.task) : (l'.common x s u c).list j = cut (Form.span (f.entry l.task j)) ((l'.common x s u c).list j) := by
  obtain ⟨_, hc, -⟩ := hd.cut
  rw [list_eq hd.ok hc ht s u c (by simp [hf]) hl hj]; exact unpack_cut _ _
theorem coin_mem {w : Party G → Vals} {ρ} (h : ρ ∈ coinOf t w) (b n) : ∃ c, OnCurve b t.dealers.toFinset t.f n w c ∧ ρ = wide (c 0) := by
  obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, onCurve_of_fit e b n, rfl⟩
theorem coin_none {w : Party G → Vals} {b n} (h : ¬ FitsIn b t.dealers.toFinset t.f n w) : coinOf t w = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => let ⟨c, hc, _⟩ := coin_mem e b n; h ⟨c, hc⟩
variable (hd : LandedIs role l d x common) (hg : GroupIs ch.group t) (ht : l.task = t) (ht' : l'.task = l.task)
include T hd hg ht ht'
theorem coin_one (hf : l.fields = [.list [(false, 8)]]) (s u c) : engine.coin ch d 0#usize ⦃ r =>
    r = .Err .Inconsistent ∧ coinOf t (l'.common x s u c).list = none ∨ ∃ e ρ, r = .Ok e ∧ coinOf t (l'.common x s u c).list = some ρ ∧ KIs e ρ.1 ⦄ := by
  subst ht
  refine spec_mono (coin_spec T hd hg hf ht' s u c) fun r hr => ?_
  cases r with
  | Err a => exact .inl ⟨by rw [hr.1], coin_none hr.2⟩
  | Ok e =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((fit_iff_halves (s := l.task.dealers.toFinset) (w := (l'.common x s u c).list) (m := (8, 0)) fun j hj =>
      listed_cut hd hf rfl ht' s u c (List.mem_toFinset.1 hj)).2 ⟨hr.1, fitsIn_zero⟩)
    exact .inr ⟨e, wide (v 0), rfl, by rw [coinOf, hv]; rfl, hr.2 v (onCurve_of_fit hv _ _)⟩
theorem coin_first (hf : l.fields = [.list [(false, 8), (true, 16)]]) (s u c) : engine.coin ch d 0#usize ⦃ r =>
    r = .Err .Inconsistent ∧ coinOf t (l'.common x s u c).list = none ∨ ∃ e, r = .Ok e ∧
      FitsIn false t.dealers.toFinset t.f 8 (l'.common x s u c).list ∧ ∀ ρ ∈ coinOf t (l'.common x s u c).list, KIs e ρ.1 ⦄ := by
  subst ht
  refine spec_mono (coin_spec T hd hg hf ht' s u c) fun r hr => ?_
  cases r with
  | Err a => exact .inl ⟨by rw [hr.1], coin_none hr.2⟩
  | Ok e => exact .inr ⟨e, rfl, hr.1, fun ρ h => let ⟨v, hv, e⟩ := coin_mem h false 8; e ▸ hr.2 v hv⟩
theorem coin_second (hf : l.fields = [.list [(false, 8), (true, 16)]]) (s u c)
    (h1 : FitsIn false t.dealers.toFinset t.f 8 (l'.common x s u c).list) : engine.coin_q ch d 1#usize ⦃ r =>
    r = .Err .Inconsistent ∧ coinOf t (l'.common x s u c).list = none ∨ ∃ e ρ, r = .Ok e ∧ coinOf t (l'.common x s u c).list = some ρ ∧ QIs e ρ.2 ⦄ := by
  subst ht
  refine spec_mono (coin_q_spec T hd hg hf ht' s u c) fun r hr => ?_
  cases r with
  | Err a => exact .inl ⟨by rw [hr.1], coin_none hr.2⟩
  | Ok e =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((fit_iff_halves (s := l.task.dealers.toFinset) (w := (l'.common x s u c).list) (m := (8, 16)) fun j hj =>
      listed_cut hd hf rfl ht' s u c (List.mem_toFinset.1 hj)).2 ⟨h1, hr.1⟩)
    exact .inr ⟨e, wide (v 0), rfl, by rw [coinOf, hv]; rfl, hr.2 v (onCurve_of_fit hv _ _)⟩
/-- The last test: all lists fit, and then x y = z. -/
theorem test_spec (hk : t.slots = 0) (hf : l.fields = [.echo "gate" t.partyList t.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]]) (s u c) :
    engine.Engine.test ch d ⦃ r => let w := (l'.common x s u c).list
      r = if Passes t w then .Ok () else .Err (if (fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (w j)).isSome ∧
        (fit G.point t.parties t.f fun j => cut (8, 16) (w j)).isSome then .FalseRelation else .Inconsistent) ⦄ := by
  subst ht
  unfold engine.Engine.test
  set w := (l'.common x s u c).list
  obtain ⟨a1, -, a3, a4, -⟩ := dealers_facts hg.sound
  obtain ⟨b1, -, b3, b4, -⟩ := olds_facts hg.sound
  have sub : l.task.dealers ⊆ l.task.partyList := fun j hj => mem_olds.2 (dealers_subset _ (List.mem_toFinset.2 hj))
  have en (j) (hj : j ∈ l.task.dealers) : (Field.echo "gate" l.task.partyList l.task.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]).entry l.task j =
    [(false, 8), (true, 16), (false, 24), (false, 8)] := by simp [Field.entry, hk, hj]
  have eD : (fit G.point l.task.dealers.toFinset l.task.f fun j => skip (8, 16) (w j)).isSome ↔
      FitsIn false l.task.dealers.toFinset l.task.f 24 (fun j => skip (8, 16) (w j)) ∧ FitsIn false l.task.dealers.toFinset l.task.f 8 fun j => skip (32, 16) (w j) := by
    rw [fit_iff_halves (m := (32, 0)) fun j hj => ?_, and_iff_left fitsIn_zero]
    · exact (fitsIn_add (h := false) (n := 8) (24, 0)).trans (and_congr_right' (fitsIn_congr fun j _ k _ => by
        simp only [half_skip, Bool.false_eq_true, if_false]; congr 2; omega))
    · have := listed_cut hd hf rfl ht' s u c (sub (List.mem_toFinset.1 hj))
      rw [en j (List.mem_toFinset.1 hj)] at this
      rw [show w j = cut (40, 16) (w j) from this]
      funext k; simp only [cut, skip]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
  have eO : (fit G.point l.task.parties l.task.f fun j => cut (8, 16) (w j)).isSome ↔
      FitsIn false l.task.partyList.toFinset l.task.f 8 (fun j => skip (0, 0) (w j)) ∧ FitsIn true l.task.partyList.toFinset l.task.f 16 fun j => skip (8, 0) (w j) := by
    rw [fit_iff_halves (m := (8, 16)) fun j _ => ?_, Task.partyList, sort_toFinset]
    · exact and_congr (fitsIn_congr fun j _ k hk => by simp [half_cut, half_skip, show k < 8 from hk])
        (fitsIn_congr fun j _ k hk => by simp [half_cut, half_skip, show k < 16 from hk])
    · funext k; simp only [cut]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
  have no (h : ¬ ((fit G.point l.task.dealers.toFinset l.task.f fun j => skip (8, 16) (w j)).isSome ∧
      (fit G.point l.task.parties l.task.f fun j => cut (8, 16) (w j)).isSome)) : ¬ Passes l.task w :=
    fun ⟨⟨v, hv, _⟩, p⟩ => h ⟨by rw [hv]; rfl, p⟩
  refine spec_bind hg.dealers_spec fun D hD => spec_bind hg.olds_spec fun O hO => ?_
  replace hD : nats D.deref.val = placesOf l.task l.task.dealers := by rwa [deref_val]
  replace hO : nats O.deref.val = placesOf l.task l.task.partyList := by rwa [deref_val]
  have stop {a : Abort} (ha : a = .Inconsistent) (h : ¬ ((fit G.point l.task.dealers.toFinset l.task.f fun j => skip (8, 16) (w j)).isSome ∧
      (fit G.point l.task.parties l.task.f fun j => cut (8, 16) (w j)).isSome)) :
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) (.Err a) ⦃ r =>
        r = if Passes l.task w then .Ok () else .Err (if (fit G.point l.task.dealers.toFinset l.task.f fun j => skip (8, 16) (w j)).isSome ∧
        (fit G.point l.task.parties l.task.f fun j => cut (8, 16) (w j)).isSome then .FalseRelation else .Inconsistent) ⦄ := by
    rw [try_back, spec_ok, if_neg (no h), if_neg h, ha]
  refine spec_bind (opens T (L := fpLaws) side_p hd hg hf rfl sub a1 a3 a4 (cnt := 24) (fun j hj => by rw [en j hj]; rfl) (by omega)
    (a := (8, 16)) (fun j hj => by rw [en j hj]; rfl) ht' s u c _ hD) fun r hr => ?_
  rcases r with v | a
  swap
  · rw [try_err, bind_tc_ok]; exact stop hr.1 fun h => hr.2 (eD.1 h.1).1
  rw [try_ok, bind_tc_ok]
  refine spec_bind (opens T (L := fpLaws) side_p hd hg hf rfl sub a1 a3 a4 (cnt := 8) (fun j hj => by rw [en j hj]; rfl) (by omega)
    (a := (32, 16)) (fun j hj => by rw [en j hj]; rfl) ht' s u c _ hD) fun r1 hr1 => ?_
  rcases r1 with v1 | a
  swap
  · rw [try_err, bind_tc_ok]; exact stop hr1.1 fun h => hr1.2 (eD.1 h.1).2
  rw [try_ok, bind_tc_ok]
  refine spec_bind (opens T (L := fpLaws) side_p hd hg hf rfl (List.Subset.refl _) b1 b3 b4 (cnt := 8) (fun j _ => rfl) (by omega)
    (a := (0, 0)) (fun j _ => rfl) ht' s u c _ hO) fun r2 hr2 => ?_
  rcases r2 with v2 | a
  swap
  · rw [try_err, bind_tc_ok]; exact stop hr2.1 fun h => hr2.2 (eO.1 h.2).1
  rw [try_ok, bind_tc_ok]
  refine spec_bind (opens T (L := fqLaws) side_q hd hg hf rfl (List.Subset.refl _) b1 b3 b4 (cnt := 16) (fun j _ => rfl) (by omega)
    (a := (8, 0)) (fun j _ => rfl) ht' s u c _ hO) fun r3 hr3 => ?_
  rcases r3 with v3 | a
  swap
  · rw [try_err, bind_tc_ok]; exact stop hr3.1 fun h => hr3.2 (eO.1 h.2).2
  rw [try_ok, bind_tc_ok]
  have f1 := eD.2 ⟨hr.1, hr1.1⟩; have f2 := eO.2 ⟨hr2.1, hr3.1⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 f1
  have hv : Fps v.deref.val 24 fun k => (z 0 k).1 := by rw [deref_val]; exact (holdsIn_p.1 (hr.2 z (onCurve_of_fit hz _ _))).fps
  refine spec_bind (at_fps hv 0#usize (by simp)) fun e0 h0 => spec_bind (at_fps hv 1#usize (by simp)) fun e1 h1 =>
    spec_bind (Ext.mul_spec fpLaws _ names_p (by decide) h0 h1) fun e2 h2 => spec_bind (at_fps hv 2#usize (by simp)) fun e3 h3 =>
    spec_bind (Ext.eq_spec fpLaws _ h2 h3) fun b hb => ?_
  have p : Passes l.task w ↔ b = true := by
    rw [hb, Passes, and_iff_left f2, hz]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [show (wide (z 0)).1 = quadAt (fun k => (z 0 k).1) (8 * (0#usize : Usize).val) from congrArg Check.ofCoords (funext fun k => by simp)]
    rfl
  rw [require_eq, spec_ok]
  dsimp only
  rw [if_pos (And.intro f1 f2)]
  simp only [p]
end Refine.Helped.Check
