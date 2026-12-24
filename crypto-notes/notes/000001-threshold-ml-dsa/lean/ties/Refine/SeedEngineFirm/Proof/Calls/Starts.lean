import Refine.SeedEngineFirm.Proof.Calls.Open
import Refine.SeedEngineFirm.Proof.Calls.Ends
import Refine.SeedEngineFirm.Proof.Party.Words
import Refine.SeedEngine.Proof.Run.Join
/-! # Firm parties: the start of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Join (Bins)
variable {P : Plan} {k : keys.Keys}

theorem sort_spec (W : Words64) (F : FirmOk P) (b : P.run = false) (a : alloc.vec.Vec (alloc.vec.Vec Usize))
    (ha : a.val = List.replicate (rounds P + 1) (.new Usize)) : run.firm.Run.begin_firm_loop ⟨0#usize, P.nodes.len⟩ P.nodes a (.new Usize) ⦃ a' g =>
      a'.val.map (nats ·.val) = (List.range (rounds P + 1)).map (waitsAt P) ∧ nats g.val = givens P ⦄ := by
  have um := umax W
  have := cap_eq
  have hc := F.lengths.1
  unfold run.firm.Run.begin_firm_loop
  refine index_loop _ (fun i (y : _ × alloc.vec.Vec Usize) =>
    Bins (rounds P + 1) i (fun r w => decide ((node P w).ready.val = r ∧ Local (node P w).op)) y.1 ∧
    nats y.2.val = (List.range i).filter fun w => (node P w).op = .Given) _ _ _ _ (by simp)
    ⟨by simp [Bins, ha, nats, List.map_const'], by simp [nats]⟩ ?_ ?_
  · rintro i it it' ⟨a, g⟩ hi e ⟨I1, I2⟩
    have hi : i.val < P.nodes.val.length := by simpa using hi
    dsimp only at I1 I2
    have lg : g.val.length ≤ i.val := by rw [← nats_length, I2]; exact (List.length_filter_le _ _).trans (by simp)
    simp only [run.firm.Run.begin_firm_loop.body, e, bind_tc_ok]
    step with node_at i hi as ⟨x, hx⟩
    refine spec_bind (?_ : _ ⦃ c => (c = true ↔ (node P i.val).op = .Given) ⦄) fun c hc => ?_
    · rw [hx]; cases (node P i.val).op <;> simp
    split <;> rename_i d
    · step as ⟨g', hg'⟩
      refine ⟨_, rfl, I1.skip fun t _ => by simp [hc.1 d, Local], ?_⟩
      rw [hg', nats_append, I2]; simp [List.range_succ, List.filter_append, hc.1 d, nats]
    have same : nats g.val = (List.range (i.val + 1)).filter fun w => (node P w).op = .Given := by
      rw [I2]; simp [List.range_succ, List.filter_append, hc.not.1 d]
    step with node_at i hi as ⟨y, hy⟩
    refine spec_bind (?_ : _ ⦃ c => (c = true ↔ ¬ Local (node P i.val).op) ⦄) fun c' hc' => ?_
    · rw [hy]; have := F.growing.second _ hi; have := hc.not.1 d; revert this; revert this; cases (node P i.val).op <;> simp [Local]
    split <;> rename_i d'
    · exact (spec_ok _).2 ⟨_, rfl, I1.skip fun t _ => by simp [hc'.1 d'], same⟩
    step with node_at i hi as ⟨z, hz⟩
    subst hz
    have la : (node P i.val).ready.val < a.val.length := by
      have := (F.batch b).ready.1 _ (node_eq hi ▸ List.getElem_mem hi)
      rw [I1.length]; omega
    have := I1.short la
    step as ⟨u, back, hu, hback⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, same⟩
    rw [hback]
    exact I1.push la (fun s => by simp [not_not.1 (hc'.not.1 d'), eq_comm]) (hu ▸ hw)
  · rintro it it' ⟨a, g⟩ e I
    simp only [run.firm.Run.begin_firm_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- The element of Join is the word times the weight at slot 0. -/
theorem join_sum (B : Below) (W : Words64) (F : FirmOk P) {s y} (S : Stands P s y) (me : Usize) (hm : me.val < P.terms.n.val) {d v}
    (h : IsVec (deg P) 1 .K 1 d v) (t : v.There) : check.slots.sum P me .None d ⦃ o =>
      AreSums (deg P) [.K] [o] [v.scale (weightsAt P.terms (preparers P) me.val 0)] ⦄ := by
  have lt := F.toFramed.preparers_lt
  have T : Slots.TestOk fieldK P ⟨.K, .new _, .new _, 0#usize, .new _, false, .new _, .new _, .new _, .new _⟩ :=
    ⟨⟨F.terms, lt, F.senders.2.2.2.1 ▸ lt, fun w hw => ⟨(F.nodes w hw).2.1, (F.nodes w hw).2.2.1⟩⟩, rfl, by simp [nats], by simp [nats],
      by simp [Slots.order, nats], by simp [Slots.order, nats, cap_eq], by simp [nats], by simp, by simp, by simp, by simp⟩
  obtain ⟨a, rfl, rfl, l⟩ := IsVec.k h t
  obtain ⟨z, e⟩ := List.length_eq_one_iff.1 l
  refine spec_mono (((B.spreads W P).1 _ T s y S).2.2.2 me .None [] (.K a) (elK z) hm (.inr ⟨rfl, rfl⟩) ⟨a, rfl, fun _ _ => trivial, by simp [e, fieldK]⟩) ?_
  rintro _ ⟨u, rfl, -, q⟩
  refine ⟨rfl, rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  refine ⟨⟨rfl, by simpa using congrArg List.length q, ?_⟩, nofun⟩
  simpa [fieldK, elsK, e, weightsAt] using q

theorem start_spec (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (K : Either k) (F : FirmOk P) (coins : Array U8 64#usize)
    {c} (s q) (held : Slice U8) (M : Manned P.terms c) (hq : q.body.val.length < 2 ^ 32) : run.firm.Run.start_firm k c s (q, held) P coins ⦃ o =>
      Matches (fun a b => Acts a.1 b.1 ∧ Same a.2 b.2) o (Member.start aes k c s q (bytes held.val) P (bytes coins.val)) ⦄ := by
  have um := umax W
  have := cap_eq
  unfold run.firm.Run.start_firm run.firm.Run.begin_firm Member.start
  simp only [Std.uncurry_apply_pair]
  step with admits_on q k s ⟨K.paired.valid, K.paired.me⟩ as ⟨o, ho⟩
  rw [ho, orOrder]
  by_cases a : Admits q k s
  swap
  · simp [a, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches]
  obtain ⟨f, ef, hf⟩ := spec_imp_exists ((B.crewed W).2.1 c k).1
  obtain ⟨c', ec, hc⟩ := spec_imp_exists ((B.crewed W).2.1 c k).2
  rw [hc] at ec
  simp only [a, if_true, true_and, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, firm_eq B F, serves_terms F.kind.2.2.1 K, array_eq]
  refine spec_bind (Pₘ := fun y : firm.crew.Crew × Bool => c = y.1 ∧ (y.2 = true ↔ P.parties.preparers = q.preparers ∧ c.preparers = q.preparers))
    (by split <;> simp [*]) ?_
  rintro ⟨_, b1⟩ ⟨rfl, h1⟩
  refine spec_bind (Pₘ := fun y : firm.crew.Crew × Bool => c = y.1 ∧ (y.2 = true ↔ b1 = true ∧ f = true ∧ c.kid = q.kid))
    (by simp only [ef, bind_tc_ok]; split_ifs <;> simp [*]) ?_
  rintro ⟨_, b2⟩ ⟨rfl, h2⟩
  simp only [Std.uncurry_apply_pair] at h1 h2 ⊢
  rw [h1, hf] at h2
  have out : (q.outsiders != 0#u32) = true ↔ q.outsiders.val ≠ 0 := by simp [nums]
  by_cases g : P.parties.preparers = q.preparers ∧ c.preparers = q.preparers ∧ c.setup = k.«name» ∧ c.me = k.me ∧ c.kid = q.kid ∧
    P.run = false ∧ P.terms = k.terms ∧ GuardedAs P k ∧ q.outsiders.val = 0
  swap
  · rw [if_neg g]
    split_ifs with d1 d2 d3 d4 <;> first | exact (spec_ok _).2 rfl | skip
    obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := h2.1 d3
    obtain ⟨e6, e7⟩ := of_decide_eq_true d2
    exact absurd ⟨e1, e2, e3, e4, e5, by simpa using d1, e6, e7, not_not.1 (out.not.1 d4)⟩ g
  rw [if_pos g]
  obtain ⟨g1, g2, g3, g4, g5, b, g7, g8, g9⟩ := g
  rw [if_neg (by simp [b]), if_pos (decide_eq_true ⟨g7, g8⟩), if_pos (h2.2 ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩), if_neg (out.not.2 (not_not.2 g9))]
  have ls : q.salts.val.length ≤ 32 := by rw [a.1.2.2.2.2.2.2.2, targets_eq]; exact members_le _
  have me : k.me.val ∈ listed (preparers P) := by
    have := a.1.2.2.2.2.2.1
    rwa [targets_eq, ← listed_toFinset, List.mem_toFinset, UScalar.val_or, g9, Nat.or_zero, ← g1] at this
  have plain : printOf k = none := by
    have st := (lock_at F b (List.length_pos_of_mem me)).2.1
    have : k.«seal» = none := by simpa [GuardedAs, F.kind.2.1, List.ne_nil_of_length_pos (Nat.zero_lt_of_lt st)] using g8
    simp [printOf, this]
  have rc := F.kind.2.2.2.2.2
  step with (B.births W).1 q held (by omega) as ⟨born, n1, n2, n3, n4, n5, n6⟩
  step with ((B.births W).2.1 born (by rw [n4]; omega)).2 as ⟨id, hid⟩
  replace hid : bytes id.val = firmName q (bytes held.val) := by rw [hid, birthName, birthBytes, n1, n2, n3, n4, n5, n6, firmName]
  step as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (.new Usize) (vecClone_eq _ (fun _ => rfl) _) n' as ⟨w, hw⟩
  step with sort_spec W F b w (by rw [hw, hn', hn]) as ⟨wait, given, w1, w2⟩
  step with helps_holds.1 as ⟨v0, hv0⟩
  step with helps_holds.1 as ⟨v1, hv1⟩
  step with helps_holds.1 as ⟨v2, hv2⟩
  step with helps_holds.1 as ⟨v3, hv3⟩
  refine spec_bind (Join.empty_of W k id P F.terms (Join.no_powers P F.kind.2.2.2.1) _ _ _) ?_
  rintro _ ⟨e, z, pr, he, hz, hpr, rfl⟩
  simp only [ec, bind_tc_ok]
  step with new_spec as ⟨st, hst⟩
  generalize hx : Member.fresh _ _ _ _ = x
  have xp : x.plan = P := by rw [← hx]; rfl
  have xm : x.me = k.me.val := by rw [← hx]; rfl
  have fit : x.On k := by rw [← hx]; exact ⟨rfl, rfl, g7.symm, rfl⟩
  generalize hr : run.Run.mk P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = r
  have R : Acts r x := by
    rw [← hx, ← hr]
    refine ⟨⟨rfl, rfl, rfl, hid, he⟩, ⟨hid, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, .nil, nofun⟩, ⟨.none, nofun⟩, ⟨w1, ?_, ?_, fun l hl => ?_⟩,
      ⟨fun u => ?_, w2⟩, by simp, ⟨me, Nat.zero_le _, nofun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl hz⟩, rfl, ⟨hpr, plain, rfl⟩,
      ⟨⟨st, rfl, hst _ hid.symm⟩, rfl⟩, ?_, by simp [Member.fresh, cap_eq], fun _ => ⟨b, rfl, rfl⟩⟩
    · simp [hv0, Member.fresh]
    · simp [hv1, Member.fresh]
    · simp [Shows, hv2, Member.fresh]
    · simp [hv3, Member.fresh]
    · simp [Member.fresh]
    · simp [Member.fresh]; omega
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
      refine ⟨(List.length_filter_le ..).trans (by simp [Member.fresh]), fun w hw => ?_⟩
      simpa [waitsAt, Member.fresh] using And.imp_right (fun d => by simp at d; exact d.2) (List.mem_filter.1 hw)
    · cases b.symm.trans u
    · rintro _ ⟨⟩; exact ⟨M, b⟩
  have first : committed P 0 = [.K] := by
    have : commitIn P 0 = none := List.getLast?_eq_none_iff.2 (List.filter_eq_nil_iff.2 fun i hi => by
      have hi := List.mem_range.1 hi
      have := (F.tallies.2 (tallies P)[i]! (by rw [getElem!_pos (tallies P) i hi]; exact List.getElem_mem hi)).rounds.1
      simp only [decide_eq_true_eq]; omega)
    simp [committed, this]
  step with words_spec B W A (xp ▸ F) R K fit 0#usize (by simp) (by simp) (by simp [worded]) as ⟨d, hd⟩
  obtain ⟨d1, -, -, d4⟩ := hd
  replace d4 := d4 0 (by simp [xp, first])
  simp only [xp, asks, worded, first] at d1 d4
  step as ⟨y, hy⟩
  step with join_sum B W F (xp ▸ R.store) k.me (g7 ▸ K.paired.me) (d := y) (v := (x.words aes k 0)[0]!) (by simpa [hy, widened, d1] using d4.1)
    (by simpa using d4.2) as ⟨sum, hs⟩
  have join := (B.commits W).1
  step with ((B.commits W).2 id id 0#usize firm.tally.JOIN held).1 as ⟨label, hl⟩
  simp only [lift, bind_tc_ok]
  rw [← xm] at hs
  step with run_commit_spec B W R label firm.tally.JOIN (Array.make 1#usize [.K]).to_slice (Array.make 1#usize [sum]).to_slice
    (by simp [CheckRing]) (by simp) (by rw [xp]; exact hs) as ⟨o, r', c1, c2⟩
  step as ⟨u, hu⟩
  rw [hl, hid, join] at c1 c2
  exact ⟨c2, by rw [Same, hu, to_slice_val]; exact c1⟩

theorem startsFirm (B : Below) : StartsFirm := fun W _ _ A L _ _ coins K F =>
  ⟨fun _ s q held => start_spec B W A K F coins s q held, fun id => open_spec B W A L K F id coins⟩

end Refine.SeedEngineFirm.Proof
