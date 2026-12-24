import Refine.MoulinMajorityFull.Proof.CheckPlan
import Refine.MoulinMajorityFull.Proof.CheckWeigh
import Refine.MoulinMajorityFull.Proof.PackedCheckBridgeSums
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
import Refine.MoulinMajorityFull.Proof.PackedCheckShowsView
import Refine.MoulinMajorityFull.Proof.PackedCheckWeighed
import Refine.MoulinMajorityFull.Proof.PackedProgCheckSummed
import Refine.MoulinMajorityFull.Proof.QuorumLoops
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {member : Bool}

theorem weighed_game (ht : Ok t) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩)
    {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq} {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {n : ℕ} {x : Self} {s : S} (hx : At n x s) {link1 : link.Link} (eo : I.link x = ok (some link1))
    {a b : field.Kp} {ρ σ : Check.Kp} (ha : Check.Is4 a ρ) (hb : Check.Is4 b σ) {ck len : Usize} (hck : ck.val = t.slots)
    (hlen : len.val = (plan t).k1 * (plan t).k2) :
    packed.check.weighed packed2 link1 (Array.make 2#usize [a, b] (by simp)) ck len ⦃ r =>
      ∃ V W, Reads V t v l (decide (i ∈ t.signers)) ∧
        ListsIs r.1 t len.val (Run.of t.slots (polysPerUnit t) ρ σ V) ρ σ (G.point i) (mu t i σ)
          (weightIn t.dealers.toFinset i).1 (decide (i ∈ t.signers)) W ∧
        (Run.of t.slots (polysPerUnit t) ρ σ V).x.length + 1 + polysPerUnit t ≤ len.val ∧
        (Run.of t.slots (polysPerUnit t) ρ σ V).x.length = (Run.of t.slots (polysPerUnit t) ρ σ V).y.length ∧
        (i ∈ t.signers → W.1 = (combined (MoulinMajority.read v) ρ l').x ∧
          (∀ e, algebraMap Moulin.Fp Check.Kp (W.2.1 e) = (combined (MoulinMajority.read v) ρ l').y e) ∧ W.2.2 = (combined (MoulinMajority.read v) ρ l').z) ∧
        (i ∉ t.signers → r.2 = packed2) ∧
        (i ∈ t.signers → r.2 = { packed2 with summed := r.2.summed, kept := r.2.kept } ∧ OkP r.2.kept ∧
          wordsP r.2.kept = (List.range (count t true).1).map (keptAt t v)) ⦄ := by
  have hmx : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨o', eo', hiso⟩ := hL.link n x s hx
  rw [eo] at eo'
  obtain rfl : o' = some link1 := (Result.ok_injective eo').symm
  have hmem : member = true := by simpa using hiso.symm
  subst hmem
  obtain ⟨cr, hcr, hCI, hpl, hseat⟩ := hL.party n x s link1 hx eo
  have hF := ht.facts
  have hnews : t.receiverList = [] := by simp [Task.receiverList, hF.new]
  have hold : i ∈ t.parties := by
    have hmemA : i ∈ allParties t := hseat ▸ List.getElem_mem hpl
    simpa [allParties, hnews, Task.partyList, Finset.mem_sort] using hmemA
  have hseat' : (true && decide (i ∈ t.parties)) = true := by simp [hold]
  set keeps := decide (i ∈ t.signers) with hkeeps
  have hkeeps' : (true && decide (i ∈ t.signers)) = keeps := by simp [hkeeps]
  rw [hseat', hkeeps'] at hc hT
  obtain ⟨m, hmI, hmf, hmv, hmd1, hmd0, hmt0, hmt1, hmw, hview⟩ := hc.wide
  obtain ⟨y, V, hVO, ⟨hRd, hsqR⟩, hplain⟩ := hview rfl
  have hll : l.length ≤ 2 ^ 24 := hc.short
  have hk2 := hF.k2
  have hk63 := hF.k63
  have hS2 : ShowsLaw packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals packed2 V := by
    have es : packed2.reveals = c.reveals := by simpa using congrArg packed.program.Packed.reveals hT.closed.shape
    have eou : packed2.outputs = c.outputs := by simpa using congrArg packed.program.Packed.outputs hT.closed.shape
    have ec := hT.closed.claims.1
    set m2 := ((m.take false 16).2.take false (8 + Packed.rest t false)).2 with hm2
    have hVO2 : ViewOf packed2 V m2 (m2.path y) := by
      obtain ⟨⟨h1, h2, h3⟩, heach⟩ := hVO
      refine ⟨⟨by rw [es]; exact h1, by rw [ec]; exact h2, by rw [eou]; exact h3⟩, fun s' hs' => ?_⟩
      obtain ⟨r, sh, o, a1, a2, a3, rest⟩ := heach s' hs'
      exact ⟨r, sh, o, by rw [ec]; exact a1, by rw [es]; exact a2, by rw [eou]; exact a3, rest⟩
    exact packed_shows_law hVO2 (hT.closed.wide m hmI) (by simpa [hm2, Prog.take] using hmf)
  have hsq : ∀ sh < V.shows, V.kind sh = .square → 0 < V.pairs sh := hsqR
  have hcoins : Check.Tab Check.Is4 (Array.make 2#usize [a, b] (by simp)).val 2 fun j => if j = 0 then ρ else σ := by
    refine ⟨rfl, fun j hj => ?_⟩
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact ha
    · exact hb
  have hGok : G.Ok := ht.setup
  have hNP : NewPoints t := fun k hk => by simp [hnews] at hk
  have hSm : Small t := by
    unfold Small
    have h1 : t.partyList.length = #t.parties := by simp [Task.partyList]
    have h1' := hF.old128
    have h2 := hF.keep
    have h3 : #t.signers ≤ #t.parties := Finset.card_le_card hF.keepOld
    simp only [hnews, List.append_nil]
    omega
  have hpt : cr.point link1.place ⦃ z => z.val = G.point i ⦄ := by
    step with quorum_point_spec hGok hNP hCI link1.place hpl as ⟨z, hz⟩
    rw [hz, hseat]
  have holdP : cr.points .Old ⦃ z => z.val.map (·.val) = t.partyList.map G.point ⦄ := by
    step with quorum_points_spec hGok hNP hCI hSm .Old as ⟨z, hz⟩
    exact hz
  have hdealP : cr.points .Dealers ⦃ z => z.val.map (·.val) = t.dealers.map G.point ⦄ := by
    step with quorum_points_spec hGok hNP hCI hSm .Dealers as ⟨z, hz⟩
    exact hz
  have hhasP : cr.has .Signers link1.place ⦃ z => z = keeps ⦄ := by
    step with quorum_has_spec hCI hSm .Signers link1.place as ⟨z, hz⟩
    rw [hz, hkeeps, decide_eq_decide, inSide_iff ht.task .Signers hpl, hseat]
    simp [sideParties, holders, Finset.mem_sort]
  have hB : mixBase t + polysPerVector t ≤ l.length := hl.sizes.2.2
  obtain ⟨hxy, hcl, -, -, -⟩ := first_run (by omega) hRd hB ρ σ (G.point i)
  have hxl : (Run.of t.slots (polysPerUnit t) ρ σ V).x.length = (l.map (·.pairs.length)).sum := by
    rw [run_x ρ σ hRd, List.length_flatMap]; simpa using sum_zipIdx_fst l (·.pairs.length)
  obtain ⟨hp0, hp1⟩ := hF.products
  obtain ⟨hkk, -, -, hk12⟩ := Plan.rounds_ok (plan t) hp0 hp1
  have hs1 := hl.sizes.1
  have hlenR : (Run.of t.slots (polysPerUnit t) ρ σ V).x.length + 1 + polysPerUnit t ≤ len.val := by
    rw [hxl, hlen]; simp only at hs1; omega
  obtain ⟨-, hk1l, -, hk2l⟩ := Plan.k_le (plan t) hp0 hp1
  have hbig : len.val < 2 ^ 31 := by
    rw [hlen]; nlinarith
  have hbc : (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31 := by rw [hcl]; omega
  have hkb : t.slots * (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31 := by rw [hcl]; nlinarith
  obtain ⟨W, packed3, hW, hWg, hP3⟩ : ∃ (W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp) (packed3 : packed.program.Packed),
      (keeps = true → ∀ r : field.Kp, Check.Is4 r ρ → TakesWeigh packed2 r len W packed3) ∧
      (i ∈ t.signers → W.1 = (combined (MoulinMajority.read v) ρ l').x ∧
        (∀ e, algebraMap Moulin.Fp Check.Kp (W.2.1 e) = (combined (MoulinMajority.read v) ρ l').y e) ∧ W.2.2 = (combined (MoulinMajority.read v) ρ l').z) ∧
      (i ∈ t.signers → packed3 = { packed2 with summed := packed3.summed, kept := packed3.kept } ∧ OkP packed3.kept ∧
          wordsP packed3.kept = (List.range (count t true).1).map (keptAt t v)) := by
    by_cases hk : i ∈ t.signers
    · have hkt : keeps = true := by simp [hkeeps, hk]
      obtain ⟨ms, hmsI, hmsf, hmsv, hmsd0, hmsd1, hmst0, hmst1, hmsw, hseen⟩ := hc.summed
      obtain ⟨ys, hSeen, -⟩ := hseen hkt
      set ms2 := ((ms.take true (ownCount t)).2.take true (8 + Packed.rest t true)).2 with hms2
      have hIs2 : Prog.Is packed2.summed ms2 := hT.closed.summed ms hmsI
      have hf2 : ms2.follows = false := by simp [hms2, Prog.take, hmsf, hkt]
      have hcl2 : ms2.Closed := by
        refine ⟨hmsv, funext fun bb => ?_⟩
        cases bb
        · simp [hms2, Prog.take, Function.update, hmst0, hmsd0]
        · simp [hms2, Prog.take, Function.update, hmst1, hmsd1, count, ownCount]; omega
      have hSeen2 : Check.Seen ms2 (ms2.path ys) (MoulinMajority.read v) l' := hSeen
      have hprod : ms2.products ≤ len.val := by
        have hz : (ms.claims.zip ms.values).map (·.1) = ms.claims :=
          List.map_fst_zip (by rw [hmsv]; rfl)
        have e1 := congrArg (fun L => (L.map fun z => z.1.1.length).sum) hSeen
        simp only [Prog.seen, List.map_map, Function.comp_def, List.length_map] at e1
        have e2 : ms2.products = (l'.map fun y => y.1.1.length).sum := by
          show (ms.claims.map (·.pairs.length)).sum = _
          conv_lhs => rw [← hz, List.map_map]
          exact e1
        have hs2 := hl.sizes.2.1
        simp only [products] at hs2
        rw [e2, hlen]
        omega
      obtain ⟨⟨prog, packed3⟩, etake, hprog, hsh, -, hok3, hwd3⟩ := spec_imp_exists (take_summed_spec hmI.wide ht hc hT.closed)
      refine ⟨ms2.weigh (ms2.path ys) ρ, packed3, fun _ r hr => ⟨prog, etake, ?_⟩, fun _ => ?_, fun _ => ⟨hsh, hok3, by rw [hwd3, if_pos hkt]⟩⟩
      · have hprog' : prog = packed2.summed := hprog
        rw [hprog']
        refine spec_mono (Prog.weigh_spec hIs2 hf2 hcl2 r hr.1 len hprod) fun z hz => ?_
        obtain ⟨l1, l2, l3, hper, a, ha0, haok, haval⟩ := hz ys
        rw [hr.2] at hper haval
        refine ⟨⟨l1, fun j hj => ?_⟩, ⟨l2, fun j hj => ?_⟩, ⟨l3, fun j hj => ?_⟩⟩
        · obtain ⟨a1, b1, e1, ok1, v1, -, -, -⟩ := hper j (by simp only at hj; omega)
          rw [List.getElem?_eq_some_iff] at e1
          obtain ⟨_, e1⟩ := e1
          rw [e1]; exact ⟨ok1, v1⟩
        · obtain ⟨a1, b1, -, -, -, e2, ok2, v2⟩ := hper j (by simp only at hj; omega)
          rw [List.getElem?_eq_some_iff] at e2
          obtain ⟨_, e2⟩ := e2
          rw [e2]; exact ⟨ok2, v2⟩
        · have hj0 : j = 0 := by simp only at hj; omega
          subst hj0
          rw [List.getElem?_eq_some_iff] at ha0
          obtain ⟨_, ha0⟩ := ha0
          rw [ha0]; exact ⟨haok, haval⟩
      · obtain ⟨e1, e2, e3⟩ := Check.weighed_eq hSeen2 hcl2 ρ
        exact ⟨e1.symm, fun e => (e2 e).symm, e3.symm⟩
    · refine ⟨(0, 0, 0), packed2, fun h => absurd h (by simp [hkeeps, hk]), fun h => absurd h hk, fun h => absurd h hk⟩
  have hap := Check.apart_olds hGok ht.task
  have hinjF : Set.InjOn (fun j => (G.point j : Moulin.Fp)) {j | j ∈ t.partyList} := by
    intro a' ha' b' hb' e
    have ha2 := hap.2.2.1 a' ha'
    have hb2 := hap.2.2.1 b' hb'
    have hP : 128 < Moulin.P := by unfold Moulin.P; norm_num
    have e' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e'
    exact hap.2.1 ha' hb' e'
  have hiO : i ∈ t.partyList := (Finset.mem_sort _).2 hold
  have hμ : (∑ s ∈ range t.slots, slotWL ((t.partyList.map G.point).map Nat.cast) ((List.range t.slots).map fun s => (slotAt s : Moulin.Fp))
      (G.point i : Moulin.Fp) s • σ ^ (s + 1)) = mu t i σ := by
    unfold mu
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s < t.slots := Finset.mem_range.1 hs
    congr 1
    unfold slotWL
    rw [List.map_map]
    rw [if_pos (show ((G.point i : ℕ) : Moulin.Fp) ∈ t.partyList.map (Nat.cast ∘ G.point) from List.mem_map.2 ⟨i, hiO, rfl⟩)]
    have hg : ((List.range t.slots).map fun s => (slotAt s : Moulin.Fp)).getD s 0 = (slotAt s : Moulin.Fp) := by
      simp [List.getD_eq_getElem?_getD, hs']
    rw [hg]
    exact wtL_weight t.partyList hap.1 G.point hinjF hiO t.parties (fun j => (Finset.mem_sort _).symm) (slotAt s)
  have hw : (if (G.point i : Moulin.Fp) ∈ (t.dealers.map G.point).map Nat.cast then
      wtL ((t.dealers.map G.point).map Nat.cast) (G.point i : Moulin.Fp) 0 else 0) = (weightIn t.dealers.toFinset i).1 := by
    have hDO : ∀ j ∈ t.dealers, j ∈ t.partyList := fun j hj => (Finset.mem_sort _).2 (dealers_subset t (List.mem_toFinset.2 hj))
    rw [List.map_map]
    unfold weightIn
    by_cases hid : i ∈ t.dealers
    · rw [if_pos (show ((G.point i : ℕ) : Moulin.Fp) ∈ t.dealers.map (Nat.cast ∘ G.point) from List.mem_map.2 ⟨i, hid, rfl⟩),
        if_pos (List.mem_toFinset.2 hid)]
      have := wtL_weight t.dealers (dealers_nodup t) G.point (hinjF.mono fun j hj => hDO j hj) hid t.dealers.toFinset
        (fun j => List.mem_toFinset) 0
      exact this
    · rw [if_neg (by
          intro hm
          obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
          exact hid (hinjF (hDO j hj) hiO e ▸ hj)), if_neg (fun h => hid (List.mem_toFinset.1 h))]
      rfl
  refine spec_mono (weighed_spec t (by omega) (by omega) hck hS2 hsq hcoins hcr hpt holdP hdealP hhasP len hlenR hbig hbc hkb hW) ?_
  rintro r ⟨hLI, hr2⟩
  rw [hμ, hw] at hLI
  refine ⟨V, W, hRd, hLI, hlenR, hxy, hWg, fun hk => ?_, fun hk => ?_⟩
  · rw [hr2, if_neg (by simp [hkeeps, hk])]
  · rw [hr2, if_pos (by simp [hkeeps, hk])]
    exact hP3 hk
end Refine.MoulinMajorityFull.Packed
