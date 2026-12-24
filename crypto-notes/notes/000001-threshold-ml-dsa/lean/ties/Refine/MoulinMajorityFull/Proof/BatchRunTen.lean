import Refine.MoulinMajorityFull.Proof.BatchBounds
import Refine.MoulinMajorityFull.Proof.BatchRunCode
import Refine.MoulinMajorityFull.Proof.BatchRunLateTurn
import Refine.MoulinMajorityFull.Proof.BatchRunSix
import Refine.MoulinMajorityFull.Proof.BatchRunTail
open Common Moulin MoulinMajority
open moulin_majority_full.batch moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32000 in
theorem ten_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {member : Bool} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop}
    {rOf : S → Broadcast G} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (ht : t = .batch S₀ kr K) (hK : K % 4 = 0) (hK0 : 0 < K)
    {β : Type} {R : β → MoulinMajority.Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept) {e : ℕ → Fp} {live : ℕ → ℕ} {a6 c6 : ℕ}
    {pq : ℕ → Ys → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))} {sf : ℕ → ℕ → Ys → ℕ → Fp} {B : ℕ → ℕ}
    {m M : Prog} (room : RunRoom m K) {c0 : program.Program} {s0 : S}
    {ee : PreCommit G (β × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (pq · ys)
      (shownOf (shownAt ys m.count (K / 4) 11264), nxOf (pts true) live (shownAt ys m.count (K / 4) 11264), keptAt pts ys a6 c6 K 256)
      0 (L · ys) (fun j k => sf j k ys)) ee M 10)
    {x : Self} {s : S} (hx : At 10 x s) (ho : p.own s = o)
    (hwS : wordOf s = wordOf s0) (hdS : ∀ dy, DyAt s0 dy → DyAt s dy) (hrS : rOf s = rOf s0)
    {circ : batch.Circuit} {c : program.Program} (hc : Is c M) (hf : M.Fine pts) (hextM : Ext c0 c)
    (hcl5 : circ.coins.val.length = K)
    (hco5 : ∀ j (hj : j < circ.coins.val.length), CoinBits M circ.coins.val[j] (B j) (coinBits e K j) ∧
      (segsOf circ.coins.val[j].comparisons).map (·.length) = List.replicate 15 1 ∧
      (∀ ys, M.SegsAt ys (segsOf circ.coins.val[j].comparisons) (L j ys)) ∧ M.SegsFree (segsOf circ.coins.val[j].comparisons) ∧
      CoinSets M circ.coins.val[j] made2 (sf j) ∧ CoinSetsFree M circ.coins.val[j] made2)
    (hfitM : M.Fits (2000 * K)) (hcntM : M.count = m.count + 3168 * K + 256 * K + 373 * K + 120 * K)
    (hprdM : M.products = m.products + 3168 * K + 2816 * K + 373 * K + 120 * K)
    (htfM : M.taken false = m.taken false + 845 * K) (httM : M.taken true = m.taken true + 256 * K)
    (hdeM : M.dealt = m.dealt) (hfoM : M.follows = m.follows) (hvalM : M.values.length = M.count)
    (hwM : m.wires ≤ M.wires) (holdM : ∀ w < m.wires, ∀ ys, M.val ys w = m.val ys w)
    (hfolM : member = true → i ∈ t.dealers → M.follows = false)
    {starts : alloc.vec.Vec Usize} {made1 : alloc.vec.Vec (Option program.Masked)} {mks : List program.Masked}
    (hst' : starts.val.map (·.val) = (List.range K).map fun j => m.count + 11264 * (j / 4) + 2816 * (j % 4))
    (hmd' : made1.val = mks.map some) (hmks : mks.length = K) (hur : MaskedRow pts M mks K 256 a6 c6)
    (hc6 : c6 = m.count + 3168 * K) (ha6 : a6 = m.taken true) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (tailRest I starts made1 (circ, x, c, .Ok ()))
      ((earlyP p ee).run s) (line x)
      fun r z v => At 11 z.1 v.2 ∧ p.own v.2 = o ∧ wordOf v.2 = wordOf s0 ∧ (∀ dy, DyAt s0 dy → DyAt v.2 dy) ∧
        rOf v.2 = rOf s0 ∧ match v.1 with
        | .done (out, seen, n) => n = 11 ∧ ∃ shown m'' a6 c6 c10 a11 c11, r = .Ok shown ∧ Is z.2 m'' ∧ Ext c0 z.2 ∧
            m''.Fine pts ∧ m''.follows = m.follows ∧ m''.dealt = m.dealt ∧ m''.taken false = m.taken false + 845 * K ∧
            m''.taken true = m.taken true + 498 * K ∧ m''.landed = m''.count ∧
            m''.values.length = m''.count ∧ m''.count = m.count + 4161 * K ∧ m''.products = m.products + 6477 * K ∧
            (∀ w < m.wires, ∀ ys, m''.val ys w = m.val ys w) ∧ ∀ v', seen.map (evalShown ah) = m''.seen (m''.path v') ∧ ∃ o',
            endOf pts K live m.count a6 c6 c10 a11 c11 (m''.path v') = .done o' ∧ R out o' ∧ ShownList m'' (m''.path v') shown.val o' ∧
            (∀ s' ∈ shown.val, AttemptAt m'' (pts true) (m.dealt true) K live s' o') ∧ ∀ τ, K ≤ τ → o'.revealed τ = none
        | .last _ => False := by
  have hafresh : key.afresh = ok () := by
    obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
    cases u; exact e
  simp only [tailRest]
  simp
  refine Check.meets_step (bounds_loop_spec (pts := pts) hc hf circ.coins (fun j ys => L j ys)
    (fun j hj => ⟨(hco5 j hj).2.1, (hco5 j hj).2.2.1, (hco5 j hj).2.2.2.1⟩)
    (hfitM.mono (by rw [hcl5]; omega))
    ⟨by rw [hcl5, hcntM]; have h1 := room.spare.1; rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1 ⊢; clear * - h1; omega,
     by rw [hcl5, hprdM]; have h2 := room.spare.2; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢; clear * - h2; omega⟩) ?_
  rintro ⟨v, c14⟩ ⟨m14, w14, tk14, n14, p14, l14, hv14, b14⟩
  simp only at l14 hv14 b14
  have hvl : v.val.length = K := by rw [l14, hcl5]
  have g14 := w14.grows
  refine Check.meets_step (show (CANDIDATES * alloc.vec.Vec.len v : Result Usize) ⦃ r => r.val = 2 * v.val.length ⦄ by
    unfold CANDIDATES; step*) ?_
  intro i8 hi8
  have hb15 : ∀ j (hj : j < v.val.length), CoinBits m14 v.val[j] (B j) (coinBits e K j) ∧
      (∀ ys, m14.SegsAt ys (segsOf v.val[j].comparisons) (L j ys)) ∧ m14.SegsFree (segsOf v.val[j].comparisons) ∧
      (segsOf v.val[j].comparisons).map (·.length) = List.replicate 15 1 ∧ CoinSets m14 v.val[j] made2 (sf j) ∧
      CoinSetsFree m14 v.val[j] made2 := by
    intro j hj
    have hj' : j < circ.coins.val.length := by omega
    rw [(hv14 j hj hj').1]
    obtain ⟨a1, a2, a3, a4, a5, a6'⟩ := hco5 j hj'
    have b1 := a1.grows g14
    exact ⟨⟨b1.numbers, b1.noise, b1.candidates, b1.has, b1.ready⟩, fun ys => (a3 ys).grows g14, a4.grows g14, a2,
      fun k hk => (a5 k hk).grows g14, fun k hk => (a6' k hk).grows (a5 k hk) g14⟩
  refine Check.meets_step (ties_loop_spec (pts := pts) w14.is w14.fine v B (coinBits e K) pq L sf hb15
    (by unfold Prog.PreTake; rw [tk14, g14.same.2.2.1, hvl, httM, hdeM]; have := room.kept; unfold Prog.PreTake at this; omega)
    (fun k hk hm => by
      rcases g14.used _ hm with h | ⟨b, k', a1, a2, -⟩
      · rw [g14.first, tk14] at h
        have hk2 : M.taken true + k < M.dealt true := by
          rw [httM, hdeM]; have := room.kept; unfold Prog.PreTake at this; rw [hvl] at hk; omega
        exact hf.unused true (M.taken true + k) (by omega) hk2 (by rw [← add_assoc]; exact h)
      · rw [tk14] at a2; omega)
    (Fits.after (n := 2 * circ.coins.val.length) (hfitM.mono (by rw [hcl5, hvl]; omega)) g14)
    ⟨by rw [n14, hvl, hcl5, hcntM]; have h1 := room.spare.1; rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1 ⊢; clear * - h1; omega,
     by rw [p14, hvl, hprdM]; have h2 := room.spare.2; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢; clear * - h2; omega⟩
    _ (by simp [alloc.vec.Vec.with_capacity, hvl]; scalar_tac)) ?_
  rintro ⟨c15, tied1⟩ ⟨m15, w15, ta15, tb15, n15, p15, mks2, hmks2, htied, hmk2, st15⟩
  simp [hafresh]
  refine show_step_law (Q' := fun ys => stageEnd (pts true) K
      (shownOf (shownAt ys m.count (K / 4) 11264), nxOf (pts true) live (shownAt ys m.count (K / 4) 11264),
        keptAt pts ys a6 c6 K 256)
      (below (2 * K) (after M.count ys)) (keptAt pts ys (m14.taken true) m14.count (2 * K) 121))
    hS hp hk hx ho (by norm_num) (by norm_num) w15.is hA
    (fun ys => by
      have h1 := b14 ys
      have h2 := st15 ys
      rw [hcl5] at h1; rw [hvl] at h2
      exact steps10 (fun j hj => by
        have := segs_lengths ((hco5 j (by rw [hcl5]; exact hj)).2.2.1 ys)
        rw [(hco5 j (by rw [hcl5]; exact hj)).2.1] at this
        have e := congrArg List.length this; simpa using e) h1 h2)
    (fun ys => sends10)
    ⟨(w15.grows.same.2.2.2.1).trans (g14.same.2.2.2.1), (w15.grows.same.2.2.2.2).trans (g14.same.2.2.2.2)⟩
    (fun hm hi => by
      rw [w15.grows.same.1, g14.same.1]; exact hfolM hm hi)
    (by
      have hw15 : m15.waiting = 244 * K := by
        have hv := (w15.grows.same.2.2.2.2).trans (g14.same.2.2.2.2)
        simp only [Prog.waiting]; rw [hv, hvalM, n15, n14, hvl, hcl5]; omega
      rw [hw15, ht]; simpa using rounds_shown (G := G) S₀ kr K (j := 5) (by norm_num)) ?_ ?_
  · intro x11 c11' s11 e11 sums11 hx11 ho11 hw11 hd11 hr11 hl11 hc11' hext11' hA11
    simp
    have hst : starts.val.length = K := by simpa using congrArg List.length hst'
    have htd' : tied1.val = mks2.map some := by rw [htied]; simp [alloc.vec.Vec.with_capacity]
    have hpre11 : m15.PreLand sums11 := by
      unfold Prog.PreLand; rw [hl11]; simp only [Prog.waiting]; have := w15.fine.shown; omega
    have hval11 : (m15.land sums11).values.length = (m15.land sums11).count := by
      have := hpre11; unfold Prog.PreLand at this; simpa [Prog.land, Prog.count] using this
    have hcnt15 : m15.count = m.count + 4161 * K := by
      rw [n15, n14, hvl, hcl5, hcntM]; ring
    have hbnd : ∀ j (hj : j < v.val.length), v.val[j].bounds.val + 2 ≤ (m15.land sums11).values.length := by
      intro j hj
      have hj' : j < circ.coins.val.length := by omega
      rw [(hv14 j hj hj').2, hval11]; show M.count + 2 * j + 2 ≤ m15.count
      rw [hcnt15, hcntM]; omega
    have hKmax : K < 1000000 := by
      have h1 := room.spare.1; rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1; clear * - h1; omega
    have htr : (alloc.vec.Vec.new Revealed).val.length + v.val.length ≤ Usize.max := by
      have big : 2 ^ 32 - 1 ≤ Usize.max := by clear * -; scalar_tac
      rw [hvl]; show ([] : List Revealed).length + K ≤ _; simp only [List.length_nil, zero_add]; clear * - hKmax big; omega
    have hK2 : 2 * v.val.length + 2 ≤ Usize.max := by
      have big : 2 ^ 32 - 1 ≤ Usize.max := by clear * -; scalar_tac
      rw [hvl]; clear * - hKmax big; omega
    refine Check.meets_step (good_loop_spec hc11' v starts made1 tied1 _ (by rw [hst, hvl]) (by rw [hmd', List.length_map, hmks, hvl])
      (by rw [htd', List.length_map, hmks2]) hbnd htr hK2) ?_
    rintro ⟨tries, good⟩ ⟨hbad, hgood⟩
    have hE : Ended pts (m15.land sums11) K (m.dealt true) m.count a6 c6
        M.count (m14.taken true) m14.count v.val starts.val mks mks2 := by
      refine ⟨hK, ⟨hvl, fun j hj => (hv14 j hj (by omega)).2⟩, hst', ⟨by rw [hmks], fun j hj => ?_⟩,
        ⟨by rw [hmks2, hvl], fun j hj => ⟨(hmk2 j hj).1, (hmk2 j hj).2.1, ((hmk2 j hj).2.2).land sums11⟩⟩, ?_, ?_⟩
      · obtain ⟨q1, q2, q3⟩ := hur.2 j hj
        exact ⟨q1, q2, ((q3.grows g14).grows w15.grows).land sums11⟩
      · have hcv : c6 = m.count + 3168 * K := hc6
        rw [hval11]; show _ ∧ _ ∧ _ ∧ _
        refine ⟨?_, ?_, ?_, ?_⟩ <;> show _ ≤ m15.count <;> rw [hcnt15]
        · omega
        · rw [hcv]; omega
        · rw [hcntM]; omega
        · rw [n14, hcl5, hcntM]; omega
      · have hk := room.kept; unfold Prog.PreTake at hk
        refine ⟨?_, ?_⟩
        · rw [ha6]; omega
        · rw [tk14, httM]; omega
    by_cases hbits : ∀ j (hj : j < v.val.length), BitsAt (m15.land sums11) v.val[j]
    · obtain ⟨r0, hr0, l, hl, hF⟩ := hgood hbits
      simp only at hr0 hl
      rw [hmd', htd'] at hF
      obtain ⟨out, seen, he, hpost⟩ := (end_game hA11 hE).2 hbits l hF
      subst hr0
      subst he
      conv => enter [4]; simp [prep_branch_ok]
      refine Check.meets_done ?_
      have hl' : tries.val = l := by rw [hl]; rfl
      have hext : Ext c0 c11' := hextM.trans (w14.ext.trans (w15.ext.trans hext11'))
      refine ⟨hx11, ho11, hw11.trans hwS, fun dy h => hd11 dy (hdS dy h),
        hr11.trans hrS, rfl, tries, rfl, m15.land sums11, hc11', hext, w15.fine.land hpre11,
        ?_, ?_, ?_, ?_, rfl, hval11, hcnt15, ?_, ?_, a6, c6, M.count,
        m14.taken true, m14.count, fun v' => ?_⟩
      · show m15.follows = m.follows; rw [w15.grows.same.1, g14.same.1]; exact hfoM
      · show m15.dealt = m.dealt; rw [w15.grows.same.2.2.1, g14.same.2.2.1]; exact hdeM
      · show m15.taken false = _; rw [ta15, tk14, htfM]
      · show m15.taken true = _; rw [tb15, tk14, httM, hvl]; ring
      · show m15.products = _; rw [p15, p14, hprdM]; ring
      · intro w hw ys
        have wM := lt_of_lt_of_le hw hwM
        have o14 := (g14.old w wM).2 ys
        have w14' := lt_of_lt_of_le wM g14.wires.1
        have o15 := (w15.grows.old w w14').2 ys
        exact o15.trans (o14.trans (holdM w hw ys))
      · obtain ⟨hs1, o', h1, h2, h3, h4, h5⟩ := hpost v'
        rw [hl']
        exact ⟨hs1, o', h1, h2, h3, h4, h5⟩
    · have hb' := hbad hbits
      simp only at hb'
      subst hb'
      have hfail := (end_game hA11 hE).1 hbits
      subst hfail
      conv => enter [4]; simp [prep_branch_err, prep_residual_err]
      exact Check.meets_fail (x := .SquareOrBit) (by intro h; cases h) (x11, c11') s11
  · rintro err ⟨z1, z2⟩
    exact ⟨(z1, z2), by simp [prep_branch_err, prep_residual_err], rfl⟩

end Refine.MoulinMajorityFull.Batch
