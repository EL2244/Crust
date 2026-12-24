import Refine.MoulinMajorityFull.Proof.BatchLoadParts
import Refine.MoulinMajorityFull.Proof.BatchRunSeven
open Common Moulin
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32000 in
theorem six_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {member : Bool} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop}
    {rOf : S → Broadcast G} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (ht : t = .batch S₀ kr K) (hK : K % 4 = 0) (hK0 : 0 < K)
    {β : Type} {R : β → Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    {m0 m : Prog} {live : ℕ → ℕ} {pq : ℕ → Ys → ℕ → Fp} {s : S} {circ : batch.Circuit} {c : program.Program}
    {cls : Params} (hcls : ClassReads cls (G.params t.committee)) {vlw : Wv}
    (hlh : m.Has vlw (2816 * K) fun _ g => liveAt (pts true) live g)
    (hld : ∀ j < 2816 * K, vlw.get m.lists j < m.one ∧ vlw.get m.lists j ∉ m.used ∧
      ∀ b k, m.taken b ≤ k → k < m.dealt b → vlw.get m.lists j ≠ m.first b + k)
    (hfol : member = true → i ∈ t.dealers → m.follows = false)
    {mw : program.Wires} {vm : Wv} (hmw : IsW c mw vm) (hmh : m.Has vm 2816 fun _ g => pts true (5632 * K + g))
    (room : RunRoom m K) (hbl : circ.blocks.val.length = K / 4)
    {nonces : alloc.vec.Vec ((core.ops.range.Range Usize) × program.Wires)} {c1 : program.Program} {m1 : Prog}
    (x1 : Ext c c1) (g1 : (m.spend vlw).Grows m1 (33792 * circ.blocks.val.length)) (t1 : m1.taken = m.taken)
    (n1 : m1.count = m.count + 11264 * circ.blocks.val.length)
    (p1 : m1.products = m.products + 11264 * circ.blocks.val.length)
    (l1 : nonces.val.length = circ.blocks.val.length)
    (pl1 : ∀ b (hb : b < nonces.val.length), Places nonces.val[b].1 (m.count + 11264 * b, m.count + 11264 * b + 11264) ∧
      ∃ x, wv nonces.val[b].2 = Wv.run x 11264 ∧
        m1.Has (wv nonces.val[b].2) 11264 fun ys i => liveAt (pts true) live (11264 * b + i) + ys (m.count + 11264 * b + i))
    (hcl : circ.coins.val.length = K) {B Q : (i : ℕ) → i < circ.coins.val.length → ℕ}
    {circ1 : batch.Circuit} {c2 : program.Program} {m2 : Prog} {K2 : ℕ → Ys → List (List (Fp × Fp))}
    {s2 : ℕ → ℕ → Ys → ℕ → Fp} (w2 : Went pts c1 m1 c2 m2 (2259 * circ.coins.val.length))
    (tk2 : m1.Takes m2 (352 * circ.coins.val.length)) (cl2 : circ1.coins.val.length = circ.coins.val.length)
    (hco2 : ∀ i (hi : i < circ1.coins.val.length),
      CoinBits m2 circ1.coins.val[i] (if hi : i < circ.coins.val.length then B i hi else 0) (coinBits (m0.sign pts) K i) ∧
      CoinPairs m2 circ1.coins.val[i] (if hi : i < circ.coins.val.length then Q i hi else 0) (pq i) ∧
      (segsOf circ1.coins.val[i].comparisons).map (·.length) = List.replicate 13 12 ++ List.replicate 2 11 ∧
      (∀ ys, m2.SegsAt ys (segsOf circ1.coins.val[i].comparisons) (K2 i ys)) ∧ CoinSets m2 circ1.coins.val[i] made1 (s2 i))
    {x6 : Self} {c6 : program.Program} {s6 : S} {e6 : PreCommit G (β × List OpenedRelation × ℕ)} {sums6 : List Fp}
    (hx6 : At 6 x6 s6) (ho6 : p.own s6 = o) (hw6 : wordOf s6 = wordOf s) (hd6 : ∀ dy, DyAt s dy → DyAt s6 dy)
    (hr6 : rOf s6 = rOf s) (hl6 : sums6.length = m2.waiting) (hc6 : Is c6 (m2.land sums6)) (hext6 : Ext c2 c6)
    (hA6 : ShowsAt t i o R ah plain kept (fun ys => stage6 t.row (pts true) (m0.sign pts) K live (pq · ys)
      (shownAt ys m.count (K / 4) 11264) (K2 · ys) fun i k => s2 i k ys) e6 (m2.land sums6) 6) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (sixCode I circ1 cls nonces mw (.Ok (), x6, c6))
      ((earlyP p e6).run s6) (line x6)
      fun r z v => At 11 z.1 v.2 ∧ p.own v.2 = o ∧ wordOf v.2 = wordOf s ∧ (∀ dy, DyAt s dy → DyAt v.2 dy) ∧ rOf v.2 = rOf s ∧
        match v.1 with
        | .done (out, seen, n) => n = 11 ∧ ∃ shown m'' a6 c6 c10 a11 c11, r = .Ok shown ∧ Is z.2 m'' ∧ Ext c z.2 ∧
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
  simp only [sixCode]
  simp
  have hxe6 : Ext c c6 := x1.trans (w2.ext.trans hext6)
  have hvm6 : (m2.land sums6).Has vm 2816 (fun _ g => pts true (5632 * K + g)) :=
    (((hmh.spend vlw).grows g1).grows w2.grows).land sums6
  have hW2 : m2.wires ≤ m.wires + 33792 * (K / 4) + 2259 * K := by
    have a := g1.wires.2; have b := w2.grows.wires.2; simp only [Prog.spend] at a; rw [hbl] at a; rw [hcl] at b; omega
  have hL2 : m2.lists.length ≤ m.lists.length + 33792 * (K / 4) + 2259 * K := by
    have a := g1.lists.2; have b := w2.grows.lists.2; simp only [Prog.spend] at a; rw [hbl] at a; rw [hcl] at b; omega
  have hpm : (m2.land sums6).PreMap vm := by
    refine ⟨?_, fun j hj => ?_⟩
    · show m2.wires + vm.len < 2 ^ 32 - 1
      rw [hmh.len]; have hf := room.fits.1; have := hW2
      rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num] at hf ⊢; clear * - hW2 hf; omega
    · have hj2 : j < 2816 := by rw [← hvm6.len]; exact hj
      exact (hvm6.val j hj2).1
  refine Check.meets_step (map_spec hc6 (x := mw) (v := vm) (hmw.ext hxe6) .Slots hpm) ?_
  rintro ⟨sl, c7⟩ ⟨hc7, hsl, hext7⟩
  have hN : ntt.N = 256#usize := UScalar.eq_of_val_eq (by simp [Gate.n_val])
  have hP11 : POLYNOMIALS = 11#usize := by unfold POLYNOMIALS; rfl
  rw [hN, hP11]
  refine Check.meets_step (show (256#usize * 11#usize : Result Usize) ⦃ r => r.val = 2816 ⦄ by step*) ?_
  intro i2 hi2
  have hsl' : IsW c7 sl (Wv.run m2.wires 2816) := by
    have e := hsl; simp only [Prog.map, Prog.node, Prog.land, hmh.len] at e; exact e
  refine Check.meets_step (mirror_spec hc7 (sl := sl) (S := m2.wires) hsl'
    (fun j hj => by
      have hj' : j < 2816 := hj
      simp only [get_run, Prog.map, Prog.node, Prog.land, hmh.len]; omega) _
    (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) ?_
  intro mir hmir
  have hf6 : (m2.land sums6).Fine pts := w2.fine.land (by
    simp only [Prog.PreLand, hl6, Prog.waiting]; have := w2.fine.shown; omega)
  have a7 := map_adds hf6 hvm6.len (mapOf .Slots)
  have s7 := map_has hvm6 (mapOf .Slots)
  obtain ⟨hl8, hget⟩ := mirror_list m2.wires (mir.val.map (·.val)) (by rw [hmir]; rfl)
  refine Check.meets_step (list_spec hc7 _ (by
    show _ + ((mir.deref).val.map (·.val)).length < _
    have e8 : ((mir.deref).val.map (·.val)).length = 2816 := by simpa [alloc.vec.Vec.deref] using hl8
    rw [e8]; have h2 := room.fits.2
    simp only [Prog.map, Prog.node, Prog.land]; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢; clear * - h2 hL2; omega)) ?_
  rintro ⟨mw2, c8⟩ ⟨hc8, hmw2, hext8⟩
  have a8 := list_adds a7.fine ((mir.deref).val.map (·.val))
  have hmh8 : ((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val)) |>.2.Has
      (((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val))).1 2816
      (fun ys j => (mapOf .Slots).apply 2816 (fun g => pts true (5632 * K + g)) (256 * (j % 11) + (255 - j / 11))) := by
    refine list_has (by simpa [alloc.vec.Vec.deref] using hl8) fun j hj => ?_
    have e : ((mir.deref).val.map (·.val)).getD j 0 = m2.wires + 256 * (j % 11) + (255 - j / 11) := by
      simpa [alloc.vec.Vec.deref] using hget j hj
    rw [e]
    have := s7.val (256 * (j % 11) + (255 - j / 11)) (by omega)
    have hmo : ((m2.land sums6).map vm (mapOf .Slots)).1 = Wv.run m2.wires 2816 := by
      simp [Prog.map, Prog.node, Prog.land, hmh.len]
    rw [hmo, get_run, show m2.wires + (256 * (j % 11) + (255 - j / 11)) = m2.wires + 256 * (j % 11) + (255 - j / 11) by omega] at this
    exact this
  have hnl : nonces.val.length = K / 4 := by rw [l1, hbl]
  have hm6W : ∀ w, (m2.land sums6).wait w = false := fun _ => rfl
  have ht8 : (((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val))).2.taken = m2.taken := rfl
  have hc8' : (((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val))).2.count = m2.count := by
    simp [Prog.list, Prog.map, Prog.node, Prog.land, Prog.count]
  have hp8 : (((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val))).2.products = m2.products := by
    simp [Prog.list, Prog.map, Prog.node, Prog.land, Prog.products]
  have hcnt2 : m2.count = m.count + 3168 * K := by rw [tk2.2.2.1, n1, hbl, hcl]; omega
  have hprd2 : m2.products = m.products + 3168 * K := by rw [tk2.2.2.2, p1, hbl, hcl]; omega
  have htk2 : m2.taken true = m.taken true := by rw [tk2.2.1, t1]
  have hd2 : m2.dealt = m.dealt := w2.grows.same.2.2.1.trans g1.same.2.2.1
  refine Check.meets_step (cross_all_spec (pts := pts) (xm := fun ys j => (mapOf .Slots).apply 2816 (fun g => pts true (5632 * K + g))
      (256 * (j % 11) + (255 - j / 11))) hc8 a8.fine K nonces (by rw [hnl]; omega)
    (fun b ys i => liveAt (pts true) live (11264 * b + i) + ys (m.count + 11264 * b + i)) (fun b => m.count + 11264 * b)
    (fun b hb => by
      obtain ⟨hpl, xb, hwv, hhas⟩ := pl1 b hb
      have h6 := (hhas.grows w2.grows).land sums6
      refine ⟨by rw [hwv]; rfl, (h6.grows a7.grows).grows a8.grows, ?_, hpl.1, ?_⟩
      · exact (h6.grows a7.grows).ready a8.grows (h6.ready a7.grows (ready_land sums6 _))
      · have := room.spare.1; rw [hnl] at hb; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num]
        rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at this; clear * - this hb hK; omega)
    hmw2 hmh8 (list_ready fun w hw => by simp [Prog.map, Prog.node, Prog.land, Prog.Waits]) cls hcls
    (by unfold Prog.PreTake; rw [ht8, htk2]; show _ ≤ m2.dealt true; rw [hd2]; have := room.kept; unfold Prog.PreTake at this; omega)
    (fun j hj => by
      show m2.first true + m2.taken true + j ∉ m2.used
      exact fresh_after (N := 256 * K) g1 w2.grows (congrFun t1 true) tk2.2.1
        (by rw [tk2.1, t1, hcl]; have := room.plain; unfold Prog.PreTake at this; omega)
        (fun j' hj' b k a1 a2 => (hld j' (by rw [hlh.len] at hj'; exact hj')).2.2 b k a1 a2)
        (fun j' hj' => room.fresh j' (by omega)) (by have := room.kept; unfold Prog.PreTake at this; omega) j hj)
    (by
      have e8 : ((mir.deref).val.map (·.val)).length = 2816 := by simpa [alloc.vec.Vec.deref] using hl8
      have g8w := a8.grows.wires.2; have g7w := a7.grows.wires.2; have g8l := a8.grows.lists.2; have g7l := a7.grows.lists.2
      rw [e8] at g8w g8l
      rw [show (m2.land sums6).wires = m2.wires from rfl] at g7w
      rw [show (m2.land sums6).lists = m2.lists from rfl] at g7l
      have hf1 := room.fits.1; have hf2 := room.fits.2
      rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num] at hf1; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at hf2
      refine ⟨?_, ?_⟩
      · rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num]; clear * - g8w g7w hf1 hW2; omega
      · rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num]; clear * - g8l g7l hf2 hL2; omega)
    (by rw [hc8', hp8, hcnt2, hprd2]; have h1 := room.spare.1; have h2 := room.spare.2
        rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1 ⊢; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢
        exact ⟨by clear * - h1; omega, by clear * - h2; omega⟩)
    _ _ (by simp [alloc.vec.Vec.with_capacity]; scalar_tac) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac) circ1.coins.len
    (by simp [cl2, hcl])) ?_
  rintro ⟨c9, starts, made1⟩ ⟨m9, w9, tk9a, tk9b, n9, p9, st9, mks, hmks, hmade, hmk, stc⟩
  simp
  rw [run_loop3_unfold]
  unfold batch.Circuit.run_loop3.body
  simp
  have hisok : (core.result.Result.Ok () : core.result.Result Unit End).is_ok = ok true := rfl
  rw [hisok]
  simp only [bind_tc_ok, if_true, bind_assoc_eq]
  have G6 := (a7.grows.trans a8.grows).trans w9.grows
  have hsz := sizes
  have hroom2 : roomOf lens2 = 740 := by decide
  have hcl1 : circ1.coins.val.length = K := by rw [cl2, hcl]
  have hc9 : m9.count = m.count + 3168 * K + 256 * K := by
    rw [n9]; show m2.count + _ = _; rw [hcnt2]
  refine Check.meets_step (round2_spec (pts := pts) w9.is w9.fine circ1
    (fun i => if hi : i < circ.coins.val.length then B i hi else 0) (coinBits (m0.sign pts) K) lens2
    (fun i ys => K2 i ys) (fun i k ys => s2 i k ys)
    (fun i hi => by
      obtain ⟨cb, cp, sl, sa, cs⟩ := hco2 i hi
      exact ⟨(cb.land sums6).grows G6, sl, fun ys => ((sa ys).land sums6).1.grows G6, ((sa 0).land sums6).2.grows G6,
        fun k hk => ((cs k hk).land sums6).1.grows G6, fun k hk => ((cs k hk).land sums6).2.grows ((cs k hk).land sums6).1 G6⟩)
    (by unfold Prog.PreTake; rw [hsz.1, hcl1, tk9b]; show m2.taken false + _ ≤ m9.dealt false
        rw [w9.grows.same.2.2.1]; show _ ≤ m2.dealt false; rw [tk2.1, congrFun t1 false, hd2, hcl]
        have := room.plain; unfold Prog.PreTake at this; omega)
    (by
      rw [hroom2, hcl1]
      have g9w := w9.grows.wires.2; have g9l := w9.grows.lists.2
      have e8 : ((mir.deref).val.map (·.val)).length = 2816 := by simpa [alloc.vec.Vec.deref] using hl8
      have g8w := a8.grows.wires.2; have g7w := a7.grows.wires.2; have g8l := a8.grows.lists.2; have g7l := a7.grows.lists.2
      rw [e8] at g8w g8l
      rw [show (m2.land sums6).wires = m2.wires from rfl] at g7w
      rw [show (m2.land sums6).lists = m2.lists from rfl] at g7l
      have hf1 := room.fits.1; have hf2 := room.fits.2
      rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num] at hf1; rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at hf2
      refine ⟨?_, ?_⟩
      · rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num]; clear * - g9w g8w g7w hf1 hW2; omega
      · rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num]; clear * - g9l g8l g7l hf2 hL2; omega)
    (by
      rw [hsz.1, hcl1]; refine ⟨?_, ?_⟩
      · rw [hc9]; have h1 := room.spare.1; rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1 ⊢; clear * - h1; omega
      · rw [p9]; show m2.products + _ + _ < _; rw [hprd2]; have h2 := room.spare.2
        rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢; clear * - h2; omega)) ?_
  rintro ⟨circ2, c10⟩ ⟨m10, K3, s3, w10, tk10, bl10, cl10, hco10, mr2, st10a, st10b⟩
  simp only [hafresh, bind_tc_ok]
  simp
  refine show_step_law (Q' := fun ys => stageLate (pts true) (m0.sign pts) K (pq · ys)
      (shownOf (shownAt ys m.count (K / 4) 11264), nxOf (pts true) live (shownAt ys m.count (K / 4) 11264),
        keptAt pts ys ((m2.land sums6).taken true) (m2.land sums6).count K 256) 3 (K3 · ys) (fun i k => s3 i k ys))
    hS hp hk hx6 ho6 (by norm_num) (by norm_num) w10.is hA6
      (fun ys => by
        have b8 : Boards pts ys (m2.land sums6) (((m2.land sums6).map vm (mapOf .Slots)).2.list ((mir.deref).val.map (·.val))).2 [] :=
          (a7.trans a8).boards hf6 ys
        have h1 := (stc ys).before b8
        rw [ht8, hc8'] at h1
        have h2 := st10a ys 3
        have h3 := st10b ys
        rw [hcl1] at h2 h3
        exact steps6 (c := m.count) hK0 hK (fun b _ i _ => rfl)
          (fun k hk b hb => by
            show (mapOf .Slots).apply 2816 _ _ = _
            rw [show 256 * ((11 * k + b) % 11) + (255 - (11 * k + b) / 11) = 256 * b + (255 - k) by omega]
            rw [show mapOf .Slots = Mapping.slots from rfl, slots_apply _ _ (by omega)]
            rw [show (256 * b + (255 - k)) / 256 = b by omega, show (256 * b + (255 - k)) % 256 = 255 - k by omega]; rfl)
          h1 h2 h3)
      (fun ys => sends6 hK0)
      ⟨w10.grows.same.2.2.2.1.trans (G6.same.2.2.2.1), w10.grows.same.2.2.2.2.trans (G6.same.2.2.2.2)⟩
      (fun hm hi => by rw [w10.grows.same.1, G6.same.1]; show m2.follows = false; rw [w2.grows.same.1, g1.same.1]; exact hfol hm hi)
      (by
        have hw10 : m10.waiting = 629 * K := by
          have hv := w10.grows.same.2.2.2.2.trans G6.same.2.2.2.2
          have hpl : (m2.land sums6).values.length = (m2.land sums6).count := by
            simp only [Prog.land, List.length_append, hl6, Prog.waiting, Prog.count]; have := w2.fine.shown; simp only [Prog.count] at this; omega
          simp only [Prog.waiting]; rw [hv, hpl, tk10.2.2.1]
          show m9.count + _ - _ = _
          rw [n9, hsz.1, hcl1]; show (m2.land sums6).count + _ + _ - (m2.land sums6).count = _; omega
        rw [hw10, ht]; simpa using rounds_shown (G := G) S₀ kr K (j := 1) (by norm_num)) ?_ ?_
  · intro x7 c7' s7 e7 sums7 hx7 ho7 hw7 hd7 hr7 hl7 hc7' hext7' hA7
    show Meets _ _ _ (sevenCode I circ2 starts made1 (.Ok (), x7, c7')) _ _ _
    have hcl2 : circ2.coins.val.length = K := by rw [cl10, hcl1]
    have hpl7 : m10.values.length + sums7.length = m10.count := by
      rw [hl7]; simp only [Prog.waiting]; have := w10.fine.shown; simp only [Prog.count] at this ⊢; omega
    have hwires10 : m10.wires ≤ m.wires + 33792 * (K / 4) + 2259 * K + 5632 + 16384 * K + 1580 * K := by
      have g10 := w10.grows.wires.2; have g9 := w9.grows.wires.2; have g8 := a8.grows.wires.2; have g7 := a7.grows.wires.2
      have e8 : ((mir.deref).val.map (·.val)).length = 2816 := by simpa [alloc.vec.Vec.deref] using hl8
      rw [e8] at g8; rw [show (m2.land sums6).wires = m2.wires from rfl] at g7; rw [hroom2, hcl1] at g10; clear * - g10 g9 g8 g7 hW2; omega
    have hlists10 : m10.lists.length ≤ m.lists.length + 33792 * (K / 4) + 2259 * K + 5632 + 16384 * K + 1580 * K := by
      have g10 := w10.grows.lists.2; have g9 := w9.grows.lists.2; have g8 := a8.grows.lists.2; have g7 := a7.grows.lists.2
      have e8 : ((mir.deref).val.map (·.val)).length = 2816 := by simpa [alloc.vec.Vec.deref] using hl8
      rw [e8] at g8; rw [show (m2.land sums6).lists = m2.lists from rfl] at g7; rw [hroom2, hcl1] at g10; clear * - g10 g9 g8 g7 hL2; omega
    have hwM7 : m.wires ≤ m10.wires :=
      le_trans g1.wires.1 (le_trans w2.grows.wires.1 (le_trans a7.grows.wires.1 (le_trans a8.grows.wires.1
        (le_trans w9.grows.wires.1 w10.grows.wires.1))))
    have hold7 : ∀ w < m.wires, ∀ ys, m10.val ys w = m.val ys w := by
      intro w hw ys
      have w1 : w < m1.wires := lt_of_lt_of_le hw g1.wires.1; have w2' : w < m2.wires := lt_of_lt_of_le w1 w2.grows.wires.1
      have w7 := lt_of_lt_of_le w2' a7.grows.wires.1; have w8 := lt_of_lt_of_le w7 a8.grows.wires.1; have w9' := lt_of_lt_of_le w8 w9.grows.wires.1
      exact ((w10.grows.old w w9').2 ys).trans (((w9.grows.old w w8).2 ys).trans (((a8.grows.old w w7).2 ys).trans
        (((a7.grows.old w w2').2 ys).trans (((w2.grows.old w w1).2 ys).trans ((g1.old w hw).2 ys)))))
    refine meets_weaken (seven_meets (e := m0.sign pts) (pq := pq) (L := K3) (sf := s3)
      (B := fun i => if hi : i < circ.coins.val.length then B i hi else 0) hS ht hK hK0 hp hk room hA7 hx7 ho7
      (hw7.trans hw6) (fun dy h => hd7 dy (hd6 dy h)) (hr7.trans hr6) hc7' (w10.fine.land hpl7)
      (x1.trans (w2.ext.trans (hext6.trans (hext7.trans (hext8.trans (w9.ext.trans (w10.ext.trans hext7'))))))) hcl2
      (fun j hj => by
        obtain ⟨cb, sl, sa, cs⟩ := hco10 j hj
        exact ⟨cb.land sums7, sl, fun ys => ((sa ys).land sums7).1, ((sa 0).land sums7).2,
          fun k hk => ((cs k hk).land sums7).1, fun k hk => ((cs k hk).land sums7).2⟩)
      (by show m10.count = _; rw [tk10.2.2.1, hsz.1, hcl1, hc9])
      (by show m10.products = _; rw [tk10.2.2.2, hsz.1, hcl1, p9]; show m2.products + _ + _ = _; rw [hprd2])
      (by show m10.taken false = _; rw [tk10.1, hsz.1, hcl1, tk9b]; show m2.taken false + _ = _; rw [tk2.1, congrFun t1 false, hcl])
      (by show m10.taken true = _; rw [tk10.2.1, tk9a]; show m2.taken true + _ = _; rw [htk2])
      (by show m10.dealt = _; rw [w10.grows.same.2.2.1, G6.same.2.2.1]; exact hd2)
      (by show m10.follows = _; rw [w10.grows.same.1, G6.same.1]; show m2.follows = _; rw [w2.grows.same.1, g1.same.1]; rfl)
      hwM7 hold7
      ⟨by show m10.wires + _ < _; have hf1 := room.fits.1
          rw [show (2:ℕ) ^ 32 - 1 = 4294967295 by norm_num] at hf1 ⊢; clear * - hf1 hwires10; omega,
       by show m10.lists.length + _ < _; have hf2 := room.fits.2
          rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at hf2 ⊢; clear * - hf2 hlists10; omega⟩
      hfol (by rw [st9]; simp [alloc.vec.Vec.with_capacity]) (by rw [hmade]; simp [alloc.vec.Vec.with_capacity]) hmks
      ⟨hmks, fun j hj => ⟨(hmk j hj).1, (hmk j hj).2.1, ((hmk j hj).2.2.grows w10.grows).land sums7⟩⟩ hcnt2 htk2)
      (fun _ _ h => h) (fun r z v h => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        rcases v with ⟨(⟨out, seen, n⟩ | lm), σ⟩
        · obtain ⟨hn, shown, m'', a6, c6, c10, a11, c11, hr, his, hext, hfine, hfo, hde, htf, htt, hla, hva, hco, hpr,
            hold, hall⟩ := h6
          exact ⟨hn, shown, hr, m'', his, hext, hfine, hfo, hde, htf, htt, hla, hva, hco, hpr, hold, a6, c6, c10, a11, c11,
            hall⟩
        · exact h6)
  · rintro err ⟨z1, z2⟩
    exact ⟨(z1, z2), by simp [prep_branch_err, prep_residual_err, run_loop3_err]; exact add_one_bind _ (by decide) _ _ (fun _ => rfl), rfl⟩

end Refine.MoulinMajorityFull.Batch
