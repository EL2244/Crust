import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoSqueeze

/-!
# `frodo_squeeze4`: `_CORRECT` and `_SAFE`

The routine permutes two states in the halves of the vector registers, and two more in turn in
general registers at twice the rate, while the other waits in the frame. A round of the first two
with two rounds of the state in general registers is one symbolic run.
-/

namespace FrodoAsm.Arm

open trace_event Keccak Term FrodoAsm.Frodo Frodo.Squeeze

namespace Frodo.squeeze4

/-! ## Two rounds in general registers -/

/-- The block is two rounds, with the constants `rc` and `rc'`, of the state in general
registers. -/
private def twoOk (rc rc' : T) (σ : Sym) : Bool :=
  reads (kx ((rc', .atom 26) :: laneTable rc))
    ((List.range 25).map fun i => .opx .ror (ROT.getD i 0) (σ.x (LANE.getD i 0)) (.c 0))
    ((List.range 25).map
      (roundT (roundT (fun i => (KT.atom i).ror (ROT.getD i 0)) (.atom 25)) (.atom 26)))

private theorem lazy_two {e : Env} {L : List Region} {σ : Sym} {s' : St} {rc rc' : T}
    {A : List (BitVec 64)} {ir : Nat} (h : After e L σ s') (hok : twoOk rc rc' σ = true)
    (hA : lazy A e.regs) (hrc : (rc.eval e).x = round_constant ir)
    (hrc' : (rc'.eval e).x = round_constant (ir + 1)) :
    lazy (keccak_round (keccak_round A ir) (ir + 1)) s'.regs := by
  let rho : Nat → BitVec 64 := fun n =>
    if n < 25 then e.regs (BitVec.ofNat 5 (LANE.getD n 0)) else round_constant (ir + (n - 25))
  have hs : Says e rho V.x ((rc', .atom 26) :: laneTable rc) := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hrc'
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact (ite_eq_left (List.mem_range.1 hi)).symm
    · rw [List.mem_singleton.1 hp]
      exact hrc
  have := reads_sound (g := fun t => (t.eval e).x) (fun _ _ => kx_sound hs) hok
  rw [List.map_map, List.map_map] at this
  have hl : ∀ i, i < 25 → LANE.getD i 0 < 32 := by decide
  rw [← hA]
  refine Eq.trans (lanes_congr fun i hi => congrArg (BitVec.rotateRight · _) (h.x _ (hl i hi)))
    (this.trans ((eval_roundT rho _ (ir := ir + 1) rfl).trans (congrArg (keccak_round · (ir + 1))
      ((eval_roundT rho _ (ir := ir) rfl).trans
        (congrArg (keccak_round · ir) (lanes_congr fun i hi => ?_))))))
  rw [KT.eval_ror]
  exact congrArg (BitVec.rotateRight · _) (ite_eq_left hi)

/-! ## The checks -/

/-- The words of the state that waits in the frame. -/
private def spareAt : List Nat := tab 25 fun i => 224 + 8 * i

/-- The frame has these terms as the state that waits. -/
private def spareW (t : Nat → T) : Want := { cx := tab 25 fun i => (0, 224 + 8 * i, t i) }

private def blockW : Want := { cx := [(0, 0, fr 56), (0, 424, .opx .add 1 (fr 32) (fr 40))] }

private def halfW : Want := { cx := [(0, 8, fr 56)] }

private def roundL : List Region := [⟨fr 8, 0, 64, false⟩, ⟨fr 0, 0, 32, false⟩]

/-- The pointers to the constants move by `2 d` and by `d`, and the first is compared with their
end if it moves. -/
private def stepW (d : Nat) : Want where
  cx := [(0, 8, (fr 8).plus (2 * d)), (0, 0, (fr 0).plus d)]
  zf := if d = 0 then [] else [((fr 8).plus (2 * d), fr 16)]

/-- The check of part `r` of a pass, from `lo` to `hi`. -/
private def roundPasses (r d lo hi : Nat) : Bool :=
  passes (block dec (frameR 624 :: roundL) frodo_squeeze4_words lo hi)
    (innerOk 624 roundL (32 :: 48 :: 424 :: spareAt) [stepW d] fun σ =>
      twoOk (.ld false 1 (16 * r)) (.ld false 1 (16 * r + 8)) σ &&
        pairOk (loc r) (loc (r + 1)) (.ld false 2 (8 * r)) σ)

private def swapL : List Region := [⟨fr 424, 0, 168, true⟩]

private def swapW : Want where
  cx := [(0, 424, .opx .add 0 (fr 424) (fr 40))]
  zf := [(fr 0, fr 16)]

private def storeL : List Region :=
  [⟨fr 32, 0, 168, true⟩, ⟨.opx .add 0 (fr 32) (fr 40), 0, 168, true⟩]

private theorem entry_ok : passes (block dec (entryL 4 624) frodo_squeeze4_words 0 at_block)
    (entryOk 4 624 [laneW (loadT 1 400), spareW (loadT 1 600)]) = true := by
  decide +kernel

private theorem block_ok : passes (block dec [frameR 624] frodo_squeeze4_words at_block at_half)
    (innerOk 624 [] (32 :: 48 :: spareAt) [blockW, pairKeep, laneKeep] fun _ => true) = true := by
  decide +kernel

private theorem half_ok : passes (block dec [frameR 624] frodo_squeeze4_words at_half at_round)
    (innerOk 624 [] (32 :: 48 :: 0 :: 424 :: spareAt) [halfW, pairKeep, laneKeep] fun _ => true) =
      true := by
  decide +kernel

private theorem round0_ok : roundPasses 0 0 at_round at_round1 = true := by decide +kernel
private theorem round1_ok : roundPasses 1 0 at_round1 at_round2 = true := by decide +kernel
private theorem round2_ok : roundPasses 2 0 at_round2 at_round3 = true := by decide +kernel
private theorem round3_ok : roundPasses 3 32 at_round3 at_to_round = true := by decide +kernel

private theorem swap_ok :
    passes (block dec (frameR 624 :: swapL) frodo_squeeze4_words (at_to_round + 1) at_to_half)
      (innerOk 624 swapL [32, 48, 0] [swapW, pairKeep, storeN 1 21,
        laneW fun i => fr (224 + 8 * i), spareW fun i => .x (LANE.getD i 0)] fun _ => true) =
      true := by
  decide +kernel

private theorem store_ok :
    passes (block dec (frameR 624 :: storeL) frodo_squeeze4_words (at_to_half + 1) at_to_block)
      (innerOk 624 storeL spareAt
        [nextW, pairKeep, laneKeep, pairStore 1 0, pairStore 2 1] fun _ => true) = true := by
  decide +kernel

private theorem exit_ok :
    passes (block dec [⟨.x 31, 0, 624, false⟩] frodo_squeeze4_words (at_to_block + 1) at_return)
      ((exitW 624).ok [⟨.x 31, 0, 624, false⟩]) = true := by
  decide +kernel

/-! ## The run -/

variable {c : Cfg 4 624} {s s' : St}

/-- The state `A` waits in the frame. -/
private def Spare (c : Cfg 4 624) (A : List (BitVec 64)) (s : St) : Prop :=
  waits A fun i => c.cell s (224 + 8 * i)

private theorem Spare.kept {A : List (BitVec 64)} (h : Spare c A s) {more : List Nat}
    (hk : ∀ o, o ∈ more ++ spareAt → c.cell s' o = c.cell s o) : Spare c A s' :=
  (lanes_congr fun _ hi => congrArg (BitVec.rotateRight · _)
    (hk _ (List.mem_append_right _ (mem_tab (fun i => 224 + 8 * i) hi)))).trans h

private theorem spare_of {t : Nat → T} {ps : List (Nat × Nat)} {A : List (BitVec 64)}
    (h : (spareW t).got (s.env c.tops ((0, 0) :: ps)) s')
    (hA : waits A fun i => ((t i).eval (s.env c.tops ((0, 0) :: ps))).x) : Spare c A s' :=
  (lanes_congr fun _ hi => congrArg (BitVec.rotateRight · _)
    (got_cell h (mem_tab (fun i => (0, 224 + 8 * i, t i)) hi))).trans hA

/-- The vector registers have the first two states after `k` permutations and `v` rounds. States
2 and 3 take turns: that of turn `t` is in general registers after `m` rounds, and the next
waits. -/
private def Regs (c : Cfg 4 624) (l : List Nat) (k v t m : Nat) (s0 s : St) : Prop :=
  c.consts s0 → (∀ h, h < 2 → paired l h (c.state s0 h k v) s.simd) ∧
    lazy (c.state s0 (2 + t % 2) (t / 2) m) s.regs ∧
    Spare c (c.state s0 (2 + (t + 1) % 2) ((t + 1) / 2) 0) s

/-- The number of blocks of row `r` that are written at block `k` and turn `t`. -/
private def rowsAt (k t r : Nat) : Nat := if r < 2 then k else (t + 3 - r) / 2

/-- The state before block `k`. -/
private def AtBlock (c : Cfg 4 624) (k : Nat) (_ : Unit) (s0 s : St) : Prop :=
  Base c (rowsAt k (2 * k)) s0 s ∧ Ptr c k s ∧ Regs c home k 0 (2 * k) 0 s0 s

/-- The state before half `j` of block `k`. -/
private def AtHalf (c : Cfg 4 624) (k j : Nat) (_ : Unit) (s0 s : St) : Prop :=
  Base c (rowsAt k (2 * k + j)) s0 s ∧ Ptr c k s ∧ c.cell s 0 = c.rc + BitVec.ofNat 64 (96 * j) ∧
    c.cell s 424 = c.out + BitVec.ofNat 64 ((2 + j) * c.stride + 168 * k) ∧
    Regs c home k (12 * j) (2 * k + j) 0 s0 s

/-- The state after `m` parts of half `j` of block `k`, with the pointers moved by `2 p` and
`p`. -/
private def AtRound (c : Cfg 4 624) (k j p : Nat) (l : List Nat) (m : Nat) (_ : Unit) (s0 s : St) :
    Prop :=
  Base c (rowsAt k (2 * k + j)) s0 s ∧ Ptr c k s ∧ c.cell s 8 = c.rc + BitVec.ofNat 64 (2 * p) ∧
    c.cell s 0 = c.rc + BitVec.ofNat 64 (96 * j + p) ∧
    c.cell s 424 = c.out + BitVec.ofNat 64 ((2 + j) * c.stride + 168 * k) ∧
    Regs c l k (12 * j + m) (2 * k + j) (2 * m) s0 s

private theorem first (hc : c.ok frodo_squeeze4_words) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc 0) c.start (ins c.pc at_block) (AtBlock c 0) :=
  entry hc (by decide) entry_ok fun _ _ hw hb hp hq =>
    ⟨hb.grow fun r hr => .inl (by unfold rowsAt; split <;> omega), hp, fun _ => ⟨hq,
      state_entry (c := c) 2 ▸ lazy_laneW (hw _ (.head _)) (waits_loadT 1 400),
      state_entry (c := c) 3 ▸ spare_of (hw _ (.tail _ (.head _))) (waits_loadT 1 600)⟩⟩

private theorem start (hc : c.ok frodo_squeeze4_words) (k : Nat) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc at_block) (AtBlock c k) (ins c.pc at_half)
      (AtHalf c k 0) := by
  refine inner hc block_ok [] ⟨rfl, by simp [top, Cfg.tops], by simp⟩ nofun
    (fun _ _ _ _ _ hp => absurd hp List.not_mem_nil) ?_
  intro s0 s σ s' _ hb hP _ _ hw hk hb'
  simp only [List.forall_mem_cons] at hw
  refine ⟨hb', hP.1.kept hk, ?_, ?_, fun hD => ⟨fun h hh => paired_kept hw.2.1 ((hP.2 hD).1 h hh),
    lazy_kept hw.2.2.1 (hP.2 hD).2.1, (hP.2 hD).2.2.kept (more := [32, 48]) hk⟩⟩
  · rw [got_cell hw.1 (.head _), eval_fr, hb.first, BitVec.add_zero]
  · rw [got_cell hw.1 (.tail _ (.head _)), T.eval, FX.eval, eval_fr, eval_fr, hP.1.out, hb.stride]
    have : BitVec.ofNat 64 c.stride <<< 1 = BitVec.ofNat 64 (2 * c.stride) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [this, add_ofNat_add_ofNat, Nat.add_comm]

private theorem half (hc : c.ok frodo_squeeze4_words) (k j : Nat) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc at_half) (AtHalf c k j) (ins c.pc at_round)
      (AtRound c k j 0 home 0) := by
  refine inner hc half_ok [] ⟨rfl, by simp [top, Cfg.tops], by simp⟩ nofun
    (fun _ _ _ _ _ hp => absurd hp List.not_mem_nil) ?_
  intro s0 s σ s' _ hb ⟨hp, h0, h424, hR⟩ _ _ hw hk hb'
  simp only [List.forall_mem_cons] at hw
  refine ⟨hb', hp.kept hk, ?_, (hk 0 (by simp)).trans h0, (hk 424 (by simp)).trans h424,
    fun hD => ⟨fun h hh => paired_kept hw.2.1 ((hR hD).1 h hh), lazy_kept hw.2.2.1 (hR hD).2.1,
      (hR hD).2.2.kept (more := [32, 48, 0, 424]) hk⟩⟩
  rw [got_cell hw.1 (.head _), eval_fr, hb.first, BitVec.add_zero]

private theorem round (hc : c.ok frodo_squeeze4_words) {r d lo hi : Nat}
    (hok : roundPasses r d lo hi = true) (hr : r < 4) (hd : d ≤ 32) (k : Nat) {j u : Nat}
    (hj : j < 2) (hu : u < 3) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc lo) (AtRound c k j (32 * u) (loc r) (4 * u + r))
      (ins c.pc hi) fun g s0 s => (d ≠ 0 → (s.fl = false ↔ 32 * u + d < 96)) ∧
        AtRound c k j (32 * u + d) (loc (r + 1)) (4 * u + r + 1) g s0 s := by
  refine inner hc hok [(3, 2 * (32 * u)), (3, 96 * j + 32 * u)]
    ⟨rfl, by simp [roundL, top, Cfg.tops]; omega, by simp [roundL]⟩ (by simp [roundL]) ?_ ?_
  · intro s0 s _ hP
    simp only [roundL, List.zip_cons_cons, List.forall_mem_cons, eval_fr, hP.2.1, hP.2.2.1]
    exact ⟨(BitVec.add_zero _).symm, (BitVec.add_zero _).symm, nofun⟩
  · intro s0 s σ s' hm hb ⟨hp, h8, h0, h424, hR⟩ hchk ha hw hk hb'
    have hw := hw _ (.head _)
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hchk
    have e8 := T.eval_plus _ _ (2 * d)
      (eval_fr (c := c) (s := s) [(3, 2 * (32 * u)), (3, 96 * j + 32 * u)] 8)
    have e0 := T.eval_plus _ _ d
      (eval_fr (c := c) (s := s) [(3, 2 * (32 * u)), (3, 96 * j + 32 * u)] 0)
    rw [h8, add_ofNat_add_ofNat, ← Nat.mul_add] at e8
    rw [h0, add_ofNat_add_ofNat, Nat.add_assoc] at e0
    refine ⟨fun hd0 => ?_, hb', hp.kept hk, by rw [got_cell hw (.head _), e8],
      by rw [got_cell hw (.tail _ (.head _)), e0], (hk 424 (by simp)).trans h424, fun hD => ?_⟩
    · refine (hw.zf ((fr 8).plus (2 * d), fr 16) (by simp [stepW, hd0])).trans ?_
      rw [e8, eval_fr, hb.last]
      exact (rc_ne (by omega)).trans (by omega)
    · have rc (i off o ir : Nat) := eval_rc (i := i) (off := off) (o := o) (ir := ir)
        (ps := [(0, 0), (3, 2 * (32 * u)), (3, 96 * j + 32 * u)]) hc hm hD
      exact ⟨fun h hh => paired_round hh ha h2 ((hR hD).1 h hh)
          (rc 2 _ _ (12 * j + (4 * u + r)) rfl (by omega) (by omega)),
        lazy_two ha h1 (hR hD).2.1 (rc 1 _ _ (2 * (4 * u + r)) rfl (by omega) (by omega))
          (rc 1 _ _ (2 * (4 * u + r) + 1) rfl (by omega) (by omega)),
        (hR hD).2.2.kept (more := [32, 48, 424]) hk⟩

private theorem rounds (hc : c.ok frodo_squeeze4_words) (k : Nat) {j : Nat} (hj : j < 2) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc at_round) (AtRound c k j 0 home 0)
      (ins c.pc (at_to_round + 1)) (AtRound c k j 96 home 12) := by
  refine Seg.loop (I := fun u => AtRound c k j (32 * u) home (4 * u)) (k := 3) (by decide)
    fun u hu => ?_
  refine ((round hc round0_ok (by decide) (by decide) k hj hu).trans ?_).trans
    (Seg.bne hc.apart (i := at_to_round) (by decide +kernel) _)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round1_ok (by decide) (by decide) k hj hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round2_ok (by decide) (by decide) k hj hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round3_ok (by decide) (by decide) k hj hu).trans ?_)
  exact Seg.imp fun _ _ _ _ h => ⟨(h.1 (by decide)).trans (by omega), h.2⟩

private theorem swap (hc : c.ok frodo_squeeze4_words) {k j : Nat} (hk : k < c.blocks)
    (hj : j < 2) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc (at_to_round + 1)) (AtRound c k j 96 home 12)
      (ins c.pc at_to_half) fun g s0 s => (s.fl = false ↔ j + 1 < 2) ∧
        AtHalf c k (j + 1) g s0 s := by
  have hin := row_inside hc (show 2 + j < 4 by omega) hk
  have hn : rowsAt k (2 * k + j) (2 + j) = k := by unfold rowsAt; split <;> omega
  have e1 : (2 * k + j) % 2 = j := by omega
  have e2 : (2 * k + j) / 2 = k := by omega
  refine inner hc swap_ok [(1, (2 + j) * c.stride + 168 * k)]
    ⟨rfl, by simp [swapL, top, Cfg.tops, hin], by simp [swapL]⟩ ?_ ?_ ?_
  · simp only [swapL, List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨fun _ => ⟨2 + j, by rw [hn]; exact ⟨hk, rfl, trivial⟩⟩, nofun⟩
  · intro s0 s _ hP
    simp only [swapL, List.zip_cons_cons, List.forall_mem_cons, eval_fr, hP.2.2.2.1]
    exact ⟨(BitVec.add_zero _).symm, nofun⟩
  · intro s0 s σ s' _ hb ⟨hp, _, h0, h424, hR⟩ _ _ hw hkp hb'
    simp only [List.forall_mem_cons] at hw
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hw
    refine ⟨(h1.zf _ (.head _)).trans ?_, hb'.grow fun r hr => ?_, hp.kept hkp,
      (hkp 0 (by simp)).trans h0, ?_, fun hD => ⟨fun h hh => paired_kept h2 ((hR hD).1 h hh),
        lazy_laneW h4 ?_, spare_of h5 ?_⟩⟩
    · rw [eval_fr, eval_fr, h0, hb.last]
      exact (rc_ne (by omega)).trans (by omega)
    · by_cases he : r = 2 + j
      · subst he
        rw [hn]
        refine .inr ⟨by unfold rowsAt; split <;> omega, hk, fun hD l hl => ?_⟩
        have := lazy_storeN h3 (hR hD).2.1 hl (by decide)
        rwa [e1, e2, place_at rfl] at this
      · exact .inl (by unfold rowsAt; split <;> omega)
    · rw [got_cell h1 (.head _), T.eval, FX.eval, eval_fr, eval_fr, h424, hb.stride,
        BitVec.shiftLeft_zero, add_ofNat_add_ofNat, ← Nat.add_assoc 2, Nat.succ_mul (2 + j),
        Nat.add_right_comm]
    · simp only [eval_fr]
      exact (hR hD).2.2
    · rw [show (2 * k + (j + 1) + 1) % 2 = (2 * k + j) % 2 by omega,
        show (2 * k + (j + 1) + 1) / 2 = (2 * k + j) / 2 + 1 by omega]
      exact (hR hD).2.1

private theorem store (hc : c.ok frodo_squeeze4_words) {k : Nat} (hk : k < c.blocks) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc (at_to_half + 1)) (AtHalf c k 2)
      (ins c.pc at_to_block) fun g s0 s => (s.fl = false ↔ k + 1 < c.blocks) ∧
        AtBlock c (k + 1) g s0 s := by
  have := hc.row
  refine inner hc store_ok [(1, 0 * c.stride + 168 * k), (1, 1 * c.stride + 168 * k)]
    ⟨rfl, by simp [storeL, top, Cfg.tops]; omega, by simp [storeL]; omega⟩ ?_ ?_ ?_
  · simp only [storeL, List.zip_cons_cons, List.forall_mem_cons]
    refine ⟨fun _ => ⟨0, ?_⟩, fun _ => ⟨1, ?_⟩, nofun⟩ <;> exact ⟨hk, rfl, trivial⟩
  · intro s0 s hb hP
    simp only [storeL, List.zip_cons_cons, List.forall_mem_cons, T.eval.eq_6, FX.eval, eval_fr,
      hP.1.out, hb.stride, BitVec.shiftLeft_zero, add_ofNat_add_ofNat]
    refine ⟨?_, ?_, nofun⟩ <;> exact congrArg (c.out + BitVec.ofNat 64 ·) (by omega)
  · intro s0 s σ s' _ hb ⟨hp, _, _, hR⟩ _ _ hw hkp hb'
    simp only [List.forall_mem_cons] at hw
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hw
    refine ⟨(hp.next hc hk h1).1, hb'.grow fun r hr => ?_, (hp.next hc hk h1).2,
      fun hD => ⟨fun h hh => paired_kept h2 ((hR hD).1 h hh), lazy_kept h3 (hR hD).2.1,
        (hR hD).2.2.kept (more := []) hkp⟩⟩
    have h0 : r = 0 ∨ r = 1 ∨ ¬ r < 2 := by omega
    rcases h0 with rfl | rfl | h0
    · refine .inr ⟨rfl, hk, fun hD l hl => ?_⟩
      have := paired_store (by decide) h4 ((hR hD).1 0 (by decide)) hl
      rwa [place_at rfl] at this
    · refine .inr ⟨rfl, hk, fun hD l hl => ?_⟩
      have := paired_store (by decide) h5 ((hR hD).1 1 (by decide)) hl
      rwa [place_at rfl] at this
    · exact .inl (by rw [rowsAt, rowsAt, ite_eq_right h0, ite_eq_right h0, Nat.mul_succ])

private theorem run (hc : c.ok frodo_squeeze4_words) :
    Seg c.tops c.pc frodo_squeeze4_words (ins c.pc 0) c.start (ins c.pc (at_to_block + 1))
      fun _ s0 s => Base c (fun _ => c.blocks) s0 s :=
  ((first hc).trans (Seg.loop (I := AtBlock c) hc.pos fun k hk =>
    (((start hc k).trans (Seg.loop (I := AtHalf c k) (k := 2) (by decide) fun j hj =>
      (((half hc k j).trans (rounds hc k hj)).trans (swap hc hk hj)).trans
        (Seg.bne hc.apart (i := at_to_half) (by decide +kernel) _))).trans (store hc hk)).trans
      (Seg.bne hc.apart (i := at_to_block) (by decide +kernel) _))).trans
    (Seg.imp fun _ _ _ _ h => h.1.grow fun r hr => .inl (by unfold rowsAt; split <;> omega))

/-- The arguments as the shared lemmas take them. -/
private def cfg (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
    (rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) : Cfg 4 624 :=
  ⟨sp - 624#64, out, states, rc, stride, blocks, BitVec.ofNat 64 pc, ra⟩

private theorem whole (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
    (rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) :
    ∃ E, aligned 16 sp ∧ frodo_squeeze4_regions out stride states blocks rc (sp - 624#64) pc →
      Call (cfg out stride states blocks rc pc sp ra).tops (BitVec.ofNat 64 pc)
        frodo_squeeze4_words ra (cfg out stride states blocks rc pc sp ra).args
        (cfg out stride states blocks rc pc sp ra).post E := by
  refine events_of_imp fun ⟨hal, hr⟩ => ?_
  have hc : (cfg out stride states blocks rc pc sp ra).ok frodo_squeeze4_words := by
    refine ⟨⟨?_, ?_, ?_⟩, aligned_16_sub hal 624 (by decide), hr.pos, hr.row, hr.stride_le⟩
    · have := hr.stride_le
      simp [Cfg.tops, cfg]
      omega
    · simp [Cfg.tops, cfg, hr.frame_out, no_overlap_symm hr.states_frame,
        no_overlap_symm hr.rc_frame, no_overlap_symm hr.states_out,
        no_overlap_symm hr.rc_out]
    · simpa [writable, Cfg.tops, cfg, ← length_bytes_of_words, frodo_squeeze4_mc] using
        And.intro hr.code_frame hr.code_out
  exact call hc exit_ok (by decide +kernel) (run hc)

end Frodo.squeeze4

theorem FRODO_SQUEEZE4_SUBROUTINE_CORRECT (out : BitVec 64) (stride : Nat) (states : BitVec 64)
    (blocks : Nat) (rc : BitVec 64) (A : List (BitVec 64)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_squeeze4_regions out stride states blocks rc (stackpointer - 624#64) pc) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_squeeze4_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc] st ∧
        memory_words states 100 (st.memory) = A ∧
        memory_words rc 24 (st.memory) = round_constants)
      (fun st => st.PC = returnaddress ∧
        ∀ r, r < 4 →
          subrange (load_list out (4 * stride) (st.memory)) (r * stride)
              (r * stride + 168 * blocks) =
            squeezed (group A r) 168 (168 * blocks))
      (frame [(stackpointer - 624#64, 624), (out, 4 * stride)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, hrc⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, (h.2.2.2.2 hrc :)⟩, h.2.2.2.1⟩)
    ((Frodo.squeeze4.whole out stride states blocks rc pc _ returnaddress).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

theorem FRODO_SQUEEZE4_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → Nat → BitVec 64 → Nat → BitVec 64 → Nat → BitVec 64 → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
        (rc : BitVec 64) (pc : Nat) (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_squeeze4_regions out stride states blocks rc (stackpointer - 624#64) pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_squeeze4_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out stride states blocks rc pc stackpointer returnaddress ∧
              trace_within e2
                [(stackpointer - 624#64, 624), (out, 4 * stride), (states, 800), (rc, 192)]
                [(stackpointer - 624#64, 624), (out, 4 * stride)])
          (frame [(stackpointer - 624#64, 624), (out, 4 * stride)]) := by
  refine ⟨fun out stride states blocks rc pc sp ra =>
    (Frodo.squeeze4.whole out stride states blocks rc pc sp ra).choose, ?_⟩
  rintro e out stride states blocks rc pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.squeeze4.whole out stride states blocks rc pc _ ra).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

end FrodoAsm.Arm
