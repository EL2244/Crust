import Refine.MoulinMajorityFull.Proof.PackedProgSendTake
import Refine.MoulinMajorityFull.Proof.PackedProgStart
import Refine.MoulinMajorityFull.Proof.PackedProgStartIs
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}

theorem new_spec' (hw : System.Platform.numBits = 64) (γ : ℕ → Broadcast G) (L : packed.program.Layout)
    (plain kept : secret.Secret (alloc.vec.Vec field.Fp)) (kq : secret.Secret (alloc.vec.Vec field.Fq))
    (covers : secret.Secret (alloc.vec.Vec field.Fp)) (room : Usize) (hL : LayoutIs L t)
    (hH : Holds t seat keeps V vq cov plain kept kq covers) (ht : Ok t) (hroom : room.val = 2 * roots t)
    (hz : seat = false → V = 0) (hz' : keeps = false → V true = 0) :
    packed.program.Packed.new L plain kept kq covers room ⦃ c =>
      let mw := Prog.start (!seat) (ptsW t V) (roots t) fun b => if b then 0 else (count t false).1
      let ms := Prog.start (!keeps) (ptsS t V) 0 fun b => if b then (count t true).1 else 0
      Is c t seat keeps V vq cov γ 3 mw ms ∧ Boardable c t seat V γ 3 mw ∧
      (c.named.val.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))) =
        [(0, .Square, (List.range (roots t)).map fun j => Packed.width t * (mixing t + tied t) + j)] ∧
      c.outs.val = [] ∧ c.reads.val = [] ⦄ := by
  unfold packed.program.Packed.new
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, alloc.vec.Vec.is_empty, core.mem.drop]
  have hz0 := sized ht
  have hR := room_of_ok ht
  have hroots : 0 < roots t := by
    have := hz0.units.2.2.1; unfold roots; omega
  have hstart11 : roots t ≤ start t 11 := by
    have : zeroed t 3 ≤ start t 11 :=
      Finset.single_le_sum (f := zeroed t) (fun _ _ => Nat.zero_le _) (by simp)
    simpa [zeroed] using this
  have hstart12 : roots t ≤ start t 12 := by
    have : zeroed t 3 ≤ start t 12 :=
      Finset.single_le_sum (f := zeroed t) (fun _ _ => Nat.zero_le _) (by simp)
    simpa [zeroed] using this
  have hcF21 : (count t false).1 ≤ 2 ^ 21 := hz0.counts.2.2.2.2.1
  have hcT21 : (count t true).1 ≤ 2 ^ 21 := hz0.counts.2.1
  have hrestF : rest t false ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  have hrestT : rest t true ≤ (count t true).1 := by simp only [count, if_true]; omega
  have hcntF : 0 < (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  have hcntT : 0 < (count t true).1 := by simp only [count, if_true]; omega
  have hrootsF : roots t ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  have hWm : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  have hmvF : L.mixing_values ⦃ i => i.val = rest t false ⦄ := by
    unfold packed.program.Layout.mixing_values
    have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
    have hR1 := hR.1; simp only [coverCount] at hR1
    step as ⟨i, hi⟩
    · rw [hL.width, hL.mixing]; omega
    · rw [hi, hL.width, hL.mixing]; simp [rest]
  have hmvT : L.tied_values ⦃ i => i.val = rest t true ⦄ := by
    unfold packed.program.Layout.tied_values
    have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
    have hrv : rest t true = Packed.width t * t.slots * tied t := by simp [rest]; ring
    have : Packed.width t * t.slots * tied t ≤ 2 ^ 21 := hrv ▸ (hrestT.trans hcT21)
    have hw128 : Packed.width t ≤ 128 := by have := hz0.sizes.2.2.2.2.1; unfold Packed.width; omega
    have hk63 : t.slots ≤ 63 := hz0.sizes.2.2.1
    step as ⟨x, hx⟩
    · rw [hL.width, hL.k]; have : Packed.width t * t.slots ≤ 128 * 63 := Nat.mul_le_mul hw128 hk63; omega
    step as ⟨i, hi⟩
    · rw [hx, hL.width, hL.k, hL.tied]; omega
    · rw [hi, hx, hL.width, hL.k, hL.tied, hrv]
  have hdF := dealt_make L.plain
  have hdT := dealt_make' L.kept
  refine spec_bind (prog_start_spec hw false seat plain L.signs room _ L.mixing_values (count t false).1 (rest t false)
    (V false) (by simpa using hH.plainIs) hH.ok.1 hcntF hmvF hrestF (by rw [hdF]; simp [hL.plain])
    (by rw [hdF]; simp [Prog.PreStart, hL.signs, hL.plain]; omega)) fun wide hwide => ?_
  refine spec_bind (prog_start_spec hw true keeps kept 0#usize room _ L.tied_values (count t true).1 (rest t true)
    (V true) (by simpa using hH.keptIs) hH.ok.2.1 hcntT hmvT hrestT (by rw [hdT]; simp [hL.kept])
    (by rw [hdT]; simp [Prog.PreStart, hL.kept]; omega)) fun summed hsummed => ?_
  simp only [secret.Secret.Insts.CoreDefaultDefault.default, bind_tc_ok, packed.program.Layout.first_zero]
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hR1 := hR.1
  have hR2 := hR.2.2.2.2
  simp only [coverCount] at hR1
  step as ⟨s0, hs0⟩
  step as ⟨mt, hmt⟩
  · rw [hL.mixing, hL.tied]; omega
  step as ⟨fz, hfz⟩
  · rw [hmt, hL.width, hL.mixing, hL.tied]; omega
  step as ⟨nw, hnw⟩
  step as ⟨sv, hsv, hsv'⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step with Prog.Vec.Wires.dealt_spec wide ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨w, hw0⟩
  have hWp : 0 < Packed.width t := by
    have := hz0.sizes.2.2.2.1; have := hz0.sizes.2.1; unfold Packed.width; unfold deg at *; omega
  have hcx : 11 * polysPerUnit t * t.candidates ≤ Packed.width t * tied t := by
    have := Check.le_per_mul (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) hWp
    unfold tied; omega
  have hWt : Packed.width t * tied t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  step with take_spec _ L.signs false (hm := fun h => absurd h (by simp)) as ⟨cv, pk, hcv, hpk, hpz⟩
  · simp only [takeFirst, takeEnd, Bool.false_eq_true, if_false]
    rw [hL.width, hL.mixing, hL.tied, hL.covers, hL.signs]
    have : (0#usize).val = 0 := rfl
    omega
  · simp only [takeEnd, Bool.false_eq_true, if_false]; rw [hL.covers]; omega
  · simp only [Bool.false_eq_true, if_false]; rw [hL.signs]; simp; omega
  · simp only; rw [hL.width]; exact hWp
  have hpw : pk.wide = wide := by rw [hpk] <;> simp
  have hps : pk.summed = summed := by rw [hpk] <;> simp
  have hpl : pk.layout = L := by rw [hpk] <;> simp
  have hpc : pk.covers = covers := by rw [hpk] <;> simp
  have hpq : pk.kept_q = kq := by rw [hpk] <;> simp
  have hpk' : pk.kept = s0 := by rw [hpk] <;> simp
  have hpt : pk.ties = 0#usize := by rw [hpk] <;> simp
  have hpv : pk.served = sv := by rw [hpk] <;> simp
  have hpn : pk.named = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpx : pk.next = 0#usize := by rw [hpk] <;> simp
  have hpf : pk.in_transit = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpp : pk.places = 0#usize := by rw [hpk] <;> simp
  have hpsh : pk.reveals = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpg : pk.given = s1 := by rw [hpk] <;> simp
  have hpg2 : pk.given_kept = s2 := by rw [hpk] <;> simp
  have hpd : pk.delta = w := by rw [hpk] <;> simp
  have hpcl : pk.clear = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpo : pk.outs = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpr : pk.reads = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpu : pk.outputs = alloc.vec.Vec.new _ := by rw [hpk] <;> simp
  have hpz' : pk.closed = false := by rw [hpk] <;> simp
  step as ⟨v3, hv3⟩
  have hcv' : cv.val.map (·.val) = (List.range (roots t)).map (Packed.width t * (mixing t + tied t) + ·) := by
    rw [hcv]; simp [takeFirst, hL.width, hL.mixing, hL.tied, hL.signs]
  have hnv : v3.val = [(0#usize, ⟨.Square, cv⟩, .Roots)] := by rw [hv3, hpn]; simp
  have hparts : NewParts { pk with named := v3 } t seat keeps V vq cov
      (Prog.start (!seat) (ptsW t V) (roots t) fun b => if b then 0 else (count t false).1)
      (Prog.start (!keeps) (ptsS t V) 0 fun b => if b then (count t true).1 else 0) := by
    refine ⟨?wide, ?summed, ?layout, ?covers, ?keptQ, ?kept, ?zeros, ?ties, ?served, ?named, ?next, ?flying,
      ?places, ?shows, ?given, ?delta, ?clear, ?outs, ?reads, ?outputs, ?closed⟩
    case layout => simp only [hpl]; exact hL
    case covers => simp only [hpc]; exact ⟨hH.coversIs, hH.ok.2.2.2⟩
    case keptQ => simp only [hpq]; exact ⟨hH.kqIs, hH.ok.2.2.1⟩
    case kept => simp only [hpk']; exact hs0
    case zeros => simp only; simpa [hL.signs] using hpz
    case ties => simp only [hpt]; rfl
    case named => exact ⟨cv, by simp only; exact hnv, hcv'⟩
    case next => simp only [hpx]; rfl
    case flying => simp only [hpf]; rfl
    case places => simp only [hpp]; rfl
    case shows => simp only [hpsh]; rfl
    case given => simp only [hpg, hpg2]; exact ⟨hs1, hs2⟩
    case clear => simp only [hpcl]; rfl
    case outs => simp only [hpo]; rfl
    case reads => simp only [hpr]; rfl
    case outputs => simp only [hpu]; rfl
    case closed => simp only [hpz']
    case wide =>
      simp only [hpw]
      refine ⟨?_, hwide.2.1, by rw [hwide.2.2.1, hL.signs, if_neg (by omega)], by rw [hwide.2.2.2, hL.signs, if_neg (by omega)]⟩
      have := hwide.1
      rw [hdF, hL.signs, hL.plain] at this
      convert this using 2
      funext b j; cases b <;> simp [ptsW]
    case summed =>
      simp only [hps]
      have := hsummed.1
      rw [hdT, hL.kept] at this
      simp only [show (0#usize).val = 0 from rfl] at this
      convert this using 2
      funext b j; cases b <;> simp [ptsS]
    case served =>
      simp only [hpv]; rw [hsv, hnw, hfz, hmt, hL.width, hL.mixing, hL.tied]
      congr 1
    case delta =>
      simp only [hpd]; have := hw0.1; simpa using this.symm
  obtain ⟨his, hbd⟩ := start_is γ ht hH.indexed hz hz' hparts
  refine ⟨his, hbd, ?_, by simp only [hpo]; rfl, by simp only [hpr]; rfl⟩
  simp only [hnv]
  simp [hcv']
end Refine.MoulinMajorityFull.Packed
