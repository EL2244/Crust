import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedProgNx
import Refine.MoulinMajorityFull.Proof.PackedRunBlockFive
import Refine.MoulinMajorityFull.Proof.PackedRunStages
import MoulinMajority.Proof.PostPut
open Refine.MoulinMajorityFull.Packed Moulin Moulin.Proof.Nonce MoulinMajority MoulinMajority.Packed
open _root_.Rust moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
variable {G : Setup} {Self S : Type} {C : Setting G Self S} {t : MoulinMajority.Task G}

theorem read_sum (V : Dealt) (s : Finset ℕ) (a : ℕ → Fp) (x : ℕ → Affine) : MoulinMajority.read V (∑ e ∈ s, a e • x e) = ∑ e ∈ s, a e * MoulinMajority.read V (x e) := by
  show readAt V _ = _
  rw [map_sum]
  rfl
theorem lead_six (ht : Ok t) (V : Dealt) (r : Broadcast G) {b q : ℕ} (hb : b < t.attempts / 4) (hq : q < 44 * polysPerUnit t) :
    evalP V (leadAt t r 6 (44 * polysPerUnit t * b + q)) = ([(MoulinMajority.read V (out t 4 (inBlock t 3 2 (44 * polysPerUnit t * b + q))),
      ∑ e ∈ Finset.range 44, (Pal (q / polysPerUnit t) e : Fp) * MoulinMajority.read V (mixed t (44 * polysPerUnit t * b + (polysPerUnit t * e + q % polysPerUnit t))))], 0) := by
  have c0 : 0 < polysPerUnit t := by have := ht.facts.c_pos; omega
  have lt : 44 * polysPerUnit t * b + q < Packed.ahead t 6 := block_lt ht hb hq
  have hu : q / polysPerUnit t < 44 := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hq)
  have e1 : (44 * polysPerUnit t * b + q) / polysPerUnit t = 44 * b + q / polysPerUnit t := by
    rw [show 44 * polysPerUnit t * b = polysPerUnit t * (44 * b) by ring, Nat.mul_add_div c0]
  have e2 : (44 * polysPerUnit t * b + q) % polysPerUnit t = q % polysPerUnit t := by
    rw [show 44 * polysPerUnit t * b = polysPerUnit t * (44 * b) by ring, Nat.mul_add_mod]
  have e3 (e : ℕ) : polysPerUnit t * (44 * b + q / polysPerUnit t - q / polysPerUnit t + e) + q % polysPerUnit t = 44 * polysPerUnit t * b + (polysPerUnit t * e + q % polysPerUnit t) := by
    rw [Nat.add_sub_cancel]; ring
  rw [leadAt, leading, List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  simp only [show ¬ (6 = 5) by omega, if_false, evalP, List.map_cons, List.map_nil, e1, e2, (pair_at hu).1, e3]
  refine congrArg₂ Prod.mk (congrArg (fun z => [(_, z)]) ?_) rfl
  exact read_sum V _ _ _
theorem covers_six (ht : Ok t) (r : Broadcast G) {b : ℕ} (hb : b < t.attempts / 4) {l : List ℕ} (hl : l.length = 4)
    (e : ∀ i < 4, l.getD i 0 = candidateOf t r (4 * b + i)) :
    coversOf (Packed.width t * mixing t) (11 * polysPerUnit t) l = blockCovers t r 6 b := by
  have c0 : 0 < 11 * polysPerUnit t := by have := ht.facts.c_pos; omega
  rw [coversOf, blockCovers, hl, show 11 * polysPerUnit t * 4 = 44 * polysPerUnit t by ring]
  refine List.map_congr_left fun x hx => ?_
  have hx := List.mem_range.1 hx
  have lt : 44 * polysPerUnit t * b + x < Packed.ahead t 6 := block_lt ht hb hx
  rw [coverOf, if_neg (by omega), if_pos (.inl lt), tiedOf, if_pos rfl, show 44 * polysPerUnit t * b = 11 * polysPerUnit t * (4 * b) by ring,
    Nat.mul_add_div c0, Nat.mul_add_mod, e _ (Nat.div_lt_of_lt_mul (by omega)), Nat.add_assoc]
theorem outs_le {c seat keeps V vq cov γ n mw ms} (h : Packed.Is c t seat keeps V vq cov γ n mw ms) : c.outs.val.length ≤ mw.count := by
  have e := congrArg List.length h.named.2.2.2.2.2
  rw [List.length_range] at e
  have nd : (c.named.val.map (·.1.val)).Nodup := h.named.2.1.imp fun h => h.ne
  have sub : (c.named.val.map (·.1.val)) ⊆ List.range mw.count := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h.inWide y hy
    exact List.mem_range.2 (by omega)
  have := (List.subperm_of_subset nd sub).length_le
  rw [List.length_map, List.length_range] at this
  exact e ▸ (List.length_filterMap_le ..).trans this

def Naming (C : Setting G Self S) (s : S) (γ : ℕ → Broadcast G) (p₀ : packed.program.Packed) (mw ms : Prog) (k : ℕ)
    (p : packed.program.Packed) (made : List (Usize × Usize)) : Prop := ∃ mw',
  Packed.Is p C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ 6 mw' ms ∧
  Did (ptsW C.t (C.V s)) p₀.wide mw p.wide mw' (47 * (44 * polysPerUnit C.t) * k)
    ((List.range (44 * polysPerUnit C.t * k)).map fun j => evalP (C.V s) (leadAt C.t (γ 3) 6 j)) 0 0 ∧
  mw'.kept.length ≤ 44 * 44 * polysPerUnit C.t * k ∧ Leads C.t (γ 3) 6 .Nx p₀.outs.val.length k p ∧ p.summed = p₀.summed ∧
  p.reads = p₀.reads ∧ p.outs.val.length = p₀.outs.val.length + k ∧
  made.map (fun z => (z.1.val, z.2.val)) = (List.range k).map fun b => (p₀.outs.val.length + b, placesTo C.t 6 + 44 * polysPerUnit C.t * b)

theorem naming_spec (ht : Ok C.t) {x s γ fl mw ms} (h : Stage C 6 x s γ fl mw ms) {sums : Slice (Std.Array program.Masked 3#usize)}
    (hs : SumsAt C.t (C.V s) mw sums.val) (cc : Usize) (hc : cc.val = polysPerUnit C.t) {ly : alloc.vec.Vec program.Wires}
    (hy : MixedAt C.t (C.V s) mw ly.val) {drawn : audit.Drawn} (hd : Drawn C γ drawn) {made : alloc.vec.Vec (Usize × Usize)} (hm : made.val = []) :
    block_rounds_loop2 ⟨0#usize, Slice.len sums⟩ fl.packed drawn sums cc ly made
      ⦃ z => z.2.1 = drawn ∧ Naming C s γ fl.packed mw ms (C.t.attempts / 4) z.1 z.2.2.val ⦄ := by
  have F := ht.facts
  have := F.B_le; have := F.c_le; have := F.c_pos; have := F.K32; have hB := F.B_blocks; have := F.cands_le
  have := F.width_le; have := mixing_le ht
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have sp := h.space ht (by omega) (by omega)
  have cn := (h.count (by omega)).1
  have h3 := (h.r3 (by omega)).2
  have hK : (Slice.len sums).val = C.t.attempts / 4 := by simpa using hs.1
  have lv : nats drawn.live.val = (List.range C.t.candidates).filter (· ∉ (γ 3).audited) := hd.live
  have ll : drawn.live.val.length = C.t.attempts := by
    rw [← nats_length, lv, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      show ((List.range C.t.candidates).filter (· ∉ (γ 3).audited)).toFinset = Finset.range C.t.candidates \ (γ 3).audited by ext; simp,
      Finset.card_sdiff, Finset.inter_eq_left.2 h3.2, Finset.card_range, h3.1, Task.candidates]; omega
  unfold block_rounds_loop2
  refine span_loop _ (fun k (z : packed.program.Packed × alloc.vec.Vec (Usize × Usize)) => Naming C s γ fl.packed mw ms k z.1 z.2.val)
    _ _ _ _ (by simp) ⟨mw, h.pk, .refl h.pk.wide.1 h.pk.wide.2.1 _, by simp [h.rests.room.2.2.2.2.1 le_rfl],
    leads_zero h.pk (h.rests.named (by omega)) _ _, rfl, rfl, rfl, by simp [hm]⟩ ?_ ?_
  · rintro b it it' ⟨p, u⟩ _ hb e ⟨m1, i1, d1, k1, L1, s1, r1, o1, l1⟩
    rw [hK] at hb
    have g1 := d1.went.grows
    have hb4 : 44 * polysPerUnit C.t * (b.val + 1) ≤ polysPerVector C.t := hB ▸ Nat.mul_le_mul_left _ hb
    have room : 47 * (44 * polysPerUnit C.t) * b.val + 47 * (44 * polysPerUnit C.t) = 47 * (44 * polysPerUnit C.t * (b.val + 1)) := by ring
    have kr : 44 * 44 * polysPerUnit C.t * b.val + 44 * 44 * polysPerUnit C.t = 44 * (44 * polysPerUnit C.t * (b.val + 1)) := by ring
    have sp1 : Space m1 (47 * (44 * polysPerUnit C.t)) := sp.rest d1 (by omega)
    have hb' : b.val < sums.val.length := hs.1 ▸ hb
    have hbl : b.val < ly.val.length := hy.1 ▸ hb
    have lu : u.val.length = b.val := by simpa using congrArg List.length l1
    simp only [block_rounds_loop2.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    subst hw
    have Y := (hy.2 b.val hbl).grows g1
    refine spec_bind (across_units_spec d1.went.is d1.went.fine (Y.isW _) Y.has Y.ready cc hc (by omega) (by omega)
      (sp1.1.mono (by omega)) (by omega)) ?_
    rintro ⟨ac, c2⟩ ⟨m2, a2, A2, k2⟩
    have d2 := Did.of_adds d1.went.fine a2
    step with dist_attempts_spec as ⟨i, hi⟩
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    step with dist_attempts_spec as ⟨i3, hi3⟩
    step as ⟨j4, h4⟩
    rw [hi] at h1; rw [hi3, h2] at h4
    step as ⟨sl, hsl⟩
    have sl4 : (nats sl.val).length = 4 ∧ ∀ q < 4, (nats sl.val).getD q 0 = candidateOf C.t (γ 3) (4 * b.val + q) := by
      have e : nats sl.val = ((nats drawn.live.val).drop (4 * b.val)).take 4 := by
        rw [hsl, List.slice, h1, h4, nats, nats, List.map_take, List.map_drop]; congr 1; omega
      refine ⟨by rw [e]; simp; omega, fun q hq => ?_⟩
      rw [e, candidateOf, ← lv, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq, List.getElem?_drop, List.getD_eq_getElem?_getD]
    refine spec_bind (cx_covers_spec p.layout cc sl (by rw [i1.layout.width, i1.layout.mixing])
      (lt_of_le_of_lt (Nat.mul_le_mul (by omega : _ ≤ 128) (by omega : _ ≤ 128 * 352)) (by omega)) (by omega)
      (by rw [← nats_length, sl4.1]; omega) fun z hz => ?_) fun at' hat => ?_
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hz
      have hq4 : q < 4 := by rw [← sl4.1, nats_length]; exact hq
      have := sl4.2 q hq4
      rw [List.getD_eq_getElem _ _ (by simpa using hq)] at this
      have lt := live_lt (t := C.t) (γ 3) (4 * b.val + q) (by unfold Task.candidates; omega)
      simp only [nats, List.getElem_map] at this; omega
    have ea : (alloc.vec.Vec.deref at').val.map (·.val) = blockCovers C.t (γ 3) 6 b.val := by
      rw [show (alloc.vec.Vec.deref at').val = at'.val by simp [alloc.vec.Vec.deref], ← covers_six ht _ hb sl4.1 sl4.2, ← hc]; exact hat
    have la : (alloc.vec.Vec.deref at').val.length = 44 * polysPerUnit C.t := by simpa [blockCovers] using congrArg List.length ea
    step as ⟨sm, hsm⟩
    subst hsm
    step as ⟨sg, hsg⟩
    have SG : Wired c2 m2 sg.values (1 * (44 * polysPerUnit C.t))
        fun q => MoulinMajority.read (C.V s) (out C.t 4 (inBlock C.t 3 2 (44 * polysPerUnit C.t * b.val + q))) := by
      rw [one_mul, hsg]; exact .of_holds ((hs.2 b.val hb' 2 (by simp)).grows (g1.trans a2.adds.grows)) _
    have AC : Wired c2 m2 ac (1 * (44 * polysPerUnit C.t)) fun q => ∑ e ∈ Finset.range 44, (Pal (q / polysPerUnit C.t) e : Fp) *
        MoulinMajority.read (C.V s) (mixed C.t (44 * polysPerUnit C.t * b.val + (polysPerUnit C.t * e + q % polysPerUnit C.t))) := by
      rw [one_mul]
      refine ⟨A2.isW _, A2.has.congr fun _ q _ => ?_, A2.ready⟩
      split
      · next hf =>
        have z : C.V s = 0 := i1.zero.2 (by simpa [i1.wide.2.2] using hf)
        refine (Finset.sum_eq_zero fun e _ => ?_).symm
        rw [z]; exact (congrArg _ (add_zero (0 : Fp))).trans (mul_zero _)
      · rfl
    have I2 := is_went i1 a2.went
    have L2 := L1.went i1 a2.went
    have fr := L2.fresh ht h3 (.inr rfl) hb
    obtain ⟨pre, fP, B⟩ := products_calls a2.adds.fine SG AC (by omega) (by omega)
    have C2 : m2.count = placesTo C.t 6 + 44 * polysPerUnit C.t * b.val := by
      rw [a2.adds.quiet.count, d1.count.1, cn, List.length_map, List.length_range]
    have ol := outs_le I2
    have s2 := sp1.2.1
    refine spec_bind (nx_spec I2 SG.isW AC.isW _ ⟨ea ▸ fr.1, fun a ha => ?_⟩ ⟨la ▸ pre, by omega, by
      have : Usize.size = Usize.max + 1 := by simp [Usize.size, Usize.max, Usize.numBits]
      rw [a2.adds.quiet.count] at ol; omega, by rw [la, a2.adds.quiet.count]; omega, by
      have := sp1.2.2; rw [SG.len, a2.adds.quiet.products]; omega⟩) ?_
    · have m : a.val ∈ blockCovers C.t (γ 3) 6 b.val := ea ▸ List.mem_map_of_mem ha
      refine ⟨?_, ?_, fr.2 _ m⟩ <;> obtain ⟨j, hj, e⟩ := List.mem_map.1 m <;>
        rw [← e, coverOf, if_neg (by omega), if_pos (.inl (block_lt ht hb (List.mem_range.1 hj)))]
      · omega
      · exact Nat.add_lt_add_left (F.tiedOf6 _ _) _
    rintro ⟨pr, p3⟩ ⟨i3', e3, g3, s3, o3, a3, n3, nb, n1, n2⟩
    rw [la] at i3' g3 a3
    rw [ea] at n3
    have D3 := Did.mk (k := 44 * polysPerUnit C.t) (a := 0) (b := 0) ⟨i3'.wide.1, e3, g3.mono (by omega), fP⟩ B.1 ⟨rfl, rfl⟩
      ⟨B.2.1.trans (by rw [List.length_map, List.length_range]), by rw [List.length_map, List.length_range]⟩ (B.2.2.le.trans (by omega))
    step as ⟨u2, hu2⟩
    refine ⟨_, rfl, _, i3', ((d1.trans d2).trans D3).cast (by rw [Nat.mul_succ (47 * _)]; omega) ?_ rfl rfl, (show m2.kept.length ≤ _ by
      rw [Nat.mul_succ (44 * 44 * _)]; omega), L2.snoc I2.wide.1 C2 s3.next a3 n3 fun _ => o1 ▸ nb, s3.summed.trans s1, s3.reads.trans r1,
      by rw [o3, ← Nat.add_assoc, ← o1], ?_⟩
    · rw [List.append_nil, range_block]
      refine congrArg _ (List.map_congr_left fun q hq => ?_)
      rw [lead_six ht _ _ hb (List.mem_range.1 hq)]
      simp only [List.range_one, List.map_cons, List.map_nil, one_mul, Nat.add_zero]
    · rw [hu2, List.map_append, l1, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, n1, n2, C2, ← o1]
  · rintro it it' ⟨p, u⟩ e I
    simp only [block_rounds_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hK ▸ I⟩
end Refine.MoulinMajorityFull.PackedRun
