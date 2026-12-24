import Refine.MoulinMajorityFull.Proof.PackedRunBlockMixed
import Refine.MoulinMajorityFull.Proof.PackedRunCoinSpecs
open Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
variable {G : Setup} {Self S : Type} {C : Setting G Self S} {t : MoulinMajority.Task G}

def leadAt (t : MoulinMajority.Task G) (r : Broadcast G) (n j : ℕ) : SlotRelation := (leading t r n).getD j ⟨[], 0, 0⟩
theorem leading_eq (r : Broadcast G) (n : ℕ) : leading t r n = (List.range (Packed.ahead t n)).map (leadAt t r n) :=
  List.ext_getElem (by simp [leading]) fun j h _ => by simp [leadAt, List.getElem?_eq_getElem h]
theorem inBlock_at (n e b : ℕ) {q : ℕ} (hq : q < 44 * polysPerUnit t) :
    inBlock t n e (44 * polysPerUnit t * b + q) = 44 * polysPerUnit t * (n * b + e) + q := by
  simp only [inBlock, (pair_at hq).1, (pair_at hq).2]
theorem lead_five (ht : Ok t) (V : Dealt) (r : Broadcast G) {b q : ℕ} (hb : b < t.attempts / 4) (hq : q < 44 * polysPerUnit t) :
    evalP V (leadAt t r 5 (44 * polysPerUnit t * b + q)) = (halfSigns (fun j => MoulinMajority.read V (plainValue t j))
      (fun j => MoulinMajority.read V (Packed.given t false 3 (roots t + j))) (44 * polysPerUnit t) b q Nonce.M ++
      [(MoulinMajority.read V (out t 4 (inBlock t 3 0 (44 * polysPerUnit t * b + q))), MoulinMajority.read V (out t 4 (inBlock t 3 1 (44 * polysPerUnit t * b + q))))], 0) := by
  have lt : 44 * polysPerUnit t * b + q < Packed.ahead t 5 := block_lt ht hb hq
  rw [leadAt, leading, List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  simp only [if_true, evalP, List.map_append, signs_read V _ fun e => inBlock_at 22 e b hq]
  rfl
theorem range_block (n b : ℕ) {α : Type} (f : ℕ → α) :
    (List.range (n * (b + 1))).map f = (List.range (n * b)).map f ++ (List.range n).map fun q => f (n * b + q) := by
  rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]; rfl

def Mixing (C : Setting G Self S) (s : S) (γ : ℕ → Broadcast G) (p₀ : packed.program.Packed) (mw ms : Prog) (k : ℕ)
    (z : packed.program.Packed × alloc.vec.Vec program.Wires) : Prop := ∃ mw',
  Packed.Is z.1 C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ 5 mw' ms ∧
  Did (ptsW C.t (C.V s)) p₀.wide mw z.1.wide mw' (64 * (44 * polysPerUnit C.t) * k)
    ((List.range (44 * polysPerUnit C.t * k)).map fun j => evalP (C.V s) (leadAt C.t (γ 3) 5 j)) 0 0 ∧
  mw'.kept = mw.kept ∧ Leads C.t (γ 3) 5 .Mixed 0 k z.1 ∧ z.1.summed = p₀.summed ∧ z.1.reads = p₀.reads ∧ z.2.val.length = k ∧
  ∀ b (hb : b < z.2.val.length), (wv z.2.val[b]).listed = 0 ∧ mw'.Has (wv z.2.val[b]) (44 * polysPerUnit C.t)
    fun ys j => C.V s false (mixAt C.t (44 * polysPerUnit C.t * b + j)) + ys (placesTo C.t 5 + 44 * polysPerUnit C.t * b + j)

theorem mixing_spec (ht : Ok C.t) {x s γ fl mw ms} (h : Stage C 5 x s γ fl mw ms) {sums : Slice (Std.Array program.Masked 3#usize)}
    (hs : SumsAt C.t (C.V s) mw sums.val) (cc : Usize) (hc : cc.val = polysPerUnit C.t) {a : program.Wires}
    (ha : Circ.Holds mw a (roots C.t) fun _ j => MoulinMajority.read (C.V s) (plainValue C.t j)) {ly : alloc.vec.Vec program.Wires} (hl : ly.val = []) :
    block_rounds_loop0 ⟨0#usize, Slice.len sums⟩ fl.packed sums cc a fl.packed.delta ly
      ⦃ z => Mixing C s γ fl.packed mw ms (C.t.attempts / 4) z ⦄ := by
  have F := ht.facts
  have := F.B_le; have := F.T_le; have := F.c_le; have := F.c_pos; have := F.K32; have hB := F.B_blocks
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hr : roots C.t = 22 * polysPerVector C.t + 764 * attemptGroups C.t := rfl
  have hd := (h.signs ht (by omega)).1
  have sp := h.space ht (by omega) (by omega)
  have cn := (h.count (by omega)).1
  have hK : (Slice.len sums).val = C.t.attempts / 4 := by simpa using hs.1
  unfold block_rounds_loop0
  refine span_loop _ (Mixing C s γ fl.packed mw ms) _ _ _ _ (by simp) ⟨mw, h.pk, .refl h.pk.wide.1 h.pk.wide.2.1 _, rfl,
    leads_zero h.pk (h.rests.named (by omega)) _ _, rfl, rfl, by simp [hl], by simp [hl]⟩ ?_ ?_
  · rintro b it it' ⟨p, u⟩ _ hb e ⟨m1, i1, d1, k1, L1, s1, r1, l1, w1⟩
    rw [hK] at hb
    have g1 := d1.went.grows
    have hb4 : 44 * polysPerUnit C.t * (b.val + 1) ≤ polysPerVector C.t := hB ▸ Nat.mul_le_mul_left _ hb
    simp only [block_rounds_loop0.body, e, bind_tc_ok]
    refine spec_bind (runs_spec d1.went.is (ha.grows g1) (hd.grows g1) cc b (by omega)
      (by rw [hc, show 22 * b.val + 22 = 22 * (b.val + 1) by ring, Nat.mul_left_comm]; omega) (by omega)) ?_
    rintro ⟨xs, ys⟩ ⟨hx, hy⟩
    rw [hc] at hx hy
    have hb' : b.val < sums.val.length := hs.1 ▸ hb
    step as ⟨sm, hsm⟩
    subst hsm
    have C1 : m1.count = placesTo C.t 5 + 44 * polysPerUnit C.t * b.val := by rw [d1.count.1, cn, List.length_map, List.length_range]
    refine spec_bind (block_mixed_spec ht (h.r3 (by omega)).2 i1 cc b hc hb L1 C1 hx hy
      ((hs.2 b.val hb' 0 (by simp)).grows g1) ((hs.2 b.val hb' 1 (by simp)).grows g1)
      (sp.rest d1 (by rw [show ∀ n, 64 * n * b.val + 64 * n = 64 * (n * (b.val + 1)) from fun n => by ring]; omega))) ?_
    rintro ⟨w, p2⟩ ⟨m2, i2, d2, k2, L2, s2, r2, pl, w2⟩
    dsimp only at l1 ⊢
    step as ⟨u2, hu2⟩
    refine ⟨_, rfl, m2, i2, (d1.trans d2).cast (by rw [Nat.mul_succ]) ?_ rfl rfl, k2.trans k1, L2, s2.trans s1, r2.trans r1,
      by simp [hu2, l1], fun q hq => ?_⟩
    · rw [range_block]
      exact congrArg _ (List.map_congr_left fun q hq => (lead_five ht _ _ hb (List.mem_range.1 hq)).symm)
    simp only [hu2] at hq ⊢
    by_cases hl : q < u.val.length
    · simp only [List.getElem_append_left hl]
      exact ⟨(w1 q hl).1, (w1 q hl).2.grows d2.went.grows⟩
    · obtain rfl : q = b.val := by simp at hq; omega
      simp only [List.getElem_append_right (show u.val.length ≤ b.val by omega), l1, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨pl, C1 ▸ w2⟩
  · rintro it it' ⟨p, u⟩ e I
    simp only [block_rounds_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hK ▸ I⟩

theorem SumsAt.next (ht : Ok C.t) {V V' : Dealt} {n k : ℕ} (h5 : 5 ≤ n) (hV : Agrees C.t n V V') {mw mw' : Prog} {sums}
    (h : SumsAt C.t V mw sums) (g : mw.Grows mw' k) (r : Broadcast G) : SumsAt C.t V' (nextW C V' r n mw') sums := by
  refine ⟨h.1, fun b hb e he => ?_⟩
  have H := holds_stays (C := C) (V' := V') (r := r) (n := n) (by omega) ((h.2 b hb e he).grows g)
  refine ⟨H.plain, H.has.congr fun _ q hq => ?_, H.ready⟩
  have lt := ht.facts.inBlock_lt (n := 3) (show e < 3 by simpa using he) (block_lt ht (h.1 ▸ hb) hq)
  have e1 := agrees_a hV (by omega) (j := Packed.start C.t 4 + inBlock C.t 3 e (44 * polysPerUnit C.t * b + q)) (by simp; omega)
  have e2 := hV false (place C.t false 4 + inBlock C.t 3 e (44 * polysPerUnit C.t * b + q))
    (lt_of_lt_of_le (by rw [MoulinMajority.Packed.place_succ C.t false 4, gives_false]; simp; omega) (place_mono C.t false h5))
  exact (congrArg₂ (· + ·) e1 e2).symm
def MixedAt (t : MoulinMajority.Task G) (V : Dealt) (mw : Prog) (ly : List program.Wires) : Prop := ly.length = t.attempts / 4 ∧
  ∀ b (hb : b < ly.length), Circ.Holds mw ly[b] (44 * polysPerUnit t) fun _ j => MoulinMajority.read V (mixed t (44 * polysPerUnit t * b + j))

theorem opens_of (ht : Ok C.t) {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h4 : 4 ≤ n) (h10 : n ≤ 10) {c mw' k L}
    (d : Did (ptsW C.t (C.V s)) fl.packed.wide mw c mw' k L 0 0) (hk : k ≤ 2 ^ 25) (hL : L.length = Packed.ahead C.t n) :
    Opens C.t (C.V s) n c mw' := by
  have sp := (h.space ht h4 (by omega)).rest d (k' := 2 ^ 20) (by omega)
  obtain ⟨cn, -, cv⟩ := h.count h4
  exact ⟨d.went.is, d.went.fine, by rw [d.went.grows.same.2.2.1, h.pk.dealt.1], by rw [d.count.1, cn, hL],
    d.went.grows.same.2.2.2.2 ▸ cv, by rw [d.taken.1, h.rests.taken.1, max_eq_left h4, min_eq_left (by omega)]; rfl, sp.1, sp.2⟩
theorem joined (ht : Ok C.t) {n x s γ fl mw ms} (h : Stage C n x s γ fl mw ms) (h4 : 4 ≤ n) (h10 : n ≤ 10) {c mw₁ k}
    (d : Did (ptsW C.t (C.V s)) fl.packed.wide mw c mw₁ k ((leading C.t (γ 3) n).map (evalP (C.V s))) 0 0) (hk : k ≤ 2 ^ 24 - 2 ^ 20)
    {c' mw₂ coins} (b : Boarded C (C.V s) n c mw₁ c' mw₂ coins) :
    (∀ ys, (mw₂.board ys).drop mw₂.landed = (showsAt C.t (γ 3) n).map (evalP (C.V s))) ∧
    mw₂.count = mw₂.landed + openedIn C.t n ∧ mw₂.values.length = placesTo C.t n ∧ mw.Grows mw₂ (2 ^ 25) ∧
    mw₂.taken false = Packed.start C.t (min (n + 1) 11) ∧ mw₂.taken true = 0 ∧
    (zeroed C.t n ≤ 2 ^ 20 → mw₂.products ≤ mw.products + 2 ^ 24) := by
  obtain ⟨cn, cl, cv⟩ := h.count h4
  have g := d.went.grows.trans b.went.grows
  have tk := h.rests.taken
  rw [max_eq_left h4, min_eq_left (by omega)] at tk
  refine ⟨fun ys => ?_, ?_, g.same.2.2.2.2 ▸ cv, g.mono (by omega), ?_, by rw [b.takes.2.1, d.taken.2, tk.2], fun z => ?_⟩
  · rw [waiting_claims g (cn.trans cl.symm) (fun zs => by rw [b.board, d.board, List.append_assoc]), showsAt_tailing _ _ h4 (by omega),
      List.map_append]
  · rw [b.takes.2.2.1, d.count.1, g.same.2.2.2.1, cn, cl, List.length_map, leading_len, openedIn, if_neg (show n ≠ 11 by omega)]
    omega
  · rw [b.takes.1, d.taken.1, tk.1, min_eq_left (by omega), MoulinMajority.Packed.start_succ _ (by omega)]; rfl
  · have := b.takes.2.2.2; have := d.products; omega
end Refine.MoulinMajorityFull.PackedRun
