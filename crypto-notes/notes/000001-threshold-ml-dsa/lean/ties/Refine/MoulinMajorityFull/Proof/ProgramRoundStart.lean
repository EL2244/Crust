import Refine.MoulinMajorityFull.Proof.ProgramClaimAdd
import Refine.MoulinMajorityFull.Proof.ProgramVecCalls
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program}

def start0 (pt : Bool → ℕ → Fp) (signs : ℕ) (d : Bool → ℕ) : Prog :=
  { start true pt signs d with taken := fun _ => 0, claims := [] }

theorem is_start0 (signs : Usize) (dealt : Array Usize 2#usize) (pre : PreStart signs.val (dealtOf dealt))
    (pt : Bool → ℕ → Fp) (wires : Usize) (hw : wires.val = dealtOf dealt false + dealtOf dealt true + 1)
    (values : alloc.vec.Vec field.Fp) (hv : values.val = []) (used : alloc.vec.Vec U64)
    (hu : used.val = List.replicate ((dealtOf dealt false + dealtOf dealt true + 63) / 64) 0#u64)
    (s : secret.Secret (alloc.vec.Vec field.Fp)) (hs : (s : alloc.vec.Vec field.Fp).val = [])
    (hwide : System.Platform.numBits = 64) :
    Is {
        points := s, follows := 1#usize, received := 0#usize, signs, dealt, taken := Array.repeat 2#usize 0#usize,
        wires, nodes := alloc.vec.Vec.new program.Node, terms := alloc.vec.Vec.new program.Term,
        inputs := alloc.vec.Vec.new (program.Wires × program.By), maps := alloc.vec.Vec.new program.Mapping,
        floor := core.num.Usize.MAX, lists := alloc.vec.Vec.new Wire, bounds := alloc.vec.Vec.new (Array U32 2#usize),
        kept := alloc.vec.Vec.new field.Fp, claims := alloc.vec.Vec.new program.Claims, count := 0#usize,
        products := 0#usize, values, used }
      (start0 pt signs.val (dealtOf dealt)) := by
  obtain ⟨p1, p2⟩ := pre
  refine {
    follows := rfl
    signs := ⟨rfl, p1⟩
    dealt := ⟨rfl, rfl⟩
    taken := ⟨by simp [start0], by simp [start0]⟩
    wires := ⟨hw, by simp [start0, start, Prog.one]⟩
    room := ⟨⟨by simp [start0, start]; omega, by simp [start0, start], by simp [start0, start]⟩, by simp⟩
    sizes := ⟨by simp, by simp, by simp, by simp, by simp⟩
    lists := by simp [start0, start]
    kept := ⟨by simp [start0, start], by simp⟩
    values := ⟨by simp [hv, start0, start], by simp [hv]⟩
    claims := by simp [start0]
    count := by simp [start0, Prog.count]
    shown := by simp [start0, start]
    recs := by simp
    products := by simp [start0, Prog.products]
    landed := ⟨by simp, by simp [start0, start]⟩
    ready := by simp [start0]
    used := ⟨by simp [hu, start0, start, Prog.one], by simp [start0, start], fun w hw' => by simp [hu, start0, start]⟩
    nodes := ⟨by simp, by simp, fun w => by simp [start0, start]⟩
    floor := by simp
    points := fun e => by simp [start0, start] at e
    follower := fun _ => ⟨by simp [pts, hs], by simp⟩
    wide := hwide }

theorem public_spec (hw : System.Platform.numBits = 64) (signs shows : Usize) (dealt : Array Usize 2#usize) (pre : PreStart signs.val (dealtOf dealt))
    (pts : Bool → ℕ → Fp) :
    program.Program.public signs dealt shows ⦃ c => Is c (start true pts signs.val (dealtOf dealt)) ⦄ := by
  unfold program.Program.public
  have pre' := pre
  obtain ⟨p1, p2⟩ := pre'
  have hd0 : (dealt.val.getD 0 0#usize).val = dealtOf dealt false := rfl
  have hd1 : (dealt.val.getD 1 0#usize).val = dealtOf dealt true := rfl
  simp only [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  have ub := Claim.usize_big
  have e0 : ((dealt.val)[0]'(by simp)).val = dealtOf dealt false := by simp [dealtOf]
  have e1 : ((dealt.val)[1]'(by simp)).val = dealtOf dealt true := by simp [dealtOf]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hs1 : i.val + i1.val ≤ Usize.max := by rw [hi, hi1, e0, e1]; omega
  step as ⟨i2, hi2⟩
  have hs2 : i2.val + (1#usize).val ≤ Usize.max := by rw [hi2, hi, hi1, e0, e1]; simp; omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hs3 : i4.val + i5.val ≤ Usize.max := by rw [hi4, hi5, e0, e1]; omega
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨v1, hv1, hv1'⟩
  have hw3 : i3.val = dealtOf dealt false + dealtOf dealt true + 1 := by rw [hi3, hi2, hi, hi1, e0, e1]
  have hu1 : v1.val = List.replicate ((dealtOf dealt false + dealtOf dealt true + 63) / 64) 0#u64 := by
    have e63 : ∀ a : ℕ, a + 64 - 1 = a + 63 := fun a => by omega
    rw [hv1, hi7, hi6, hi4, hi5, e0, e1, e63]
  have h0 := is_start0 signs dealt pre pts i3 hw3 (alloc.vec.Vec.with_capacity U64 shows) (by simp [alloc.vec.Vec.with_capacity])
    v1 hu1 (alloc.vec.Vec.new U64) (by simp) hw
  have pt : (start0 pts signs.val (dealtOf dealt)).PreTake (dealtKind program.Dealt.Plain) signs.val := by
    simp [Prog.PreTake, start0, start, dealtKind, p1]
  step with Vec.take_spec h0 program.Dealt.Plain signs pt as ⟨a1, c1, hc1, hw1, hx1⟩
  have ha1 : wv a1 = Wv.run 0 signs.val := by
    rw [← hw1.1]; simp [Prog.take, start0, start, dealtKind, Prog.first]
  have hw1' : IsW c1 a1 (wv a1) := ⟨rfl, hw1.2⟩
  step with Vec.Wires.dealt_spec c1 ⟨0#usize, 0#usize⟩ (by simp) (by simp) as ⟨w, hw⟩
  have hwv : wv w = ⟨0, 0, 1, 0⟩ := by rw [← hw.1]; rfl
  have hw' : IsW c1 w (wv w) := ⟨rfl, hw.2⟩
  have hsig : signs.val < 2 ^ 32 := by omega
  simp only [Std.lift, bind_tc_ok]
  have hi8 : (UScalar.cast UScalarTy.U32 signs).val = signs.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hsig)
  have hm1w : ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.wires =
      dealtOf dealt false + dealtOf dealt true + 1 := by simp [Prog.take, start0, start]
  have hm1wait : ∀ x, ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.wait x = false := by
    intro x; simp [Prog.take, start0, start]
  have hmade : ∀ i < a1.len.val, (wv a1).get ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.lists i <
      ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.wires := by
    intro i hi
    have hl : a1.len.val = signs.val := by have := congrArg Wv.len ha1; simpa [wv, Wv.run] using this
    rw [ha1, hm1w]; simp [Wv.get, Wv.run]; omega
  have hl1 : a1.len.val = signs.val := by have := congrArg Wv.len ha1; simpa [wv, Wv.run] using this
  have hwl : w.len.val = 0 := by have := congrArg Wv.len hwv; simpa [wv] using this
  have hr : Claim.RecOk ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2 c1
      { x := a1, y := a1, v := w, len := UScalar.cast UScalarTy.U32 signs, per := 1#u32, less := 0#u32 } := by
    refine ⟨by simp [hl1, hi8], rfl, .inl hwl, by simp, fun z hz => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hw1', hmade⟩
    · exact ⟨hw1', hmade⟩
    · exact ⟨hw', fun i hi => by omega⟩
  have hpre : ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.PreClaim
      (wv a1) (wv a1) (wv w) := by
    refine ⟨fun i hi => hmade i (by simpa [wv] using hi), fun i hi => hmade i (by simpa [wv] using hi),
      fun i hi => by simp [wv, hwl] at hi, ?_, ?_, ?_⟩ <;> exact fun ⟨i, _, e⟩ => by rw [hm1wait] at e; cases e
  have hq : ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.count +
      (UScalar.cast UScalarTy.U32 signs).val < 2 ^ 32 ∧
      ((start0 pts signs.val (dealtOf dealt)).take (dealtKind program.Dealt.Plain) signs.val).2.products + a1.len.val < 2 ^ 32 := by
    simp [Prog.take, start0, Prog.count, Prog.products, hi8, hl1]; omega
  step with Claim.claim_spec hc1 _ hr hpre hq none as ⟨rg, c2, hz1, hz2, hz3⟩
  convert hz1 using 1
  rw [ha1, hwv, hi8]
  simp only [Prog.claim, Prog.take, start0, start, dealtKind, Prog.first]
  congr 1
  · funext b; cases b <;> simp [Function.update]
  · simp [Wv.get, Wv.run]

theorem one_val : (field.Fp.ONE).val = 1 := by unfold field.Fp.ONE; rfl
theorem one_ok : FpOk field.Fp.ONE := by unfold FpOk; rw [one_val]; decide
theorem one_of : fpOf field.Fp.ONE = 1 := by simp [fpOf, one_val]

theorem new_is {c : program.Program} {pt : Bool → ℕ → Fp} {signs : ℕ} {d : Bool → ℕ} (h : Is c (start true pt signs d))
    (P : alloc.vec.Vec field.Fp) (hP : P.val.length = d false + d true + 1) (hc : ∀ x ∈ P.val, FpOk x)
    (hv : ∀ w < d false + d true + 1, fpOf (P.val.getD w 0#u64) = dealtVal d pt w) :
    Is { c with points := P, follows := 0#usize } (start false pt signs d) := by
  have hn : c.nodes.val = [] := by
    cases e : c.nodes.val with
    | nil => rfl
    | cons n _ =>
      have h1 := h.nodes.1 n (by rw [e]; exact List.mem_cons_self)
      have h0 := h1.1
      have h2 := (h.nodes.2.2 n.out.val).2 ⟨n, by rw [e]; exact List.mem_cons_self, le_rfl, by omega⟩
      simp [start] at h2
  refine {
    follows := rfl
    signs := h.signs
    dealt := h.dealt
    taken := h.taken
    wires := h.wires
    room := h.room
    sizes := h.sizes
    lists := h.lists
    kept := h.kept
    values := h.values
    claims := h.claims
    count := h.count
    shown := h.shown
    recs := h.recs
    products := h.products
    landed := h.landed
    ready := h.ready
    used := h.used
    nodes := ⟨fun n hn' => by simp [hn] at hn', by simp [hn], fun w => by simp [hn, start]⟩
    floor := h.floor
    points := fun _ => ⟨by simp only [pts]; rw [hP]; rfl, fun w hw => ?_⟩
    follower := fun e => by simp [start] at e
    wide := h.wide }
  have hw' : w < P.val.length := by rw [hP]; exact hw
  refine ⟨hc _ (show P.val.getD w 0#u64 ∈ P.val by rw [List.getD_eq_getElem _ _ hw']; exact List.getElem_mem _),
    fun _ v => hv w hw, fun e => by simp [start] at e⟩

theorem new_spec (hw : System.Platform.numBits = 64) (points : secret.Secret (alloc.vec.Vec field.Fp)) (signs shows : Usize)
    (dealt : Array Usize 2#usize) (pre : PreStart signs.val (dealtOf dealt))
    (hl : (points : alloc.vec.Vec field.Fp).val.length = dealtOf dealt false + dealtOf dealt true)
    (hc : ∀ x ∈ (points : alloc.vec.Vec field.Fp).val, FpOk x) :
    program.Program.new points signs dealt shows ⦃ c => Is c (start false
      (ptsOf (points : alloc.vec.Vec field.Fp).val (dealtOf dealt)) signs.val (dealtOf dealt)) ⦄ := by
  unfold program.Program.new
  have pre' := pre
  obtain ⟨p1, p2⟩ := pre'
  have ub := Claim.usize_big
  have e0 : ((dealt.val)[0]'(by simp)).val = dealtOf dealt false := by simp [dealtOf]
  have e1 : ((dealt.val)[1]'(by simp)).val = dealtOf dealt true := by simp [dealtOf]
  step with public_spec hw signs shows dealt pre (ptsOf (points : alloc.vec.Vec field.Fp).val (dealtOf dealt)) as ⟨c1, hc1⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hs1 : i.val + i1.val ≤ Usize.max := by rw [hi, hi1, e0, e1]; omega
  step as ⟨rv, hrv⟩
  have heq : alloc.vec.Vec.len (points : alloc.vec.Vec field.Fp) = rv :=
    UScalar.eq_of_val_eq (by rw [alloc.vec.Vec.len_val, hrv, hi, hi1, e0, e1]; exact hl)
  rw [if_pos heq]
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
  have hlp : (points : alloc.vec.Vec field.Fp).val.length < Usize.max := by rw [hl]; omega
  step with alloc.vec.Vec.push_spec as ⟨np, hnp⟩
  have hone : FpOk field.Fp.ONE := one_ok
  refine new_is hc1 np (by rw [hnp, List.length_append, hl]; rfl) (fun x hx => ?_) (fun w hw => ?_)
  · rw [hnp, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hc x hx
    · simp only [List.mem_singleton] at hx; rw [hx]; exact hone
  · rw [hnp]
    simp only [dealtVal, ptsOf]
    by_cases a : w < dealtOf dealt false
    · rw [if_pos a, List.getD_append _ _ _ _ (by omega)]; simp
    · rw [if_neg a]
      by_cases b : w < dealtOf dealt false + dealtOf dealt true
      · rw [if_pos b, List.getD_append _ _ _ _ (by omega)]; simp only [if_true]; congr 2; omega
      · rw [if_neg b, List.getD_append_right _ _ _ _ (by omega)]
        have : w - (points : alloc.vec.Vec field.Fp).val.length = 0 := by omega
        rw [this]; simp [one_of]

end Refine.MoulinMajorityFull.Prog.Round
