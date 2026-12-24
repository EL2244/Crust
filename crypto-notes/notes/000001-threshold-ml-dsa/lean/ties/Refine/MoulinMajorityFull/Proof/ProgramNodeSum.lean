import Refine.MoulinMajorityFull.Proof.ProgramNodeMake
import Refine.MoulinMajorityFull.Proof.ProgramNodeWait
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

def nonzero (l : List program.Term) : List program.Term := l.filter fun z => z.2 != field.Fp.ZERO

theorem Waiting.congr {wait : ℕ → Bool} (h : Waiting c wait) {c' : program.Program} (hn : c'.nodes = c.nodes) (hf : c'.floor = c.floor) :
    Waiting c' wait :=
  ⟨hn ▸ h.pos, hn ▸ h.sorted, hn ▸ h.iff, by rw [hf, hn]; exact h.floor⟩
theorem sum_loop_spec (h : Is c m) (terms : Slice program.Term) (n : Usize) (hn : n.val = terms.val.length)
    (hlen : c.terms.val.length + terms.val.length < Usize.max) :
    Program.sum_loop ⟨0#usize, n⟩ c.points c.follows c.received c.signs c.dealt c.taken c.wires c.nodes c.terms c.inputs
      c.maps c.floor c.lists c.bounds c.kept c.claims c.count c.products c.values c.used terms false ⦃ r =>
      r.1.val = c.terms.val ++ nonzero terms.val ∧ r.2 = (nonzero terms.val).any fun z => m.wait z.1.val ⦄ := by
  have hW := Node.Is.waiting h
  unfold Program.sum_loop
  refine Loop.range_loop _ n.val (fun j (s : alloc.vec.Vec program.Term × Bool) =>
      s.1.val = c.terms.val ++ nonzero (terms.val.take j) ∧ s.2 = (nonzero (terms.val.take j)).any fun z => m.wait z.1.val)
    _ _ _ rfl (Nat.zero_le _) ⟨by simp [nonzero], by simp [nonzero]⟩ ?_ ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h1, h2⟩
    unfold Program.sum_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < terms.val.length := by omega
    have htake : terms.val.take (i.val + 1) = terms.val.take i.val ++ [terms.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    step as ⟨t, et⟩
    have hnz : nonzero (terms.val.take (i.val + 1)) = nonzero (terms.val.take i.val) ++ (if t.2 != field.Fp.ZERO then [t] else []) := by
      rw [htake, nonzero, List.filter_append, ← et]; simp only [List.filter_cons, List.filter_nil]; rfl
    have h1' : v.val = c.terms.val ++ nonzero (terms.val.take i.val) := h1
    have h2' : w = (nonzero (terms.val.take i.val)).any fun z => m.wait z.1.val := h2
    rcases t with ⟨wire, factor⟩
    step as ⟨t1, et1⟩
    obtain rfl : (wire, factor) = t1 := et.trans et1.symm
    step as ⟨b, eb⟩
    · simp [field.Fp.Insts.CoreCmpPartialEqFp.eq]
    have hlen' : (nonzero (terms.val.take i.val)).length ≤ terms.val.length :=
      (List.length_filter_le _ _).trans (List.length_take_le' _ _)
    by_cases hb : b = true
    · rw [if_pos hb]
      have hf : factor ≠ field.Fp.ZERO := eb.1 hb
      have hpush : v.val.length < Usize.max := by rw [h1', List.length_append]; omega
      step with alloc.vec.Vec.push_spec v ((wire, factor) : program.Term) hpush as ⟨v10, ev10⟩
      have hif : ((wire, factor).2 != field.Fp.ZERO) = true := by simpa using hf
      by_cases hw : w = true
      · rw [if_pos hw]
        refine ⟨(v10, true), rfl, by rw [ev10, h1', hnz, if_pos hif, List.append_assoc], by rw [hnz, if_pos hif, List.any_append, ← h2', hw]; simp⟩
      · rw [if_neg hw]
        step with waits_at_spec (hW.congr (c' := { c with terms := v10 }) rfl rfl) wire as ⟨b2, eb2⟩
        refine ⟨(v10, b2), rfl, by rw [ev10, h1', hnz, if_pos hif, List.append_assoc], ?_⟩
        rw [hnz, if_pos hif, List.any_append, ← h2', eb2]; simp only [hw, Bool.false_or]
        show m.wait wire.val = (m.wait wire.val || false); rw [Bool.or_false]
    · rw [if_neg hb]
      have hf : factor = field.Fp.ZERO := by by_contra hf; exact hb (eb.2 hf)
      refine ⟨(v, w), rfl, by rw [h1', hnz]; simp [hf], by rw [h2', hnz]; simp [hf]⟩
  · rintro it ⟨v, w⟩ e ⟨h1, h2⟩
    unfold Program.sum_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨(v, w), rfl, ?_, ?_⟩
    · rw [h1, List.take_of_length_le (by omega)]
    · rw [h2, List.take_of_length_le (by omega)]

theorem ne_zero_iff {x : field.Fp} (hx : FpOk x) : (x != field.Fp.ZERO) = true ↔ fpOf x ≠ 0 := by
  have e1 : fpOf x = 0 ↔ x.val = 0 := by
    unfold fpOf
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d hx, fun e => by rw [e]; exact dvd_zero _⟩
  have e2 : x = field.Fp.ZERO ↔ x.val = 0 := ⟨fun e => by rw [e, zero_val], fun e => UScalar.eq_of_val_eq (by rw [e, zero_val])⟩
  simp only [bne_iff_ne, ne_eq, e1, e2]
theorem nonzero_map {l : List program.Term} (hl : ∀ z ∈ l, FpOk z.2) :
    (nonzero l).map termOf = (l.map termOf).filter (·.2 ≠ 0) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz := ne_zero_iff (hl z (.head _))
    simp only [nonzero, List.filter_cons, List.map_cons] at ih ⊢
    by_cases e : fpOf z.2 = 0
    · have : ¬ (z.2 != field.Fp.ZERO) = true := fun x => hz.1 x e
      simp only [this, termOf, e, ne_eq, not_true_eq_false, decide_false]
      exact ih fun y hy => hl y (.tail _ hy)
    · have : (z.2 != field.Fp.ZERO) = true := hz.2 e
      simp only [this, if_true, List.map_cons, termOf, e, ne_eq, not_false_eq_true, decide_true]
      congr 1
      exact ih fun y hy => hl y (.tail _ hy)

theorem sum_spec (h : Is c m) (terms : Slice program.Term) (ht : terms.val.length < 2 ^ 32) (hc : ∀ z ∈ terms.val, FpOk z.2)
    (pre : m.PreSum (terms.val.map termOf)) :
    c.sum terms ⦃ r => Is r.2 (m.sum (terms.val.map termOf)).2 ∧ r.1.val = (m.sum (terms.val.map termOf)).1 ∧ Ext c r.2 ⦄ := by
  have hw : System.Platform.numBits = 64 := h.wide
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
  have hsz := h.sizes
  have hwires := h.wires
  have hr := h.room.1.1
  have hlen : c.terms.val.length + terms.val.length < Usize.max := by
    rw [hmax]
    have : c.terms.val.length ≤ 2 ^ 32 * (2 ^ 32 - 2) :=
      hsz.2.2.2.1.trans (Nat.mul_le_mul_left _ (by omega))
    omega
  unfold program.Program.sum
  step with sum_loop_spec h terms (Slice.len terms) (by simp) hlen as ⟨v, w, hv, hwv⟩
  step as ⟨cnt, ecnt⟩
  have ecnt' : cnt.val = (nonzero terms.val).length := by rw [ecnt]; simp [hv]
  have key := nonzero_map hc
  have hmem : ∀ z ∈ nonzero terms.val, z ∈ terms.val := fun z hz => List.mem_of_mem_filter hz
  have hz1 : ∀ z ∈ nonzero terms.val, z.1.val < m.wires := fun z hz => pre.2 (termOf z) (List.mem_map_of_mem (hmem z hz))
  have hwv' : w = ((terms.val.map termOf).filter (·.2 ≠ 0)).any fun z => m.wait z.1 := by
    rw [hwv, ← key, List.any_map]; rfl
  have hnl : (nonzero terms.val).length ≤ terms.val.length := List.length_filter_le _ _
  have hnt : ∀ c'' : program.Program, c''.terms = v → ∀ nd : program.Node, nd.first = alloc.vec.Vec.len c.terms → nd.count = cnt →
      nodeTerms c'' nd = nonzero terms.val := by
    intro c'' e1 nd e2 e3
    simp only [nodeTerms, e1, e2, e3, hv, ecnt', alloc.vec.Vec.len_val, List.drop_left', List.take_length]
  have hTERMS : program.TERMS.val = 0 := by unfold program.TERMS; rfl
  have hlenterms : (alloc.vec.Vec.len c.terms).val = c.terms.val.length := by simp
  have hvl : v.val.length = c.terms.val.length + (nonzero terms.val).length := by rw [hv, List.length_append]
  have hnw : w = false → ∀ z ∈ nonzero terms.val, m.wait z.1.val = false := fun hw0 z hz => by
    rw [hwv] at hw0; exact Bool.eq_false_iff.2 fun e => by
      have := List.any_eq_false.1 hw0 z hz; simp [e] at this
  refine spec_bind (node_spec (f := fun ys _ => ((((terms.val.map termOf).filter (·.2 ≠ 0))).map fun z => z.2 * m.val ys z.1).sum)
    h v c.inputs c.maps (by rw [hv]; exact List.prefix_append _ _) List.prefix_rfl List.prefix_rfl
    1#usize program.TERMS (alloc.vec.Vec.len c.terms) cnt w pre.1
    ⟨by rw [hvl]; have := hsz.2.2.2.1; omega, by have := hsz.2.2.2.2; omega, by have := hsz.2.2.1; omega⟩
    (fun hw1 => ⟨by decide, fun nd hnd c'' e1 e2 e3 e4 e5 e6 e7 => ?_⟩)
    (fun hw0 => ⟨.inl ⟨rfl, hlenterms, rfl, rfl⟩, fun nd hnd P₁ W₁ hW1 hP1 hF1 => ?_⟩)) ?_
  · obtain ⟨ho, hl, hk, hf, hcn, -⟩ := hnd
    have hnt' := hnt c'' e1 nd hf hcn
    have hl1 : nd.len.val = 1 := by rw [hl]; rfl
    refine ⟨by omega, by rw [ho]; exact h.wires.2, by show nd.out.val + nd.len.val ≤ m.wires + (1#usize).val; rw [ho, hl],
      .inl ⟨by rw [hk, hTERMS], hl1, ?_, ?_, fun ys => ?_⟩⟩
    · rw [hf, hcn, e1, hlenterms, ecnt', hvl]
    · intro z hz; rw [hnt'] at hz; exact ⟨by rw [ho]; exact hz1 z hz, hc z (hmem z hz)⟩
    · rw [hnt', ho]
      have e8 := (node_new m (1#usize).val (fun ys _ => ((((terms.val.map termOf).filter (·.2 ≠ 0))).map
        fun z => z.2 * m.val ys z.1).sum) w (i := 0) (by decide)).1 ys
      rw [add_zero] at e8
      rw [e8, ← key, List.map_map]
      congr 1; apply List.map_congr_left; intro z hz
      simp only [Function.comp]
      rw [(node_old m (1#usize).val _ w (x := (termOf z).1) (hz1 z hz)).1 ys]
  · by_cases hfo : m.follows = true
    · have hcf : c.follows.val = 1 := by rw [h.follows, hfo]; rfl
      refine spec_mono (evaluate_follower _ nd hcf) ?_
      rintro c₃ rfl
      exact ⟨P₁, rfl, (fun e => by rw [hfo] at e; cases e), fun _ => rfl⟩
    · have hfo' : m.follows = false := by simpa using hfo
      have hcf : c.follows.val = 0 := by rw [h.follows]; simp [hfo']
      obtain ⟨q1, q2⟩ := h.points hfo'
      obtain ⟨ho, hl, hk, hf, hcn, -⟩ := hnd
      have hP1' := hP1 hfo'
      have hnt' := hnt { c with points := P₁, wires := W₁, terms := v } rfl nd hf hcn
      refine spec_mono (evaluate_terms_spec _ nd (fun x => fpOf ((pts c).getD x 0#u64)) hcf (by rw [hk, hTERMS])
        (by rw [hf, hcn, hlenterms, ecnt']; show _ ≤ v.val.length; rw [hvl])
        (by show nd.out.val < (P₁ : alloc.vec.Vec field.Fp).val.length; rw [hP1', ho]; simp [q1]) (fun z hz => ?_)) ?_
      · rw [hnt'] at hz
        have hzw := hz1 z hz
        refine ⟨by rw [ho]; exact hzw, hc z (hmem z hz), (pts c).getD z.1.val 0#u64, ?_, (q2 _ hzw).1, rfl⟩
        show (P₁ : alloc.vec.Vec field.Fp).val[z.1.val]? = _
        rw [hP1', List.getElem?_append_left (by rw [q1]; exact hzw), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [q1]; exact hzw)]; rfl
      · rintro c₃ ⟨p, rfl, hpl3, hoff, hpt⟩
        refine ⟨p, rfl, fun _ => ⟨?_, fun x hx => ?_, fun i hi => ?_⟩, (fun e => by rw [hfo'] at e; cases e)⟩
        · rw [hpl3]; show (P₁ : alloc.vec.Vec field.Fp).val.length = _; rw [hP1']; simp [q1]
        · rw [hoff x (.inl (by rw [ho]; exact hx))]; show (P₁ : alloc.vec.Vec field.Fp).val[x]? = _
          rw [hP1', List.getElem?_append_left (by rw [q1]; exact hx)]
        · have hi0 : i = 0 := by have : i < 1 := hi; omega
          subst hi0
          obtain ⟨y, hy, hy1, hy2⟩ := hpt 0 (by decide)
          rw [ho] at hy
          have hg : (p : alloc.vec.Vec field.Fp).val.getD (m.wires + 0) 0#u64 = y := by
            rw [List.getD_eq_getElem?_getD]; simp only [pts] at hy; rw [hy]; rfl
          refine ⟨hg ▸ hy1, fun v => ?_⟩
          rw [hg, hy2, hnt', ← key, List.map_map]
          beta_reduce
          congr 1; apply List.map_congr_left; intro z hz
          simp only [Function.comp]
          rw [(q2 (termOf z).1 (hz1 z hz)).2.1 (hnw hw0 z hz) v]
  · rintro ⟨wr, c'⟩ ⟨hIs, hIsW, hExt⟩
    refine ⟨?_, ?_, hExt⟩
    · show Is c' (m.node 1 (fun ys _ => ((((terms.val.map termOf).filter (·.2 ≠ 0))).map fun z => z.2 * m.val ys z.1).sum)
        (((terms.val.map termOf).filter (·.2 ≠ 0)).any fun z => m.wait z.1)).2
      rw [← hwv']; exact hIs
    · show wr.at.val = m.wires
      have := congrArg Wv.base hIsW.1; simp [wv, Wv.run] at this; omega
end Refine.MoulinMajorityFull.Prog.Node
