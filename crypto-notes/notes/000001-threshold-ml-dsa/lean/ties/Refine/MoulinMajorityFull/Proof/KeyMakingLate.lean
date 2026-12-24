import Refine.MoulinMajorityFull.Proof.CircuitLess
import Refine.MoulinMajorityFull.Proof.KeyMakingFlow
import Rust.MoulinMajorityFull.Funs.Key
open Moulin MoulinMajority moulin_majority_full.program
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def goodThen (p : ℕ → Fp) (lt : Fp) : MoulinMajority.Program Fp ((ℕ → Fp) × Fp) := do pure (p, (← goodC 1 fun _ => lt) 0)
def goodAfter (p y : ℕ → Fp) : MoulinMajority.Program Fp ((ℕ → Fp) × Fp) :=
  (needC (∀ i < 1, y i = 0 ∨ y i = 1) >>= fun _ => pure y) >>= fun y => pure (p, y 0)

theorem goodThen_next (p : ℕ → Fp) (lt : Fp) (r : List (Fp × Fp)) :
    (goodThen p lt).next r = goodAfter p (fun j => (r.getD j 0).1) := by
  unfold goodThen goodC reveal openRelations goodAfter
  simp only [Program.map_step, Program.bind_step'', Program.next]
  rw [show (pure (fun x => r.getD x 0) : MoulinMajority.Program Fp (ℕ → Fp × Fp)) = Program.done (fun x => r.getD x 0) from rfl,
    Program.map_done, Program.bind_done'']
  unfold needC
  split_ifs <;> rfl

theorem single6 {L : List (List (ℕ × ℕ))} (e : L.map (·.length) = List.replicate 6 1) {u : ℕ} (hu : u < 6) :
    (L.getD u []).length = 1 := by
  have n : L.length = 6 := by simpa using congrArg List.length e
  have := congrArg (·[u]?) e
  simp only [List.getElem?_map, List.getElem?_replicate, if_pos hu, List.getElem?_eq_getElem (n ▸ hu : u < L.length)] at this
  rw [List.getD_eq_getElem _ _ (n ▸ hu)]; simpa using this

theorem results_loop_spec (bounds : circuit.Comparisons) (e : (segsOf bounds).map (·.length) = List.replicate 6 1) :
    key.results_loop ⟨0#usize, key.CANDIDATES⟩ bounds (alloc.vec.Vec.with_capacity program.Wire key.CANDIDATES)
      ⦃ v => nats v.val = (List.range 6).map fun u => (((segsOf bounds).getD u []).headD 0).1 ⦄ := by
  have h6 : key.CANDIDATES.val = 6 := by simp [key.CANDIDATES]
  unfold key.results_loop
  refine span_loop _ (fun k (s : alloc.vec.Vec program.Wire) => nats s.val = (List.range k).map fun u =>
    (((segsOf bounds).getD u []).headD 0).1) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro i it it' s _ hi q hs
    have hi : i.val < 6 := h6 ▸ hi
    unfold key.results_loop.body
    simp only [q, bind_tc_ok]
    have len : s.val.length = i.val := by simpa [nats] using congrArg List.length hs
    have := big
    step with result_spec _ i (single6 e hi) as ⟨z, hz⟩
    step with alloc.vec.Vec.push_spec s z (by scalar_tac) as ⟨s', hs'⟩
    exact ⟨_, rfl, by rw [hs', nats_append, hs, List.range_succ, List.map_append]; simp [nats, hz]⟩
  · intro it it' s q hs
    unfold key.results_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h6 ▸ hs⟩

theorem goods_steps {ys : Ys} {m' : Prog} {lt : ℕ → Fp} (hb : Boards pts ys m m' (lanesOf none 6 0 0 0 lt)) (p : ℕ → ℕ → Fp) :
    Steps pts ys m m' [all 6 fun i => goodThen (p i) (lt i)] [all 6 fun i => goodAfter (p i) (below 1 (after (m.count + i) ys))] := by
  rw [all_eq, all_eq]
  refine Steps.map_one (Steps.beside ?_) _
  have f1 (i : ℕ) : (goodThen (p i) (lt i)).first = [⟨[], lt i, none⟩] := rfl
  have ga (i : ℕ) (a : Fp) : goodAfter (p i) (fun j => ([(ys (m.count + i), a)].getD j 0).1) =
      goodAfter (p i) (below 1 (after (m.count + i) ys)) := by
    congr 1; funext j; rcases j with _ | j <;> simp [below, after]
  have r6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  have ef : ((List.range 6).map fun i => goodThen (p i) (lt i)).flatMap Program.first = lanesOf none 6 0 0 0 lt := by
    simp only [r6, List.map, List.flatMap_cons, List.flatMap_nil, f1, lanesOf]; rfl
  refine ⟨fun q hq => ?_, ef ▸ hb, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hq; trivial
  · rw [ef, reply_lanes]
    simp only [r6, List.map, nexts, f1, List.length_singleton, goodThen_next, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, ga]

def keyTestRest (r : Row) (c : ℕ → MoulinMajority.Num Fp) (o : ℕ → Fp) : MoulinMajority.Program Fp (ℕ → Fp) := do
  let cap (i : ℕ) : ℕ := if i = 0 then r.cap0 else r.cap1
  let l ← all 4 fun n => (fun l j => l.getD j 0) <$> mergeRounds 4 ((c (n / 2)).segmentsC
    (if n % 2 = 0 then (o (n / 2)).val + 1 else (o (n / 2) - cap (n / 2)).val))
  maskedOpen true 2 [(fun i => (l (2 * i) 0).2, fun i => (l (2 * i) 1).1), (fun i => -(l (2 * i + 1) 0).2, fun i => (l (2 * i + 1) 1).1)]
    fun i => (l (2 * i) 0).1 - (l (2 * i + 1) 0).1 + if (o i).val < cap i then 1 else 0
theorem keyTestC_eq (r : Row) (c : ℕ → MoulinMajority.Num Fp) (x : ℕ → Fp) :
    keyTestC r c x = reveal 2 [] (fun i => x i + (c i).val) >>= keyTestRest r c := rfl

theorem results_spec (h : Is c m) (f : m.Fine pts) (bounds : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))}
    (hK : ∀ ys, m.SegsAt ys (segsOf bounds) (K ys)) (w : m.SegsFree (segsOf bounds))
    (hl : (segsOf bounds).map (·.length) = List.replicate 6 1) (pv : ℕ → Ys → ℕ → Fp) (fit : m.Fits 6)
    (hq : m.count + 6 < 2 ^ 31 ∧ m.products < 2 ^ 32) :
    key.results c bounds ⦃ s c' => ∃ m', Went pts c m c' m' 6 ∧ Places s (m.count, m.count + 6) ∧ m'.count = m.count + 6 ∧
      m'.products = m.products ∧
      m'.taken = m.taken ∧ ∀ ys, Steps pts ys m m' [all 6 fun i => goodThen (pv i ys) (resultOf (K ys) i)]
        [all 6 fun i => goodAfter (pv i ys) (below 1 (after (m.count + i) ys))] ⦄ := by
  let r (u : ℕ) := (((segsOf bounds).getD u []).headD 0).1
  unfold key.results
  step with results_loop_spec bounds hl as ⟨v, hv⟩
  have hv : (alloc.vec.Vec.deref v).val.map (·.val) = (List.range 6).map r := by rw [Circ.deref_val]; exact hv
  step with list_spec h (alloc.vec.Vec.deref v) (by rw [hv]; show m.lists.length + _ < _; simpa using fit.2) as ⟨w1, c1, is1, w1v, ex1⟩
  rw [hv] at is1 w1v
  have a := list_adds f ((List.range 6).map r)
  have has := list_has (m := m) (l := (List.range 6).map r) (n := 6) (f := fun ys k => resultOf (K ys) k) (by simp)
    fun i hi => by
      rw [show ((List.range 6).map r).getD i 0 = r i by simp [hi]]
      exact ⟨((hK 0).result (single6 hl hi)).1, fun ys => ((hK ys).result (single6 hl hi)).2⟩
  have rd := list_ready (m := m) (l := (List.range 6).map r) fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    exact w.result (single6 hl (List.mem_range.1 hk))
  step with show_spec is1 w1v ⟨(none_ready _).1, (none_ready _).1, has.made, (none_ready _).2, (none_ready _).2, rd⟩
    ⟨by show m.count + 6 < _; omega, by show m.products + 0 < _; omega⟩ as ⟨pl, c2, is2, hp, ex2⟩
  obtain ⟨g, f2, e2, bd⟩ := shows_calls a.fine has
  have bd (ys) := (a.boards f ys).trans (bd ys)
  refine ⟨_, ⟨is2, ex1.trans ex2, (a.grows.trans g).mono (by simp), f2⟩, ?_, (bd 0).count.trans (by simp [lanesOf]),
    by simp [shows, claim, Prog.list, Prog.products, Function.comp_def], ?_,
    fun ys => goods_steps (bd ys) fun i => pv i ys⟩
  · rw [e2] at hp; simpa [Prog.list, Prog.count] using hp
  · simp [shows, claim, Prog.list]

def testBound (ov : ℕ → Fp) (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (ov (n / 2)).val + 1 else (ov (n / 2) - (cap (n / 2) : Fp)).val
def testSegs (e : ℕ → Fp) (a : ℕ → ℕ) (pv : ℕ → Ys → ℕ → Fp) (ov : ℕ → Fp) (cap : ℕ → ℕ) (ys : Ys) (n : ℕ) :
    List (List (Fp × Fp)) :=
  (List.range n).map fun j => (candNum e (a (j / 2)) (pv (a (j / 2)) ys)).segments (testBound ov cap j)

theorem hcast_small' {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)

theorem testSegs_succ (e : ℕ → Fp) (a : ℕ → ℕ) (pv : ℕ → Ys → ℕ → Fp) (ov : ℕ → Fp) (cap : ℕ → ℕ) (ys : Ys) (k : ℕ) :
    testSegs e a pv ov cap ys (2 * (k + 1)) = testSegs e a pv ov cap ys (2 * k) ++
      [(candNum e (a k) (pv (a k) ys)).segments ((ov k).val + 1),
       (candNum e (a k) (pv (a k) ys)).segments (ov k - (cap k : Fp)).val] := by
  have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have d0 : 2 * k / 2 = k := by omega
  have d1 : (2 * k + 1) / 2 = k := by omega
  have m0 : 2 * k % 2 = 0 := by omega
  have m1 : (2 * k + 1) % 2 = 1 := by omega
  rw [testSegs, testSegs, e1, List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
  simp [testBound, d0, d1, m0, m1]

theorem pushes_spec (h : Is c m) (f : m.Fine pts) {x : key.Fourth} {e : ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp}
    (hx : FourthAt m x e pv) (hw : ∀ w, m.wait w = false) (a : Array Usize 2#usize) (ha : ∀ i < 2, (a.val[i]!).val < 6)
    (o : Slice field.Fp) (ov : ℕ → Fp) (ho : Fps o.val 2 ov) (cls : params.Params) (row : Row)
    (hcap : (cls.caps.val[0]!).val = row.cap0 ∧ (cls.caps.val[1]!).val = row.cap1 ∧ row.cap0 < P ∧ row.cap1 < P)
    (fit : m.Fits 176) :
    key.pushes c x a o cls ⦃ z => ∃ m', Added pts c m z.2 m' 176 ∧
      (∀ ys, m'.SegsAt ys (segsOf z.1) (testSegs e (fun i => (a.val[i]!).val) pv ov
        (fun i => if i = 0 then row.cap0 else row.cap1) ys 4)) ∧ m'.SegsFree (segsOf z.1) ⦄ := by
  unfold key.pushes key.pushes_loop
  step as ⟨t0, ht0⟩
  have lc : x.candidates.val.length = 6 := hx.cands
  have lp : x.paired.val.length = 6 := hx.pairs
  have la : a.val.length = 2 := a.property
  have lo : o.val.length = 2 := ho.1
  have lk : cls.caps.val.length = 2 := cls.caps.property
  refine span_loop _ (fun k (s : program.Program × circuit.Comparisons) => ∃ m', Added pts c m s.1 m' (88 * k) ∧
      (∀ ys, m'.SegsAt ys (segsOf s.2) (testSegs e (fun i => (a.val[i]!).val) pv ov
        (fun i => if i = 0 then row.cap0 else row.cap1) ys (2 * k))) ∧ m'.SegsFree (segsOf s.2) ∧
      (segsOf s.2).length = 2 * k) _ _ _ _ (by simp)
    ⟨m, Added.refl h f 0, fun ys => by simp [ht0, testSegs, SegsAt], by simp [ht0, SegsFree], by simp [ht0]⟩ ?_ ?_
  · rintro i it it' ⟨c1, t1⟩ _ hi q ⟨m1, ad, sg, sf, sl⟩
    have hi : i.val < 2 := hi
    unfold key.pushes_loop.body
    simp only [q, bind_tc_ok]
    step as ⟨ci, hci⟩
    have hci' : ci = a.val[i.val]! := by rw [hci, getElem!_pos a.val i.val (by omega)]
    have hc6 : ci.val < 6 := hci' ▸ ha i.val hi
    step as ⟨w, hw'⟩
    step as ⟨w1, hw1⟩
    step as ⟨fo, hfo⟩
    have fo1 : Fp1 fo (ov i.val) := by rw [hfo, ← getElem!_pos o.val i.val (by omega)]; exact ho.2 i.val hi
    step as ⟨v0, hv0⟩
    have lt0 : v0.val < P := hv0 ▸ fo1.1
    have pm : P + 1 < 4 ^ 22 := by norm_num [P]
    step as ⟨k1, hk1⟩
    obtain ⟨hc, -, hp, hpl⟩ := hx.each ci.val hc6
    rw [getElem!_pos _ _ (by omega), ← hw'] at hc
    rw [getElem!_pos _ _ (by omega), ← hw1] at hp hpl
    have rp : ¬ m.Waits (wv w1) := fun ⟨_, _, e'⟩ => by rw [hw] at e'; cases e'
    have g1 := ad.adds.grows
    step with push_spec ad.is ad.adds.fine t1 k1 (hc.isW c1) (isW_plain c1 rfl hpl) (hc.grows g1).has (hc.grows g1).ready
      (hp.grows g1) (hp.ready g1 rp) (by norm_num) (by rw [hk1]; omega)
      (Fits.after (n := 88 * i.val) (fit.mono (by omega)) g1) (by rw [sl]; omega)
      as ⟨j1, t2, c2, m2, l2, ad2, hj1, e2, len2, fr2, sg2⟩
    step as ⟨w2, hw2⟩
    step as ⟨w3, hw3⟩
    step as ⟨f1, hf1⟩
    step as ⟨i3, hi3⟩
    have cap3 : i3.val = (if i.val = 0 then row.cap0 else row.cap1) := by
      rw [hi3]; rcases (by omega : i.val = 0 ∨ i.val = 1) with e0 | e0 <;> simp [e0, ← hcap.1, ← hcap.2.1, getElem!_pos, lk]
    have capP : i3.val < P := by rw [cap3]; split <;> omega
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = i3.val := by rw [hi4]; exact hcast_small' i3 (by have h62 : P < 2 ^ 62 := (by norm_num [P]); omega)
    step with from_i64_spec as ⟨f2, hf2⟩
    have f11 : Fp1 f1 (ov i.val) := by rw [hf1, ← hfo]; exact fo1
    step with sub_spec f1 f2 _ _ f11 hf2 as ⟨f3, hf3⟩
    step as ⟨i5, hi5⟩
    have lt5 : i5.val < P := hi5 ▸ hf3.1
    have g2 := ad2.adds.grows
    rw [← hw'] at hw2
    rw [← hw1] at hw3
    subst hw2 hw3 hi5
    step with push_spec ad2.is ad2.adds.fine t2 i5 (hc.isW c2) (isW_plain c2 rfl hpl) ((hc.grows g1).grows g2).has
      ((hc.grows g1).grows g2).ready ((hp.grows g1).grows g2) ((hp.ready g1 rp) |> fun r => (hp.grows g1).ready g2 r)
      (by norm_num) (by omega) (Fits.after (n := 88 * i.val + 2 * 22) (fit.mono (by omega)) (g1.trans g2))
      (by rw [e2, List.length_append, sl]; simp; omega)
      as ⟨j2, t3, c3, m3, l3, ad3, hj2, e3, len3, fr3, sg3⟩
    have g3 := ad3.adds.grows
    refine ⟨_, rfl, m3, ((ad.trans ad2).trans ad3).mono (by omega), fun ys => ?_, ?_, ?_⟩
    · rw [e3, e2, show 2 * (i.val + 1) = 2 * (i.val + 1) from rfl, testSegs_succ, List.append_assoc]
      have k1v : k1.val = (ov i.val).val + 1 := by rw [hk1, hv0, fo1.val]
      refine List.rel_append (((sg ys).grows g2).grows g3) (List.Forall₂.cons (by simpa [candNum, ← hci', k1v] using (sg2 ys).grows g3) (List.Forall₂.cons ?_ .nil))
      have v5 : i5.val = (ov i.val - ((if i.val = 0 then row.cap0 else row.cap1 : ℕ) : Fp)).val := by
        rw [hf3.val, hi4', cap3]; push_cast; rfl
      simpa [candNum, ← hci', hk1, hv0, fo1.val, v5] using sg3 ys
    · intro l hl
      rw [e3, e2] at hl
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with (hl | rfl) | rfl
      · exact ((sf l hl).grows g2).grows g3
      · exact fr2.grows g3
      · exact fr3
    · rw [e3, e2]; simp [sl]; omega
  · rintro it it' ⟨c1, t1⟩ q hs
    unfold key.pushes_loop.body
    simp only [q, bind_tc_ok]
    obtain ⟨m1, ad, sg, sf, -⟩ := hs
    exact (spec_ok _).2 ⟨_, rfl, m1, ad, sg, sf⟩

end Refine.MoulinMajorityFull.Key
