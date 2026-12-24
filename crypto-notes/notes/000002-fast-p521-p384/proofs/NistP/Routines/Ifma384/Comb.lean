import NistP.Routines.Ifma384.CombProg
import NistP.Cores.P384Ifma256Ends.Target
import NistP.Cores.P384Ifma256.Finish
import NistP.Cores.P521Ifma256.BitsSound
import NistP.Cores.P521Ifma256.Join
import NistP.Cert.Field.Bridge
import NistP.Cert.Shell.Tactic
/-! # [k]G on P-384 in four lanes (gen/comb384.go): from the digits to the point -/
namespace NistP.Routines.Ifma384.Comb
open NistP.P384Ifma256 NistP.Sched NistP.OverScript NistP.Word NistP.Models NistP.Cores Isa NistP.Arith
set_option exponentiation.threshold 400

/-- The bits of `k + half` are the signs of the digits of `2 k - n`. -/
def half : ℕ := (2 ^ 384 - 1 - params384.n) / 2

/-- Tooth `t` of entry `q = 32 r + 4 m + j`: row `r`, table `m`, lane `j`. -/
def place (q t : ℕ) : ℕ := 8 * (6 * (q / 4 % 8) + t) + q / 32 + 2 * (q % 4)
def teeth (q : ℕ) : List Sel := (List.range 6).map fun t => .bit (place q t)
/-- The entry is taken with the opposite sign. -/
def turned (q : ℕ) : Bool := (q % 4 != 1) != (q / 32 == 1)

/-- What the six bits `d` select. They are complemented if the entry is turned; then, with the top one clear, it is the negative of the row with the complemented number. -/
def entry (q d : ℕ) : ℤ × ℤ :=
  let e := if turned q then 63 - d else d
  let r := (tables.getD (q / 4 % 8) []).getD (if e < 32 then 31 - e else e - 32) (0, 0)
  (r.1, if e < 32 then -r.2 else r.2)

def pick (q : ℕ) (c : ℤ × ℤ → ℤ) : Item := .pick 0 64 (.var q) ((List.range 64).map fun d => .smul (c (entry q d)) (.const 1))

/-- From the 64 digits to (4 C X, N z, 4 C z), for the results (X, N, z, C) of `chain`: the point is (X / z, N / (4 C)). -/
def flow : Flow :=
  let r := fun i => (chain.outsAt (64 + ·) 192).getD i (.const 0)
  ⟨64, (List.range 64).flatMap (fun q => [pick q (·.1), pick q (·.2)]) ++ chain.itemsAt (64 + ·) 192,
    [.mul (r 0) (.smul 4 (r 3)), .mul (r 1) (r 2), .mul (r 2) (.smul 4 (r 3))]⟩

theorem script : (script% "comb.script").proves params384.p params384.n a b chain (lookFacts (.const 1) comb384.steps 0 0 ++ schedNz comb384)
    [.over (schedReg comb384 comb384.out) (.var 4) (.var 0) (.var 1), .nz (.var 4), .zero (.sub (.var 2) (.sq (.var 4))), .zero (.sub (.smul 2 (.var 3)) (cube (.var 4)))] = true := by
  over_script

theorem chain_correct {Tx Ty : ℕ → ℕ → F} {H : P384.Point} (h0 : H ≠ 0) (hT : TablesAff comb384 H Tx Ty) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) {X N z C : F}
    (e : chain.eval (picks Tx Ty (k + half) comb384.steps) = [X, N, z, C]) : Rep.hom (k • (2 : ℤ) • H) (X * (4 * C)) (N * z) (z * (4 * C)) := by
  revert h0 hT
  refine transfer (M := fun _ _ G => G ≠ 0 → TablesAff comb384 G Tx Ty → Rep.hom (k • (2 : ℤ) • G) _ _ _) (fun ho G hG hT => ?_) H
  obtain ⟨r1, r2⟩ := comb384.certified.sound (T := fun m i => (comb384.tables.getD m default).entry i • G) (ho G hG) rfl (fun _ _ _ _ => rfl) h1 hk
  obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) script (picks Tx Ty (k + half) comb384.steps)
    (by rw [length_picks]; decide +kernel) _ (hT.given (by decide +kernel) (r2 (by simp [comb384.except])))
  simp only [e, All, List.forall_mem_cons, Fact.Holds, schedReg_eval, ev, cube, List.cons_append, List.getD_cons_succ, List.getD_cons_zero, List.nil_append] at key
  obtain ⟨⟨x, y, ha, hx, hn⟩, hz, e1, e2, -⟩ := key
  generalize g.getD 0 0 = f at *
  push_cast at e2
  obtain rfl : z = f ^ 2 := by linear_combination e1
  have c : 4 * C = 2 * f ^ 3 := by linear_combination 2 * e2
  rw [← r1, c]
  exact ⟨x, y, by simpa [sgn, comb384.recoding, Recoding.neg, Recoding.x, Schedule.result, half] using ha,
    mul_ne_zero (pow_ne_zero _ hz) (mul_ne_zero two_ne (pow_ne_zero _ hz)), by rw [hx]; ring, by rw [hn]; ring⟩

def look (q : ℕ) : ℕ × Sel × List Sel :=
  let p := fun t => sel (turned q) (place q t)
  (q / 4 % 8, p 5, [p 0, p 1, p 2, p 3, p 4])

theorem digit (x p0 p1 p2 p3 p4 p5 : ℕ) (fl : Bool) :
    let d := bitsNum x [.bit p0, .bit p1, .bit p2, .bit p3, .bit p4, .bit p5]
    let e := if fl then 63 - d else d
    let s := (sel fl p5).eval x
    d < 64 ∧ s = (!decide (e < 32)) ∧ Sched.index x s [sel fl p0, sel fl p1, sel fl p2, sel fl p3, sel fl p4] = if e < 32 then 31 - e else e - 32 := by
  cases fl <;> simp only [bitsNum, Sched.index, sel, Sel.eval, Bool.false_eq_true, ite_true, ite_false] <;>
    generalize x.testBit p0 = b0, x.testBit p1 = b1, x.testBit p2 = b2, x.testBit p3 = b3, x.testBit p4 = b4,
      x.testBit p5 = b5 <;> revert b0 b1 b2 b3 b4 b5 <;> decide

theorem pick_eval {q d : ℕ} (hd : d < 64) (c) {env : List F} (h : env.getD q 0 = d) : (pick q c).eval ZMod.val env = [(c (entry q d) : F)] := by
  simp only [pick, Item.eval, Expr.eval, Int.cast_zero, h]
  rw [pick_cast (len := 64) (by omega) (by omega)]
  simp [List.getD_eq_getElem?_getD, hd, Expr.eval]

theorem flow_correct {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := flow.eval ZMod.val ((List.range 64).map fun q => (bitsNum (k + half) (teeth q) : F))
    Rep.hom (k • P384.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨H, hH, h2⟩ := exists_halfG
  have key := @chain_correct _ _ H (fun z => P384.G_ne_zero (by rw [← h2, z]; exact zsmul_zero _))
    (holds_of_areCombs (s := {}) (ls := tables) hH (by decide +kernel)) k h1 hk
  generalize k + half = x at key ⊢
  generalize hD : ((List.range 64).map fun q => (bitsNum x (teeth q) : F)) = D
  have hl : D.length = 64 := by simp [← hD]
  have hq : ∀ q < 64, ∀ u, (D ++ u).getD q 0 = (bitsNum x (teeth q) : F) := fun q hq u => by
    rw [getD_prefix _ _ (by omega), ← hD]; simp [List.getD_eq_getElem?_getD, hq]
  obtain ⟨r1, l1⟩ := Flow.run_groups ZMod.val D (fun q => [pick q (·.1), pick q (·.2)]) (fun q => picked (tabX {} tables) (tabY {} tables) x (look q)) 2 64
    (fun _ => rfl) fun q h pre _ => by
      obtain ⟨d1, d2, d3⟩ := digit x (place q 0) (place q 1) (place q 2) (place q 3) (place q 4) (place q 5) (turned q)
      rw [show [Sel.bit (place q 0), .bit (place q 1), .bit (place q 2), .bit (place q 3), .bit (place q 4), .bit (place q 5)] = teeth q from rfl] at d1 d2 d3
      simp only [Flow.run, pick_eval d1 _ (hq q h _), List.append_assoc, picked, picks, look, d3]
      rw [d2]
      simp only [entry, tabX, tabY, Word.Scale.x, Word.Scale.y]
      generalize (if turned q then 63 - bitsNum x (teeth q) else bitsNum x (teeth q)) = e
      by_cases c : e < 32 <;> simp [c]
  rw [← picks_eq _ _ _ 64 look (ss := comb384.steps) (by decide +kernel) (by decide +kernel)] at r1 l1
  generalize picks (tabX {} tables) (tabY {} tables) x comb384.steps = pk at r1 l1 key
  obtain ⟨t, r2, -, o2⟩ := Chain.run_itemsAt ZMod.val (c := chain) (ρ := (64 + ·)) (env := D ++ pk) (x := pk) (base := 192)
    (by simp [hl, l1]) l1 fun i hi => ⟨by have : i < 128 := hi; simp [hl, l1]; omega, by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl]⟩
  simp only [flow, Flow.eval, Flow.run_append, r1, r2, List.map_cons, List.map_nil, Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
  simp only [Int.cast_ofNat]
  exact h2 ▸ key o2.symm

/-- The words of `k + half`. -/
def addFn : Fn :=
  ⟨6, [.op .add (.n 0) (.c 0x8989f34a999d6b46) (.c 0), .op (.carry 64) (.n 0) (.c 0x8989f34a999d6b46) (.c 0),
    .op .adc (.n 1) (.c 0x53f2f926dba7ac42) (.n 7), .op (.carry 64) (.n 1) (.c 0x53f2f926dba7ac42) (.n 7),
    .op .adc (.n 2) (.c 0x1c4e593f05e46910) (.n 9), .op (.carry 64) (.n 2) (.c 0x1c4e593f05e46910) (.n 9),
    .op .adc (.n 3) (.c 0) (.n 11), .op (.carry 64) (.n 3) (.c 0) (.n 11), .op .adc (.n 4) (.c 0) (.n 13), .op (.carry 64) (.n 4) (.c 0) (.n 13),
    .op .adc (.n 5) (.c 0) (.n 15)], [.n 6, .n 8, .n 10, .n 12, .n 14, .n 16]⟩

open Shell in
theorem addFn_num (F : Calls) (x : List W) (h : (baseIn params384.n fmt384).InRange x) :
    wordsNat (addFn.eval F x) = (((baseIn params384.n fmt384).res params384.p x).getD 0 0).val + half := by
  have hk := (sum_runs [(64, 0, 6, ⟨1, params384.n - 1⟩)] (by decide +kernel)).1 h.2.1 _ (List.mem_singleton_self _)
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel)]
  obtain ⟨σ, hs, hin, ho, -⟩ := Fn.intro F addFn x (by decide +kernel)
  simp only [List.map, List.getD_cons_zero] at hk ⊢
  rw [hin.part 0 6 (by decide)] at hk ⊢
  have lt : wv (seg σ 0 6) < params384.n := by unfold wv; simp only [Nat.zero_add] at hk; omega
  change _ = ZMod.val ((wv (seg σ 0 6) : Nat) : ZMod params384.p) + _
  rw [ZMod.val_cast_of_lt (lt.trans (by decide +kernel)), ho]
  clear hk hin ho h
  simp only [addFn, half, params384, List.map, Atom.eval, wordsNat] at *
  fn_nat
  simp only [val, seg, Nat.reduceAdd, Nat.reducePow] at lt ⊢
  lia

/-- The element that holds digit `q`; element 0 is the scalar. -/
def inputs (specs : List (List Sel)) : List ℕ := (List.range 64).map fun q => 1 + specs.idxOf (teeth q)

theorem slp_flow {m : ℕ} (s : Slp) (x : List (ZMod m)) (h : x.length = s.nIn) : s.flow.eval ZMod.val x = s.eval x := by
  have e : ((List.range s.nIn).map Expr.var).map (·.eval x) = x := List.ext_getElem (by simp [h]) fun i _ hi => by simp [Expr.eval, hi]
  have l : (s.eval x).length = s.outs.length := by simp [Slp.eval]
  simp only [Slp.flow, Flow.eval, Flow.run, Item.eval, e]
  exact List.ext_getElem (by simp [l]) fun i _ hi => by simp [Expr.eval, ← h, List.getElem?_append_right, hi]

/-- Stage `i` is program `i`; the digits come last. -/
def rel (specs : List (List Sel)) (progs : List Slp) : ℕ → List (ZMod params384.p) → List (ZMod params384.p) → Prop :=
  Flow.rel _ (progs.map Slp.flow) fun _ a b => b = specs.map fun l => (bitsNum ((a.getD 0 0).val + half) l : ZMod params384.p)

theorem stages_meet {G : Calls} {specs d} {l : List (Glue.Stage × Slp)} (hd : Meets params384.p d.i d.o (d.src.fn G) fun a b => b = specs.map fun l => (bitsNum ((a.getD 0 0).val + half) l : ZMod params384.p))
    (hl : ∀ e ∈ l, Runs G params384.p e) (hn : ∀ e ∈ l, e.1.i.elems.length = e.2.nIn) (id : ℕ) (g : Glue.Stage) (h : (l.map (·.1) ++ [d])[id]? = some g) :
    Meets params384.p g.i g.o (g.src.fn G) (rel specs (l.map (·.2)) id) := by
  unfold rel Flow.rel
  rcases e : l[id]? with _ | a
  · have := List.getElem?_eq_none_iff.1 e
    rw [List.getElem?_append_right (by simpa), List.getElem?_singleton] at h
    split at h <;> cases h
    simpa [e] using hd
  · rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 e).1), List.getElem?_map, e] at h
    cases h
    have m := List.mem_of_getElem? e
    intro x hx
    refine ⟨(hl a m x hx).1, ?_⟩
    simp only [List.getElem?_map, e, Option.map_some]
    rw [(hl a m x hx).2, slp_flow _ _ (by rw [Side.length_res, hn a m])]

open NistP.Arith.Net in
theorem base_of {specs progs steps res} {g : List W → List W}
    (net : Meets params384.p (baseIn params384.n fmt384) (looseOut 3 fmt384) g (Rel (Glue.withPick (rel specs progs)) steps res))
    (first : (⟨progs.length, [.var 0], 1, specs.length⟩ : FStep) ∈ steps) (few : progs.length < 2 ^ 20) (all : ∀ q < 64, teeth q ∈ specs)
    (found : Flow.found params384.p 100000 (progs.map Slp.flow) steps flow ((inputs specs).map .var) res = true) : Shell.P384.CoreBaseHom g :=
  Shell.P384.coreBaseHom fun x hx => by
  obtain ⟨h1, v, ha, hs, hb⟩ := net x hx
  refine ⟨h1, ?_⟩
  obtain ⟨k1, k2⟩ := Flow.scalar_range (p := params384.p) (by decide +kernel) hx rfl (List.mem_singleton.2 rfl)
  have h0 : ((baseIn params384.n fmt384).res params384.p x).getD 0 0 = v 0 := by rw [ha, Side.length_res]; rfl
  have hd : (List.range' 1 specs.length).map v = specs.map fun l => (bitsNum ((v 0).val + half) l : ZMod params384.p) := by
    have := hs _ first
    rw [FStep.Holds, Glue.withPick, if_pos few, rel, Flow.rel, List.getElem?_eq_none (by simp)] at this
    simpa using this
  have hr := Flow.found_sound found Flow.rel_flow hs
  rw [Flow.map_var, ← hb, inputs, List.map_map, List.map_congr_left (f := v ∘ _) (g := fun q => (bitsNum ((v 0).val + half) (teeth q) : ZMod params384.p)) fun q hq => by
    have i := List.idxOf_lt_length_of_mem (all q (List.mem_range.1 hq))
    simpa [i] using congrArg (·[specs.idxOf (teeth q)]?) hd] at hr
  rw [← h0] at hr
  exact hr ▸ flow_correct k1 k2

end NistP.Routines.Ifma384.Comb
