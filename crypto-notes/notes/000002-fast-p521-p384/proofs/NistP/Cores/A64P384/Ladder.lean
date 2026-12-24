import NistP.Cores.A64P384.Recode
import NistP.Cores.A64P384.Follow
import NistP.Cores.P384Adx.Half
import NistP.Cores.Portable.Lag
import NistP.Models.Portable.Mul
/-!
# [k] P: from the stages to the model of the portable design

The state is `[X, N, Z, K, E]` with the tangent's numerator `K N + E` (`Portable/Lag.lean`); y-coordinates of the table carry the offset `H`.
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.A64P384
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Arith.Glue NistP.Formulas NistP.Cores.P384Adx NistP.Portable NistP.Models.Portable

/-- The last doubling of a window and the addition: inputs `X N Z K E x v`. -/
def addChain : Chain :=
  ⟨7, [(lastP false, [.var 0, .var 1, .var 2, .var 3, .var 4]),
       (addP true, [.var 7, .var 8, .var 9, .var 5, .sub (.var 6) (.const H), .const oneHalf])],
    [.var 10, .var 11, .var 12, .var 13, .var 14]⟩

theorem addChain_eval {R : Type} [CommRing R] (X N Z K E x v : R) : addChain.eval [X, N, Z, K, E, x, v] =
    (addP true).eval ((lastP false).eval [X, N, Z, K, E] ++ [x, v - ((H : Int) : R)] ++ [((oneHalf : Int) : R)]) := by
  obtain ⟨a, b, c, e⟩ : ∃ a b c, (lastP false).eval [X, N, Z, K, E] = [a, b, c] := ⟨_, _, _, rfl⟩
  obtain ⟨p, q, r, s, t, e'⟩ : ∃ p q r s t, (addP true).eval [a, b, c, x, v - ((H : Int) : R), ((oneHalf : Int) : R)] = [p, q, r, s, t] := ⟨_, _, _, _, _, rfl⟩
  simp only [addChain, Chain.eval, Chain.run, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero, e, List.cons_append, List.nil_append, e']

/-- Inputs `F x v`, results `X N L`. -/
def startChain : Chain := ⟨3, [(ladder_start_1m1s.prog, [.var 1, .var 0])], [.var 1, .sub (.var 2) (.const H), .var 3]⟩

/-- Inputs `X N Z F`. -/
def endChain : Chain := ⟨4, [(ladder_end_1m.prog, [.var 1, .var 2, .var 3, .const oneHalf])], [.var 0, .var 4, .var 5]⟩

/-! ## The table -/

def tableIn : Side := { words := [], sums := [tight 0, tight 6], elems := [limbs 64 0 6, limbs 64 6 6] }

def tableOut : Side := { words := [], sums := points 0 32 ++ [tight 384], elems := (List.range 65).map fun j => limbs 64 (6 * j) 6 }

def unshift (l : List Fp) : List Fp := l.mapIdx fun i v => if i % 2 = 1 then v - H else v

def Tabulates (a b : List Fp) : Prop := odd_multiples_63.prog.eval [a.getD 0 0, a.getD 1 0, (oneHalf : Fp)] = unshift b

/-- Hints (not trusted): a line that is not linear is taken for an element of the same value at a sample point. -/
def valueHints {m : Nat} (d : Defs m) (q : Slp) (ins outs : List Net.Lin) : EquivHints := Id.run do
  let v := sample d
  let mut env := ins.map d.lin
  let mut hs := #[]
  for e in q.lines do
    let p : FPoly m := e.eval env
    let x := valueAt m v p.t
    let h : Option EquivHint := if FPoly.linear p.t then none else do
      let k ← v.findIdx? fun y => y == x || y + x == m
      let r : FPoly m := d.lin ⟨[(k, if v[k]! == x then 1 else -1)], 0⟩
      pure ⟨r.t, ← EquivFind.expansions m 0 d.defs none (p - r).t []⟩
    env := env ++ [⟨(h.map (·.form)).getD p.t⟩]
    hs := hs.push h
  return ⟨[], hs.toList, sameHints d (q.outs.map fun i => env.getD i ((0 : Int) : FPoly m)) (outs.map d.lin)⟩

def tableOk (rs : List Routine) (steps : List FStep) (res : List Net.Lin) : Bool :=
  let d := defsOf params384.p (chains rs) 2 steps
  let ins : List Net.Lin := [.var 0, .var 1, ⟨[], oneHalf⟩]
  let outs := res.mapIdx fun i l => if i % 2 = 1 then ⟨l.terms, l.c - H⟩ else l
  Isa.foundOk (fun _ => valueHints d odd_multiples_63.prog ins outs) (runs d odd_multiples_63.prog ins outs)

theorem tableOk_sound {rs steps res} (h : tableOk rs steps res = true) {a b : List Fp} (ha : a.length = 2)
    (r : Rel (withPick (Computes rs)) steps res a b) : Tabulates a b := by
  obtain ⟨v, h1, h2, h3⟩ := r
  unfold tableOk at h
  dsimp only at h
  obtain ⟨hs, h⟩ := Isa.foundOk_elim h
  have := runs_sound p_pos (defsOf_ok p_pos (chains_computes rs) 2 h2) h
  rw [ha] at h1
  subst h1 h3
  refine Eq.trans ?_ (this.trans ?_)
  · simp [Net.Lin.eval, linSum, Net.Lin.var, List.range_succ]
  · apply List.ext_getElem <;> simp only [unshift, List.length_map, List.length_mapIdx, List.getElem_map, List.getElem_mapIdx, implies_true]
    intro i _ _
    split
    · simp only [Net.Lin.eval]; push_cast; ring
    · rfl

/-! ## A window -/

def Window (a b : List Fp) : Prop :=
  ∀ t, Stands (a.take 5) t → Stands b (window (oneHalf : Fp) t [a.getD 5 0, a.getD 6 0 - H])

def WindowStages (seven : Bool) : Nat → List Fp → List Fp → Prop
  | 0 => fun a b => b = (dblP seven).chain.eval a
  | _ => fun a b => b = addChain.eval a

def five (n : Nat) : List Net.Lin := (List.range 5).map fun i => .var (n + i)

def windowSteps : List FStep :=
  [⟨0, five 0, 7, 5⟩, ⟨0, five 7, 12, 5⟩, ⟨0, five 12, 17, 5⟩, ⟨0, five 17, 22, 5⟩, ⟨0, five 22, 27, 5⟩,
   ⟨1, five 27 ++ [.var 5, .var 6], 32, 5⟩]

theorem five_eval (v : Nat → Fp) (n : Nat) : (five n).map (·.eval v) = (List.range' n 5).map v := by
  simp [five, List.range_succ, List.range'_succ, Nat.add_assoc]

theorem window_of {seven : Bool} {a b : List Fp} (ha : a.length = 7)
    (r : Rel (withPick (WindowStages seven)) windowSteps (five 32) a b) : Window a b := by
  obtain ⟨v, h1, h2, h3⟩ := r
  have step {x : FStep} (hx : x ∈ windowSteps) (hi : x.id < 2 ^ 20) :
      WindowStages seven x.id (x.args.map (·.eval v)) ((List.range' x.base x.n).map v) := by
    have := h2 x hx
    rwa [FStep.Holds, withPick, ite_eq_left hi] at this
  have dbl (n k : Nat) (hx : (⟨0, five n, k, 5⟩ : FStep) ∈ windowSteps) :
      (List.range' k 5).map v = (dblP seven).eval ((List.range' n 5).map v) := by
    have := step hx (show 0 < _ by decide)
    rwa [WindowStages, five_eval, Slp.chain_eval _ _ (by simp [dblP])] at this
  intro t ht
  rw [ha] at h1
  subst h1
  have h0 : Stands ((List.range' 0 5).map v) t := ht
  have s5 := h0.iter (seven := seven) 5
  rw [show (dblP seven).eval^[5] ((List.range' 0 5).map v) = (List.range' 27 5).map v by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [← dbl 0 7 (by simp [windowSteps]), ← dbl 7 12 (by simp [windowSteps]), ← dbl 12 17 (by simp [windowSteps]),
      ← dbl 17 22 (by simp [windowSteps]), ← dbl 22 27 (by simp [windowSteps])]] at s5
  have e : (List.range' 32 5).map v = addChain.eval [v 27, v 28, v 29, v 30, v 31, v 5, v 6] := by
    have := step (x := ⟨1, five 27 ++ [.var 5, .var 6], 32, 5⟩) (by simp [windowSteps]) (by decide)
    simp only [WindowStages, List.map_append, five_eval, List.map, Net.Lin.eval_var] at this
    exact this
  rw [h3, five_eval, e, window, ← s5.last (seven := false), addChain_eval, Int.cast_natCast]
  exact Stands.add (l := (lastP false).eval [v 27, v 28, v 29, v 30, v 31] ++ [v 5, v 6 - H] ++ [(oneHalf : Fp)]) rfl

/-! ## The whole function -/

def Stages : Nat → List Fp → List Fp → Prop
  | 0 => Tabulates
  | 1 => Recodes (recode params384.n)
  | 2 => Selects
  | 3 => fun a b => b = startChain.eval a
  | 4 => Window
  | _ => fun a b => b = endChain.eval a

def stateAt : Nat → List Net.Lin
  | 0 => [.var 198, .var 199, ⟨[], 1⟩, ⟨[], 0⟩, .var 200]
  | j + 1 => five (201 + 5 * j)

def windowStep (j : Nat) : FStep := ⟨4, stateAt j ++ [.var (72 + 2 * j), .var (73 + 2 * j)], 201 + 5 * j, 5⟩

/-- The scalar and the point are the elements 0, 1, 2. -/
def coreSteps : List FStep :=
  [⟨0, [.var 1, .var 2], 3, 65⟩, ⟨1, [.var 0], 68, 2⟩, ⟨2, .var 68 :: .var 69 :: (List.range 64).map fun i => .var (3 + i), 70, 128⟩,
   ⟨3, [.var 67, .var 70, .var 71], 198, 3⟩] ++ (List.range 63).map windowStep ++
  [⟨5, [.var 511, .var 512, .var 513, .var 67], 516, 3⟩]

def coreRes : List Net.Lin := [.var 516, .var 517, .var 518]

theorem getD_range' (v : Nat → Fp) {b n i : Nat} (h : i < n) : ((List.range' b n).map v).getD i 0 = v (b + i) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem flip_eq (w : Nat) (m : Bool) : flipOf w m 63 = (decide (w < 32) ^^ flipStart 63 m) ∧
    ∀ j < 63, flipOf w m (62 - j) = (decide (w < 32) ^^ flipAt (flipStart 63 m) j) := by
  refine ⟨by cases m <;> simp [flipOf, flipStart], fun j hj => ?_⟩
  rw [flipAt_eq, flipOf, show decide ((62 - j) % 2 = 0 ∨ 62 - j = 63) = !decide (j % 2 = 1) from by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega]
  cases m <;> cases decide (w < 32) <;> cases decide (j % 2 = 1) <;> rfl

theorem core_ladder {a b : List Fp} (ha : a.length = 3) (r : Rel (withPick Stages) coreSteps coreRes a b) :
    b = coreMul params384.n 63 (oneHalf : Fp) (a.getD 0 0).val (a.getD 1 0) (a.getD 2 0) := by
  obtain ⟨v, h1, h2, h3⟩ := r
  have step {x : FStep} (hx : x ∈ coreSteps) (hi : x.id < 2 ^ 20) :
      Stages x.id (x.args.map (·.eval v)) ((List.range' x.base x.n).map v) := by
    have := h2 x hx
    rwa [FStep.Holds, withPick, ite_eq_left hi] at this
  rw [ha] at h1
  subst h1
  change _ = ladder _ (odd_multiples_63.prog.eval [v 1, v 2, _]) 63 (recode _ (v 0).val).1 (recode _ (v 0).val).2
  have s0 : Tabulates [(Net.Lin.var 1).eval v, (Net.Lin.var 2).eval v] ((List.range' 3 65).map v) :=
    step (x := ⟨0, [.var 1, .var 2], 3, 65⟩) (by simp [coreSteps]) (by decide)
  have s1 : Recodes (recode params384.n) [(Net.Lin.var 0).eval v] [v 68, v 69] := step (x := ⟨1, [.var 0], 68, 2⟩) (by simp [coreSteps]) (by decide)
  have s2 := step (x := ⟨2, .var 68 :: .var 69 :: (List.range 64).map fun i => .var (3 + i), 70, 128⟩) (by simp [coreSteps]) (by decide)
  have s3 := step (x := ⟨3, [.var 67, .var 70, .var 71], 198, 3⟩) (by simp [coreSteps]) (by decide)
  have s4 (j : Nat) (hj : j < 63) := step (x := windowStep j) (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))) (show 4 < _ by decide)
  have s5 := step (x := ⟨5, [.var 511, .var 512, .var 513, .var 67], 516, 3⟩) (by simp [coreSteps]) (by decide)
  simp only [Net.Lin.eval_var] at s0 s1
  rw [show odd_multiples_63.prog.eval [v 1, v 2, _] = _ from s0]
  generalize hT : unshift ((List.range' 3 65).map v) = T
  have eT (i : Nat) (hi : i < 65) : T.getD i 0 = if i % 2 = 1 then v (3 + i) - H else v (3 + i) := by
    simp [← hT, unshift, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hi]
  obtain ⟨k1, k2⟩ := s1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at k1 k2
  generalize recode params384.n (v 0).val = q at k1 k2
  have rows (i : Nat) (hi : i < 64) (f : Bool) (hf : flipOf (bits (halved 384 q.1) i) q.2 i = (decide (bits (halved 384 q.1) i < 32) ^^ f)) :
      entry T f (bits (halved 384 q.1) i) = [v (70 + 2 * (63 - i)), v (71 + 2 * (63 - i)) - H] := by
    have h := s2 i hi q.2 (by simpa using k2)
    have hp : place (bits (halved 384 q.1) i) < 32 := by
      have := bits_lt (halved 384 q.1) i
      unfold place; split <;> omega
    have g (j : Nat) (hj : j < 64) : ((Net.Lin.var 68 :: .var 69 :: (List.range 64).map fun i => Net.Lin.var (3 + i)).map (Net.Lin.eval v)).getD (2 + j) 0
        = v (3 + j) := by
      simp [List.getD_eq_getElem?_getD, Nat.add_comm 2 j, List.getElem?_range hj]
    have k : (((Net.Lin.var 68 :: .var 69 :: (List.range 64).map fun i => Net.Lin.var (3 + i)).map (Net.Lin.eval v)).getD 0 0).val
        = halved 384 q.1 := by simpa using k1
    simp only [k] at h
    change _ = List.getD _ (2 + 2 * place (bits (halved 384 q.1) i)) 0 ∧ _ = if flipOf (bits (halved 384 q.1) i) q.2 i then
      -(List.getD _ (3 + 2 * place (bits (halved 384 q.1) i)) 0 - _) else List.getD _ (3 + 2 * place (bits (halved 384 q.1) i)) 0 - _ at h
    rw [getD_range' v (by omega), getD_range' v (by omega), show ∀ j, 3 + 2 * j = 2 + (2 * j + 1) by omega, g _ (by omega),
      g _ (by omega), hf] at h
    rw [entry, eT _ (by omega), eT _ (by omega), ite_eq_right (by omega), ite_eq_left (show (2 * _ + 1) % 2 = 1 by omega), ← h.1, ← h.2,
      show 70 + (2 * (63 - i) + 1) = 71 + 2 * (63 - i) by omega]
  have eF : T.getD 64 0 = v 67 := eT 64 (by decide)
  have inv (j : Nat) (hj : j ≤ 63) : Stands ((stateAt j).map (·.eval v)) (state (oneHalf : Fp) T (halved 384 q.1) 63 (flipStart 63 q.2) j) := by
    induction j with
    | zero =>
      rw [state, rows 63 (by decide) _ (flip_eq _ _).1, eF]
      simp only [Stages, startChain, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval, List.cons_append, List.nil_append,
        ladder_start_1m1s.prog, Slp.eval, Slp.runLines, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd] at s3
      refine ⟨v 198, v 199, 1, 0, v 200, by simp [stateAt, Net.Lin.eval, linSum, Net.Lin.var], ?_⟩
      simp [start, s3, ladder_start_1m1s.prog, Slp.eval, Slp.runLines, Expr.eval]
    | succ j ih =>
      have i1 := ih (by omega)
      have h := s4 j (by omega)
      have l5 : ((stateAt j).map (·.eval v)).length = 5 := i1.length
      simp only [windowStep, Stages, Window, List.map_append] at h
      have h := h _ (by rw [List.take_left' l5]; exact i1)
      have g (k : Nat) (l : List Fp) : ((stateAt j).map (·.eval v) ++ l).getD (5 + k) 0 = l.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l5, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      rw [g 0, g 1] at h
      simp only [List.map, Net.Lin.eval_var, List.getD_cons_zero, List.getD_cons_succ] at h
      rw [state, show 63 - 1 - j = 62 - j by omega, rows _ (by omega) _ ((flip_eq _ _).2 j (by omega)), show 63 - (62 - j) = j + 1 by omega,
        stateAt, five_eval, show 70 + 2 * (j + 1) = 72 + 2 * j by omega, show 71 + 2 * (j + 1) = 73 + 2 * j by omega]
      exact h
  obtain ⟨X, N, Z, K, E, e1, e2⟩ := inv 63 (by decide)
  rw [ladder, show 6 * (63 + 1) = 384 from rfl, e2, eF, h3]
  simp only [stateAt, five_eval, List.range', List.map, List.cons.injEq, Nat.reduceMul, Nat.reduceAdd] at e1
  simp only [Stages, endChain, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval, List.cons_append, List.nil_append,
    ladder_end_1m.prog, Slp.eval, Slp.runLines, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd] at s5
  simp [coreRes, Models.Portable.finish, s5, e1.1, e1.2.1, e1.2.2.1, ladder_end_1m.prog, Slp.eval, Slp.runLines, Expr.eval]

theorem coreMul_of {g : List W → List W}
    (h : Meets params384.p (mulIn params384.p params384.n fmt384) (looseOut 3 fmt384) g (Rel (withPick Stages) coreSteps coreRes)) :
    CoreMul P384 fmt384 g := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  refine ⟨h1, fun P hP => ?_⟩
  have e := core_ladder rfl h2
  have ek : (limbs 64 0 6).val (mulIn params384.p params384.n fmt384).words x = (Shell.wv (Shell.sub x 0 6) : Nat) :=
    limbs_val x (by decide) (by decide)
  have hk := hx.2.1 _ (List.mem_cons_self ..)
  change 1 ≤ (limbs 64 0 6).val (mulIn params384.p params384.n fmt384).words x ∧
    (limbs 64 0 6).val (mulIn params384.p params384.n fmt384).words x ≤ (params384.n : Int) - 1 at hk
  rw [ek] at hk
  have h2 : Shell.wv (Shell.sub x 0 6) < params384.n := by omega
  have ea : (((mulIn params384.p params384.n fmt384).res params384.p x).getD 0 0).val = Shell.wv (Shell.sub x 0 6) := by
    change (((limbs 64 0 6).val (mulIn params384.p params384.n fmt384).words x : Int) : ZMod params384.p).val = _
    rw [ek, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (h2.trans (by decide +kernel))]
  obtain ⟨X, Y, Z, e', r⟩ := coreMul384 two_half hP (k := _) (ea ▸ (by omega)) (ea ▸ h2)
  have k (l : List P384.F) (h : l = [X, Y, Z]) (Q : P384.Point) (r : Rep.jac Q X Y Z) :
      Rep.jac Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) := by subst h; exact r
  exact k _ (e.trans e') _ r

end NistP.Cores.A64P384
