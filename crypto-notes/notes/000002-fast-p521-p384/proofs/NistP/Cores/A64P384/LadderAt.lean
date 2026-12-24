import NistP.Cores.A64P384.Ladder
import NistP.Models.Portable.MulAt
import NistP.Cores.Common.Scaled
/-! # [k] P for a point in Jacobian coordinates: the table takes its scale into the frame -/
set_option exponentiation.threshold 800
namespace NistP.Cores.A64P384.At
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Arith.Glue NistP.Formulas NistP.Cores.P384Adx NistP.Portable NistP.Models.Portable

def tableIn : Side := { words := [], sums := [tight 0, tight 6, tight 12], elems := [limbs 64 0 6, limbs 64 6 6, limbs 64 12 6] }

def Tabulates (a b : List Fp) : Prop := odd_multiples_63_jac.prog.eval [a.getD 0 0, a.getD 1 0, a.getD 2 0, (oneHalf : Fp)] = unshift b

def tableOk (rs : List Routine) (steps : List FStep) (res : List Net.Lin) : Bool :=
  let d := defsOf params384.p (chains rs) 3 steps
  let ins : List Net.Lin := [.var 0, .var 1, .var 2, ⟨[], oneHalf⟩]
  let outs := res.mapIdx fun i l => if i % 2 = 1 then ⟨l.terms, l.c - H⟩ else l
  Isa.foundOk (fun _ => valueHints d odd_multiples_63_jac.prog ins outs) (runs d odd_multiples_63_jac.prog ins outs)

theorem tableOk_sound {rs steps res} (h : tableOk rs steps res = true) {a b : List Fp} (ha : a.length = 3)
    (r : Rel (withPick (Computes rs)) steps res a b) : Tabulates a b := by
  obtain ⟨v, h1, h2, h3⟩ := r
  unfold tableOk at h
  dsimp only at h
  obtain ⟨hs, h⟩ := Isa.foundOk_elim h
  have := runs_sound p_pos (defsOf_ok p_pos (chains_computes rs) 3 h2) h
  rw [ha] at h1
  subst h1 h3
  refine Eq.trans ?_ (this.trans ?_)
  · simp [Net.Lin.eval, linSum, Net.Lin.var, List.range_succ]
  · apply List.ext_getElem <;> simp only [unshift, List.length_map, List.length_mapIdx, List.getElem_map, List.getElem_mapIdx, implies_true]
    intro i _ _
    split
    · simp only [Net.Lin.eval]; push_cast; ring
    · rfl

def Stages : Nat → List Fp → List Fp → Prop
  | 0 => Tabulates
  | 1 => Recodes (recode params384.n)
  | 2 => Selects
  | 3 => fun a b => b = startChain.eval a
  | 4 => Window
  | _ => fun a b => b = endChain.eval a

def stateAt : Nat → List Net.Lin
  | 0 => [.var 199, .var 200, ⟨[], 1⟩, ⟨[], 0⟩, .var 201]
  | j + 1 => five (202 + 5 * j)

def windowStep (j : Nat) : FStep := ⟨4, stateAt j ++ [.var (73 + 2 * j), .var (74 + 2 * j)], 202 + 5 * j, 5⟩

/-- The scalar and the point are the elements 0 to 3. -/
def coreSteps : List FStep :=
  [⟨0, [.var 1, .var 2, .var 3], 4, 65⟩, ⟨1, [.var 0], 69, 2⟩, ⟨2, .var 69 :: .var 70 :: (List.range 64).map fun i => .var (4 + i), 71, 128⟩,
   ⟨3, [.var 68, .var 71, .var 72], 199, 3⟩] ++ (List.range 63).map windowStep ++
  [⟨5, [.var 512, .var 513, .var 514, .var 68], 517, 3⟩]

def coreRes : List Net.Lin := [.var 517, .var 518, .var 519]

theorem core_ladder {a b : List Fp} (ha : a.length = 4) (r : Rel (withPick Stages) coreSteps coreRes a b) :
    b = coreMulAt params384.n 63 (oneHalf : Fp) (a.getD 0 0).val (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) := by
  obtain ⟨v, h1, h2, h3⟩ := r
  have step {x : FStep} (hx : x ∈ coreSteps) (hi : x.id < 2 ^ 20) :
      Stages x.id (x.args.map (·.eval v)) ((List.range' x.base x.n).map v) := by
    have := h2 x hx
    rwa [FStep.Holds, withPick, ite_eq_left hi] at this
  rw [ha] at h1
  subst h1
  change _ = ladder _ (odd_multiples_63_jac.prog.eval [v 1, v 2, v 3, _]) 63 (recode _ (v 0).val).1 (recode _ (v 0).val).2
  have s0 : Tabulates [(Net.Lin.var 1).eval v, (Net.Lin.var 2).eval v, (Net.Lin.var 3).eval v] ((List.range' 4 65).map v) :=
    step (x := ⟨0, [.var 1, .var 2, .var 3], 4, 65⟩) (by simp [coreSteps]) (by decide)
  have s1 : Recodes (recode params384.n) [(Net.Lin.var 0).eval v] [v 69, v 70] := step (x := ⟨1, [.var 0], 69, 2⟩) (by simp [coreSteps]) (by decide)
  have s2 := step (x := ⟨2, .var 69 :: .var 70 :: (List.range 64).map fun i => .var (4 + i), 71, 128⟩) (by simp [coreSteps]) (by decide)
  have s3 := step (x := ⟨3, [.var 68, .var 71, .var 72], 199, 3⟩) (by simp [coreSteps]) (by decide)
  have s4 (j : Nat) (hj : j < 63) := step (x := windowStep j) (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))) (show 4 < _ by decide)
  have s5 := step (x := ⟨5, [.var 512, .var 513, .var 514, .var 68], 517, 3⟩) (by simp [coreSteps]) (by decide)
  simp only [Net.Lin.eval_var] at s0 s1
  rw [show odd_multiples_63_jac.prog.eval [v 1, v 2, v 3, _] = _ from s0]
  generalize hT : unshift ((List.range' 4 65).map v) = T
  have eT (i : Nat) (hi : i < 65) : T.getD i 0 = if i % 2 = 1 then v (4 + i) - H else v (4 + i) := by
    simp [← hT, unshift, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hi]
  obtain ⟨k1, k2⟩ := s1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at k1 k2
  generalize recode params384.n (v 0).val = q at k1 k2
  have rows (i : Nat) (hi : i < 64) (f : Bool) (hf : flipOf (bits (halved 384 q.1) i) q.2 i = (decide (bits (halved 384 q.1) i < 32) ^^ f)) :
      entry T f (bits (halved 384 q.1) i) = [v (71 + 2 * (63 - i)), v (72 + 2 * (63 - i)) - H] := by
    have h := s2 i hi q.2 (by simpa using k2)
    have hp : place (bits (halved 384 q.1) i) < 32 := by
      have := bits_lt (halved 384 q.1) i
      unfold place; split <;> omega
    have g (j : Nat) (hj : j < 64) : ((Net.Lin.var 69 :: .var 70 :: (List.range 64).map fun i => Net.Lin.var (4 + i)).map (Net.Lin.eval v)).getD (2 + j) 0
        = v (4 + j) := by
      simp [List.getD_eq_getElem?_getD, Nat.add_comm 2 j, List.getElem?_range hj]
    have k : (((Net.Lin.var 69 :: .var 70 :: (List.range 64).map fun i => Net.Lin.var (4 + i)).map (Net.Lin.eval v)).getD 0 0).val
        = halved 384 q.1 := by simpa using k1
    simp only [k] at h
    change _ = List.getD _ (2 + 2 * place (bits (halved 384 q.1) i)) 0 ∧ _ = if flipOf (bits (halved 384 q.1) i) q.2 i then
      -(List.getD _ (3 + 2 * place (bits (halved 384 q.1) i)) 0 - _) else List.getD _ (3 + 2 * place (bits (halved 384 q.1) i)) 0 - _ at h
    rw [getD_range' v (by omega), getD_range' v (by omega), show ∀ j, 3 + 2 * j = 2 + (2 * j + 1) by omega, g _ (by omega),
      g _ (by omega), hf] at h
    rw [entry, eT _ (by omega), eT _ (by omega), ite_eq_right (by omega), ite_eq_left (show (2 * _ + 1) % 2 = 1 by omega), ← h.1, ← h.2,
      show 71 + (2 * (63 - i) + 1) = 72 + 2 * (63 - i) by omega]
  have eF : T.getD 64 0 = v 68 := eT 64 (by decide)
  have inv (j : Nat) (hj : j ≤ 63) : Stands ((stateAt j).map (·.eval v)) (state (oneHalf : Fp) T (halved 384 q.1) 63 (flipStart 63 q.2) j) := by
    induction j with
    | zero =>
      rw [state, rows 63 (by decide) _ (flip_eq _ _).1, eF]
      simp only [Stages, startChain, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval, List.cons_append, List.nil_append,
        ladder_start_1m1s.prog, Slp.eval, Slp.runLines, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd] at s3
      refine ⟨v 199, v 200, 1, 0, v 201, by simp [stateAt, Net.Lin.eval, linSum, Net.Lin.var], ?_⟩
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
        stateAt, five_eval, show 71 + 2 * (j + 1) = 73 + 2 * j by omega, show 72 + 2 * (j + 1) = 74 + 2 * j by omega]
      exact h
  obtain ⟨X, N, Z, K, E, e1, e2⟩ := inv 63 (by decide)
  rw [ladder, show 6 * (63 + 1) = 384 from rfl, e2, eF, h3]
  simp only [stateAt, five_eval, List.range', List.map, List.cons.injEq, Nat.reduceMul, Nat.reduceAdd] at e1
  simp only [Stages, endChain, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval, List.cons_append, List.nil_append,
    ladder_end_1m.prog, Slp.eval, Slp.runLines, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd] at s5
  simp [coreRes, Models.Portable.finish, s5, e1.1, e1.2.1, e1.2.2.1, ladder_end_1m.prog, Slp.eval, Slp.runLines, Expr.eval]

theorem coreMul_of {g : List W → List W}
    (h : Meets params384.p (scaledIn params384.p params384.n fmt384) (looseOut 3 fmt384) g (Rel (withPick Stages) coreSteps coreRes)) :
    CoreScaled P384 fmt384 g := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  refine ⟨h1, fun P hP => ?_⟩
  have e := core_ladder rfl h2
  have ek : (limbs 64 0 6).val (scaledIn params384.p params384.n fmt384).words x = (Shell.wv (Shell.sub x 0 6) : Nat) :=
    limbs_val x (by decide) (by decide)
  have hk := hx.2.1 _ (List.mem_cons_self ..)
  change 1 ≤ (limbs 64 0 6).val (scaledIn params384.p params384.n fmt384).words x ∧
    (limbs 64 0 6).val (scaledIn params384.p params384.n fmt384).words x ≤ (params384.n : Int) - 1 at hk
  rw [ek] at hk
  have h2 : Shell.wv (Shell.sub x 0 6) < params384.n := by omega
  have ea : (((scaledIn params384.p params384.n fmt384).res params384.p x).getD 0 0).val = Shell.wv (Shell.sub x 0 6) := by
    change (((limbs 64 0 6).val (scaledIn params384.p params384.n fmt384).words x : Int) : ZMod params384.p).val = _
    rw [ek, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (h2.trans (by decide +kernel))]
  obtain ⟨X, Y, Z, e', r⟩ := coreMulAt384 two_half hP (k := _) (ea ▸ (by omega)) (ea ▸ h2)
  have k (l : List P384.F) (h : l = [X, Y, Z]) (Q : P384.Point) (r : Rep.jac Q X Y Z) :
      Rep.jac Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) := by subst h; exact r
  exact k _ (e.trans e') _ r

end NistP.Cores.A64P384.At
