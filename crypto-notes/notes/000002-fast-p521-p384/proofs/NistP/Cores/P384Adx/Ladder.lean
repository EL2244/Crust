import NistP.Cores.P384Adx.Half
import NistP.Models.P384Adx.Scaled
import NistP.Cores.Common.Scaled
/-!
# [k] P: from the stages to the model

In two of the three orders the state of the ladder carries `g = s N ^ 2` from window to window (`s = some ±1`).
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.P384Adx
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Arith.Glue NistP.FPoly NistP.Formulas NistP.Models.P384Adx

def square {R : Type} [Mul R] [IntCast R] (s : Option Int) (n : R) : List R :=
  match s with
  | none => []
  | some c => [(c : R) * (n * n)]

/-- Inputs `X N Z L x u (g)`, results `X N Z L (g)`. -/
def Window (s : Option Int) (a b : List Fp) : Prop :=
  a.drop 6 = square s (a.getD 1 0) →
    b.take 4 = window (oneHalf : Fp) (a.take 4) [a.getD 4 0, a.getD 5 0] ∧ b.drop 4 = square s (b.getD 1 0)

def firstDefs (s : Option Int) : Defs params384.p :=
  ⟨vars _ 0 6 ++ square s (var 1), vars _ 0 (6 + (square s (0 : Int)).length)⟩

def windowP (d : Defs params384.p) (H : List (List (Option EquivHint))) : Option (List (FPoly params384.p)) :=
  let run := fun k q ins => runsTo d q ins (H.getD k [])
  (run 0 dbl_tangent_4m4s.prog (vars _ 0 4)).bind fun s => (run 1 dbl_tangent_4m4s.prog s).bind fun s =>
  (run 2 dbl_tangent_4m4s.prog s).bind fun s => (run 3 dbl_tangent_4m4s.prog s).bind fun s =>
  (run 4 dbl_tangent_4m4s.prog s).bind fun s => (run 5 dbl_tangent_last_3m3s.prog s).bind fun s =>
  run 6 madd_neg_tangent_half_10m3s.prog (s ++ [var 4, var 5] ++ [(oneHalf : FPoly params384.p)])

def windowOk (s : Option Int) (rs : List Routine) (steps : List FStep) (res : List Net.Lin) : Bool :=
  let d := steps.foldl (Defs.step (chains rs)) (firstDefs s)
  Isa.foundOk (fun _ => chainHints d (vars _ 0 4) (List.replicate 5 (dbl_tangent_4m4s.prog, []) ++
    [(dbl_tangent_last_3m3s.prog, []), (madd_neg_tangent_half_10m3s.prog, [var 4, var 5, oneHalf])])) fun H =>
  match windowP d H with
  | some w => sameP d ((res.map d.lin).take 4) w && sameP d ((res.map d.lin).drop 4) (square s (d.lin (res.getD 1 (.var 0)))) &&
      decide (1 < res.length)
  | none => false

theorem foldl_ok {rs : List Routine} {v : Nat → Fp} : ∀ (l : List FStep) (d : Defs params384.p), d.Ok v →
    (∀ s ∈ l, s.Holds (withPick (Computes rs)) v) → (l.foldl (Defs.step (chains rs)) d).Ok v
  | [], _, h, _ => h
  | s :: r, _, h, hl => foldl_ok r _ (Defs.step_ok p_pos (chains_computes rs) h (hl s (List.mem_cons_self ..)))
      fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem square_map (v : Nat → Fp) (s : Option Int) (p : FPoly params384.p) :
    (square s p).map (ev v) = square s (ev v p) := by
  have H := hom v (hm0 _) p_pos
  cases s
  · rfl
  · simp only [square, List.map, ev, H.mul, H.int]

theorem windowOk_sound {s rs steps res} (h : windowOk s rs steps res = true) {a b : List Fp}
    (ha : a.length = 6 + (square s (0 : Int)).length) (r : Rel (withPick (Computes rs)) steps res a b) : Window s a b := by
  obtain ⟨v, h1, h2, h3⟩ := r
  intro hg
  have H := hom v (hm0 _) p_pos
  have vs (n : Nat) : DefsOk v (vars params384.p 0 n) := by
    simpa using defsOk_append (v := v) (a := []) (fun i => val_var v i) (of_map_eq (map_vars v 0 n))
  rw [ha] at h1
  have i0 : (firstDefs s).Ok v := ⟨defsOk_append (vs 6) fun j hj => by
    cases s with
    | none => cases hj
    | some c =>
      obtain rfl : j = 0 := by simpa [square] using hj
      rw [h1] at hg
      have : v 6 = (c : Fp) * (v 1 * v 1) := List.head_eq_of_cons_eq hg
      change val v ((c : FPoly params384.p) * (var 1 * var 1)).t = v 6
      rw [H.mul, H.mul, H.int, val_var, this], vs _⟩
  have hd := foldl_ok steps _ i0 h2
  unfold windowOk at h
  simp only at h
  generalize steps.foldl (Defs.step (chains rs)) (firstDefs s) = d at h hd
  obtain ⟨_, h⟩ := Isa.foundOk_elim h
  split at h
  case h_2 => cases h
  rename_i w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e : (res.map d.lin).map (ev v) = b := h3 ▸ Defs.lins_val p_pos hd.rep res
  have e1 := sameP_sound p_pos hd h.1.1
  have e2 := sameP_sound p_pos hd h.1.2
  rw [List.map_take, e] at e1
  rw [List.map_drop, e, square_map, ev, Defs.lin_val p_pos hd.rep] at e2
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [windowP, Option.bind_eq_some_iff] at hw
    obtain ⟨s1, r1, s2, r2, s3, r3, s4, r4, s5, r5, s6, r6, r7⟩ := hw
    rw [runsTo_sound p_pos hd r7, List.map_append, List.map_append, runsTo_sound p_pos hd r6, runsTo_sound p_pos hd r5,
      runsTo_sound p_pos hd r4, runsTo_sound p_pos hd r3, runsTo_sound p_pos hd r2, runsTo_sound p_pos hd r1]
    have t : a.take 4 = (vars params384.p 0 4).map (ev v) ∧ a.getD 4 0 = v 4 ∧ a.getD 5 0 = v 5 := by
      rw [h1, show (vars params384.p 0 4).map (ev v) = _ from map_vars v 0 4]
      cases s <;> exact ⟨rfl, rfl, rfl⟩
    rw [window, t.1, t.2.1, t.2.2]
    simp only [List.map, ev, val_var, H.int]
  · rw [h3]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h.2, Option.map_some, Option.getD_some]

def startChain (s : Option Int) : Chain :=
  ⟨3, [], .smul 3 (.mul (.sub (.var 0) (.sq (.var 2))) (.add (.var 0) (.sq (.var 2)))) ::
    match s with | none => [] | some c => [.smul c (.sq (.var 1))]⟩

def endChain : Chain := ⟨3, [], [.mul (.const oneHalf) (.var 0), .mul (.var 1) (.var 2)]⟩

def negSquare : Chain := ⟨1, [], [.neg (.sq (.var 0))]⟩

/-- What the six stages of the function do. -/
def Stages (s : Option Int) (q : Slp) : Nat → List Fp → List Fp → Prop
  | 0 => RecodesWindows
  | 1 => fun a b => b = q.eval a
  | 2 => Selects
  | 3 => fun a b => b = (startChain s).eval a
  | 4 => Window s
  | _ => fun a b => b = endChain.eval a

/-- The elements of the state after `j` windows; `n` is their number. -/
def stateAt (n : Nat) : Nat → List Net.Lin
  | 0 => [.var 71, .var 72, ⟨[], 1⟩, .var 199, .var 200]
  | j + 1 => (List.range 5).map fun i => .var (196 + n + n * j + i)

def windowStep (n j : Nat) : FStep :=
  ⟨4, (stateAt n j).take 4 ++ [.var (73 + 2 * j), .var (74 + 2 * j)] ++ ((stateAt n j).drop 4).take (n - 4), 196 + n + n * j, n⟩

/-- The scalar and the point are the elements 0 to 3. -/
def coreSteps (n : Nat) : List FStep :=
  [⟨0, [.var 0], 4, 2⟩, ⟨1, [.var 1, .var 2, .var 3], 6, 65⟩, ⟨2, .var 4 :: .var 5 :: (List.range 64).map fun i => .var (6 + i), 71, 128⟩,
   ⟨3, [.var 71, .var 72, .var 70], 199, n - 3⟩] ++ (List.range 63).map (windowStep n) ++
  [⟨5, [.var (197 + 63 * n), .var (198 + 63 * n), .var 70], 196 + 64 * n, 2⟩]

def coreRes (n : Nat) : List Net.Lin := [.var (196 + 63 * n), .var (196 + 64 * n), .var (197 + 64 * n)]

theorem getD_range' (v : Nat → Fp) {b n i : Nat} (h : i < n) : ((List.range' b n).map v).getD i 0 = v (b + i) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem core_ladder {s : Option Int} {q : Slp} {a b : List Fp} (ha : a.length = 4)
    (r : Rel (withPick (Stages s q)) (coreSteps (4 + (square s (0 : Int)).length)) (coreRes (4 + (square s (0 : Int)).length)) a b) :
    b = ladder (oneHalf : Fp) (q.eval [a.getD 1 0, a.getD 2 0, a.getD 3 0]) (a.getD 0 0).val := by
  obtain ⟨v, h1, h2, h3⟩ := r
  generalize hn : 4 + (square s (0 : Int)).length = n at h2 h3
  have step {x : FStep} (hx : x ∈ coreSteps n) (hi : x.id < 2 ^ 20) :
      Stages s q x.id (x.args.map (·.eval v)) ((List.range' x.base x.n).map v) := by
    have := h2 x hx
    rwa [FStep.Holds, withPick, ite_eq_left hi] at this
  rw [ha] at h1
  subst h1
  change _ = ladder _ (q.eval [v 1, v 2, v 3]) (v 0).val
  have s0 : RecodesWindows [(Net.Lin.var 0).eval v] [v 4, v 5] := step (x := ⟨0, [.var 0], 4, 2⟩) (by simp [coreSteps]) (by decide)
  have s1 : (List.range' 6 65).map v = q.eval [(Net.Lin.var 1).eval v, (Net.Lin.var 2).eval v, (Net.Lin.var 3).eval v] :=
    step (x := ⟨1, [.var 1, .var 2, .var 3], 6, 65⟩) (by simp [coreSteps]) (by decide)
  have s2 := step (x := ⟨2, .var 4 :: .var 5 :: (List.range 64).map fun i => .var (6 + i), 71, 128⟩) (by simp [coreSteps]) (by decide)
  have s3 := step (x := ⟨3, [.var 71, .var 72, .var 70], 199, n - 3⟩) (by simp [coreSteps]) (show 3 < _ by decide)
  have s4 (j : Nat) (hj : j < 63) := step (x := windowStep n j) (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))) (show 4 < _ by decide)
  have s5 := step (x := ⟨5, [.var (197 + 63 * n), .var (198 + 63 * n), .var 70], 196 + 64 * n, 2⟩) (by simp [coreSteps])
    (show 5 < _ by decide)
  simp only [Net.Lin.eval_var] at s0 s1
  rw [← s1]
  generalize hT : (List.range' 6 65).map v = T
  have eT (i : Nat) (hi : i < 65) : T.getD i ((0 : Int) : Fp) = v (6 + i) := by rw [← hT, Int.cast_zero, getD_range' v hi]
  have rows (i : Nat) (hi : i < 64) : row T (v 0).val i = [v (71 + 2 * (63 - i)), v (72 + 2 * (63 - i))] := by
    have h := s2 i hi _ (by simpa using s0.2)
    have hp := place_lt (v 0).val i
    have g (j : Nat) (hj : j < 64) : ((Net.Lin.var 4 :: .var 5 :: (List.range 64).map fun i => Net.Lin.var (6 + i)).map (Net.Lin.eval v)).getD (2 + j) 0
        = v (6 + j) := by
      simp [List.getD_eq_getElem?_getD, Nat.add_comm 2 j, List.getElem?_range hj]
    have k : (((Net.Lin.var 4 :: .var 5 :: (List.range 64).map fun i => Net.Lin.var (6 + i)).map (Net.Lin.eval v)).getD 0 0).val
        = halved (v 0).val := by simpa using s0.1
    simp only [k] at h
    change _ = List.getD _ (2 + 2 * place (v 0).val i) 0 ∧ _ = if flip (v 0).val i then -List.getD _ (3 + 2 * place (v 0).val i) 0
      else List.getD _ (3 + 2 * place (v 0).val i) 0 at h
    rw [getD_range' v (by omega), getD_range' v (by omega), show ∀ j, 3 + 2 * j = 2 + (2 * j + 1) by omega, g _ (by omega),
      g _ (by omega)] at h
    rw [row, eT _ (by omega), eT _ (by omega), ← h.1, ← h.2, show 71 + (2 * (63 - i) + 1) = 72 + 2 * (63 - i) by omega]
  have inv (j : Nat) (hj : j ≤ 63) : ((stateAt n j).take 4).map (·.eval v) = state (oneHalf : Fp) T (v 0).val j ∧
      (((stateAt n j).drop 4).take (n - 4)).map (·.eval v) = square s (((stateAt n j).getD 1 (.var 0)).eval v) := by
    induction j with
    | zero =>
      rw [state, rows 63 (by decide), eT 64 (by decide)]
      subst hn
      cases s <;>
        simp only [Stages, startChain, square, List.length, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval,
          List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, Nat.reduceAdd, Nat.reduceSub] at s3 <;>
        simp [stateAt, square, s3, ladder_start_frame.prog, Slp.eval, Slp.runLines, Expr.eval, Net.Lin.eval, linSum, Net.Lin.var]
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h := s4 j (by omega)
      have l4 : (((stateAt n j).take 4).map (·.eval v)).length = 4 := by cases j <;> rfl
      have g1 : ∀ l, (((stateAt n j).take 4).map (·.eval v) ++ l).getD 1 0 = ((stateAt n j).getD 1 (.var 0)).eval v := by
        cases j <;> exact fun _ => rfl
      simp only [windowStep, Stages, Window, List.map_append, List.append_assoc] at h
      generalize ((stateAt n j).take 4).map (·.eval v) = st at h i1 l4 g1
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, st = [a, b, c, d] := by
        match st, l4 with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      have h := h (by rw [g1, ← i2]; rfl)
      rw [state, ← i1, rows _ (by omega), show 63 - (62 - j) = j + 1 by omega]
      simp only [List.map, Net.Lin.eval_var, List.cons_append, List.nil_append, List.take, List.getD_cons_succ, List.getD_cons_zero] at h
      rw [show 71 + 2 * (j + 1) = 73 + 2 * j by omega, show 72 + 2 * (j + 1) = 74 + 2 * j by omega, ← h.1]
      have h2 := h.2
      subst hn
      cases s <;> simp [stateAt, square, List.range', List.range_succ, Nat.add_assoc] at h2 ⊢
      exact h2
  rw [ladder, ← (inv 63 (by decide)).1, eT 64 (by decide), h3]
  simp only [Stages, endChain, List.range', List.map, Net.Lin.eval_var, Chain.eval, Chain.run, Expr.eval,
    List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true] at s5
  have e0 : 196 + n + n * 62 = 196 + 63 * n := by omega
  simp only [coreRes, stateAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, List.take, Net.Lin.eval_var, e0,
    show 197 + 64 * n = 196 + 64 * n + 1 by omega, s5.1, s5.2, show 196 + 63 * n + 1 = 197 + 63 * n by omega,
    show 196 + 63 * n + 2 = 198 + 63 * n by omega]
  simp [ladder_end_frame.prog, Slp.eval, Slp.runLines, Expr.eval, mul_comm]

theorem coreMul_of {s : Option Int} {q : Slp} {g : List W → List W}
    (hq : ∀ (P : P384.Point) X Y Z, Rep.jac P X Y Z → TableOk P (q.eval [X, Y, Z]))
    (h : Meets params384.p (scaledIn params384.p params384.n fmt384) (looseOut 3 fmt384) g
      (Rel (withPick (Stages s q)) (coreSteps (4 + (square s (0 : Int)).length)) (coreRes (4 + (square s (0 : Int)).length)))) :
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
  obtain ⟨X, Y, Z, e', r⟩ := ladder_correct two_half (hP.elim fun _ h => h.elim fun _ h => h.1.ne_zero) (hq P _ _ _ hP) (k := _) (ea ▸ (by omega)) (ea ▸ h2)
  have k (l : List P384.F) (h : l = [X, Y, Z]) (Q : P384.Point) (r : Rep.jac Q X Y Z) :
      Rep.jac Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) := by subst h; exact r
  exact k _ (e.trans e') _ r

end NistP.Cores.P384Adx
