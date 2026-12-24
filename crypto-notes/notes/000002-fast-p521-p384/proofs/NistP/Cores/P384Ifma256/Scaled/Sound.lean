import NistP.Cores.P384Ifma256.Scaled.Defs
import NistP.Cores.P384Ifma256.TargetSound
/-! # The routine for a point in Jacobian coordinates computes [k]P -/
namespace NistP.P384Ifma256.Scaled
open Sched OverScript

section
variable {R : Type} [CommRing R]

/-- The state after `i` doublings. -/
def state (x y z : R) : ℕ → List R
  | 0 => enter.eval [x, y, z]
  | i + 1 => planeDbl.eval (state x y z i)

/-- Its coordinates. -/
def co (x y z : R) (i q : ℕ) : R := (state x y z i).getD q 0

theorem state_eq (x y z : R) (i : ℕ) : state x y z i = [co x y z i 0, co x y z i 1, co x y z i 2, co x y z i 3] := by
  have : (state x y z i).length = 4 := by cases i <;> simp only [state, Slp.eval, List.length_map] <;> rfl
  unfold co
  match state x y z i, this with
  | [_, _, _, _], _ => rfl

theorem dbl_co (x y z : R) (i : ℕ) : planeDbl.eval [co x y z i 0, co x y z i 1, co x y z i 2, co x y z i 3] =
    [co x y z (i + 1) 0, co x y z (i + 1) 1, co x y z (i + 1) 2, co x y z (i + 1) 3] := by
  rw [← state_eq, ← state_eq, state]

def states (x y z : R) (n : ℕ) : List R := [x, y, z] ++ (List.range n).flatMap (state x y z)

theorem length_states (x y z : R) (n : ℕ) : (states x y z n).length = 3 + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [states, List.range_succ, List.flatMap_append, ← List.append_assoc, List.length_append] at ih ⊢
    rw [ih, List.flatMap_singleton, state_eq]; rfl

theorem states_succ (x y z : R) (n : ℕ) : states x y z (n + 1) = states x y z n ++ state x y z n := by
  simp [states, List.range_succ]

theorem states_getD (x y z : R) {n i q : ℕ} (hi : i < n) (hq : q < 4) : (states x y z n).getD (3 + 4 * i + q) 0 = co x y z i q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [states_succ]
    by_cases e : i = n
    · subst e
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, length_states, co]
    · rw [getD_prefix _ _ (by rw [length_states]; omega), ih (by omega)]

theorem run_dbl (x y z : R) (n : ℕ) : Chain.run (states x y z 1) ((List.range n).map dblApp) = states x y z (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append, ih, states_succ x y z (n + 1)]
    simp only [List.map_cons, List.map_nil, Chain.run, dblApp, Expr.eval, Int.cast_zero]
    rw [states_getD x y z n.lt_succ_self (by omega), states_getD x y z n.lt_succ_self (by omega),
      states_getD x y z n.lt_succ_self (by omega), states_getD x y z n.lt_succ_self (by omega), ← state_eq, state]

theorem tableChain_eval (x y z : R) : tableChain.eval [x, y, z] = table.eval (triples.map fun t => co x y z (96 * t.2.2 + t.1) t.2.1) := by
  have e : Chain.run [x, y, z] ((enter, [.var 0, .var 1, .var 2]) :: (List.range 290).map dblApp) = states x y z 291 := by
    rw [← run_dbl x y z 290]; simp [Chain.run, states, state, Expr.eval]
  rw [tableChain, eval_last _ _ _ _ _ _ (by rw [e, length_states]), e, List.map_map]
  refine congrArg table.eval (List.map_congr_left fun t ht => ?_)
  have : ∀ t ∈ triples, 96 * t.2.2 + t.1 < 291 ∧ t.2.1 < 4 := by decide
  simpa only [Function.comp, Expr.eval, Int.cast_zero] using states_getD x y z (this t ht).1 (this t ht).2

theorem lanesChain_eval (x y z K0 K1 K2 K3 : R) :
    lanesChain.eval [co x y z 0 0, co x y z 0 1, co x y z 0 2, co x y z 0 3, K0, co x y z 96 0, co x y z 96 1, co x y z 96 2, co x y z 96 3, K1,
      co x y z 192 0, co x y z 192 1, co x y z 192 2, co x y z 192 3, K2, co x y z 288 0, co x y z 288 1, co x y z 288 2, co x y z 288 3, K3] =
      tableChain.eval [x, y, z] := by
  have : lanesChain = ⟨20, lanesChain.apps.dropLast ++ [(table, (lanesChain.apps.getLastD default).2)],
      (List.range table.outs.length).map fun i => .var (52 + i)⟩ := by decide +kernel
  rw [this, tableChain_eval, eval_last]
  · refine congrArg table.eval ?_
    simp [lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co, triples, List.range_succ]
  · simp [lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co]

end

theorem OnPlane.scale {Q : Pt'} {w t s eta K l : F} (h : OnPlane Q w t s eta K) (hl : l ≠ 0) : OnPlane Q (l ^ 3 * w) (l ^ 3 * t) (l ^ 3 * s) (l ^ 2 * eta) (l ^ 3 * K) := by
  simp only [OnPlane, All, planeFacts, List.forall_mem_cons, Fact.Holds, ev, numer, cube, List.getD_cons_zero, List.getD_cons_succ, zero_add] at h ⊢
  obtain ⟨⟨x, y, a, b, c⟩, k, d, e, -⟩ := h
  exact ⟨⟨x, y, a, by linear_combination l ^ 6 * b, by linear_combination l ^ 9 * c⟩, mul_ne_zero (pow_ne_zero _ hl) k, by linear_combination l ^ 12 * d, by linear_combination l ^ 9 * e, nofun⟩

theorem onPlane (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y z : F} (h : Rep.jac P x y z) (i : ℕ) :
    ∃ K, OnPlane ((2 : ℤ) ^ i • P) (co x y z i 0) (co x y z i 1) (co x y z i 2) (co x y z i 3) K := by
  induction i with
  | zero =>
    obtain ⟨u, v, h, hz, rfl, rfl⟩ := h
    obtain ⟨K, k⟩ := P384Ifma256.onPlane ho h 0
    refine ⟨(z ^ 8) ^ 3 * K, ?_⟩
    convert OnPlane.scale k (pow_ne_zero 8 hz) using 1 <;>
      simp [co, state, P384Ifma256.co, P384Ifma256.state, enter, P384Ifma256.enter, P384Ifma256.enter.lines0, Slp.eval, Slp.runLines, Expr.eval] <;> ring
  | succ i ih =>
    obtain ⟨K, ih⟩ := ih
    obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) step_script _ rfl _ (All.append ih (by
      simpa only [All, List.forall_mem_singleton, Fact.Holds] using Over.ne_zero (ih _ List.mem_cons_self)))
    have : stepChain.eval [co x y z i 0, co x y z i 1, co x y z i 2, co x y z i 3, K] =
        [co x y z (i + 1) 0, co x y z (i + 1) 1, co x y z (i + 1) 2, co x y z (i + 1) 3] := by
      simp [stepChain, stepChain.apps0, Chain.eval, Chain.run, Expr.eval, dbl_co]
    rw [this] at key
    exact ⟨g.getD 0 0, by
      simpa [OnPlane, All, planeFacts, Fact.Holds, ev, numer, cube, Lin.eval, pow_succ', mul_smul] using key⟩

theorem tableChain_outs : tableChain.outs.length = 68 := by decide +kernel

theorem table_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y z : F} (h : Rep.jac P x y z)
    {T : List F} (hT : T = tableChain.eval [x, y, z]) :
    T.length = 68 ∧ T.getD 64 0 * T.getD 66 0 ≠ 0 ∧ T.getD 64 0 = T.getD 65 0 ∧ T.getD 66 0 = T.getD 67 0 ∧
    ∀ j < 4, ∀ i < 8, Over ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j)) • P) (T.getD 64 0 * T.getD 66 0)
      (T.getD (16 * j + i) 0) (2 * T.getD (16 * j + 8 + i) 0) := by
  choose K hK using onPlane ho h
  obtain ⟨g, key⟩ := lanes_correct ho (Q := fun j => (2 : ℤ) ^ (96 * j) • P) (hK (96 * 0)) (hK (96 * 1)) (hK (96 * 2)) (hK (96 * 3))
  have hP : ∀ j < 4, ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P).getD j 0 = (2 : ℤ) ^ (96 * j) • P := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  generalize ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P) = Ps at hP key
  simp only [Nat.reduceMul] at key
  rw [lanesChain_eval, ← hT] at key
  have hl : T.length = 68 := hT ▸ (eval_length _ _).trans tableChain_outs
  have e : ∀ i < 68, (T ++ g).getD i 0 = T.getD i 0 := fun i hi => getD_prefix _ _ (hl ▸ hi) _
  simp only [All, tableClaims, List.forall_mem_cons, Fact.Holds, ev] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2 k3
  refine ⟨hl, k1, sub_eq_zero.1 k2, sub_eq_zero.1 k3, fun j hj i hi => ?_⟩
  have := k4 _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
  simp only [ev, Lin.eval, hP j hj] at this
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
  simpa [mul_smul] using this

theorem horner_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y z : F} (h : Rep.jac P x y z)
    {S : Schedule} {o : ℕ} {sc : Script} (ho6 : o + 2 < 6)
    (hs : sc.proves params384.p params384.n a b hornerChain (hornerGiven S) (hornerClaims S o) = true)
    (ht : S.tables = p384_ifma256_mul_signed.tables) (hl : looksOk S = true) (hn : (lookFacts (.const 1) S.steps 0 0).length = 96)
    {s : ℕ} (safe : S.Safe (fun m i => (S.tables.getD m default).entry i • P) s)
    {T Y : List F} (hT : T = tableChain.eval [x, y, z])
    (hY : Y = hornerChain.eval (picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0) s S.steps ++
      T.drop 64)) :
    Y.getD (o + 2) 0 * Y.getD 6 0 ≠ 0 ∧ Over (-S.result (fun m i => (S.tables.getD m default).entry i • P) s)
      (Y.getD (o + 2) 0 * Y.getD 6 0) (Y.getD o 0) (Y.getD (o + 1) 0) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := table_correct ho h hT
  generalize hp : picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0) s S.steps = pk at hY
  have hlen : pk.length = 192 := by rw [← hp, length_picks, hn]
  have e : ∀ i, (pk ++ T.drop 64).getD (192 + i) 0 = T.getD (64 + i) 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  norm_num only at e0 e1 e2 e3
  obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) hs (pk ++ T.drop 64)
    (by simp [hlen, t0, hornerChain]) _
    (All.append (by
      subst hp
      refine lookFacts_hold (S := S) (T := fun m i => (S.tables.getD m default).entry i • P) _ fun tab top low hm i hi => ?_
      obtain ⟨q1, q2⟩ := looksOk_spec hl hm
      rw [q2] at hi
      rw [ht] at q1 hi ⊢
      have : ∀ j < p384_ifma256_mul_signed.tables.length, j < 4 ∧ ∀ i < 2 ^ (p384_ifma256_mul_signed.tables.getD j default).low.length,
          i < 8 ∧ (p384_ifma256_mul_signed.tables.getD j default).entry i = ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by
        decide +kernel
      obtain ⟨q3, q4⟩ := this tab q1
      simp only [ev, e0, e2, (q4 i hi).2]
      exact t4 tab q3 i (q4 i hi).1)
    (All.append (by
      simp only [All, List.forall_mem_cons, Fact.Holds, ev, e0, e1, e2, e3]
      exact ⟨t1, sub_eq_zero.2 t2, sub_eq_zero.2 t3, by simp⟩) (schedNz_holds safe _)))
  rw [← hY] at key
  have hy : Y.length = 7 := by rw [hY, eval_length]; rfl
  have e : ∀ i < 7, (Y ++ g).getD i 0 = Y.getD i 0 := fun i hi => getD_prefix _ _ (hy ▸ hi) _
  simp only [All, hornerClaims, List.forall_mem_cons, Fact.Holds, ev, eval_linAdd, schedReg_eval, Lin.eval, zero_add,
    neg_smul, one_smul] at key
  obtain ⟨k1, k2, -⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2
  rw [e _ (by omega), e _ (by omega)] at k1
  exact ⟨k2, k1⟩

theorem coreMulF_correct {P : P384.Point} {x y z : F} (h : Rep.jac P x y z) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    Rep.jac (k • P) ((coreMulF k x y z).getD 0 0) ((coreMulF k x y z).getD 1 0) ((coreMulF k x y z).getD 2 0) := by
  revert h
  refine transfer (M := fun _ _ P => Rep.jac P x y z → Rep.jac (k • P) _ _ _) (fun ho P h => ?_) P
  have nz : P ≠ 0 := let ⟨_, _, a, _⟩ := h; a.ne_zero
  obtain ⟨r1, r2⟩ := p384_ifma256_mul_signed.certified.sound (T := fun m i =>
    (p384_ifma256_mul_signed.tables.getD m default).entry i • P) (ho P nz) (one_smul _ P) (fun _ _ _ _ => rfl) h1 hk
  change sgn (makeOdd params384.n k).2 • p384_ifma256_mul_signed.result _ (signs k) = _ at r1
  change signs k ∉ _ → p384_ifma256_mul_signed.Safe _ (signs k) at r2
  have hflag : (k % 2 == 1) = !(makeOdd params384.n k).2 := by unfold makeOdd; split <;> simp [*]
  have hodd : (makeOdd params384.n k).1 % 2 = 1 := by
    have : params384.n % 2 = 1 := by decide +kernel
    have : k < params384.n := hk
    unfold makeOdd; split <;> simp only <;> omega
  unfold coreMulF
  simp only [Int.cast_zero, hflag]
  generalize hT : tableChain.eval [x, y, z] = T
  generalize hY : hornerChain.eval (picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0)
    (signs k) p384_ifma256_mul_signed.steps ++ T.drop 64) = Y
  have : Y.length = 7 := by rw [← hY, eval_length]; rfl
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 y6, Y = [y0, y1, y2, y3, y4, y5, y6] := by
    match Y, this with
    | [_, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  rw [← r1]
  by_cases sp : (makeOdd params384.n k).1 = K0
  · have hs : signs k = signBits 384 K0 := by rw [signs, sp]
    obtain ⟨a1, a2⟩ := Schedule.accepts_sound twin_accepts (ho P nz)
      (T := fun m i => (twinSchedule.tables.getD m default).entry i • P) (fun _ _ _ _ => rfl) (x := signs k) hs.ge hs.le
    have := horner_correct ho h (by omega) twin_script rfl (by decide +kernel) (by decide +kernel) (a2 (by simp))
      hT.symm (hY.symm.trans (by rw [picks_twin]))
    have e : twinSchedule.result (fun m i => (twinSchedule.tables.getD m default).entry i • P) (signs k) =
        p384_ifma256_mul_signed.result (fun m i => (p384_ifma256_mul_signed.tables.getD m default).entry i • P) (signs k) := by
      rw [a1, (Schedule.accepts_sound p384_ifma256_mul_signed.check0 (ho P nz) (fun _ _ _ _ => rfl)
        (x := signs k) (hs ▸ range_K0.1) (hs ▸ range_K0.2)).1]
    rw [e] at this
    simpa [mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, sp] using
      finish_jac this.1 this.2 (makeOdd params384.n k).2
  · have safe := r2 (by rw [except_eq, List.mem_singleton]; exact fun e => sp (signBits_inj hodd K0_odd e))
    have := horner_correct ho h (by omega) horner_script rfl (by decide +kernel) (by decide +kernel) safe
      hT.symm hY.symm
    simpa [mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, sp] using
      finish_jac this.1 this.2 (makeOdd params384.n k).2

theorem table_outs : (tableChain.outsAt (194 + ·) 197).all (fun | .var i => i < 197 + tableChain.width | _ => false) = true := by
  decide +kernel

theorem horner_outs : (hornerChain.outsAt (fun i => if i < 192 then 197 + tableChain.width + 3 * (i / 2) + 2 * (i % 2) else
    197 + tableChain.width + 288 + (i - 192)) (197 + tableChain.width + 292)).all
    (fun | .var i => i < 197 + tableChain.width + 292 + hornerChain.width | _ => false) = true := by
  decide +kernel

theorem mul_picks (Tx Ty : ℕ → ℕ → F) (x : ℕ) : picks Tx Ty x p384_ifma256_mul_signed.steps =
    (List.range 96).flatMap fun q => picked Tx Ty x (mulLook q) :=
  picks_eq Tx Ty x 96 mulLook (by decide +kernel) (by decide +kernel)

theorem mulFlowOf_eval {c1 c2 : Chain} (n1 : c1.nIn = 3) (n2 : c1.outs.length = 68)
    (n3 : (c1.outsAt (194 + ·) 197).all (fun | .var i => i < 197 + c1.width | _ => false) = true)
    (n4 : c2.nIn = 196) (n5 : c2.outs.length = 7)
    (n6 : (c2.outsAt (fun i => if i < 192 then 197 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 197 + c1.width + 288 + (i - 192))
      (197 + c1.width + 292)).all (fun | .var i => i < 197 + c1.width + 292 + c2.width | _ => false) = true)
    {s : ℕ} {sp od : Bool} {D T : List F} {x y z : F} (hl : D.length = 194)
    (hq : ∀ q < 96, D.getD q 0 = (mulNumber s q : F) ∧ D.getD (96 + q) 0 = (mulSign s q : F))
    (hf : D.getD 192 0 = (sp.toNat : F) ∧ D.getD 193 0 = (od.toNat : F)) (hT' : T = c1.eval [x, y, z]) :
    (mulFlowOf c1 c2).eval ZMod.val (D ++ [x, y, z]) =
      mulFinish.eval (c2.eval (((List.range 96).flatMap fun q => picked (fun j i => T.getD (16 * j + i) 0)
        (fun j i => T.getD (16 * j + 8 + i) 0) s (mulLook q)) ++ T.drop 64) ++ [flag sp, flag od]) := by
  obtain ⟨t, r1, l1, o1⟩ := Chain.run_itemsAt ZMod.val (c := c1) (ρ := (194 + ·)) (env := D ++ [x, y, z]) (x := [x, y, z])
    (base := 197) (by simp [hl]) n1.symm fun i hi => ⟨by simp [hl]; omega, by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl]⟩
  have hT : (c1.eval [x, y, z]).length = 68 := (eval_length _ _).trans n2
  rw [← hT'] at o1 hT
  generalize hE : D ++ [x, y, z] ++ t = env at r1 o1
  have le : env.length = 197 + c1.width := by simp [← hE, hl, l1]; omega
  have hD' : ∀ i < 194, ∀ u, (env ++ u).getD i 0 = D.getD i 0 := fun i hi u => by
    rw [← hE, List.append_assoc, List.append_assoc, getD_prefix _ _ (by omega)]
  have o1' : ∀ u, (c1.outsAt (194 + ·) 197).map (·.eval (env ++ u)) = T := fun u => by
    rw [← o1]; exact eval_stable n3 le u
  generalize hO : c1.outsAt (194 + ·) 197 = O at o1'
  have part : ∀ u a i, i < 8 → (((O.drop a).take 8).map (·.eval (env ++ u))).getD i 0 = T.getD (a + i) 0 := fun u a i hi => by
    rw [List.map_take, List.map_drop, o1']
    simp [List.getD_eq_getElem?_getD, hi]
  let Tx := fun j i => T.getD (16 * j + i) 0
  let Ty := fun j i => T.getD (16 * j + 8 + i) 0
  obtain ⟨r2, l2⟩ := Flow.run_groups ZMod.val env (fun q =>
      [Item.pick 0 3 (.var q) ((O.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((O.drop (16 * (q % 4) + 8)).take 8),
        .pick 0 1 (.var (96 + q)) [.var (197 + c1.width + 3 * q + 1), .neg (.var (197 + c1.width + 3 * q + 1))]])
    (fun q => [(picked Tx Ty s (mulLook q)).getD 0 0, Ty (q % 4) (mulNumber s q),
      (picked Tx Ty s (mulLook q)).getD 1 0]) 3 96 (fun _ => rfl) fun q h pre hp => by
      obtain ⟨d1, d2, d3⟩ := mulDigit_spec s q
      simp only [Flow.run, Item.eval, Expr.eval, Int.cast_zero, List.append_assoc, hD' q (by omega), hD' (96 + q) (by omega),
        hq q h, List.map_cons, List.map_nil]
      rw [pick_cast (len := 3) d1 (by omega), pick_cast (len := 3) d1 (by omega), part _ _ _ d1, part _ _ _ d1,
        pick_cast (len := 1) (by rw [d2]; cases (mulLook q).2.1.eval s <;> simp) (by omega)]
      have : ∀ a b : F, (env ++ (pre ++ ([a] ++ [b]))).getD (197 + c1.width + 3 * q + 1) 0 = b := fun a b => by
        rw [← le, ← hp]; simp [List.getD_eq_getElem?_getD, add_assoc]
      rw [this, d2]
      simp only [picked, picks, d3]
      cases (mulLook q).2.1.eval s <;> simp [Tx, Ty, mulLook]
  have g3 := fun q r (hq : q < 96) (hr : r < 3) => getD_groups (fun q => [(picked Tx Ty s (mulLook q)).getD 0 0,
    Ty (q % 4) (mulNumber s q), (picked Tx Ty s (mulLook q)).getD 1 0]) 3 96 (fun _ => rfl) hq hr (0 : F)
  have g2 := fun q r (hq : q < 96) (hr : r < 2) =>
    getD_groups (fun q => picked Tx Ty s (mulLook q)) 2 96 (fun _ => rfl) hq hr (0 : F)
  have lp : ((List.range 96).flatMap fun q => picked Tx Ty s (mulLook q)).length = 192 := by
    simp [List.length_flatMap, picked, picks]
  generalize ((List.range 96).flatMap fun q => [(picked Tx Ty s (mulLook q)).getD 0 0, Ty (q % 4) (mulNumber s q),
    (picked Tx Ty s (mulLook q)).getD 1 0]) = u at r2 l2 g3
  generalize ((List.range 96).flatMap fun q => picked Tx Ty s (mulLook q)) = pk at g2 lp ⊢
  have r3 : Flow.run ZMod.val (env ++ u) [Item.app ⟨4, [], [0, 1, 2, 3]⟩ (O.drop 64)] = env ++ u ++ T.drop 64 := by
    simp only [Flow.run, Item.eval, List.map_drop, o1']
    have : (T.drop 64).length = 4 := by simp [hT]
    match T.drop 64, this with
    | [_, _, _, _], _ => rfl
  obtain ⟨v, r4, l4, o4⟩ := Chain.run_itemsAt ZMod.val (c := c2) (ρ := fun i =>
      if i < 192 then 197 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 197 + c1.width + 288 + (i - 192))
    (env := env ++ u ++ T.drop 64) (x := pk ++ T.drop 64) (base := 197 + c1.width + 292)
    (by simp [le, l2, hT]) (by rw [List.length_append, List.length_drop, lp, hT, n4]) fun i hi => by
      rw [n4] at hi
      simp only [Int.cast_zero]
      split
      · refine ⟨by simp [le, l2]; omega, ?_⟩
        rw [getD_prefix pk _ (by omega), getD_prefix _ _ (by simp [le, l2]; omega), ← le, add_assoc,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD, g3 _ _ (by omega) (by omega)]
        conv_rhs => rw [← Nat.div_add_mod i 2, g2 _ _ (by omega) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
      · refine ⟨by simp [le, l2, hT]; omega, ?_⟩
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp [le, l2]), List.getElem?_append_right (by omega)]
        simp [le, l2, lp]
  simp only [mulFlowOf, hO, Flow.eval, Flow.run_append, r1, r2, r3, r4]
  have e : (env ++ u ++ T.drop 64 ++ v).length = 197 + c1.width + 292 + c2.width := by
    simp only [List.length_append, List.length_drop, le, l2, l4, hT]
  have o4' := fun w => (eval_stable n6 e w).trans o4
  have hf' : ∀ w, (env ++ u ++ T.drop 64 ++ v ++ w).getD 192 0 = (sp.toNat : F) ∧
      (env ++ u ++ T.drop 64 ++ v ++ w).getD 193 0 = (od.toNat : F) := fun w => by
    simp only [List.append_assoc]
    rw [hD' 192 (by omega), hD' 193 (by omega)]
    exact hf
  have hH : (c2.eval (pk ++ T.drop 64)).length = 7 := (eval_length _ _).trans n5
  rw [← e]
  generalize c2.outsAt _ _ = H at o4'
  generalize env ++ u ++ T.drop 64 ++ v = en at o4' hf'
  generalize c2.eval (pk ++ T.drop 64) = Y at o4' hH
  have hY : ∀ w i, (H.getD i (.const 0)).eval (en ++ w) = Y.getD i 0 := fun w i => by
    rw [← o4' w]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases H[i]? <;> simp [Expr.eval]
  have hb : ∀ (c : Bool) (l : List F), pickOf ZMod.val 0 1 (c.toNat : F) l = l.getD c.toNat 0 := fun c l =>
    pick_cast (by cases c <;> simp) (by omega) l
  have h0 := hf' []; have y0 := hY []
  rw [List.append_nil] at h0 y0
  simp only [Flow.run, Item.eval, List.map_cons, List.map_nil, Expr.eval, Int.cast_zero, List.append_assoc, hf', hY, h0, y0, hb]
  match Y, hH with
  | [_, _, _, _, _, _, _], _ =>
    cases sp <;> cases od <;>
      simp [mulEnd, mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag] <;> ring

theorem mulFlow_eval (k : ℕ) (x y z : F) :
    mulFlow.eval ZMod.val (((mulDigits k).map (Nat.cast : ℕ → F)) ++ [x, y, z]) = coreMulF k x y z := by
  unfold coreMulF mulDigits
  simp only [Int.cast_zero, mul_picks]
  generalize signs k = s, (makeOdd params384.n k).1 = k', K0 = c
  refine mulFlowOf_eval rfl tableChain_outs table_outs rfl rfl horner_outs (by simp) (fun q hq => ?_) ?_ rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hq]
  · simp only [List.getD_eq_getElem?_getD, List.map_append]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> by_cases e : k' = c <;> simp [h, e, beq_eq_decide]

/-- STATUS: the flow of the P-384 core for IFMA on 256 bits gives [k]P.
The result is stated for 1 ≤ k < n. It is stated for finite points P of the curve in Jacobian coordinates. -/
theorem mulFlow_correct {P : P384.Point} {x y z : P384.F} (h : Rep.jac P x y z) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := mulFlow.eval ZMod.val (((mulDigits k).map (Nat.cast : ℕ → F)) ++ [x, y, z])
    Rep.jac (k • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  rw [mulFlow_eval]
  exact coreMulF_correct h h1 hk

end NistP.P384Ifma256.Scaled
