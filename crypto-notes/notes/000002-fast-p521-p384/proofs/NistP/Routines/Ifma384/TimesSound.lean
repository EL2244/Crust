import NistP.Routines.Ifma384.TimesFlow
import NistP.Routines.Ifma384.TimesOdd
import NistP.Routines.Ifma384.TimesLine
import NistP.Routines.Ifma384.TimesTwin
import NistP.Cores.P384Ifma256.Scaled.Sound
/-! # The flow computes [k]P -/
namespace NistP.Routines.Ifma384
open P384Ifma256 Sched OverScript

theorem oddChain_eval {R : Type} [CommRing R] (x y z : R) : oddChain.eval [x, y, z] = odd.eval (Scaled.triples.map fun t => Scaled.co x y z (96 * t.2.2 + t.1) t.2.1) := by
  have e : Chain.run [x, y, z] ((Scaled.enter, [.var 0, .var 1, .var 2]) :: (List.range 290).map Scaled.dblApp) = Scaled.states x y z 291 := by
    rw [← Scaled.run_dbl x y z 290]; simp [Chain.run, Scaled.states, Scaled.state, Expr.eval]
  rw [oddChain, eval_last _ _ _ _ _ _ (by rw [e, Scaled.length_states]), e, List.map_map]
  refine congrArg odd.eval (List.map_congr_left fun t ht => ?_)
  have : ∀ t ∈ Scaled.triples, 96 * t.2.2 + t.1 < 291 ∧ t.2.1 < 4 := by decide
  simpa only [Function.comp, Expr.eval, Int.cast_zero] using Scaled.states_getD x y z (this t ht).1 (this t ht).2

theorem lanes_eval {R : Type} [CommRing R] (x y z K0 K1 K2 K3 : R) :
    Ifma384.lanesChain.eval [Scaled.co x y z 0 0, Scaled.co x y z 0 1, Scaled.co x y z 0 2, Scaled.co x y z 0 3, K0, Scaled.co x y z 96 0, Scaled.co x y z 96 1, Scaled.co x y z 96 2, Scaled.co x y z 96 3, K1,
      Scaled.co x y z 192 0, Scaled.co x y z 192 1, Scaled.co x y z 192 2, Scaled.co x y z 192 3, K2, Scaled.co x y z 288 0, Scaled.co x y z 288 1, Scaled.co x y z 288 2, Scaled.co x y z 288 3, K3] =
      oddChain.eval [x, y, z] := by
  have : Ifma384.lanesChain = ⟨20, Ifma384.lanesChain.apps.dropLast ++ [(odd, (Ifma384.lanesChain.apps.getLastD default).2)],
      (List.range odd.outs.length).map fun i => .var (52 + i)⟩ := by decide +kernel
  rw [this, oddChain_eval, eval_last]
  · refine congrArg odd.eval ?_
    simp [Ifma384.lanesChain, Ifma384.lanesChain.apps0, Chain.run, Expr.eval, Scaled.dbl_co, Scaled.triples, List.range_succ]
  · simp [Ifma384.lanesChain, Ifma384.lanesChain.apps0, Chain.run, Expr.eval, Scaled.dbl_co]

theorem lanes_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {Q : ℕ → Pt'}
    {w0 t0 s0 e0 K0 w1 t1 s1 e1 K1 w2 t2 s2 e2 K2 w3 t3 s3 e3 K3 : F} (h0 : OnPlane (Q 0) w0 t0 s0 e0 K0)
    (h1 : OnPlane (Q 1) w1 t1 s1 e1 K1) (h2 : OnPlane (Q 2) w2 t2 s2 e2 K2) (h3 : OnPlane (Q 3) w3 t3 s3 e3 K3) :
    ∃ g : List F, All (fun i => (Ifma384.lanesChain.eval [w0, t0, s0, e0, K0, w1, t1, s1, e1, K1, w2, t2, s2, e2, K2, w3, t3, s3, e3, K3] ++
      g).getD i 0) ((List.range 4).map Q) tableClaims :=
  checkChain_sound (m := params384.p) two_ne (orders ho) odd_script _ rfl _ (by
    refine All.append (h0.at rfl rfl).1 (All.append (h1.at rfl rfl).1 (All.append (h2.at rfl rfl).1
      (All.append (h3.at rfl rfl).1 ?_)))
    simp only [All, List.forall_mem_cons]
    exact ⟨Over.ne_zero (h0 _ List.mem_cons_self), Over.ne_zero (h1 _ List.mem_cons_self),
      Over.ne_zero (h2 _ List.mem_cons_self), Over.ne_zero (h3 _ List.mem_cons_self), by simp⟩)

theorem odd_outs : oddChain.outs.length = 68 := by decide +kernel

theorem table_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y z : F} (h : Rep.jac P x y z)
    {T : List F} (hT : T = oddChain.eval [x, y, z]) :
    T.length = 68 ∧ T.getD 64 0 * T.getD 66 0 ≠ 0 ∧ T.getD 64 0 = T.getD 65 0 ∧ T.getD 66 0 = T.getD 67 0 ∧
    ∀ j < 4, ∀ i < 8, Over ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j)) • P) (T.getD 64 0 * T.getD 66 0)
      (T.getD (16 * j + i) 0) (2 * T.getD (16 * j + 8 + i) 0) := by
  choose K hK using Scaled.onPlane ho h
  obtain ⟨g, key⟩ := Ifma384.lanes_correct ho (Q := fun j => (2 : ℤ) ^ (96 * j) • P) (hK (96 * 0)) (hK (96 * 1)) (hK (96 * 2)) (hK (96 * 3))
  have hP : ∀ j < 4, ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P).getD j 0 = (2 : ℤ) ^ (96 * j) • P := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  generalize ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P) = Ps at hP key
  simp only [Nat.reduceMul] at key
  rw [lanes_eval, ← hT] at key
  have hl : T.length = 68 := hT ▸ (eval_length _ _).trans odd_outs
  have e : ∀ i < 68, (T ++ g).getD i 0 = T.getD i 0 := fun i hi => getD_prefix _ _ (hl ▸ hi) _
  simp only [All, tableClaims, List.forall_mem_cons, Fact.Holds, ev] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2 k3
  refine ⟨hl, k1, sub_eq_zero.1 k2, sub_eq_zero.1 k3, fun j hj i hi => ?_⟩
  have := k4 _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
  simp only [ev, Lin.eval, hP j hj] at this
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
  simpa [mul_smul] using this

/-- −1 for even k: the y of the entries are negated, which gives multiples of −P. -/
def sign (even : Bool) : F := if even then -1 else 1

theorem line_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y z : F} (h : Rep.jac P x y z) (even : Bool)
    {S : Schedule} {o : ℕ} {sc : Script} (ho6 : o + 2 < 6)
    (hs : sc.proves params384.p params384.n a b lineChain (lineGiven S) (lineClaims S o) = true)
    (ht : S.tables = times384.tables) (hl : looksOk S = true) (hn : (lookFacts (.const 1) S.steps 0 0).length = 96)
    {s : ℕ} (safe : S.Safe (fun m i => (S.tables.getD m default).entry i • (sgn even • P)) s)
    {T Y : List F} (hT : T = oddChain.eval [x, y, z])
    (hY : Y = lineChain.eval (picks (fun j i => T.getD (16 * j + i) 0) (fun j i => sign even * T.getD (16 * j + 8 + i) 0) s S.steps ++ T.drop 64)) :
    Y.getD (o + 2) 0 * Y.getD 6 0 ≠ 0 ∧ Over (S.result (fun m i => (S.tables.getD m default).entry i • (sgn even • P)) s)
      (Y.getD (o + 2) 0 * Y.getD 6 0) (Y.getD o 0) (Y.getD (o + 1) 0) := by
  obtain ⟨t0, t1, t2, t3, t5⟩ := table_correct ho h hT
  have t4 : ∀ j < 4, ∀ i < 8, Over ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j)) • (sgn even • P)) (T.getD 64 0 * T.getD 66 0)
      (T.getD (16 * j + i) 0) (2 * (sign even * T.getD (16 * j + 8 + i) 0)) := fun j hj i hi => by
    obtain ⟨u, v, e1, e2, e3⟩ := t5 j hj i hi
    cases even
    · exact ⟨u, v, by simpa [sgn] using e1, e2, by simpa [sign] using e3⟩
    · exact ⟨u, -v, by simpa [sgn] using e1.neg, e2, by simp only [sign, if_true]; linear_combination -e3⟩
  generalize sgn even • P = P at *
  generalize hp : picks (fun j i => T.getD (16 * j + i) 0) (fun j i => sign even * T.getD (16 * j + 8 + i) 0) s S.steps = pk at hY
  have hlen : pk.length = 192 := by rw [← hp, length_picks, hn]
  have e : ∀ i, (pk ++ T.drop 64).getD (192 + i) 0 = T.getD (64 + i) 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  norm_num only at e0 e1 e2 e3
  obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) hs (pk ++ T.drop 64)
    (by simp [hlen, t0, lineChain]) _
    (All.append (by
      subst hp
      refine lookFacts_hold (S := S) (T := fun m i => (S.tables.getD m default).entry i • P) _ fun tab top low hm i hi => ?_
      obtain ⟨q1, q2⟩ := looksOk_spec hl hm
      rw [q2] at hi
      rw [ht] at q1 hi ⊢
      have : ∀ j < times384.tables.length, j < 4 ∧ ∀ i < 2 ^ (times384.tables.getD j default).low.length,
          i < 8 ∧ (times384.tables.getD j default).entry i = ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by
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
  simp only [All, lineClaims, List.forall_mem_cons, Fact.Holds, ev, schedReg_eval] at key
  obtain ⟨k1, k2, -⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2
  rw [e _ (by omega), e _ (by omega)] at k1
  exact ⟨k2, k1⟩

/-- (4 X, 4 N, 2 Z Zc) of the addition (`main`) or of the doubling. -/
def finish (main : Bool) (Y : List F) : List F :=
  let o := if main then 0 else 3
  [4 * Y.getD o 0, 4 * Y.getD (o + 1) 0, 2 * (Y.getD (o + 2) 0 * Y.getD 6 0)]

theorem finish_jac {Q : Pt'} {X N Z : F} (hz : Z ≠ 0) (h : Over Q Z X N) : Rep.jac Q (4 * X) (4 * N) (2 * Z) := by
  obtain ⟨x, y, ha, hx, hn⟩ := h
  exact ⟨x, y, ha, mul_ne_zero two_ne hz, by rw [hx]; ring, by rw [hn]; ring⟩

theorem model_correct {P : P384.Point} {x y z : F} (h : Rep.jac P x y z) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) {T : List F} (hT : T = oddChain.eval [x, y, z]) :
    let b := finish ((makeOdd params384.n k).1 != K0) (lineChain.eval (picks (fun j i => T.getD (16 * j + i) 0)
      (fun j i => sign (makeOdd params384.n k).2 * T.getD (16 * j + 8 + i) 0) (signs k) times384.steps ++ T.drop 64))
    Rep.jac (k • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  revert h
  refine transfer (M := fun _ _ P => Rep.jac P x y z → Rep.jac (k • P) _ _ _) (fun ho P h => ?_) P
  have nz : sgn (makeOdd params384.n k).2 • P ≠ 0 := by
    obtain ⟨_, _, a, _⟩ := h
    cases (makeOdd params384.n k).2 <;> simpa [sgn] using a.ne_zero
  obtain ⟨r1, r2⟩ := times384.certified.sound (T := fun m i => (times384.tables.getD m default).entry i • (sgn (makeOdd params384.n k).2 • P))
    (ho _ nz) (one_smul _ _) (fun _ _ _ _ => rfl) h1 hk
  change sgn (makeOdd params384.n k).2 • times384.result _ (signs k) = _ at r1
  change signs k ∉ _ → times384.Safe _ (signs k) at r2
  have hodd : (makeOdd params384.n k).1 % 2 = 1 := by
    have : params384.n % 2 = 1 := by decide +kernel
    have : k < params384.n := hk
    unfold makeOdd; split <;> simp only <;> omega
  have r : times384.result (fun m i => (times384.tables.getD m default).entry i • (sgn (makeOdd params384.n k).2 • P)) (signs k) = k • P := by
    revert r1; cases (makeOdd params384.n k).2 <;> simp [sgn]
  rw [← r]
  by_cases sp : (makeOdd params384.n k).1 = K0
  · have hs : signs k = signBits 384 K0 := by rw [signs, sp]
    obtain ⟨a1, a2⟩ := Schedule.accepts_sound twin_accepts (ho _ nz)
      (T := fun m i => (twin.tables.getD m default).entry i • (sgn (makeOdd params384.n k).2 • P)) (fun _ _ _ _ => rfl) (x := signs k) hs.ge hs.le
    have p : ∀ Tx Ty : ℕ → ℕ → F, picks Tx Ty (signs k) times384.steps = picks Tx Ty (signs k) twin.steps := fun Tx Ty => by
      have : times384.steps = times384.steps.take 304 ++ [.add 303 98 false, .neg 304] := by decide +kernel
      rw [this, twin, picks_append, picks_append]; rfl
    have := line_correct ho h _ (by omega) twin_script rfl (by decide +kernel) (by decide +kernel) (a2 (by simp)) hT rfl
    have range : times384.range0.lo ≤ signBits 384 K0 ∧ signBits 384 K0 ≤ times384.range0.hi := by decide +kernel
    rw [a1, ← (Schedule.accepts_sound times384.check0 (ho _ nz) (fun _ _ _ _ => rfl) (x := signs k) (hs ▸ range.1) (hs ▸ range.2)).1, ← p] at this
    simpa only [finish, sp, bne_self_eq_false, Bool.false_eq_true, if_false, List.getD_cons_zero, List.getD_cons_succ] using finish_jac this.1 this.2
  · have safe := r2 (by
      rw [show times384.except = [signBits 384 K0] by decide +kernel, List.mem_singleton]; exact fun e => sp (signBits_inj hodd K0_odd e))
    have := line_correct ho h _ (by omega) line_script rfl (by decide +kernel) (by decide +kernel) safe hT rfl
    simpa only [finish, bne_iff_ne.2 sp, if_true, List.getD_cons_zero, List.getD_cons_succ] using finish_jac this.1 this.2

/-- Table, top bit and low bits of entry `q = 4 c + j`; complemented in the columns whose sign is changed. -/
def look (q : ℕ) : ℕ × Sel × List Sel :=
  let p := fun t => sel (q / 4 % 2 == 0 || q / 4 == 23) (96 * (q % 4) + 4 * (q / 4) + t)
  (q % 4, p 3, [p 0, p 1, p 2])

theorem digit_spec (x : ℕ) (ev : Bool) (q : ℕ) : mulNumber x q < 8 ∧ timesSign x ev.toNat q = ((!(look q).2.1.eval x) ^^ ev).toNat ∧
    index x ((look q).2.1.eval x) (look q).2.2 = mulNumber x q := by
  obtain ⟨d1, d2, d3⟩ := digit4 x (96 * (q % 4) + 4 * (q / 4) + 0) (96 * (q % 4) + 4 * (q / 4) + 1)
    (96 * (q % 4) + 4 * (q / 4) + 2) (96 * (q % 4) + 4 * (q / 4) + 3) (q / 4 % 2 == 0 || q / 4 == 23)
  simp only [mulNumber, timesSign, mulBits, four_bits, look]
  refine ⟨d1, ?_, d3⟩
  have : (if q / 4 % 2 = 0 ∨ q / 4 = 23 then 1 else 0) = (q / 4 % 2 == 0 || q / 4 == 23).toNat := by split <;> simp_all [Bool.toNat]
  rw [this, Nat.add_mod, d2]
  cases ev <;> cases (!_) <;> rfl

theorem flowOf_eval {c1 c2 : Chain} (n1 : c1.nIn = 3) (n2 : c1.outs.length = 68)
    (n3 : (c1.outsAt (193 + ·) 196).all (fun | .var i => i < 196 + c1.width | _ => false) = true)
    (n4 : c2.nIn = 196) (n5 : c2.outs.length = 7)
    (n6 : (c2.outsAt (fun i => if i < 192 then 196 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 196 + c1.width + 288 + (i - 192))
      (196 + c1.width + 292)).all (fun | .var i => i < 196 + c1.width + 292 + c2.width | _ => false) = true)
    {s : ℕ} {ev main : Bool} {D T : List F} {x y z : F} (hl : D.length = 193)
    (hq : ∀ q < 96, D.getD q 0 = (mulNumber s q : F) ∧ D.getD (96 + q) 0 = (timesSign s ev.toNat q : F))
    (hf : D.getD 192 0 = (main.toNat : F)) (hT' : T = c1.eval [x, y, z]) :
    (timesFlowOf c1 c2).eval ZMod.val (D ++ [x, y, z]) = finish main (c2.eval (((List.range 96).flatMap fun q => picked (fun j i => T.getD (16 * j + i) 0)
      (fun j i => sign ev * T.getD (16 * j + 8 + i) 0) s (look q)) ++ T.drop 64)) := by
  obtain ⟨t, r1, l1, o1⟩ := Chain.run_itemsAt ZMod.val (c := c1) (ρ := (193 + ·)) (env := D ++ [x, y, z]) (x := [x, y, z])
    (base := 196) (by simp [hl]) n1.symm fun i hi => ⟨by simp [hl]; omega, by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hl]⟩
  have hT : (c1.eval [x, y, z]).length = 68 := (eval_length _ _).trans n2
  rw [← hT'] at o1 hT
  generalize hE : D ++ [x, y, z] ++ t = env at r1 o1
  have le : env.length = 196 + c1.width := by simp [← hE, hl, l1]; omega
  have hD' : ∀ i < 193, ∀ u, (env ++ u).getD i 0 = D.getD i 0 := fun i hi u => by
    rw [← hE, List.append_assoc, List.append_assoc, getD_prefix _ _ (by omega)]
  have o1' : ∀ u, (c1.outsAt (193 + ·) 196).map (·.eval (env ++ u)) = T := fun u => by
    rw [← o1]; exact eval_stable n3 le u
  generalize hO : c1.outsAt (193 + ·) 196 = O at o1'
  have part : ∀ u a i, i < 8 → (((O.drop a).take 8).map (·.eval (env ++ u))).getD i 0 = T.getD (a + i) 0 := fun u a i hi => by
    rw [List.map_take, List.map_drop, o1']
    simp [List.getD_eq_getElem?_getD, hi]
  let Tx := fun j i => T.getD (16 * j + i) 0
  let Ty := fun j i => sign ev * T.getD (16 * j + 8 + i) 0
  obtain ⟨r2, l2⟩ := Flow.run_groups ZMod.val env (fun q =>
      [Item.pick 0 3 (.var q) ((O.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((O.drop (16 * (q % 4) + 8)).take 8),
        .pick 0 1 (.var (96 + q)) [.var (196 + c1.width + 3 * q + 1), .neg (.var (196 + c1.width + 3 * q + 1))]])
    (fun q => [(picked Tx Ty s (look q)).getD 0 0, T.getD (16 * (q % 4) + 8 + mulNumber s q) 0,
      (picked Tx Ty s (look q)).getD 1 0]) 3 96 (fun _ => rfl) fun q h pre hp => by
      obtain ⟨d1, d2, d3⟩ := digit_spec s ev q
      simp only [Flow.run, Item.eval, Expr.eval, Int.cast_zero, List.append_assoc, hD' q (by omega), hD' (96 + q) (by omega),
        hq q h, List.map_cons, List.map_nil]
      rw [pick_cast (len := 3) d1 (by omega), pick_cast (len := 3) d1 (by omega), part _ _ _ d1, part _ _ _ d1,
        pick_cast (len := 1) (by rw [d2]; exact Bool.toNat_lt _) (by omega)]
      have : ∀ a b : F, (env ++ (pre ++ ([a] ++ [b]))).getD (196 + c1.width + 3 * q + 1) 0 = b := fun a b => by
        rw [← le, ← hp]; simp [List.getD_eq_getElem?_getD, add_assoc]
      rw [this, d2]
      simp only [picked, picks, d3]
      cases (look q).2.1.eval s <;> cases ev <;> simp [Tx, Ty, look, sign]
  have g3 := fun q r (hq : q < 96) (hr : r < 3) => getD_groups (fun q => [(picked Tx Ty s (look q)).getD 0 0,
    T.getD (16 * (q % 4) + 8 + mulNumber s q) 0, (picked Tx Ty s (look q)).getD 1 0]) 3 96 (fun _ => rfl) hq hr (0 : F)
  have g2 := fun q r (hq : q < 96) (hr : r < 2) =>
    getD_groups (fun q => picked Tx Ty s (look q)) 2 96 (fun _ => rfl) hq hr (0 : F)
  have lp : ((List.range 96).flatMap fun q => picked Tx Ty s (look q)).length = 192 := by
    simp [List.length_flatMap, picked, picks]
  generalize ((List.range 96).flatMap fun q => [(picked Tx Ty s (look q)).getD 0 0, T.getD (16 * (q % 4) + 8 + mulNumber s q) 0,
    (picked Tx Ty s (look q)).getD 1 0]) = u at r2 l2 g3
  generalize ((List.range 96).flatMap fun q => picked Tx Ty s (look q)) = pk at g2 lp ⊢
  have r3 : Flow.run ZMod.val (env ++ u) [Item.app ⟨4, [], [0, 1, 2, 3]⟩ (O.drop 64)] = env ++ u ++ T.drop 64 := by
    simp only [Flow.run, Item.eval, List.map_drop, o1']
    have : (T.drop 64).length = 4 := by simp [hT]
    match T.drop 64, this with
    | [_, _, _, _], _ => rfl
  obtain ⟨v, r4, l4, o4⟩ := Chain.run_itemsAt ZMod.val (c := c2) (ρ := fun i =>
      if i < 192 then 196 + c1.width + 3 * (i / 2) + 2 * (i % 2) else 196 + c1.width + 288 + (i - 192))
    (env := env ++ u ++ T.drop 64) (x := pk ++ T.drop 64) (base := 196 + c1.width + 292)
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
  simp only [timesFlowOf, hO, Flow.eval, Flow.run_append, r1, r2, r3, r4]
  have e : (env ++ u ++ T.drop 64 ++ v).length = 196 + c1.width + 292 + c2.width := by
    simp only [List.length_append, List.length_drop, le, l2, l4, hT]
  have o4' := fun w => (eval_stable n6 e w).trans o4
  have hf' : ∀ w, (env ++ u ++ T.drop 64 ++ v ++ w).getD 192 0 = (main.toNat : F) := fun w => by
    simp only [List.append_assoc]
    rw [hD' 192 (by omega)]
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
  have h0 := hf' []; have y0 := hY []
  rw [List.append_nil] at h0 y0
  simp only [Flow.run, Item.eval, List.map_cons, List.map_nil, Expr.eval, Int.cast_zero, List.append_assoc, List.range_succ, List.range_zero, List.nil_append, List.cons_append, h0, y0]
  match Y, hH with
  | [_, _, _, _, _, _, _], _ =>
    cases main <;> simp [lineEnd, finish, Slp.eval, Slp.runLines, Expr.eval]

/-- STATUS: the flow gives [k]P, for 1 ≤ k < n and finite points P of the curve in Jacobian coordinates. -/
theorem timesFlow_correct {P : P384.Point} {x y z : P384.F} (h : Rep.jac P x y z) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := timesFlow.eval ZMod.val (((timesDigits k).map (Nat.cast : ℕ → F)) ++ [x, y, z])
    Rep.jac (k • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  have e : 1 - k % 2 = (makeOdd params384.n k).2.toNat := by unfold makeOdd; split <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have := model_correct h h1 hk rfl
  rw [picks_eq _ _ _ 96 look (by decide +kernel) (by decide +kernel)] at this
  rw [timesFlow, flowOf_eval (s := signs k) (ev := (makeOdd params384.n k).2) (main := (makeOdd params384.n k).1 != K0) rfl odd_outs (by decide +kernel) rfl rfl (by decide +kernel)
    (by simp [timesDigits]) (fun q hq => ?_) ?_ rfl]
  · exact this
  · simp only [timesDigits, List.getD_eq_getElem?_getD, List.map_append]
    rw [List.getElem?_append_right (by simp)]
    by_cases c : (makeOdd params384.n k).1 = K0 <;> simp [c, bne, beq_eq_decide]
  · simp [timesDigits, e, List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, hq]

end NistP.Routines.Ifma384
