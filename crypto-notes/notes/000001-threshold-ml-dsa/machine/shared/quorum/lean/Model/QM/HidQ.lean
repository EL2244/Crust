import Model.QM.Flat
import Model.QM.SeedNum
import Model.QM.PoolT
import Model.PF2.Count
import Model.PF2.Top
namespace E2E.QM
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab fkey
variable {R : HReg} {α : Type}

theorem fullY' : Full (univ Y) := ⟨nodup_univ, mem_univ⟩
theorem read_one {τ : Type} (i : τ → QH → Prog Bytes Y (AH × τ)) (t : τ) (O : Bytes → Y)
    (h : ∀ x G, Q.pv O G (i t (.hash x)) = G (.y (O x), t)) (P : Prog Bytes Y α) (G : α × τ → Rat) :
    Q.pv O G ((liftHH P).via i t) = Q.pv O (fun a => G (a, t)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftHH, Prog.via, pv_bind]; rw [h]; exact ih _
  | coin d k ih => exact E_congr _ ih
theorem born_map {Q A β : Type} (O : Bytes → Y) (T : QP R Q A α) (f : α → β) (v : R.V) : (T.map f).born O v = (T.born O v).map f :=
  QP.born_bind_ofProg O T (fun r => Prog.ret (f r)) v
theorem two_born (E : Env) (T : QFH R) (O : Bytes → Y) : (twoQ E T).born O R.v0 = PW.twoOf E (T.born O R.v0) := by
  unfold twoQ PW.twoOf
  rw [born_map, QP.born_via]
theorem twoQ_bud (hB : PW.StBud) (E : Env) {T : QFH R} {q m : Nat} (h : BudH T q m) : Bud (twoQ E T) q m :=
  ⟨(QP.Budget.via _ (fun s x => (hB.1 E s x).1) h.1 _).map _, (QP.Budget.via _ (fun s x => (hB.1 E s x).2) h.2 _).map _⟩
theorem val_le_val (G G' : QP R Bytes Y Bool) (h : ∀ O, Q.pv O ind (G.born O R.v0) ≤ Q.pv O ind (G'.born O R.v0)) :
    val (univ Y) [] G ≤ val (univ Y) [] G' := by
  obtain ⟨z1, -, -, -, c1⟩ := exists_cov fullY' G' []
  obtain ⟨zs, hn, hp, m, c⟩ := exists_cov fullY' G z1
  rw [val_eq fullY' hn hp G c, val_eq fullY' hn hp G' (c1.mono m)]
  exact E_mono _ fun _ => by rw [ev_start, ev_start]; exact h _
/-- The dealer over the pool of rows. -/
noncomputable def playQ (E : Env) (k : FKey) (n : Nat) (T : QFH R) : QP R (Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP)) (Y ⊕ TA PW.Tb Y) Bool :=
  (T.via (PW.deal (PW.srcV PW.datOf) E k n) (fun _ => []) {}).bind fun r => .ofProg (PW.liftT (finish E k r.2.kr r.1 r.2.msgs))
theorem play_born (E : Env) (k : FKey) (n : Nat) (T : QFH R) (O : Bytes → Y) :
    (playQ E k n T).born O R.v0 = PW.play (PW.srcV PW.datOf) E k n (T.born O R.v0) := by
  unfold playQ PW.play
  rw [QP.born_bind_ofProg, QP.born_via]
  rfl
theorem realT_born (E : Env) (k : FKey) (n : Nat) (T : QFH R) (O : Bytes → Y) :
    (realT (PW.rowPool n) (playQ E k n T)).born O R.v0 = PW.realV E k n (T.born O R.v0) := by
  unfold realT PW.realV TPool.realGame
  refine congrArg (Prog.coin _) (funext fun κ => ?_)
  rw [born_map, QP.born_via, play_born]
theorem idealT_born (E : Env) (k : FKey) (n : Nat) (T : QFH R) (O : Bytes → Y) :
    (idealT (PW.rowPool n) (univ Y) (playQ E k n T)).born O R.v0 = PW.idealV PW.datOf E k n (T.born O R.v0) := by
  unfold idealT PW.idealV TPool.idealGame
  rw [born_map, QP.born_via, play_born]
theorem playQ_bud (hB : PW.StBud) (E : Env) (k : FKey) (n : Nat) {T : QFH R} {q m : Nat} (h : BudH T q m) {u : Nat} (a : T.Budget (fun _ => 0) 1 u) :
    (playQ E k n T).Budget (fun _ => 0) 1 u ∧ (playQ E k n T).Budget isAsk 0 (q + 101 * m + 3) ∧ (playQ E k n T).Budget isTry 0 (128 * m) := by
  have b : T.Budget (fun x => x.isHash + 101 * x.isMsg) 0 (q + 101 * m) :=
    Budget_le (fun _ => Nat.le_refl _) (Nat.zero_le _) (h.1.add (h.2.scale 101))
  have c : T.Budget (fun x => 128 * x.isMsg) 0 (128 * m) := Budget_le (fun _ => Nat.le_refl _) (Nat.zero_le _) (h.2.scale 128)
  exact ⟨(QP.Budget.via _ (fun _ _ => budget_zero _) a _).bind (m := 0) fun _ => .ofProg (budget_zero _),
    (QP.Budget.via _ (fun s x => (hB.2.1 _ E k n s x).1) b _).bind (m := 3) fun _ => .ofProg (hB.2.2 ..).1,
    (QP.Budget.via _ (fun s x => (hB.2.1 _ E k n s x).2) c _).bind (m := 0) fun _ => .ofProg (hB.2.2 ..).2⟩
theorem den_game (E : Env) (k : FKey) (n : Nat) (T : QFH R) (O : Bytes → Y) :
    Q.pv O ind (gameH E k n (T.den liftHH)) = Q.pv O ind (gameH E k n (T.born O R.v0)) := by
  unfold gameH QP.den
  rw [prog_via_bind, prog_bind_assoc, pv_bind, read_one (funH E k n) {} O (fun _ _ => rfl), Br.pv_read,
    Br.born_congr (fun x hx => Br.rd_mem R.y0 O hx)]
section
variable (E : Env) (k : FKey) (n : Nat) (T : QF R)
theorem real_born (O : Bytes → Y) :
    (poolReal (pool n) (prog3Q E k n T)).born O R.v0 = (pool n).realGame (prog3 E k n (T.born O R.v0)) := by
  unfold poolReal Pool.realGame prog3Q prog3
  refine congrArg (Prog.coin _) (funext fun κ => ?_)
  refine (QP.born_bind_ofProg O _ (fun r : Bool × _ => Prog.ret r.1) R.v0).trans ?_
  rw [QP.born_via, QP.born_bind_ofProg, QP.born_via]
  rfl
omit T in
theorem to_rows (hF : PW.StFront) (T : QFH R) : win (gameH E k n (T.den liftHH)) [] ≤ val (univ Y) [] (realT (PW.rowPool n) (playQ E k n T)) :=
  run_le_val fullY' _ _ [] fun O => by
    rw [den_game, realT_born, pv_under, pv_under]
    exact hF E k n _ O
omit T in
theorem to_pool (hM : PW.StMid) (T : QFH R) : val (univ Y) [] (idealT (PW.rowPool n) (univ Y) (playQ E k n T)) ≤
    val (univ Y) [] (poolReal (pool n) (prog3Q E k n (twoQ E T))) :=
  val_le_val _ _ fun O => by
    rw [idealT_born, real_born, two_born, pv_under, pv_under]
    exact hM E k n _ O
variable {T} {q m : Nat} (h1 : T.Budget Q2.isHash 1 q) (h2 : T.Budget Q2.isMsg 0 m)
include h1 h2
theorem prog3Q_bud {u : Nat} (a : T.Budget (fun _ => 0) 1 u) : (prog3Q E k n T).Budget (fun _ => 0) 1 u ∧ (prog3Q E k n T).Budget isOracle 0 (q + 98 * m + 3) ∧
    (prog3Q E k n T).Budget isTest 0 m := by
  have c1 : CostP isOracle 1 0 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have c2 : CostP isTest 0 1 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have b : T.Budget (cost3 1 0) 0 (q + 98 * m) :=
    Budget_le (fun x => by cases x <;> simp [cost3, Q2.isHash, Q2.isMsg]) (Nat.zero_le _) (h1.add (h2.scale 98))
  have c : T.Budget (cost3 0 1) 0 m := Budget_le (fun x => by cases x <;> simp [cost3, Q2.isMsg]) (Nat.le_refl _) h2
  exact ⟨(QP.Budget.via _ (fun _ _ => budget_zero _) a _).bind (m := 0) fun _ => .ofProg (budget_zero _),
    (QP.Budget.via _ (fun3_bud c1 E k n) b _).bind (m := 3) fun _ => .ofProg (liftP_bud c1 (finish_bud ..)),
    (QP.Budget.via _ (fun3_bud c2 E k n) c _).bind (m := 0) fun _ => .ofProg (liftP_bud c2 (finish_bud ..))⟩
end

theorem ar_pool {x r i p w f a b : Rat} (f0 : 0 ≤ f) (h1 : x ≤ r) (h2 : r ≤ f * (i + a) + b) (h3 : i ≤ p) (h4 : p ≤ f * (w + a) + (0 + b)) :
    x ≤ f * f * w + (f * (f * a + b + a) + b) := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h3 h4) f0
  grind
theorem ar_hid2 {x w f a b : Rat} (h : x ≤ f * f * w + (f * (f * a + b + a) + b)) : x ≤ f * (f * (w + a) + b + a) + b := by grind

theorem hidQ (hF : PW.StFront) (hM : PW.StMid) (hU : PW.StBud) (hR : PW.StRows) (hO : StGood) (hT : StmtPoolTQ) (hQ : StmtPoolQ) :
    StmtHidQ := by
  intro R E n q m T hb
  obtain ⟨h1, h2⟩ := twoQ_bud hU E hb
  refine ⟨⟨h1, h2⟩, fun u hu e he => ar_hid2 ?_⟩
  have f0 : 0 ≤ (1 + e) ^ u := Rat.pow_nonneg (Rat.add_nonneg zero_le_one' (Rat.le_of_lt he))
  have a0 := hidL_nonneg he n u q m
  have w0 := meetL_nonneg n
  have L0 := Rat.add_nonneg (Rat.mul_nonneg f0 (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg f0 a0) w0) a0)) w0
  have one : ∀ k : FKey, win (gameH E k n (T.den liftHH)) [] ≤ (1 + e) ^ u * (1 + e) ^ u *
      val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n (twoQ E T))) +
      ((1 + e) ^ u * ((1 + e) ^ u * hidL e n u q m + meetL n + hidL e n u q m) + meetL n) := fun k => by
    obtain ⟨b1, b2, b3⟩ := prog3Q_bud E k n h1 h2 ((QP.Budget.via _ (fun _ _ => budget_zero _) hu _).map _)
    obtain ⟨c1, c2, c3⟩ := playQ_bud hU E k n hb hu
    have s := hQ _ _ _ _ R (pool n) (univ Y) _ _ _ e fullY' (hO n) he _ _ (q + 101 * m + 3) (128 * m) b1 (b2.mono (by omega))
      (b3.mono (by omega)) []
    rw [show ((([] : Table Bytes Y).length : Nat) : Rat) = 0 from rfl, Rat.zero_mul] at s
    exact ar_pool f0 (to_rows E k n hF T) (hT _ _ _ _ _ _ R (PW.rowPool n) (univ Y) _ _ _ e fullY' (hR n) he _ _ _ _ c1 c2 c3)
      (to_pool E k n hM T) s
  generalize (1 + e) ^ u * ((1 + e) ^ u * hidL e n u q m + meetL n + hidL e n u q m) + meetL n = L at L0 one ⊢
  generalize (1 + e) ^ u * (1 + e) ^ u = F at one ⊢
  rw [succFH_eq]
  unfold win2
  rw [← E_mul_left]
  refine Rat.le_trans (E_mono _ (g := fun k => F * (if k.pass then
    val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n (twoQ E T))) else 0) + L) fun k => ?_) ?_
  · split
    · exact one k
    · rw [Rat.mul_zero, Rat.zero_add]; exact L0
  · rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right fkey.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this

end E2E.QM
