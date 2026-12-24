import Faest.QProof.GuessConcrete
import Faest.QProof.QSanityCoherent
/-! A forger that runs with probability `2^-λ` and aborts otherwise meets the hypotheses of all rows. -/
namespace Faest
open Prog Ctx QProg
variable {m d N : Nat} {S S' : Sig} {α β σ : Type}

theorem zero_short (ψ : QState d) : qnorm (applyGate (fun _ _ => 0) ψ) ≤ qnorm ψ := by
  have : applyGate (fun _ _ => 0) ψ = fun _ => 0 := by funext i; simp [applyGate, Prog.sumFin_eq, lsum_zero]
  rw [this]
  have z : qnorm (fun _ : Fin d => (0 : Rat)) = 0 := by simp [qnorm, Prog.sumFin_eq, lsum_zero]
  rw [z]; exact qnorm_nonneg ψ

def Ctx.dilute (C : Ctx) (A : C.QForger) : C.QForger :=
  ⟨A.d, fun pk => .unif (2 ^ C.P.lam - 1) fun i =>
    if i.val = 0 then A.run pk else .gate (fun _ _ => 0) zero_short (.pure ([], []))⟩

/-- After coins alone (`c = true`) or classical steps, all but one of `N + 1` branches abort. -/
inductive Dil (N : Nat) (c : Bool) : QProg S m d α → Prop
  | base (k) : (∀ i : Fin (N + 1), i.val ≠ 0 → ∃ r, k i = .gate (fun _ _ => 0) zero_short r) → Dil N c (.unif N k)
  | unif (n k) : (∀ i, Dil N c (k i)) → Dil N c (.unif n k)
  | query (q k) : c = false → (∀ r, Dil N c (k r)) → Dil N c (.query q k)

theorem Dil.weak {c} {p : QProg S m d α} (h : Dil N c p) : Dil N false p := by
  induction h with
  | base k h => exact .base k h
  | unif n k _ ih => exact .unif n k ih
  | query q k _ _ ih => exact .query q k rfl ih
theorem Dil.pre (p : Prog S α) {f : α → QProg S m d β} (h : ∀ a, Dil N false (f a)) :
    Dil N false ((ofProg p).bind f) := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact .unif n _ ih
  | query q k ih => exact .query q _ rfl ih
theorem Dil.bind {c} {p : QProg S m d α} (h : Dil N c p) (f : α → QProg S m d β) : Dil N c (p.bind f) := by
  induction h with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨r.bind f, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ ih
  | query q k e _ ih => exact .query q _ e ih
theorem Dil.simulate {c} {p : QProg S m d α} (h : Dil N c p) (g : Prog.Handler S S' σ) (ov s) :
    Dil N c (p.simulate g ov s) := by
  induction h generalizing s with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨r.simulate g ov s, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ fun i => ih i s
  | query q k e _ ih => subst e; exact Dil.pre _ fun r => ih r.1 r.2
theorem Dil.lift {c} {p : QProg S m d α} (h : Dil N c p) (g : (q : S.Q) → Prog S' (S.R q)) :
    Dil N c (p.lift g) := by
  induction h with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨r.lift g, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ ih
  | query q k e _ ih => subst e; exact Dil.pre _ ih
theorem Dil.stopAt {p : QProg (RO m) m d α} (h : Dil N true p) (t n j) : Dil N true (p.stopAt t n j) := by
  induction h with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨r.stopAt t n j, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ ih
  | query q k e => cases e
theorem Dil.punct {C : Ctx} {p : QProg C.WSig C.P.M d α} (h : Dil N true p) (sel) : Dil N true (C.punct sel p) := by
  induction h with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨C.punct sel r, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ ih
  | query q k e => cases e
theorem Dil.pick {C : Ctx} {p : QProg C.WSig C.P.M d α} (h : Dil N true p) (sel j) : Dil N true (C.pick sel p j) := by
  induction h with
  | base k h => exact .base _ fun i e => let ⟨r, x⟩ := h i e; ⟨C.pick sel r j, by rw [x]; rfl⟩
  | unif n k _ ih => exact .unif n _ ih
  | query q k e => cases e

theorem avg_first (f : Fin (N + 1) → Rat) (h : ∀ i, i.val ≠ 0 → f i = 0) : avg f = f 0 / (N + 1 : Nat) := by
  have : f = fun i => f 0 * ind (i = 0) := funext fun i => by
    by_cases e : i = 0
    · subst e; simp [ind_true]
    · rw [ind_false e, h i fun x => e (Fin.ext x), Rat.mul_zero]
  rw [this, avg_mul_left, avg_ind_eq, card_fin, Rat.div_def, Rat.div_def]; simp [ind_true]

theorem gate0_run (H : Fn m) (r : QProg (RO m) m d Bool) (ψ) :
    (QProg.gate (fun _ _ => 0) zero_short r).run H ψ b2r = 0 := by
  have e : applyGate (fun _ _ => 0) ψ = fun _ => 0 := by funext i; simp [applyGate, Prog.sumFin_eq, lsum_zero]
  rw [QProg.run, runK_gate, e]
  exact runK_zeroState H r b2r

theorem Dil.run {c} {p : QProg (RO m) m d Bool} (h : Dil N c p) (H : Fn m) :
    p.run H (qinit d) b2r ≤ 1 / (N + 1 : Nat) := by
  induction h with
  | base k h =>
    show avg (fun i => (k i).run H (qinit d) b2r) ≤ _
    rw [avg_first _ fun i e => by obtain ⟨r, x⟩ := h i e; rw [x, gate0_run], Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans ((run_QF H _ b2r_range).le _) (qnorm_init_le d))
      (Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (Nat.succ_pos N))))
  | unif n k _ ih => exact avg_le ih
  | query q k _ _ ih => exact ih _
theorem Dil.prob {c} {p : QProg (RO m) m d Bool} (h : Dil N c p) : probQROM p ≤ 1 / (N + 1 : Nat) := by
  obtain ⟨L, _, _, a, _⟩ := exists_list p p 0
  rw [probQROM_eq a]; exact Es_le h.run

theorem gap_le {a b η ε : Rat} (h : a ≤ ε) (hb : 0 ≤ b) (hη : 0 ≤ η) (hε : 0 ≤ ε) : max 0 (a - (1 + η) * b) ≤ ε := by
  have := Rat.mul_nonneg (a := 1 + η) (by grind) hb
  grind

attribute [local irreducible] Params.M
variable {C : Ctx}
theorem Dil.sim {p : QProg C.WSig C.P.M d α} (h : Dil N true p) (ro : Query → Prog S C.Ans) (ov pk body)
    (fin : α → C.View → Prog C.O β) : Dil N false (C.qSimRun ro ov pk body p fin) :=
  ((h.simulate _ _ _).bind _).weak

theorem fam_le {F : C.QFam d α} (h : ∀ sel pk, Dil N true (F sel pk)) (fin qs mode q) {η} (h0 : 0 ≤ η) :
    C.AdvLe qs mode η (1 / (N + 1 : Nat)) (1 / (N + 1 : Nat)) F fin ∧ C.guessAdvOf F q qs ≤ 1 / (N + 1 : Nat) := by
  have e : (0 : Rat) ≤ 1 / (N + 1 : Nat) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (Nat.succ_pos N)))
  have t : Dil N false (C.qTreeAdv F fin) := Dil.pre _ fun _ => (h _ _).sim ..
  have p (pk) : Dil N false (C.qPrgAdv F fin pk) :=
    .unif _ _ fun _ => Dil.pre _ fun _ => Dil.pre _ fun _ => (h _ _).sim ..
  refine ⟨⟨?_, gap_le (Dil.pre _ fun _ => p _).prob (probQROM_nonneg _) h0 e⟩, ?_⟩
  · cases mode
    · exact gap_le (t.lift _).prob (probQROM_nonneg _) h0 e
    · exact fun _ _ => gap_le ((t.lift _).lift _).prob (probQROM_nonneg _) h0 e
    · intro l _ J _
      have a : Dil N false (C.qPrpAdv (C.qMuAdv (C.qTreeAdv F fin) l) J) := ((t.lift _).simulate _ _ _).bind _
      have a' : C.qPrpReal (C.qPrpAdv (C.qMuAdv (C.qTreeAdv F fin) l) J) ≤ 1 / (N + 1 : Nat) :=
        (Dil.pre _ fun k => a.lift (C.qPrpRealOracle k)).prob
      exact gap_le a' (probQROM_nonneg _) h0 e
  · exact ((Dil.pre _ fun _ => .unif _ _ fun _ => (((((h _ _).lift _).stopAt _ _ _).bind _).weak)).bind _).prob

theorem ite_ind {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : P a) (hb : P b) : P (if c then a else b) := by
  split <;> assumption

theorem dilute_atMost {A : C.QForger} {pk p p' n} (h : (A.run pk).AtMost p p' n) :
    ((C.dilute A).run pk).AtMost p p' n := fun _ =>
  ite_ind (P := fun x : QProg C.WSig C.P.M A.d _ => x.AtMost p p' n) h trivial

theorem card_keys : ((2 ^ C.P.lam - 1 + 1 : Nat) : Rat) = 2 ^ C.P.lam := by
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]; simp

theorem dilute_game (A : C.QForger) (rho : Prog C.O C.Key) :
    probQROM ((ofProg C.keyGen).bind fun (k, pk) => C.qEufWith rho (C.dilute A) k pk) =
      (1 / 2 ^ C.P.lam : Rat) * probQROM ((ofProg C.keyGen).bind fun (k, pk) => C.qEufWith rho A k pk) := by
  rw [probQROM_keyGen, probQROM_keyGen, ← expect_mul_left]
  refine congrArg _ (funext fun (k, pk) => ?_)
  refine (probQROM_unif _ _).trans ?_
  rw [avg_first _ fun i e => ?_, card_keys]
  · show probQROM (C.qEufWith _ A k pk) / _ = 1 / _ * probQROM (C.qEufWith _ A k pk)
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  · show probQROM ((QProg.simulate (d := A.d) _ _ (if i.val = 0 then A.run pk else _) _).bind _) = 0
    rw [ite_eq_right e]
    exact (probQROM_congr (p' := .pure false) fun H => (gate0_run H _ _).trans (by simp [QProg.run, b2r])).trans rfl

theorem qRowsWitness : QRowsWitness := fun C A => by
  refine ⟨C.dilute A, ?_⟩
  intro ε
  have hε : ε = 1 / (2 ^ C.P.lam - 1 + 1 : Nat) := by rw [card_keys]
  have b (pk) : Dil (2 ^ C.P.lam - 1) true ((C.dilute A).run pk) := .base _ fun i e => ⟨_, ite_eq_right e⟩
  have me (rho pk) : Dil (2 ^ C.P.lam - 1) true (C.memo rho ((C.dilute A).run pk)) := ((b pk).simulate _ _ _).bind _
  refine ⟨fun _ _ h pk => ⟨fun t => dilute_atMost ((h pk).1 t), dilute_atMost (h pk).2⟩,
    fun _ h pk msg => dilute_atMost (h pk msg), dilute_game A _, fun _ => dilute_game A _,
    fun q qs mode η h0 => ⟨fun F hF fin => ?_, fun n F hF => ?_⟩, fun r _ => ?_⟩
  · have h : ∀ sel pk, Dil (2 ^ C.P.lam - 1) true (F sel pk) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact fun _ _ => me _ _
      · exact fun _ _ => me _ _
      · exact fun _ _ => ((me _ _).punct _).bind _
    have := fam_le h fin qs mode q h0
    rw [hε]
    exact ⟨this.1, ((Dil.pre _ fun _ => Dil.pre _ fun _ => (h _ _).sim ..).bind _).prob,
      (((Dil.pre _ fun _ => Dil.pre _ fun _ => (h _ _).sim ..).simulate _ _ _).bind _).prob, this.2⟩
  · have h : ∀ sel pk, Dil (2 ^ C.P.lam - 1) true (F sel pk) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact fun _ _ => .unif _ _ fun _ => (me _ _).pick _ _
      · exact fun _ _ => ((me _ _).punct _).bind _
    rw [hε]; exact fam_le h _ qs mode q h0
  · have i : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
    have up (x : Nat) (hx : 1 ≤ x) : ε ≤ (x : Rat) / 2 ^ C.P.lam := by
      show 1 / _ ≤ _; rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hx) i
    refine ⟨qdiv_nn (by decide) _, ?_, fun _ _ =>
      up _ (Nat.le_trans (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.le_add_left _ _))⟩
    unfold QRow.g; split
    · have := up _ (Nat.two_pow_pos C.P.lam)
      rwa [show ((2 ^ C.P.lam : Nat) : Rat) = 2 ^ C.P.lam by simp, Rat.div_def, Rat.mul_inv_cancel _
        (Rat.ne_of_gt (Rat.pow_pos (by decide)))] at this
    · have := up _ (Nat.two_pow_pos r.lg)
      rwa [show ((2 ^ r.lg : Nat) : Rat) = 2 ^ r.lg by simp] at this

end Faest
