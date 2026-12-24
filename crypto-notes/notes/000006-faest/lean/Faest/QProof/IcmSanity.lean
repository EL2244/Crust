import Faest.Spec.QIdealSanity
import Faest.QProof.QSanityExt
import Faest.QProof.RunK
import Faest.Proof.IdealGuess
import Faest.Proof.IdealMu
/-! Classical adversaries in the quantum ideal-cipher model. -/
namespace Faest.QI
open Prog hiding pure bind
variable {S : Sig} {κ n m d : Nat} {α : Type}

theorem cl_ask (q : S.Q) (k) : ((Prog.query (.inl q) k : Prog (S.cipher κ n) α).classical : QProg _ m d α) =
    .query (S := S.qcipher κ n d) (.ask q) fun r => (k r).classical := rfl
theorem cl_call (c) (k) : ((Prog.query (.inr c) k : Prog (S.cipher κ n) α).classical : QProg _ m d α) =
    .query (S := S.qcipher κ n d) (.call c) fun r => (k r).classical := rfl

theorem cl_given (B : Prog (S.cipher κ n) α) (E) : (B.classical : QProg _ m d α).given E = .ofProg (B.given E) := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih =>
    cases q with
    | inl q => exact congrArg (QProg.query q) (funext ih)
    | inr c => exact ih _

theorem cl_atMost (P : (S.qcipher κ n d).Q → Bool) (P' : (S.cipher κ n).Q → Bool) (h1 : ∀ q, P (.ask q) = P' (.inl q))
    (h2 : ∀ c, P (.call c) = P' (.inr c)) (B : Prog (S.cipher κ n) α) (j) :
    (B.classical : QProg _ m d α).AtMost P (fun _ => false) j ↔ B.AtMost P' j := by
  induction B generalizing j with
  | pure a => exact Iff.rfl
  | unif i k ih => exact forall_congr' fun i => ih i j
  | query q k ih =>
    cases q with
    | inl q => rw [cl_ask]; simp only [QProg.AtMost, Prog.AtMost, ih, h1]
    | inr c => rw [cl_call]; simp only [QProg.AtMost, Prog.AtMost, ih, h2]

theorem atMost_false (B : Prog S α) (j) : B.AtMost (fun _ => false) j := by
  induction B with
  | pure a => trivial
  | unif i k ih => exact ih
  | query q k ih => exact ih

theorem qCipherExtends : QCipherExtends := fun _ _ _ _ _ _ B =>
  ⟨cl_given B, fun p => ⟨fun h => (cl_atMost _ _ (fun _ => rfl) (fun _ => rfl) B p).1 h.2, fun h =>
    ⟨(cl_atMost _ (fun _ => false) (fun _ => rfl) (fun _ => rfl) B 0).2 (atMost_false _ _),
      (cl_atMost _ _ (fun _ => rfl) (fun _ => rfl) B p).2 h⟩⟩,
    fun P j => cl_atMost _ (Sum.elim P fun _ => false) (fun _ => rfl) (fun _ => rfl) B j⟩

theorem bind_pure_ofProg {β} (p : Prog S α) (f : α → β) :
    (QProg.ofProg p : QProg S m d α).bind (fun a => .pure (f a)) = .ofProg (p.bind fun a => .pure (f a)) :=
  ext_ofProg_bind p fun a => .pure (f a)

theorem qIdealGamesExtend : QIdealGamesExtend := fun C => by
  refine ⟨fun S B O => ?_, fun B => ?_, fun B => ?_⟩
  · simp only [Ctx.qicmProb, Ctx.icmProb, cl_given, QProg.lift_ofProg, probQROM_ofProg]
  · simp only [Ctx.qinjFree, Ctx.injFree, cl_given, bind_pure_ofProg, probQROM_ofProg]
  · simp only [Ctx.qsprIdeal, Ctx.sprIdeal, cl_given, QProg.lift_ofProg, bind_pure_ofProg]
    refine congrArg _ (funext fun E => ?_)
    simp only [Ctx.advQSPR, Ctx.advSPR, ext_ofProg_simulate]
    erw [ext_ofProg_bind]
    exact probQROM_ofProg _

theorem given_indep {B : QProg (S.qcipher κ n d) m d α} (h : B.Calls 0 0) (E E') : B.given E = B.given E' := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext fun i => ih i ⟨h.1 i, h.2 i⟩)
  | query q k ih =>
    cases q with
    | ask q => exact congrArg (QProg.query q) (funext fun r => ih r ⟨h.1 r, h.2 r⟩)
    | call c => exact absurd h.2.1 (by decide)
    | super u => exact absurd h.1.1 (by decide)
  | gate U hU k ih => exact congrArg (QProg.gate U hU) (ih h)
  | measure b k ih => exact congrArg (QProg.measure b) (funext fun i => ih i ⟨h.1 i, h.2 i⟩)
  | qquery x put hk k ih =>
    refine congrArg (QProg.qquery x put hk) (ih ⟨?_, ?_⟩)
    · simpa [QProg.AtMost] using h.1
    · simpa [QProg.AtMost] using h.2

theorem given_asks {B : QProg (S.qcipher κ n d) m d α} (E) {P j} (h : B.Asks P j) :
    (B.given E).AtMost P (fun _ => false) j := by
  unfold QProg.Asks at h
  induction B generalizing j with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    cases q with
    | ask q =>
      simp only [QProg.given, QProg.AtMost] at h ⊢
      split
      · rename_i e; rw [ite_eq_left e] at h; exact ⟨h.1, fun r => ih r (h.2 r)⟩
      · rename_i e; rw [ite_eq_right e] at h; exact fun r => ih r (h r)
    | call c => exact ih _ (h _)
    | super u => exact ih _ (h _)
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put hk k ih =>
    simp only [QProg.given, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h ⊢
    exact ih h

theorem asks_given {B : QProg (S.qcipher κ n d) m d α} (E) {P j} (h0 : B.Calls 0 0)
    (h : (B.given E).AtMost P (fun _ => false) j) : B.Asks P j := by
  unfold QProg.Asks
  induction B generalizing j with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i ⟨h0.1 i, h0.2 i⟩ (h i)
  | query q k ih =>
    cases q with
    | ask q =>
      simp only [QProg.given, QProg.AtMost] at h ⊢
      split
      · rename_i e; rw [ite_eq_left e] at h; exact ⟨h.1, fun r => ih r ⟨h0.1 r, h0.2 r⟩ (h.2 r)⟩
      · rename_i e; rw [ite_eq_right e] at h; exact fun r => ih r ⟨h0.1 r, h0.2 r⟩ (h r)
    | call c => exact absurd h0.2.1 (by decide)
    | super u => exact absurd h0.1.1 (by decide)
  | gate U hU k ih => exact ih h0 h
  | measure b k ih => exact fun i => ih i ⟨h0.1 i, h0.2 i⟩ (h i)
  | qquery x put hk k ih =>
    simp only [QProg.Calls, QProg.given, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false,
      ite_false] at h h0 ⊢
    exact ih h0 h

theorem qCipherCounts : QCipherCounts := fun _ _ _ _ _ _ _ E =>
  ⟨fun h E' => given_indep h E E', fun _ _ h => given_asks E h, fun _ _ h0 h => asks_given E h0 h⟩

def SaneNumbers (C : Ctx) : Prop :=
  let p := 2 ^ (C.P.lam / 2 - 6)
  let c := C.work 0 (2 ^ 64)
  let B := C.P.tau * C.muBlocks
  let b := Ctx.nblk (2 * C.P.lam)
  B ≤ 2 ^ 50 ∧ 2 ^ 64 * B * B < 2 ^ 128 ∧ C.qidealMu p c ≤ 1 / 4 ∧ C.qepsMu C.P.lam 8 B (2 ^ 64) p c ≤ 1 / 8 ∧
  2 ^ 64 * C.bStar * C.bStar < 2 ^ 128 ∧ C.qidealTree p c ≤ 1 / 4 ∧
  1.001 * (2 * (1.1 * C.P.L + b * c) + 2 * (4 * p * p * b)) / (2 : Rat) ^ C.P.lam ≤ 1 / 64 ∧
  (1 + 2 * C.P.lam * C.P.L * C.D * 2 ^ 64 : Nat) / (2 : Rat) ^ C.P.lam ≤ 1 / 2 ^ 36

instance (C) : Decidable (SaneNumbers C) := by unfold SaneNumbers; infer_instance

theorem qIdealNumbers : QIdealNumbers := fun s T b => by
  show SaneNumbers (faest s (Levels.T0 _) false)
  clear T; cases s <;> decide +kernel

open Ideal Guess in
theorem qKeyGuessing : QKeyGuessing := fun s T b p hp => by
  have ht : 1 ≤ (faest s T b).P.tau := by show 1 ≤ s.params.tau; cases s <;> decide
  generalize faest s T b = C at hp ht
  obtain ⟨l, hl, rfl⟩ : ∃ l : List C.Key, l.Nodup ∧ l.length = p :=
    ⟨(Enum.elems : List C.Key).take p, Enum.nodup.sublist (List.take_sublist _ _), by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [← card_bitVec] at hp; exact hp)⟩
  have t0 (P : Ctx.MuQ C → Bool) (x) : (tries C (S := C.MuSig) x l).Asks P 0 := by
    have := atMost_mapList (S := C.MuSig.cipher C.P.lam 128) (p := Sum.elim P fun _ => false) (n := 0) (l := l)
      (f := fun k => ask (S := C.MuSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
    exact this
  have t1 (x) : (tries C (S := C.MuSig) x l).Calls l.length := by
    have := atMost_mapList (S := C.MuSig.cipher C.P.lam 128) (p := Sum.isRight) (n := 1) (l := l)
      (f := fun k => ask (S := C.MuSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
    rwa [Nat.mul_one] at this
  have bad : C.badNew 1 (.new 0 [[(0, 0)]]) = false := by simp [Ctx.badNew, ht]
  have X := qCipherExtends _ _ _ C.P.M 1 _ (adv C l)
  have r E := prob_adv C l E (C.muReal E) (fun x => (bits C.P.lam).bind fun k => .pure (E.enc k x)) (fun _ => rfl) rfl
  have i E := prob_adv C l E (C.muOracle false) (fun _ => bits 128) (fun _ => rfl) rfl
  refine ⟨(adv C l).classical, (X.2.1 _).2 fun o a => (t1 _).map _, (X.2.2 _ _).2 ⟨Nat.le_refl _, fun o a => (t0 _ _).map _⟩,
    (X.2.2 _ _).2 ?_, (X.2.2 _ _).2 fun o a => (t0 _ _).map _, ?_, fun h1 E hE => ?_⟩
  · refine atMost_query.2 ⟨fun h => ?_, fun o => ?_⟩
    · exact absurd (bad.symm.trans h) (by decide)
    · simp only [Nat.zero_sub, ite_self]; exact fun a => (t0 _ _).map _
  · rw [(qIdealGamesExtend C).1, (qIdealGamesExtend C).1]
    simp only [Ctx.icmProb, r, i, expect_bind, expect_pure, expect_bits]
    simp only [icm, expect_avg_comm (β := C.Ans)]
    have := avg_mono fun a : C.Ans => gain (Ctx.ivAdd (a.setWidth 128) 0 0) hl
    rw [avg_const] at this
    refine Rat.le_trans this (Prp.le_of_eq' ?_)
    exact avg_sub _ _
  · obtain ⟨k0, rfl⟩ := List.length_eq_one_iff.1 h1
    simp only [cl_given, QProg.lift_ofProg, probQROM_ofProg, r, i, expect_bind, expect_pure, expect_bits, List.map_cons,
      List.map_nil, List.mem_singleton]
    constructor
    · rw [avg_congr fun a => avg_congr fun k => ind_true (by rw [hE k k0])]; simp only [avg_const]
    · simp only [avg_ind_eq, card_bitVec, avg_const]; decide +kernel

end Faest.QI
