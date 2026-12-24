import Faest.Spec.IdealSanity
import Faest.Proof.IdealForge
import Faest.Proof.IdealOpen
import Faest.Proof.IdealSpr
import Faest.Proof.IdealGsEqA
import Faest.Proof.IdealGuess
import Faest.Proof.IdealInj
/-! The theorems of `Faest/Spec/IdealSanity.lean`. -/
namespace Faest
open Prog Ctx Ideal

theorem cipherCalls : CipherCalls := fun κ n c => by
  refine ⟨?_, fun p => ?_⟩
  · rw [← cexp_nil, cexp_congr (g := fun _ => 1) fun E hE _ => ?_, cexp_const WF.nil]
    obtain ⟨f, k, x⟩ := c
    show (if (E.answer ⟨!f, k, E.answer ⟨f, k, x⟩⟩ == x) = true then (1 : Rat) else 0) = 1
    cases f <;> simp [Cipher.answer, (hE k x).1, (hE k x).2]
  · simp only [roundTrip, Calls, AtMost, Sum.isRight, ite_true]
    exact ⟨fun h => by have := h.2 0; omega, fun h => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩⟩

theorem idealForgers : IdealForgers := fun s T b F Q qs h =>
  ⟨fun pk => Forge.up (F pk), fun pk => ⟨fun g => Forge.asks_up ((h pk).1 g), Forge.asks_up (h pk).2, Forge.calls_up _⟩,
    fun _ _ => Forge.given_up .., fun det => by simp only [advIdeal, Forge.given_up]; exact ⟨rfl, rfl⟩⟩

open Forge in
theorem reductionsIdeal : ReductionsIdeal := fun s T b hT det strong A Q qs t hA hq => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  have h1 := fun B c a w => (idealTreeOpened s T b B _ qs c a w).2 hq t (Nat.le_refl _)
  have h2 := fun e B c => (idealInj s T b ((faest s T b).work t (qs + 1))).2 e B c
  have h3 := fun B c a => (idealSPR s T b B ((faest s T b).work t (3 * qs + 3)) qs c a).2 hq
  generalize faest s T b = C at *
  have hF := adaptO_bounded hA det
  refine ⟨?_, fun e => ?_, ?_⟩
  · cases strong
    · have := h1 _ (treeO_calls hP hF true) (treeO_trees hP hF true) (treeO_narrow hP true h0)
      simp only [icmProb, treeO_eq _ (same_real _), treeO_eq _ (same_ideal _), treeGen_true, atE_adaptO] at this
      exact this
    · have hG := guardO_bounded hF
      have := h1 _ (treeO_calls hP hG false) (treeO_trees hP hG false) (treeO_narrow hP false h0)
      simp only [icmProb, treeO_eq _ (same_real _), treeO_eq _ (same_ideal _), atE_guardO, treeGen_false, atE_adaptO] at this
      exact this
  · cases strong
    · have := h2 e _ (injO_calls hP hF)
      simp only [given_injO, atE_adaptO] at this
      exact this
    · have := h2 e _ (sufInjO_calls hP hF)
      simp only [given_sufInjO, atE_adaptO] at this
      exact this
  · refine Rat.le_trans (Prp.le_of_eq' (congrArg icm (funext fun E => ?_))) (h3 _ (sprO_calls hP hF) (sprO_new hP hF))
    dsimp only
    rw [← atE_adaptO, ← sprO_eq]; rfl

theorem allowedIsShort : AllowedIsShort
  | _, _, .ro _, _ => rfl
  | C, n, .new _ sets, h => by
    simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have len (l : List (List (Nat × Nat))) (h : ∀ s ∈ l, s.length ≤ n) : l.flatten.length ≤ l.length * n := by
      induction l with
      | nil => simp
      | cons a l ih =>
        have := h a List.mem_cons_self
        have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul]; omega
    exact decide_eq_false (Nat.not_lt.2 (Nat.le_trans (len _ h.1.1.2) (Nat.mul_le_mul_right _ h.1.1.1)))

theorem isAnc_zero (b : Nat) : isAnc 0 b = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rw [isAnc]
    split
    · rfl
    · rw [ite_eq_right (Nat.not_lt_zero _)]; exact ih _ (by omega)

theorem subtreeEnds : SubtreeEnds := fun s T b E r iv => by
  refine ⟨?_, fun α h => Gs.Eq.corr_all (C := (faest s T b).withE E) (by
    show ParamsOK s.params; clear h iv r E T; cases s <;> constructor <;> decide +kernel) h r⟩
  have no (l : List Nat) : l.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 fun _ _ => nofun
  simp only [corrOutside, isAnc_zero, Bool.not_true, no, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.foldl_nil]

theorem prg_shift (C : Ctx) (k iv t) {m m'} (h : m = m') :
    C.prg k (ivAdd iv t 0) 0 m' = (C.prg k iv t m).setWidth m' := by
  subst h
  simp [prg, Inj.ivAdd_ivAdd]

theorem injFreeCovers : InjFreeCovers := fun s T b => by
  generalize faest s T b = C
  intro hem B p hB
  have hm : C.P.ncom = 2 * C.P.lam := by rw [Params.ncom, ite_eq_left hem]
  refine ⟨B.bind fun r => (Forge.up (C.hash .H4 (C.zH4 r.1 r.2.1) 128)).bind fun iv =>
    .pure (r.2.2.map fun iy => (ivAdd iv (iy.1 + C.P.L - 1) 0, iy.2.setWidth _)),
    AtMost.bind (m := 0) hB fun r => (Forge.calls_up _).map _, expect_mono _ fun E => ?_⟩
  unfold advInj
  simp only [probROM_eq, given_bind, Forge.given_up, Forge.given_pure, bind_eq, pure_eq, wp_bind, wp_pure, decide_eq_true_eq]
  refine wp_mono _ _ fun r => wp_mono _ _ fun iv => ind_mono ?_
  rintro ⟨hl, iy, h, -, k, k', h0, h1, h2⟩
  exact ⟨by rwa [List.length_map], _, List.mem_map_of_mem h, k, k', h0,
    by rw [prg_shift _ _ _ _ hm, ← h1], by rw [prg_shift _ _ _ _ hm, ← h2]⟩

def back {κ : Nat} (y : Block) (l : List (BitVec κ)) : Prog (PrpSig.cipher κ 128) (List Block) :=
  mapList (fun k => ask (S := PrpSig.cipher κ 128) (.inr ⟨false, k, y⟩)) l

theorem back_given {κ : Nat} (y) (l : List (BitVec κ)) (E) : (back y l).given E = .pure (l.map (E.dec · y)) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [back, mapList, given_bind] at ih ⊢
    rw [ih]; rfl

theorem prpGuessing : PrpGuessing := fun s T b p hp => by
  generalize faest s T b = C at hp
  obtain ⟨l, hl, rfl⟩ : ∃ l : List C.Key, l.Nodup ∧ l.length = p :=
    ⟨(Enum.elems : List C.Key).take p, Enum.nodup.sublist (List.take_sublist _ _), by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [← card_bitVec] at hp; exact hp)⟩
  refine ⟨.query (.inl 0) fun y => (back y l).bind fun xs => .pure (decide (0 ∈ xs)), fun y => ?_, ?_⟩
  · have := atMost_mapList (S := PrpSig.cipher C.P.lam 128) (p := Sum.isRight) (n := 1) (l := l)
      (f := fun k => ask (S := PrpSig.cipher C.P.lam 128) (.inr ⟨false, k, y⟩)) fun k _ => atMost_ask _
    rw [Nat.mul_one] at this
    exact this.map _
  · have e (E : C.Ciph) : (Prog.query (S := PrpSig.cipher C.P.lam 128) (.inl 0) fun y =>
        (back y l).bind fun xs => .pure (decide (0 ∈ xs))).given E =
        .query (S := PrpSig) 0 fun y => .pure (decide (0 ∈ l.map (E.dec · y))) := by
      show Prog.query _ _ = _
      congr 1; funext y
      show ((back y l).bind _).given E = _
      rw [given_bind, back_given]; rfl
    have v {E : C.Ciph} (hE : Valid E) (y) : 0 ∈ l.map (E.dec · y) ↔ y ∈ l.map (E.enc · 0) := by
      simp only [List.mem_map]
      exact ⟨fun ⟨k, h, e⟩ => ⟨k, h, by rw [← e, (hE k y).2]⟩, fun ⟨k, h, e⟩ => ⟨k, h, by rw [← e, (hE k 0).1]⟩⟩
    refine Rat.le_trans (Guess.gain 0 hl) (Prp.le_of_eq' ?_)
    simp only [e, ← cexp_nil]
    have two {a b c d : Rat} (h : a = c) (h' : b = d) : a - b = c - d := by rw [h, h']
    refine two (cexp_congr fun E hE _ => ?_) (cexp_congr fun E hE _ => ?_)
    · simp only [prpReal, prob_eq, expect_bind, expect_bits, lift, pure_bind', expect_pure, decide_eq_true_eq, v hE]
    · simp only [prpIdeal, prob_eq, expect_bind, simulate_query, simulate_pure, expect_pure]
      rw [expect_lazyPerm_fresh (t := []) rfl List.nodup_nil (Nat.two_pow_pos _), ← Guess.lsum_unused]
      simp only [List.map_nil, List.length_nil, decide_eq_true_eq, v hE]
      congr 1; decide +kernel

end Faest
