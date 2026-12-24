import Refine.SeedEngineFirm.Proof.Honest.Track.Base
import Refine.SeedEngineFirm.Proof.Honest.Fit
import Refine.SeedEngine.Proof.Run.Part
/-! # The words of a commit cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}

theorem ring_of {c i : ℕ} (hi : i < (ringsOf P c).length) : (ringsOf P c)[i]! = (testAt P c i).ring := by
  rw [getElem!_pos _ i hi, testAt, getElem!_pos (tallies P)[c]!.tests.val i (by simpa [ringsOf] using hi)]; exact List.getElem_map _
/-- The words of ring i come from lanes that cancel. -/
theorem words_zero (hP : FirmOk P) {aes setup seed k} {x : ℕ → Member} {r c i} (A : OneSetup P.terms setup seed (preparers P) k)
    (e : commitIn P r = some c) (hi : i < (ringsOf P c).length) {ring} (er : (testAt P c i).ring = ring)
    (hx : ∀ j ∈ members (preparers P), ∀ l ∈ members (preparers P), (x j).plan = P ∧ (x j).me = j ∧ (x j).views = (x l).views)
    {lanes n} (el : unitRing (classOf ring) = lanes) (en : wordCount (deg P) ring 1 = n) (hn : n < 2 ^ 32) :
    ∃ y : ℕ → Vec, (∀ j ∈ members (preparers P), ((x j).words aes (k j) r)[(worded P r).length + i]! = wholeOf (deg P) ring 1 (y j)) ∧
      (∀ j, ∃ (I : Finset (ℕ × ℕ)) (w : _) (z : _), y j = combine lanes n I w z) ∧
      combine lanes n (members (preparers P)) (weightsAt P.terms (preparers P) · 0) y = .zero lanes n := by
  obtain ⟨j0, h0⟩ := card_pos.1 (show 0 < (members (preparers P)).card by have := hP.parties.2.2.1; omega)
  obtain ⟨lt, cr⟩ := Plans.commitIn_lt P e
  have hr : r ≤ rounds P := by
    have := (hP.tallies.2 _ (List.getElem_mem lt)).rounds.2
    rw [getElem!_pos (tallies P) c lt] at cr; omega
  have com : committed P r = ringsOf P c := by rw [committed, e]; rfl
  have la : (worded P r).length + i < (asks P r).length := by simp [asks, com, hi]
  have ask : (asks P r)[(worded P r).length + i]! = askFor ring n (0, 1) := by
    rw [asks, getElem!_pos _ _ (by simp [com, hi]), List.getElem_append_right (by omega), List.getElem_map, ← en, ← er, ← ring_of hi,
      getElem!_pos _ i hi]
    simp only [Nat.add_sub_cancel_left, com]
  have a1 : askRing (askFor ring n (0, 1)) = lanes := by rw [askRing, Plans.classNo_ask, el]
  have a2 : (askFor ring n (0, 1)).count.val = n := Build.word_val hn
  have z := (SeedEngineFirm.Proof.wordsCancel aes _ _ _ _ k (wordLabel (x j0).views[0]! r (x j0).views[r - 1]!) _ _ hP.terms A
    (Plans.asks_ok hP hr) _ la).2 (Subset.refl _) 0
  rw [ask, a1, a2] at z
  refine ⟨_, fun j hj => ?_, fun j => ?_, z (by simp [askFor, Build.word_val]) (by simp [askSpan, askFor, Build.word_val])⟩
  · obtain ⟨p, m, v⟩ := hx j hj j0 h0
    simp only [Member.words, p, m, v]
    rw [getElem!_pos _ _ (by simpa using la), List.getElem_map, List.getElem_range, if_neg (by omega), Nat.add_sub_cancel_left, com, ring_of hi, er]
  · simp only [wordOf, ask, a1, a2]; exact ⟨_, _, _, rfl⟩
theorem lanes_zero {S : Type} [Zero S] {n : ℕ} {g : ℕ → S} (h : (List.range n).map g = List.replicate n 0) {i} (hi : i < n) : g i = 0 :=
  List.eq_of_mem_replicate (h ▸ List.mem_map_of_mem (List.mem_range.2 hi))
/-- Sums of lanes that cancel cancel. -/
theorem joined_zero {U : Finset ℕ} {w : ℕ → R} {n : ℕ} {g : ℕ → R} {y : ℕ → ℕ → R} (h : ∀ a < n, ∑ j ∈ U, w j * y j a = 0) :
    ∑ j ∈ U, w j * ∑ a ∈ range n, g a * y j a = 0 := by
  simp only [mul_sum, mul_left_comm (w _)]
  rw [sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a (mem_range.1 ha), mul_zero]

theorem wordsK (hP : FirmOk P) (ht : TestOk fieldK P t) : WordsIn fieldK P t := fun aes setup seed k x r c i A e hi et hx => by
  obtain ⟨y, e1, -, z⟩ := words_zero (aes := aes) hP A e hi (ring := .K) (et ▸ ht.ring) hx (lanes := .Bit) (n := 256 / deg P) rfl rfl
    ((Nat.div_le_self ..).trans_lt (by decide))
  rw [sum_congr rfl fun j hj => by rw [e1 j hj]]
  simpa [wholeOf, fieldK, checkK, Vec.ks, weightsAt] using joined_zero (g := (gen ^ ·)) fun a ha => lanes_zero (Vec.k.inj z) ha
theorem wordsF (hP : FirmOk P) (ht : TestOk fieldF P t) : WordsIn fieldF P t := fun aes setup seed k x r c i A e hi et hx => by
  obtain ⟨y, e1, e2, z⟩ := words_zero (aes := aes) hP A e hi (ring := .F) (et ▸ ht.ring) hx (lanes := .Residue) (n := 11) rfl rfl (by decide)
  refine (sum_congr rfl fun j hj => ?_).trans (joined_zero (n := 11) (g := (genF ^ ·)) (w := fun j => inF (weightQ (preparers P) j 0))
    (y := fun j a => inF ((y j).qs.getD a 0)) fun a ha => ?_)
  · obtain ⟨I, w, u, e3⟩ := e2 j
    have len : (y j).qs.length = 11 := by simp [e3, combine, Vec.qs]
    rw [e1 j hj]
    refine congrArg _ ?_
    show fOf ((((y j).qs.map ZMod.val).drop (11 * 0)).take 11) = _
    rw [List.drop_zero, List.take_of_length_le (by simp [len]), Rings.fOf_eq, List.length_map, len]
    refine sum_congr rfl fun a ha => ?_
    have ha : a < (y j).qs.length := len ▸ mem_range.1 ha
    rw [mul_comm, List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha, List.getElem_map, ← Residue.inF_nat, ZMod.natCast_zmod_val]
  · simpa only [map_sum, map_mul, map_zero, toF_eq, weightsAt] using congrArg toF (lanes_zero (Vec.q.inj z) ha)
theorem wordsP (hP : FirmOk P) (ht : TestOk fieldP P t) : WordsIn fieldP P t := fun aes setup seed k x r c i A e hi et hx => by
  obtain ⟨y, e1, e2, z⟩ := words_zero (aes := aes) hP A e hi (ring := .P26) (et ▸ ht.ring) hx (lanes := .Short) (n := 26) rfl rfl (by decide)
  refine (sum_congr rfl fun j hj => ?_).trans (joined_zero (n := 26) (g := (genP ^ ·)) (w := fun j => inP (weight pointS (-(0 : ℕ)) (preparers P) j))
    (y := fun j a => inP ((y j).ss.getD a 0)) fun a ha => ?_)
  · obtain ⟨I, w, u, e3⟩ := e2 j
    have len : (y j).ss.length = 26 := by simp [e3, combine, Vec.ss]
    rw [e1 j hj]
    refine congrArg _ ?_
    show pOf ((((y j).ss.map ZMod.val).drop (26 * 0)).take 26) = _
    rw [List.drop_zero, List.take_of_length_le (by simp [len]), pOf_eq, List.length_map, len]
    refine sum_congr rfl fun a ha => ?_
    have ha : a < (y j).ss.length := len ▸ mem_range.1 ha
    rw [mul_comm, getElem!_pos _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha, List.getElem_map, ← inP_nat, ZMod.natCast_zmod_val]
  · have := congrArg Later.toT (lanes_zero (Vec.ten.inj z) ha)
    simp only [map_sum, map_mul, map_zero] at this
    exact this
theorem wordsL (hP : FirmOk P) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 32) (ht : TestOk (fieldL (deg P) n) P t) : WordsIn (fieldL (deg P) n) P t :=
    fun aes setup seed k x r c i A e hi et hx => by
  obtain ⟨y, e1, -, z⟩ := words_zero (aes := aes) hP A e hi (ring := .L _) (et ▸ ht.ring) hx (lanes := .Z 32#usize) (n := 256 / deg P) rfl rfl
    ((Nat.div_le_self ..).trans_lt (by decide))
  obtain ⟨dm, dn⟩ := degree_of hP.terms
  have z : (List.range (256 / deg P)).map (fun a => ∑ j ∈ members (preparers P), weightZ P.terms 32 (preparers P) j 0 * ((y j).ls 32).getD a 0) =
      List.replicate (256 / deg P) 0 := by
    exact (map_readAt_self _).symm.trans ((congrArg (Vec.ls 32) z).trans (map_readAt_self _))
  have := congrArg (down h2) (joined_zero (g := (genL 32 ^ ·)) fun a ha => lanes_zero z ha)
  rw [map_sum, map_zero] at this
  refine (sum_congr rfl fun j hj => ?_).trans this
  rw [e1 j hj, map_mul, weightZ, Gather.weight_down dm h1 h2 (h := P.terms.n.val) (by have := hP.terms.2.2.2.2.1; omega) ht.plan.2.1
    (lt_of_member ht.plan.2.1 hj), Gather.slot_down dm h1 h2, down_eq]
  simp [wholeOf, fieldL, Vec.ls, weightZ]
theorem commit_words : CommitWords := fun P hP c hc t ht => by
  have r := rules hP ((hP.tallies.2 c hc).tests t ht)
  generalize t.ring = ring at r ⊢
  cases ring
  case K => exact wordsK hP r
  case F => exact wordsF hP r
  case L => exact wordsL hP r.2.1 (by have := hP.rings.1; omega) r.2.2
  all_goals exact wordsP hP r

end Refine.SeedEngineFirm.Honest.Track
