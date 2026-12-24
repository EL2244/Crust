import SeedEngine.Specified.Proof.CipherNoted
import SeedEngine.Specified.Proof.CipherRun
import SeedEngine.Specified.Proof.JoinCallsSet
/-! The calls of the solvers with the table, two rules in turn, and the price of a label at size. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open Setup.Setting (hiddenSets)
open Keyed.Proof (keyCalls partCalls longCalls)
open JoinSets

theorem blockCalls : BlockCalls := by
  refine ⟨fun E _ Y S P T X I L N B RB opens Z C a ha A K p m h => ?_, run_counts⟩
  intro D
  have kc := keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (fun z => S.short.keyOf z.2) ∅
    (hiddenSets C) a (noted (revealed T X I L.fn opens Z C A))
  have r : D.Calls Sum.isRight m := (kc _).2.1 (noted_calls ((revealed_reads X I T L.fn opens Z C ha h.2.2).of_le fun x => by cases x <;> simp))
  have k (n c) := longCalls _ _ _ _ L.Y₀ L.gen L.long (D.via L.π.asking) n c
  refine ⟨(kc 0).1.of_le fun x => by cases x <;> simp, r,
    fun hX b hb hl => (kc _).2.2 (noted_calls (revealed_hashes X I T L.fn opens Z C hX hb hl h)),
    (k 0 _).1 _ ((partCalls _ _ _ _ L.π D L.parts m).1 L.count r), fun c hc => (k 0 _).1 _ ((partCalls _ _ _ _ L.π D L.parts c).2.1 hc), ?_⟩
  rintro U n rfl
  exact ⟨(asking_calls N _).1 _ L.len (k n 0).2.1,
    fun c hc => (asking_calls N _).2 c ((k n c).2.2.2.1 ((partCalls _ _ _ _ L.π D L.parts c).2.1 hc))⟩

theorem joinedRules : JoinedRules := by
  intro I V _ _ p p'
  have e (t : I → V) : (p.andThen p').asked t = p.asked t ∪ p'.asked t := by
    induction p with
    | stop => simp [Probe.andThen, Probe.asked]
    | ask i k ih => simp [Probe.andThen, Probe.asked, ih]
  refine ⟨e, fun c c' b b' h h' => ?_⟩
  have sub : ({t | c + c' < #((p.andThen p').asked t)} : Finset (I → V)) ⊆
      univ.filter (fun t => c < #(p.asked t)) ∪ univ.filter fun t => c' < #(p'.asked t) := fun t ht => by
    have := card_union_le (p.asked t) (p'.asked t)
    simp only [mem_filter, mem_univ, true_and, e, mem_union] at ht ⊢
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Probe.Capped, add_mul]
  exact le_trans (by exact_mod_cast this) (add_le_add h h')

theorem sum_caps {B : Type} {long : B → Prop} {cap : B → ℕ} {x y : ℝ} (hx : x = 2 ^ 128) (hy : y ≤ 1 / 2 ^ 390) (l : List B) (caps : List ℕ)
    (h : List.Forall₂ (fun b c => cap b ≤ c) (l.filter long) caps) :
    2 * (l.map fun b => if long b then (cap b * (cap b - 1) / 2 / x + y : ℝ) else 0).sum ≤ namePrice caps := by
  subst hx
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  induction l generalizing caps with
  | nil => cases h; simp
  | cons b l ih =>
    by_cases c : long b
    · rw [List.filter_cons_of_pos (by simpa using c)] at h
      obtain _ | ⟨k, h⟩ := h
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, if_pos c, ← Nat.cast_choose_two, ← Nat.cast_choose_two]
      exact add_le_add (add_le_add (by gcongr) hy) (ih _ h)
    · rw [List.filter_cons_of_neg (by simpa using c)] at h
      rw [List.map_cons, List.sum_cons, if_neg c, zero_add]
      exact ih _ h

theorem namePriced : NamePriced := by
  intro E Y S P L N z caps a b h
  have := sum_caps (long := L.long) (cap := N.cap) (x := Fintype.card L.Blk) (by exact_mod_cast a) b _ caps h
  rwa [List.map_ofFn, List.sum_ofFn] at this

end SeedEngine.Specified.Proof
