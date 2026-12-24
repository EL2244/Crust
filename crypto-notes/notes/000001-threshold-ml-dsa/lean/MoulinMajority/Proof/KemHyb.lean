import Moulin.Proof.Layer.Prim.Pair
import MoulinMajority.Proof.KemLaw
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {n : ℕ}

theorem avg_zero {β : Type} {p : PMF β} {F : β → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = 0) : avg p F = 0 := by
  unfold avg
  refine ENNReal.tsum_eq_zero.2 fun a => ?_
  by_cases ha : a ∈ p.support
  · simp [h a ha]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

theorem law_grows {table : Bool} {own : ℕ → Bool} {x : KemCall G} {s : KemState G} {r : x.Reply × KemState G}
    (hr : r ∈ (law k table own x s).support) : r.2.1 = s.1 ∧ ∃ t, r.2.2 = s.2 ++ t := by
  rcases x with i | ⟨i, ct⟩ <;> simp only [law] at hr
  · split_ifs at hr
    all_goals first
      | (obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, _, rfl⟩)
      | (rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, [], by simp⟩)
  · rw [PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨rfl, [], by simp⟩

theorem law_hosts {table : Bool} {own : ℕ → Bool} {x : KemCall G} {s : KemState G} {r : x.Reply × KemState G}
    (hr : r ∈ (law k table own x s).support) (hs : ∀ e ∈ s.2, k.host e.1 = e.1) : ∀ e ∈ r.2.2, k.host e.1 = e.1 := by
  rcases x with i | ⟨i, ct⟩ <;> simp only [law] at hr
  · split_ifs at hr with g
    all_goals first
      | (obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
         intro e he
         rcases List.mem_append.1 he with he | he
         · exact hs e he
         · rw [List.mem_singleton] at he; subst he; exact g.2)
      | (rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs)
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs

variable (k n)
def ownAt (β : Bool) (l : ℕ) : Bool := decide (n < l) || (decide (l = n) && β)
def notedAs (E : Option (Party G)) (b : Bool) (s : KemState G) : ℝ≥0∞ := indB (decide (b = true ∧ s.2[n]?.map (·.1) = E))
variable {k n} (p : Prog (KemCall G) KemCall.Reply Bool)

theorem noted_set {own : ℕ → Bool} {s : KemState G} (hs : n < s.2.length) :
    Hop.val (law k true own) (notedAs n none) p s = 0 := by
  refine val_zero (fun s : KemState G => n < s.2.length) (fun a s hs => ?_) (fun y s F hs hF => ?_) p hs
  · simp [notedAs, List.getElem?_eq_getElem hs, indB]
  · refine avg_zero fun r hr => hF r ?_
    obtain ⟨-, t, e⟩ := law_grows hr
    rw [e, List.length_append]; omega

theorem noted_other {own : ℕ → Bool} {h : Party G} {s : KemState G} {e : Party G × Bytes × Bytes} (hs : s.2[n]? = some e)
    (he : e.1 ≠ h) : Hop.val (law k true own) (notedAs n (some h)) p s = 0 := by
  refine val_zero (fun s : KemState G => ∃ e, s.2[n]? = some e ∧ e.1 ≠ h) (fun a s ⟨e, hs, he⟩ => ?_)
    (fun y s F ⟨e, hs, he⟩ hF => ?_) p ⟨e, hs, he⟩
  · simp [notedAs, hs, he, indB]
  · refine avg_zero fun r hr => hF r ⟨e, ?_, he⟩
    obtain ⟨-, t, et⟩ := law_grows hr
    rw [et, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1, hs]

theorem noted_host {own : ℕ → Bool} {h : Party G} (hh : k.host h ≠ h) {s : KemState G} (hs : ∀ e ∈ s.2, k.host e.1 = e.1) :
    Hop.val (law k true own) (notedAs n (some h)) p s = 0 := by
  refine val_zero (fun s : KemState G => ∀ e ∈ s.2, k.host e.1 = e.1) (fun a s hs => ?_)
    (fun y s F hs hF => avg_zero fun r hr => hF r (law_hosts hr hs)) p hs
  cases e : s.2[n]? with
  | none => simp [notedAs, e, indB]
  | some x =>
    have hx := hs x (List.mem_of_getElem? e)
    have : x.1 ≠ h := fun g => hh (g ▸ hx)
    simp [notedAs, e, this, indB]

theorem noted_none (s : KemState G) :
    Hop.val (law k true (ownAt n true)) (notedAs n none) p s = Hop.val (law k true (ownAt n false)) (notedAs n none) p s := by
  induction p generalizing s with
  | ret a => simp
  | draw q f ih => simp [ih]
  | ask y f ih =>
    rcases y with i | ⟨i, ct⟩ <;> simp only [Shared.Gauss.Tool.Hyb.val_ask, law]
    · by_cases g : s.2.length < k.m ∧ k.host i = i
      · rw [if_pos g, if_pos g, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map]
        by_cases e : s.2.length = n
        · exact congrArg _ (funext fun m => (noted_set _ (by simp; omega)).trans (noted_set _ (by simp; omega)).symm)
        · have o : ownAt n true s.2.length = ownAt n false s.2.length := by simp [ownAt, e]
          simp only [o]; exact congrArg _ (funext fun m => ih _ _)
      · rw [if_neg g, if_neg g, avg_pure, avg_pure]; exact ih _ _
    · simp only [avg_pure]; exact ih _ _
end MoulinMajority.KemHyb
