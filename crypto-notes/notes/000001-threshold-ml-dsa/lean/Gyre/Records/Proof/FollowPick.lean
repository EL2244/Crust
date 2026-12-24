import Gyre.Records.Proof.Mimic
import Gyre.Reshare.Proof.Program
/-! # Picks, slices and the place of a resharing -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- A pick reads the vectors of the givers alone. -/
theorem pick_congr (c : Committee p) (J : Finset (Party p)) {v v' : Party p → List Fq}
    (h : ∀ i ∈ J, ∀ k : Fin (5 * 256), (v i).getD k 0 = (v' i).getD k 0) : pick c J v = pick c J v' := by
  have fit (G : Finset (Party p)) (hG : G ⊆ J) :
      (fun P : Fin (5 * 256) → Poly p => ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = (v i).getD k 0) =
        fun P : Fin (5 * 256) → Poly p => ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = (v' i).getD k 0 :=
    funext fun P => propext (forall_congr' fun k => and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i (hG hi)])
  unfold pick; dsimp only
  rw [filter_congr (q := fun G => ∃ P : Fin (5 * 256) → Poly p, ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = (v' i).getD k 0)
    fun G hG => exists_congr fun P => iff_of_eq (congrFun (fit G (mem_powersetCard.1 hG).1) P)]
  refine Option.map_congr fun G hG => ?_
  rw [fit G (mem_powersetCard.1 (mem_filter.1 (mem_toList.1 (List.mem_of_mem_head? hG))).1).1]
theorem nth_less (v : Vec 5 Fq) (w : Long) (k : Fin (5 * 256)) : nth (less v w) k = nth w k - v k := by
  have h : k.val < 2 ^ 25 := k.2.trans (by norm_num)
  unfold nth; rw [dif_pos h, dif_pos h]; simp [less, nth]
theorem less_zero (w : Long) : less 0 w = w := by funext c; simp [less, nth]
theorem getD_slices {L : List (Party p)} {v : List Fq} (hv : ∀ l : Party p, (slice v l).length = 1280) {l} (hl : l ∈ L) (k : Fin (5 * 256)) :
    (L.flatMap (slice v)).getD (1280 * L.idxOf l + k.val) 0 = (slice v l).getD k 0 := by
  rw [← Reshare.flatMap_slice (slice v) hv L (L.idxOf l) l (List.getElem?_idxOf hl)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, show k.val < 1280 from k.2]
/-- Where a resharing sends its shares. -/
theorem place_tell {s : State p π} {x : Proc p π} {old R r V v k} (hj : x.job = .reshare old R r) (hV : x.script = some V)
    (h : (place Γ H E s x).1 = .tell v k) : V.rest.length = 2 ∧ ∀ l : Party p, (slice v l).length = 1280 := by
  unfold place at h; rw [hV] at h
  split at h
  · rename_i e _; cases e
    simp only [hj, Job.task, Reshare.program_reshare] at h
    split at h
    · rcases Reshare.moveRest_run (S := Fq) (Reshare.gifts R.com _ _) V.rest with ⟨-, e⟩ | ⟨-, e⟩ | ⟨a, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] at h <;> cases h
      exact ⟨by rw [a]; rfl, fun l => by rw [Reshare.slice_gifts, Reshare.length_gift]⟩
    · rw [Plan.stop_run] at h; cases h
  · cases h
theorem noted_tell {s : State p π} {n : ℕ} {x v k old R r} (hx : s.procs[n]? = some x) (h : (place Γ H E s x).1 = .tell v k)
    (hj : x.job = .reshare old R r) (gf) :
    noted Γ H E s gf (.release n) = update gf n fun l k => if l ∈ p.C then 0 else (slice v l).getD k 0 := by
  simp only [noted, hx, h, hj]
theorem noted_cases (s : State p π) (mv : Move p π) : (∀ gf, noted Γ H E s gf mv = gf) ∨ ∃ n x v k old R r, mv = .release n ∧
    s.procs[n]? = some x ∧ (place Γ H E s x).1 = .tell v k ∧ x.job = .reshare old R r := by
  cases mv <;> try exact .inl fun _ => rfl
  rename_i n
  cases hx : s.procs[n]? with
  | none => exact .inl fun _ => by simp only [noted, hx]
  | some x =>
    by_cases c : ∃ v k old R r, (place Γ H E s x).1 = .tell v k ∧ x.job = .reshare old R r
    · obtain ⟨v, k, old, R, r, a, b⟩ := c; exact .inr ⟨n, x, v, k, old, R, r, rfl, hx, a, b⟩
    · refine .inl fun _ => ?_
      simp only [noted, hx]; split
      · exact absurd ⟨_, _, _, _, _, ‹_›, ‹_›⟩ c
      · rfl
theorem noted_noted (s : State p π) (gf mv) : noted Γ H E s (noted Γ H E s gf mv) mv = noted Γ H E s gf mv := by
  rcases noted_cases (Γ := Γ) (H := H) (E := E) s mv with h | ⟨n, x, v, k, old, R, r, rfl, a, b, c⟩
  · exact h _
  · rw [noted_tell a b c, noted_tell a b c, update_idem]
end Gyre.Records
