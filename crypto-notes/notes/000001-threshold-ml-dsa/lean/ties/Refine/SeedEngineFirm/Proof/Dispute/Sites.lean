import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngineFirm.Proof.Vectors.Loads
/-! # The spots of a firm batch keep their bounds -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Vectors
variable {P : Plan} {p i : ℕ} {c : Carrier}

/-- The vector that carries a place holds it alone, or in a bundle. -/
theorem carrier_cases (h : carrier P p = some c) : c.loads = loads P (step P p).round.val ∧ c.i < c.loads.length ∧
    (c.load.carry = .plain p ∧ c.first = 0 ∨ ∃ s, c.load.carry = .packed s ∧ ∃ e ∈ s, e.1 = p ∧ c.first = e.2.2) := by
  obtain ⟨⟨a, k⟩, ha, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hk, ea⟩ := List.mem_zipIdx' ha
  have get : (loads P (step P p).round.val)[k]! = a := by rw [getElem!_pos _ k hk, ea]
  dsimp only at e
  split at e
  · next q hq =>
    split at e
    · next k' => cases e; exact ⟨rfl, hk, .inl ⟨by rw [Carrier.load, get, hq, k'], rfl⟩⟩
    · cases e
  · next s hs =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨rfl, hk, .inr ⟨s, by rw [Carrier.load, get, hs], b, List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb, rfl⟩⟩
  · cases e
theorem before_le {α : Type} [Inhabited α] (L : List α) (f : α → ℕ) {p q : α → Bool} (h : ∀ a, p a → q a) {i : ℕ} (hi : i < L.length)
    (hq : q L[i]!) : (((L.take i).filter p).map f).sum + f L[i]! ≤ ((L.filter q).map f).sum := by
  rw [getElem!_pos L i hi] at hq ⊢
  have a : ((L.take i).filter p ++ [L[i]]).Sublist ((L.take (i + 1)).filter q) := by
    rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons_of_pos hq]
    exact (List.monotone_filter_right _ h).append (by simp)
  simpa using ((a.trans ((List.take_sublist _ _).filter _)).map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem le_most {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ Build.most l := by
  induction l with
  | nil => cases h
  | cons b l ih => rcases List.mem_cons.1 h with rfl | h; exacts [le_max_left .., (ih h).trans (le_max_right ..)]
theorem deg_bounds (P : Plan) : 2 ≤ deg P ∧ deg P ≤ 8 := by unfold deg degreeOf degree; split_ifs <;> omega

theorem site_bounded (h : Laid P) (run : P.run = false) {bits} (hb : bits ≤ 22) (ring : FirmRing bits (step P p).ring)
    (top : ∀ k < 4, SeedEngineFirm.reach P k ≤ streamEnd k) (hp : Padded P p i) (hc : carrier P p = some c) (rid g B) :
    Bounded (siteOf P rid g p c i B) := by
  obtain ⟨e, hi, kind⟩ := carrier_cases hc
  obtain ⟨lt, lane, -⟩ := hp
  obtain ⟨-, -, -, r1, r2, -⟩ := h.steps p lt
  have mem : c.load ∈ c.loads := by rw [Carrier.load, getElem!_pos c.loads _ hi]; exact List.getElem_mem _
  have m := deg_bounds P
  have low : classOf (step P p).ring < 4 := by
    rcases ring with (r | r | r | r) | (r | r) | ⟨k, -, ⟨r, -⟩ | ⟨r, -⟩⟩ <;> simp [r, classOf]
  have all : reachIn P (step P p).round.val (classOf (step P p).ring) ≤ streamEnd (classOf (step P p).ring) :=
    (le_most (List.mem_map_of_mem (List.mem_range'_1.2 ⟨r1, by omega⟩))).trans (top _ low)
  rw [reachIn, ← e, max_le_iff] at all
  rcases load_cases (spaced h) r1 r2 (e ▸ mem) with ⟨s, most, k⟩ | ⟨q, k⟩
  · obtain ⟨e', -⟩ | ⟨s', e', a, ha, rfl, first⟩ := kind
    · rw [k.carry] at e'; cases e'
    obtain rfl : s = s' := by rw [k.carry] at e'; cases e'; rfl
    obtain ⟨-, same, -, -, -, fits⟩ := k.places a ha
    have packed : c.load.Packed := ⟨_, k.carry⟩
    have full := k.full.1
    have count := k.count
    have one := le_most (l := ((c.loads.filter (classOf ·.ring = classOf (step P a.1).ring)).filter (·.Packed)).map
      (·.count * if classOf (step P a.1).ring = 0 then deg P else 1))
      (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_filter.2 ⟨mem, by simp [same]⟩, by simpa using packed⟩))
    have cover := before_le c.loads (p := (·.Packed)) (q := (·.Packed)) (fun a => match a.ring with
      | .Z n => units n.val * deg P * a.count
      | _ => 0) (fun _ => id) hi (decide_eq_true packed)
    change coverAt (deg P) c.loads c.i + (match c.load.ring with | .Z n => units n.val * deg P * c.load.count | _ => 0) ≤ _ at cover
    have all := all.2
    rw [same] at all one
    rcases k.ring with (r | r | r) | ⟨n, r, n1, n2⟩
    all_goals simp only [r, classOf, streamEnd, wordCount, upto] at all one count cover
    all_goals simp only [Bounded, siteOf, offsets, r, packed, classOf, classAt, if_true, true_and]
    · have : 0 < c.load.count := by rw [count]; exact Nat.div_pos (by omega) (by omega)
      have := Nat.mod_lt (c.first + i) this
      have e1 : c.load.count * deg P = (deg P - 1) * c.load.count + c.load.count := by
        rw [← Nat.succ_mul, Nat.mul_comm]; congr 1; omega
      simp at all one ⊢
      omega
    · simp at all one ⊢; omega
    · simp at all one ⊢; omega
    · have : 0 < c.load.count := by rw [count]; exact Nat.div_pos (by omega) (by omega)
      have := Nat.mod_lt (c.first + i) this
      have u : 1 ≤ units n.val ∧ units n.val ≤ 3 := by unfold units upto; omega
      have u1 : 1 * 2 ≤ units n.val * deg P := Nat.mul_le_mul u.1 m.1
      have u2 : units n.val * deg P ≤ 3 * 8 := Nat.mul_le_mul u.2 m.2
      have e1 : units n.val * deg P * c.load.count = (units n.val * deg P - 1) * c.load.count + c.load.count := by
        rw [← Nat.succ_mul]; congr 1; omega
      have whole : coverAt (deg P) c.loads c.i + units n.val * deg P * c.load.count ≤ coverAt (deg P) c.loads c.loads.length := by
        rw [coverAt, coverAt, List.take_length]; exact cover
      simp at all ⊢
      omega
  · have loose := k.unpacked
    obtain ⟨e', -⟩ | ⟨s', e', -⟩ := kind
    swap; · exact absurd ⟨_, e'⟩ loose
    obtain ⟨-, -, w, ew⟩ := k.place
    have pads := before_le c.loads (·.count) (p := fun a => a.Plain ∧ a.senders &&& B = B ∧ classOf a.ring = classOf c.loads[c.i]!.ring)
      (q := fun a => a.Plain && classOf a.ring = classOf c.load.ring) (fun a => by simp +contextual [Carrier.load]) hi
      (Bool.and_eq_true_iff.2 ⟨decide_eq_true (⟨_, e'⟩ : c.load.Plain), decide_eq_true rfl⟩)
    change padAt c.loads c.i B + c.load.count ≤ _ at pads
    have cut := h.span.2 (step P p) (step_eq lt ▸ List.getElem_mem lt)
    have sz : Batch.size (step P p) = ringBytes (step P p).ring (step P p).count.val := by
      unfold Batch.size; split
      · exact (cut _ ‹_›).elim
      · rfl
    have shape : q = p ∧ c.load.count = match (step P q).ring with
        | .Z n => units n.val * (step P q).count.val
        | .L n => units n.val * 256 * (step P q).count.val
        | ring => if classOf ring = 0 then Batch.size (step P q) else wordCount (deg P) (step P q).ring (step P q).count.val := by
      rw [ew] at e' ⊢
      unfold single at e' ⊢
      simp only [run, Bool.false_eq_true, if_false] at e' ⊢
      split_ifs at e' ⊢
      exact ⟨by cases e'; rfl, rfl⟩
    obtain ⟨rfl, count⟩ := shape
    have same := k.ring
    have all := all.1
    rw [List.filter_filter, ← same] at all
    generalize ((c.loads.filter fun a => a.Plain && classOf a.ring = classOf c.load.ring).map (·.count)).sum = S at all pads
    rw [sz] at count
    rcases ring with (r | r | r | r) | (r | r) | ⟨n, n1, ⟨r, n2⟩ | ⟨r, n2⟩⟩
    all_goals rw [r] at same count
    all_goals simp only [same, classOf, streamEnd, wordCount, ringBytes] at all count
    all_goals simp only [Bounded, siteOf, offsets, same, loose, classOf, classAt, if_false, false_and]
    iterate 6 simp at all count ⊢; omega
    all_goals
      have u : units n.val = 1 ∨ units n.val = 2 := by unfold units upto; omega
      rcases u with u | u <;> simp [u] at all count ⊢ <;> omega

end Refine.SeedEngineFirm.Dispute
