import GyreHelped.Engine.Proof.Luck.FactsEcho
/-! # Control: the echo after the check's take

The check deals, echoes, takes and echoes again before its first opening, the list of the coin's sharings. The second echo binds
the take: every honest helper has taken before any honest helper opens. Without it, a helper may open while another has not yet
taken, and the coordinator then sets the later helper's points by what it delivers.

* **A delivered value sets a point** (`tape_delivered`, `tape_any`). A receiver's point of a dealer's random sharing, when the
  receiver is not one that the dealer seeds, is the value that reached it less its pad. The extraction weighs the dealer's
  points by powers of the dealer's point, which is not zero. So one delivery shifts the receiver's extracted value at any place by
  an amount that the coordinator picks, and no other receiver's value moves.
* **The control** (`two_lists`). After a first helper has opened its points, the coordinator can still give a second helper two
  different points of the same sharing by two deliveries, so two different lists through the honest points can follow the first
  opening, and the coin that hashes the list is the coordinator's pick among them.
* **The twin** (`Luck.echoBound_sign`). With the echo, once an honest helper passes the echo after the take, every honest
  helper's view extends the view that it echoed, which holds that helper's take: all takes come before the first opening. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common

variable (g : Geometry)

theorem takenRandom_delivered (st : Deal.Streams g.M) {i j : Fin g.M} (hij : i ≠ j) (hs : j ∉ Deal.seeded g i) (got : List Fq)
    (u : ℕ) : Deal.takenRandom g st i j got u = got.getD u 0 - st i j (Deal.place .pad u) := by
  simp [Deal.takenRandom, hij, hs]

/-- **A delivered value moves the receiver's point** by the change times a power of the dealer's point. -/
theorem tape_delivered (st : Deal.Streams g.M) (got : Fin g.M → List Fq) {i j : Fin g.M} (hij : i ≠ j)
    (hs : j ∉ Deal.seeded g i) (l : List Fq) (x : ℕ) :
    Deal.tape g st (update got i l) j x = Deal.tape g st got j x +
      helperPt i ^ (x % (g.M - g.h)) * (l.getD (x / (g.M - g.h)) 0 - (got i).getD (x / (g.M - g.h)) 0) := by
  simp only [Deal.tape, Deal.extract]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have hrest : ∑ a ∈ univ.erase i, helperPt a ^ (x % (g.M - g.h)) *
      Deal.takenRandom g st a j ((update got i l) a) (x / (g.M - g.h)) =
      ∑ a ∈ univ.erase i, helperPt a ^ (x % (g.M - g.h)) * Deal.takenRandom g st a j (got a) (x / (g.M - g.h)) :=
    Finset.sum_congr rfl fun a ha => by rw [update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hrest, update_self, takenRandom_delivered g st hij hs, takenRandom_delivered g st hij hs]
  ring

theorem helperPt_ne_zero {M : ℕ} (hM : M ≤ 1024) (i : Fin M) : helperPt i ≠ 0 := by
  unfold helperPt
  have h1 : i.val + 1 < q := by have := i.2; unfold q; omega
  intro h
  have hd : q ∣ i.val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h)
  have := Nat.eq_zero_of_dvd_of_lt hd h1
  omega

/-- **Any point.** One delivery gives the receiver's extracted value at a place any value. -/
theorem tape_any (hM : g.M ≤ 1024) (st : Deal.Streams g.M) (got : Fin g.M → List Fq) {i j : Fin g.M} (hij : i ≠ j)
    (hs : j ∉ Deal.seeded g i) (x : ℕ) (y : Fq) : ∃ l : List Fq, Deal.tape g st (update got i l) j x = y := by
  set u := x / (g.M - g.h)
  set c := helperPt i ^ (x % (g.M - g.h))
  have hc : c ≠ 0 := pow_ne_zero _ (helperPt_ne_zero hM i)
  refine ⟨(List.range (u + 1)).map fun v => if v = u then (got i).getD u 0 + (y - Deal.tape g st got j x) / c else 0, ?_⟩
  rw [tape_delivered g st got hij hs]
  have : ((List.range (u + 1)).map fun v => if v = u then (got i).getD u 0 + (y - Deal.tape g st got j x) / c else 0).getD u 0
      = (got i).getD u 0 + (y - Deal.tape g st got j x) / c := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  rw [this]
  field_simp
  ring

/-- **Control for the echo after the take.** A receiver that takes after another helper's opening can be given two different
points of one sharing, while a receiver that took before keeps its own. -/
theorem two_lists (hM : g.M ≤ 1024) (st : Deal.Streams g.M) (got : Fin g.M → List Fq) {i j : Fin g.M} (hij : i ≠ j)
    (hs : j ∉ Deal.seeded g i) (x : ℕ) :
    ∃ l₁ l₂ : List Fq, Deal.tape g st (update got i l₁) j x ≠ Deal.tape g st (update got i l₂) j x := by
  obtain ⟨l₁, h₁⟩ := tape_any g hM st got hij hs x 0
  obtain ⟨l₂, h₂⟩ := tape_any g hM st got hij hs x 1
  exact ⟨l₁, l₂, by rw [h₁, h₂]; exact zero_ne_one⟩
end GyreHelped.Engine.Witness
