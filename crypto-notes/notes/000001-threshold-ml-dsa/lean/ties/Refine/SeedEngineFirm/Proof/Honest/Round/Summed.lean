import Refine.SeedEngineFirm.Proof.Honest.Round.Terms
/-! # Vectors that are summed -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngineFirm.Proof hiding mem_members
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (sole)
variable {aes : Cipher} {P : Plan} {k : ℕ → keys.Keys} {r i a : ℕ} {setup g label : Bytes} {seed : ℕ → Bytes} {z : ℕ → Member} {ws : ℕ → List Vec}
  {l : Load} {e : Vec}

/-- The senders z of round r with their words ws. -/
structure Crowd (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (setup : Bytes) (seed : ℕ → Bytes) (g label : Bytes) (z : ℕ → Member)
    (ws : ℕ → List Vec) : Prop where
  plan : FirmOk P
  round : 1 ≤ r ∧ r ≤ rounds P
  keys : OneSetup P.terms setup seed (preparers P) k
  crews : Crewed P k z
  ready : ∀ j ∈ members (preparers P), Ready P r setup g (z j) j
  words : ∀ j ∈ members (preparers P), ∀ a < (worded P r).length, (ws j)[a]! = wordOf aes (k j) label (preparers P) (asks P r) a j
theorem crowd {x m} (A : AllSend aes P k r x z m) : ∃ setup seed g label, Crowd aes P k r setup seed g label z (fun j => (x j).words aes (k j) r) ∧
    ∀ j ∈ members (preparers P), ∃ rest, m j = (List.range (loads P r).length).flatMap ((z j).vector ((x j).words aes (k j) r) (loads P r)) ++ rest := by
  obtain ⟨h1, h2, setup, seed, g, label, O, F⟩ := facts A
  exact ⟨setup, seed, g, label, ⟨A.plan, ⟨h1, h2⟩, O, crewed A fun j hj => (F j hj).2.1, fun j hj => (F j hj).1, fun j hj => (F j hj).2.2.1⟩,
    fun j hj => (F j hj).2.2.2⟩

variable (C : Crowd aes P k r setup seed g label z ws)
include C
theorem Crowd.worded (hl : l ∈ loads P r) (ew : l.word = some a) : (P.run = true ∧ l.senders = preparers P) ∧
    (∀ j ∈ members (preparers P), (ws j)[a]!.Has (unitRing (classOf l.ring)) l.count ∧ (ws j)[a]! = wordOf aes (k j) label (preparers P) (asks P r) a j) ∧
    askRing (asks P r)[a]! = unitRing (classOf l.ring) ∧ Vanish P l (unitRing (classOf l.ring)) (preparers P) fun j => (ws j)[a]! := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := worded_load C.plan C.round.1 C.round.2 hl ew
  refine ⟨⟨a1, a2⟩, fun j hj => ⟨?_, C.words j hj a a3⟩, a4, fun s s1 s2 => ?_⟩
  · simp only [C.words j hj a a3, wordOf, a4, a5]
    exact Pair.combine_has _ _ _ _ _ (by cases l.ring <;> exact ⟨nofun, nofun⟩)
  · have := (wordsCancel aes _ _ _ _ k label _ _ C.plan.terms C.keys (Plans.asks_ok C.plan C.round.2) a (by rw [asks, List.length_append]; omega)).2
      (Subset.refl _) s (a6 ▸ s1) (a6 ▸ a7 ▸ s2)
    rw [a4, a5] at this
    exact (combine_congr fun j hj => C.words j hj a a3).trans this
theorem Crowd.summed (hi : i < (loads P r).length) (el : (loads P r)[i]! = l) (n : ¬ InPoints P l) (w : Worth P z (sole P l) e) :
    ∃ y : ℕ → Vec, (∀ j ∈ members l.senders, (z j).vector (ws j) (loads P r) i = encode (deg P) l.ring (y j) ∧
      Wide.Told (deg P) l.ring (step P (sole P l)).count.val (y j)) ∧
      (listed l.senders).foldl (fun s j => Vec.add s (y j)) (.zero l.ring (step P (sole P l)).count.val) = e := by
  have h := C.plan
  have hm := h.toFramed.degree
  have mem : l ∈ loads P r := el ▸ Desk.load_mem hi
  obtain ⟨S, -⟩ := Desk.summed_single h.carried C.round.1 C.round.2 mem n
  have lp := S.place.1
  have ready := fun j (hj : j ∈ members (step P (sole P l)).senders.val) => C.ready j (sender_mem h.toFramed lp hj)
  obtain ⟨told, sum⟩ := worth_parts h lp S.place.2.1 (fun j hj => ⟨(ready j hj).plan, (ready j hj).me⟩) w
  have vec (j) (hj : j ∈ members (step P (sole P l)).senders.val) : l.senders.testBit j := S.senders ▸ (mem_members.1 hj).2
  rw [S.senders]
  cases ec : l.carry with
  | packed s => exact (n (.inl ⟨s, ec⟩)).elim
  | bare p => exact (n (.inr (.inl ⟨p, ec⟩))).elim
  | list p =>
    obtain rfl : p = sole P l := by rw [sole, Load.places, ec]; rfl
    refine ⟨fun j => (z j).part (sole P l), fun j hj => ⟨?_, S.ring ▸ told j hj⟩, S.ring ▸ sum⟩
    simp only [Member.vector, el, (ready j hj).plan, (ready j hj).me, vec j hj, if_true, ec]
  | plain p =>
    obtain rfl : p = sole P l := by rw [sole, Load.places, ec]; rfl
    have nb : ¬ (P.run = true ∧ l.ring = .Bit) := fun c => n (.inr (.inr ⟨⟨_, ec⟩, c⟩))
    obtain ⟨R, _, ⟨L⟩⟩ := exists_lens (P := P) h.terms (Pair.placed h lp)
    obtain ⟨t, s⟩ := pads h C.keys C.crews C.ready lp L told (loads P r) i
    have padded := L.total fun j hj => (t j hj).has hm
    have parts := L.total fun j hj => (told j hj).has hm
    have first : (listed (step P (sole P l)).senders.val).foldl (fun s j => Vec.add s ((z j).padded (loads P r) i (sole P l)))
        (.zero (step P (sole P l)).ring (step P (sole P l)).count.val) = e :=
      (L.ext padded.1 parts.1 fun i _ => (padded.2 i).trans ((s i).trans (parts.2 i).symm)).trans sum
    cases ew : l.word with
    | none =>
      refine ⟨fun j => (z j).padded (loads P r) i (sole P l), fun j hj => ⟨?_, S.ring ▸ t j hj⟩, S.ring ▸ first⟩
      simp only [Member.vector, el, (ready j hj).plan, (ready j hj).me, vec j hj, if_true, ec, if_neg nb, ew, Option.elim_none]
    | some a =>
      obtain ⟨⟨run, all⟩, has, -, zero⟩ := C.worded mem ew
      obtain ⟨-, -, -, nl, nb', w', ew'⟩ := Message.plain_not_list mem ec
      have cnt : l.count = wordCount (deg P) (step P (sole P l)).ring (step P (sole P l)).count.val :=
        (congrArg Load.count ew').trans (Message.single_run nl nb' run).2.2.1
      have free : Pair.Free (step P (sole P l)).ring := (Pair.placed h lp).resolve_right fun g => g.elim (fun g => nb ⟨run, S.ring.trans g⟩)
        fun ⟨n, g, _⟩ => by simpa [S.place.2.1] using (((h.online run).places _ lp).2 n g).1
      have zero := zero 0 (by rw [S.slots]) (by rw [S.slots]; decide)
      rw [S.ring, cnt, ← all, S.senders] at zero has
      obtain ⟨w1, w2⟩ := whole_zero h.terms free (fun n c => by
        have := h.rings.1
        rcases (step_eq lp ▸ (h.places _ (List.getElem_mem lp)).1 : FirmRing _ (step P (sole P l)).ring) with d | d | ⟨_, -, ⟨d, -⟩ | ⟨d, _⟩⟩ <;> rw [c] at d
        exacts [by simp [PlainRing] at d, by simp [ShortRing] at d, (nomatch d), by cases d; omega])
        (senders_lt h.toFramed lp) (fun j hj => (has j hj).1) zero
      have sum2 := L.total w1
      have both := L.total fun j hj => ((t j hj).has hm).add (w1 j hj)
      refine ⟨_, fun j hj => ⟨?_, S.ring ▸ (t j hj).add hm (Pair.told_of_has free (w1 j hj))⟩, S.ring ▸ Eq.trans (L.ext both.1 padded.1 fun i _ => ?_) first⟩
      · simp only [Member.vector, el, (ready j hj).plan, (ready j hj).me, vec j hj, if_true, ec, if_neg nb, ew, Option.elim_some]
        rw [S.senders, S.ring]
      · rw [both.2, padded.2, sum_congr rfl fun j hj => L.at_add ((t j hj).has hm) (w1 j hj) i, sum_add_distrib, ← sum2.2, w2, Lens.at', L.lane_zero,
          add_zero]

end Refine.SeedEngineFirm.Honest.Round
