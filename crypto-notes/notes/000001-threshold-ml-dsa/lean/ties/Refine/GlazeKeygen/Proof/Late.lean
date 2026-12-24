import Refine.GlazeKeygen.Proof.Late.Record
/-! # An honest run, round 5 and the store -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take num done need orElse ends within run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)
open Hon
open Late

def Honest.kept (C : Crypto) (h : Honest) (i : ℕ) : Kept :=
  ⟨h.s, h.sid, hashed "glaze/key-list" (h.sid ++ h.coms) 64, h.salt, h.rho, i, h.got C i, h.uq, h.tq⟩
theorem goesOn : GoesOn := by
  intro C h hC hd
  refine ⟨starts hC hd, fun n hn hs => ⟨?_, fun hn i hi => ?_⟩⟩
  · rcases hn.lt_or_eq with hn | rfl
    · exact relayed hC hd n (by omega) hs
    · exact (relay4 hC hd (hs 0 (by omega)) (hs 1 (by omega)) (hs 2 (by omega)) (hs 3 (by omega)) (hs 4 le_rfl)).1
  · rcases (Nat.le_of_lt_succ hn).lt_or_eq with hn | rfl
    · have := goes hC hd n hn hs i hi
      generalize h.result C n i = r at this
      rcases r with _ | _ | _
      exacts [this, this, ⟨this.1, iff_of_true this.2 hn⟩]
    · have a := hs 0 (by omega); have b := hs 1 (by omega); have c := hs 2 (by omega); have d := hs 3 le_rfl
      rw [result3 hC hd a b c d hi]
      by_cases g : h.Short
      · rw [if_pos g]
        cases s : h.sign C h.made i
        · exact .inr (.inr ⟨rfl, rfl, _, forms hC hd a b c d g, s⟩)
        · exact ⟨rfl, by simp⟩
      · rw [if_neg g]
        obtain ⟨e, he⟩ := not_forall.1 g
        obtain ⟨he, l⟩ := Classical.not_imp.1 he
        exact .inr (.inl ⟨rfl, rfl, e, he, (not_lt.1 l).trans (min_le _)⟩)
theorem ends : Ends := by
  intro C h hC hd hs
  have h0 := hs 0 (by omega); have h1 := hs 1 (by omega); have h2 := hs 2 (by omega); have h3 := hs 3 (by omega); have h4 := hs 4 le_rfl
  have F := facts_of hd
  have S := F.sizes
  obtain ⟨g, s⟩ := sent4 hC hd h0 h1 h2 h3 h4
  obtain ⟨-, c, r, v⟩ := relay4 hC hd h0 h1 h2 h3 h4
  have su : Eats (setup C h.s.desc) [] h.s := (setup_ok hd).2.2.2.2.2.2.2
  have ok (i) (hi : i < h.s.c.N) : (h.kept C i).Ok := ⟨F, hi, fun H hH => by
      have := got_wd hC hd h0 i H hH; exact (congrArg List.length this.1).trans this.2,
    by simp [Honest.kept, Honest.sid, Setup.view, Honest.salt, Honest.rho, toss, Pingo.Rl.hashed_length], (sent2 hC hd h0 h1 h2 hi).1⟩
  have ce (i) (hi : i < h.s.c.N) := (ok i hi).certified (C := C) (cert := (h.seen 5)[4]!) (c ▸ range_length _ _ _ fun i hi => (v i hi).1)
    fun j (hj : j < h.s.c.N) => by rw [c, slice_range _ _ _ _ hj fun i hi => (v i hi).1]; exact (v j hj).2
  refine ⟨(h.kept C 0).read, fun i => (h.kept C i).store, forms hC hd h0 h1 h2 h3 g, ?_, fun e he => back_eq he,
    fun e he => ?_, fun i hi => ⟨(s i hi).2.1, (r i hi).trans c.symm, ?_, rfl, fun j hj n => ?_, fun asked rs e => ?_⟩⟩
  · rw [verified, run_bind, hd]; exact ce 0 (by omega) []
  · rw [(ok 0 (by omega)).read_names.2.2]; exact back_eq he
  · rw [(s i hi).2.2]; exact (ok i hi).loaded su (ce i hi)
  · rw [(ok i hi).pair_eq hj n, (ok j hj).pair_eq hi n.symm]
    show hashed _ (_ ++ le 8 (word {i, j}) ++ (h.tossed C i).pairRoot j) 32 = hashed _ (_ ++ le 8 (word {j, i}) ++ (h.tossed C j).pairRoot i) 32
    rw [root_swap hC hd h0 i j, Finset.pair_comm]; rfl
  · obtain ⟨z, e1, e2, e3⟩ := (ok i hi).keys asked rs e
    have W := (tossed_wd hC hd h0 i).2.2.2.2.2.1
    refine ⟨z, e1, e2, fun k hk e he => ?_⟩
    rw [world_eq hC hd h0 h1 h2, ← (W _).1, ← (W _).2]
    exact e3 k hk e he

end Refine.GlazeKeygen
