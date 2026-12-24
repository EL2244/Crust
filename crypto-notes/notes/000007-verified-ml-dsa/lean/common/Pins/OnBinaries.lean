import Pins.Embed
import Runs.More
import Signer.Test
/-! The textbook game on the binaries, and the bounds at stated counts. -/
namespace MlDsa.Pins
open Skel Skel.Q Lang Processor Signer Classical
open OnProgram (entry fine)
open Problems (bytesOf)
attribute [local irreducible] Fips.sign Fips.keyGen marks

theorem call {X} (hX : Plays (signer entry) entry X) {x : Bool × Shell Entry} (ok : x.2.Ok (signer entry x.1) entry) (O : Oracle) {e M sk r}
    (f : Fit e [[], M, sk, r]) (hM : M.length ≤ 2 ^ 32) :
    ∃ l, Gives O (X x e [[], M, sk, r]) l ∧ reply l = reply (marks O (entry e) [[], M, sk, r]) := by
  have s := Join.fit_small f hM
  simp only [List.forall_mem_cons] at s
  obtain ⟨u, a, -, b⟩ := Ends.call_both (fun i => (OnBinary.carried i).1) hX hX ok O e ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩
    (Join.fine_noFault (Join.fine_opened fine) O f)
  exact ⟨u, a, by rw [← Join.reply_noLeak, b, Join.reply_noLeak, marks_opened]⟩
theorem replies {X} (hX : Plays (signer entry) entry X) {x : Bool × Shell Entry} (ok : x.2.Ok (signer entry x.1) entry) (quick : Bool) :
    Replies X x quick := fun O ξ => by
  have f : Fit .keygen [[], [], [], bytesOf ξ] := ⟨_, rfl, Join.seed_bytes ξ⟩
  obtain ⟨l, a, b⟩ := call hX ok O f (Nat.zero_le _)
  obtain ⟨r, g, _, e⟩ := OnProgram.keygen_is O _ f
  have k := (Join.fine_marks fine O f).2 rfl
  rw [← b] at k
  refine ⟨r, l, g, a, by rw [b, show marks O (entry .keygen) _ = _ from e, Join.reply_append]; rfl, fun n M rnd hM => ?_⟩
  have f' : Fit (.sign quick false) [[], M.nat, (reply l).2, bytesOf rnd] := ⟨_, _, _, rfl, IsBytes.nat M, (k n).1, (k n).2, Join.seed_bytes rnd⟩
  obtain ⟨l', a', b'⟩ := call hX ok O f' (by rw [Octets.nat, List.length_map]; omega)
  obtain ⟨r', g', _, e'⟩ := OnProgram.sign_is O quick false _ _ _ f'
  exact ⟨r', l', g', a', by rw [b', e', Join.reply_append]; rfl⟩

theorem textbook (X) (hX : Plays (signer entry) entry X) (i H) (ok : Shell.Ok (signer entry i) entry H) (strong quick) (A : Textbook.Adv) (q n)
    (h : ∀ pk, (A pk).Budget Textbook.hashes q ∧ (A pk).Budget Textbook.signs n ∧ (A pk).Budget Textbook.long 0) :
    let A' := Textbook.plays (i, H) quick A
    Textbook.succ strong A ≤ succ X strong A' ∧ A'.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0 ∧
      A'.Budget (·.1.isXof) q ∧ A'.Budget (·.1.isMake) 1 ∧ A'.Budget (·.1.isSign) n := by
  have m : unfit (signer entry) entry (i, H) .make = 0 := (costs (signer entry) entry (i, H) .make).2.2 ok
  refine ⟨wins_le Orc.verify_noCoin (fun O M σ => ?_) (replies hX ok quick) strong A fun pk => (h pk).2.2, ?_, ?_, ?_, ?_⟩
  · rw [Orc.verify_eq, if_pos (.inl (by decide))]; rfl
  · have := plays_budget (x := (i, H)) (quick := quick) (fun c => unfit (signer entry) entry c.2 c.1) _ A 0 (fun pk => (h pk).2.2)
      (fun _ => Nat.le_refl _) fun M r => by
        rw [Textbook.long, Sum.elim_inr]
        split
        · next s => exact Nat.le_of_eq ((costs (signer entry) entry (i, H) (.sign 0 quick false M r)).2.2 ⟨ok, s⟩)
        · show Processor.unfit .. ≤ 1
          unfold Processor.unfit; split <;> omega
    rwa [m] at this
  · exact Nat.zero_add q ▸ plays_budget (·.1.isXof) _ A q (fun pk => (h pk).1) (fun _ => Nat.le_refl _) fun _ _ => Nat.le_refl _
  · exact plays_budget (·.1.isMake) _ A 0 (fun pk => (h pk).2.2) (fun _ => Nat.le_refl _) fun _ _ => Nat.zero_le _
  · exact Nat.zero_add n ▸ plays_budget (·.1.isSign) _ A n (fun pk => (h pk).2.1) (fun _ => Nat.le_refl _) fun _ _ => Nat.le_refl _

theorem levels (X) (hX : Plays (signer entry) entry X) (strong A) (a : A.Budget (fun c => unfit (signer entry) entry c.2 c.1) 0)
    (b : A.Budget (·.1.isXof) (2 ^ 64)) (c : A.Budget (·.1.isMake) (2 ^ 10)) (d : A.Budget (·.1.isSign) (2 ^ 64)) :
    succ X strong A ≤ lsum (List.range (2 ^ 10)) (fun g => (reduceM entry (binShows entry) A g).adv strong + 1 / 2 ^ Params.level) ∧
      ∀ g sb M t, ((reduceM entry (binShows entry) A g).solve sb M t).Budget (fun _ => 1) (2 ^ 84) :=
  have w := Free.secure hX strong A _ _ _ a b c d
  ⟨Rat.le_trans w.1 (lsum_le fun g _ => by
    have := Test.numbers.1
    unfold Test.rest at this
    unfold Params.level
    rw [Rat.add_assoc]
    exact Rat.add_le_add_left.2 this), fun g sb M t => (w.2 g sb M t).mono (by decide +kernel)⟩
end MlDsa.Pins
