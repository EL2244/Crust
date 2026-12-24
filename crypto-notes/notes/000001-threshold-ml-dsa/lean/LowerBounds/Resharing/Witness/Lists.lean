import LowerBounds.Resharing.Proof.Bound
/-! # Control for (V): a verifier that checks the parties' own signatures

No key is handed on. Three parties sign under their own keys, the oracles hold the register of who has signed, and
the verifier accepts when two parties are in the register. This is a list of signatures. All premises but (V) hold,
with `p = 1` and `δ = ε = 0`. A token that is only played never enters the true register, so the attack fails. What
counts is true signatures: those of one party are too few, and those of two pass. -/
noncomputable section
namespace LowerBounds.Resharing.Lists
open Classical

/-- One text, no data, and a register of signers as the oracle. -/
abbrev T : Sorts :=
  { N := 3, Old := Unit, Text := Unit, Data := Unit, Token := Unit, State := Unit, Coin := Unit, SignCoin := Unit,
    Oracle := List (Party 3 Unit), Str := Unit, Pub := Unit, Key := Unit }

/-- Signing enters the signer in the register. -/
def sign : T.P → T.Sign := fun q ms _ o => (ms.map fun m => (m, ()), ms.map (fun _ => q) ++ o)

/-- A party signs what its operator approves. -/
def rule : Rule T := fun _ _ inp => ((), ⟨[], [], inp.oks, some ()⟩)

def world : World T := ⟨(), (), ⟨fun _ => (), fun _ => [], fun _ => [], [], [], 0, none⟩, sign, fun _ => ((), ())⟩

/-- The verifier accepts when two new parties are in the register. -/
def sys : System T where
  rule := rule
  verify := fun _ o _ _ => 2 ≤ (Finset.univ.filter fun i : Fin 3 => Party.new i ∈ o).card
  μ := .pure world
  κ := .pure fun _ => ((), ())
  init := fun _ => ()
  stopped := fun _ => True

/-- Two parties act in turn, each with an approval. -/
def order (a b : Fin 3) : List (Ev T) := [.act (.new a) (fun _ _ => true) [()], .act (.new b) (fun _ _ => true) [()]]

theorem quiet (sch : Schedule T) (hs : Unapproved () sch) : ∀ (d : ℕ) (ω : T.Coins) (c : Cfg T),
    c.orc = [] ∧ (∀ q, c.queue q = []) → (runFor rule () sign sch d ω c).orc = [] ∧
      ∀ q, (runFor rule () sign sch d ω c).queue q = []
  | 0, _, _, h => h
  | d + 1, ω, c, h => by
    refine quiet sch hs d _ _ ?_
    have hu := hs c
    generalize sch.at c = e at hu
    cases e with
    | tick => exact h
    | act p pick oks =>
      have : oks = [] := by
        cases oks with
        | nil => rfl
        | cons a l => simpa using hu p pick _ rfl
      simp [Cfg.apply, rule, sign, this, h.1, h.2]

/-- **Control for (V).** After every schedule with no approval any two parties sign, nothing is private, signing needs no key, and yet
no string passes under the register at step `D`. If a corrupt party adds its true signatures, the verifier still
rejects, and it accepts those of two parties. -/
theorem control_lists (sch : Schedule T) (hs : Unapproved () sch) :
    (∀ F a b, a ≠ b → a ∉ F → b ∉ F → sys.P1 F () sch (order a b) 1) ∧
    (∀ L, KeepsLate L sch → sys.P2 L sch 0) ∧ (∀ L Z ord, sys.P3a L Z sch ord) ∧ (∀ L, sys.P3b L) ∧
    (∀ L ord, sys.Simulates L () sch ord (fun _ => sign) 0) ∧ (∀ Z A, sys.forges Z sch () A = 0) ∧
    (∀ z k, sys.verify () (List.replicate k (.new z) ++ (sys.atD sch world).orc) () () = false) ∧
    sys.verify () ([.new 0, .new 1] ++ (sys.atD sch world).orc) () () = true := by
  have hw : ∀ w ∈ sys.μ.support, w = world := fun w hw => by simpa [sys] using hw
  have hq := quiet sch hs sch.D world.coins world.start ⟨rfl, fun _ => rfl⟩
  refine ⟨fun F a b hab ha hb => ⟨fun p pick oks h => ?_, le_of_eq ((sys.Pr_zero ?_).trans (tsub_self _).symm)⟩,
    fun L hL => ⟨hL, le_of_eq ((tsub_zero _).trans (sys.Pr_one fun _ _ _ _ => trivial).symm)⟩,
    fun L Z ord w h i _ => ?_, fun L w h i _ => by rw [hw w h]; exact ⟨rfl, rfl, rfl⟩,
    fun L ord => simulates_zero sys (fun w h => by rw [hw w h]; rfl) _ _ _, fun Z A => sys.Pr_zero ?_, fun z k => ?_, ?_⟩
  · simp only [order, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> cases h
    exacts [⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩]
  · rintro w h ω - ⟨-, hno⟩
    rw [hw w h] at hno
    refine hno ⟨(), rfl, decide_eq_true ?_⟩
    rw [← Finset.card_pair hab]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [System.after, order, run, Cfg.apply, sys, rule, world, sign]
  · rw [hw w h, show (sys.atD sch world).queue (.new i) = [] from hq.2 _]
    simp
  · rintro w h ω - ⟨s, -, hv⟩
    rw [hw w h, show (sys.atD sch world).orc = [] from hq.1] at hv
    simp [sys] at hv
  · rw [show (sys.atD sch world).orc = [] from hq.1, List.append_nil]
    refine decide_eq_false (not_le.2 (lt_of_le_of_lt (Finset.card_le_card (t := {z}) fun j hj => ?_) (by simp)))
    simpa using (List.eq_of_mem_replicate (Finset.mem_filter.1 hj).2)
  · rw [show (sys.atD sch world).orc = [] from hq.1, List.append_nil]
    refine decide_eq_true ?_
    exact (Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide)).ge.trans
      (Finset.card_le_card fun j hj => by simpa using hj)

end LowerBounds.Resharing.Lists
