import LowerBounds.Signer.Proof.Stay
import LowerBounds.Signer.Witness.Deadline
/-! # Witnesses for the deadlines of members who stay

A toy signer has one pool of parties that never stop, and any committees from this pool, one for each epoch of `L`
heights. Each member sends its part at each tick of its epoch, and signs once it has read the parts of `k` others. The
strict toy takes parts within their epoch alone. It meets the premises, signs on timely links and never signs under the
attack. The lenient toy also takes late parts and signs in every fair run. -/
noncomputable section
namespace LowerBounds.Signer.Deadline.Pool
open Classical Function Proof

variable {M : Type}

/-- A state holds the epochs that the party has signed. An item is a vote (`none`) or a part for an epoch. -/
abbrev toy (L k : ℕ) (com : ℕ → Finset M) (strict : Bool) : Design M where
  State := ℕ → Prop
  Item := Option ℕ
  height chain := {s | ∃ p, none ∈ chain s p}.ncard
  runs _ _ _ := True
  step p st t mail _ :=
    (fun e => st e ∨ p ∈ com e ∧ (strict → t < L * (e + 1)) ∧
        ∃ G : Finset M, k ≤ G.card ∧ p ∉ G ∧ ∀ o ∈ G, ∃ s, some e ∈ mail s o,
      fun d => if d = none then [none] else if p ∈ com (t / L) then [some (t / L)] else [])
  prompt m := m.isNone
  signed st := ∃ e, st e

/-- One block at each tick, and terms of `L` heights. -/
def terms (L : ℕ) (hL : 0 < L) (com : ℕ → Finset M) : Terms M where
  height := id
  rises := monotone_id
  passes h := ⟨h, le_rfl⟩
  committee := com
  named e := L * e
  inTurn _ _ h := Nat.mul_lt_mul_of_pos_left h hL
  stop e := L * (e + 1)

/-- Nothing is signed at the start. -/
def start : M → ℕ → Prop := fun _ _ => False

/-- `p` holds the signature of epoch `e` before tick `t`. -/
def Done (S : Schedule M) (L k : ℕ) (com : ℕ → Finset M) (strict : Bool) (t : ℕ) (p : M) (e : ℕ) : Prop :=
  (run (toy L k com strict) S start t).state p e

variable {S : Schedule M} {L k : ℕ} {com : ℕ → Finset M} {b : Bool} {s t e : ℕ} {p : M}

theorem done_succ : Done S L k com b (t + 1) p e ↔ Done S L k com b t p e ∨ p ∈ com e ∧ (b → t < L * (e + 1)) ∧
    ∃ G : Finset M, k ≤ G.card ∧ p ∉ G ∧ ∀ o ∈ G, ∃ s, Arrived (toy L k com b) S start t s o (some p) (some e) := by
  simp only [Done, Arrived, run, act, if_true]

theorem sends_part {q : M} : Sends (toy L k com b) S start s p (some q) (some e) ↔ p ∈ com (s / L) ∧ e = s / L := by
  simp only [Sends, act, if_true]
  by_cases h : p ∈ com (s / L) <;> simp [h]

theorem sends_vote : Sends (toy L k com b) S start s p none none := by simp [Sends, act]

theorem height_eq [Nonempty M] (t : ℕ) : heightAt (toy L k com b) S start t = t :=
  Witness.ncard_lt fun s => ⟨fun ⟨_, hp⟩ => (arrived_iff.1 hp).2.1,
    fun hs => ⟨Classical.arbitrary M, arrived_iff.2 ⟨sends_vote, hs, .inl rfl⟩⟩⟩

theorem sends_first (hL : 0 < L) (hp : p ∈ com e) (q : M) :
    Sends (toy L k com b) S start (L * e) p (some q) (some e) :=
  sends_part.2 (by rw [Nat.mul_div_cancel_left e hL]; exact ⟨hp, rfl⟩)

/-- The strict toy meets the premises, and all its parties run at all ticks. -/
theorem premises [Nonempty M] (hL : 0 < L) (hk : 0 < k) (f : ℕ) :
    Unhindered (terms L hL com) (toy L k com true) start ∧ NeedsInTerm (terms L hL com) (toy L k com true) start f ∧
      ∀ S p t, Runs (toy L k com true) S start p t := by
  refine ⟨fun S t => height_eq t, ?_, fun _ _ _ => trivial⟩
  rintro S - t ⟨p, e, hp⟩
  change Done S L k com true t p e at hp
  induction t with
  | zero => exact hp.elim
  | succ t ih =>
    rcases done_succ.1 hp with h | ⟨-, ht, G, hG, hpG, ha⟩
    · obtain ⟨q, u, hu, h⟩ := ih h
      exact ⟨q, u, by omega, h⟩
    · obtain ⟨o, ho⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
      obtain ⟨s, hs⟩ := ha o ho
      refine ⟨p, t, by omega, trivial, s, o, _, _, e, hs, .inl rfl, fun h => hpG (h ▸ ho), rfl, ?_, ?_⟩
      · rw [height_eq, (sends_part.1 (arrived_iff.1 hs).1).2]
        exact Nat.mul_div_le s L
      · rw [height_eq]
        exact ht rfl

/-- Under the attack the run of the strict toy is fair, every part arrives, and nobody signs. -/
theorem blocked [Nonempty M] (hL : 0 < L) (hk : 0 < k) (f : ℕ) :
    let S := late (terms L hL com)
    Fair (toy L k com true) S start f ∧
      (∀ e, ∀ p ∈ com e, ∀ q, ∃ t, Arrived (toy L k com true) S start t (L * e) p (some q) (some e)) ∧
      ∀ t p e, ¬ Done S L k com true t p e := by
  obtain ⟨h1, h2, -⟩ := premises (com := com) hL hk f
  obtain ⟨g1, g2, -, -, g3⟩ := (stay _ (terms L hL com)).2 (toy L k com true) start f h1
  exact ⟨g1, fun e p hp q => g2 _ _ _ _ (sends_first hL hp q), fun t p e hp => g3 h2 t ⟨p, e, hp⟩⟩

/-- Control: if delays are at most `Δ` ticks and an epoch is longer, each member of the strict toy signs in its term. -/
theorem control_timely {Δ : ℕ} (hS : ∀ s p d, S s p d ≤ (s + Δ : ℕ)) (h1 : 1 < L) (hΔ : Δ < L) (hp : p ∈ com e)
    (hk : k < (com e).card) : Done S L k com true (L * (e + 1)) p e := by
  have h : L * (e + 1) = L * e + (L - 1) + 1 := by rw [Nat.mul_succ]; omega
  rw [h]
  refine done_succ.2 (.inr ⟨hp, fun _ => by omega, (com e).erase p, by rw [Finset.card_erase_of_mem hp]; omega, by simp,
    fun o ho => ⟨L * e, arrived_iff.2 ⟨sends_first (by omega) (Finset.mem_of_mem_erase ho) p, by omega,
      .inr ((hS _ _ _).trans ?_)⟩⟩⟩)
  exact_mod_cast (by omega : L * e + Δ ≤ L * e + (L - 1))

/-- Control: if parts still count after their term, votes wait for nothing, and each member signs in every fair run. -/
theorem control_lenient [Nonempty M] (hL : 0 < L) (f : ℕ) : Unhindered (terms L hL com) (toy L k com false) start ∧
    ∀ S, Fair (toy L k com false) S start f → ∀ e, k < (com e).card → ∀ p ∈ com e, ∃ t, Done S L k com false t p e := by
  refine ⟨fun S t => height_eq t, fun S hS e hk p hp => ?_⟩
  have : ∀ o, o ∈ com e → ∃ t, Arrived (toy L k com false) S start t (L * e) o (some p) (some e) := fun o ho =>
    hS.1 _ _ _ _ (sends_first hL ho p) fun _ _ => ⟨trivial, trivial⟩
  choose! g hg using this
  refine ⟨(com e).sup g + 1, done_succ.2 (.inr ⟨hp, by simp, (com e).erase p,
    by rw [Finset.card_erase_of_mem hp]; omega, by simp, fun o ho => ⟨L * e, ?_⟩⟩)⟩
  have ho := Finset.mem_of_mem_erase ho
  obtain ⟨h1, h2, h3⟩ := arrived_iff.1 (hg o ho)
  have h4 : g o ≤ (com e).sup g := Finset.le_sup ho
  exact arrived_iff.2 ⟨h1, by omega, h3.imp_right fun h => h.trans (by exact_mod_cast h4)⟩

/-- The committee of epoch `e` in a pool of 50: a window of 25 that moves on by 8 places in each epoch. -/
def window (e : ℕ) : Finset (ZMod 50) := (Finset.range 25).image fun i : ℕ => ((8 * e + i : ℕ) : ZMod 50)

theorem window_card (e : ℕ) : (window e).card = 25 := by
  rw [window, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi : i < 25 := by simpa using hi
  have hj : j < 25 := by simpa using hj
  have := (ZMod.natCast_eq_natCast_iff' _ _ 50).1 h
  omega

/-- With committees of 25 from a pool of 50, 17 signers, `f = 8` and epochs of 100 heights, some member never leaves.
The strict toy gives no signature under the attack and all signatures at delays under 100 ticks, and the lenient toy
signs in every fair run. -/
theorem at_25 : (∀ e, (window e).card = 25) ∧ ¬ (terms 100 (by decide) window).AllLeave ∧
    (∀ t p e, ¬ Done (late (terms 100 (by decide) window)) 100 16 window true t p e) ∧
    (∀ S : Schedule (ZMod 50), (∀ s p d, S s p d ≤ (s + 99 : ℕ)) →
      ∀ e, ∀ p ∈ window e, Done S 100 16 window true (100 * (e + 1)) p e) ∧
    ∀ S, Fair (toy 100 16 window false) S start 8 → ∀ e, ∀ p ∈ window e, ∃ t, Done S 100 16 window false t p e :=
  ⟨window_card,
    (stay _ _).1 inferInstance fun e => ⟨Finset.card_pos.1 (by change 0 < (window e).card; rw [window_card]; omega),
      Nat.mul_le_mul_left 100 (Nat.le_succ e)⟩,
    (blocked (by decide) (by decide) 8).2.2,
    fun _ hS e _ hp => control_timely hS (by decide) (by decide) hp (by rw [window_card]; omega),
    fun S hS e => (control_lenient (by decide) 8).2 S hS e (by rw [window_card]; omega)⟩

end LowerBounds.Signer.Deadline.Pool
