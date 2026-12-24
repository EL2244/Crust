import Glaze.Lasting.Names.Proof.Dispute
import Glaze.Lasting.Names.Witness.Worlds

/-! # Disputes among 17 of 25 on 48 rows, and controls

Keys have 32 bytes and hashes 64. In each play but the first party 0 is the listed verifier. The lie is that party 1 adds 1
to its value `ρ` toward party 0. -/

noncomputable section

namespace Glaze.Lasting.Names.Witness

open Finset Matrix
open scoped Classical

/-- Strings of `n` bytes. -/
abbrev Bytes (n : ℕ) : Type := Fin n → Fin 256

/-- Weights, sent vectors, streams and keys of a test on 48 rows modulo `Q`. There is a key for each pair and one spare key.
Their hashes differ, and the spare key gives other values `q` than the key of any pair. -/
structure Values where
  χ : Fin 48 → ZMod Q
  sent : Fin 25 → Fin 48 → ZMod Q
  veil : Bytes 32 → Fin 48 → ZMod Q
  pc : Bytes 32 → Fin 25 → ZMod Q
  hash : Bytes 32 → Bytes 64
  key : Option (Sym2 (Fin 25)) → Bytes 32
  apart : Function.Injective fun e => hash (key e)
  spare : ∀ e h, pc (key (some e)) h + χ ⬝ᵥ veil (key (some e)) ≠ pc (key none) h + χ ⬝ᵥ veil (key none)

/-- Such values exist. -/
theorem values : Nonempty Values := by
  obtain ⟨key⟩ : Nonempty (Option (Sym2 (Fin 25)) ↪ Bytes 32) :=
    Function.Embedding.nonempty_of_card_le (by simp [Sym2.card]; norm_num [Nat.choose])
  obtain ⟨hash⟩ : Nonempty (Bytes 32 ↪ Bytes 64) := Function.Embedding.nonempty_of_card_le (by simp)
  exact ⟨⟨0, 0, 0, fun k _ => if k = key none then 1 else 0, hash, key, hash.injective.comp key.injective,
    fun e h => by simp⟩⟩

/-- The value `q` on a key. -/
def Values.q (v : Values) (e : Option (Sym2 (Fin 25))) (h : Fin 25) : ZMod Q := v.pc (v.key e) h + v.χ ⬝ᵥ v.veil (v.key e)

/-- A dispute among the 17 signers in which party `j` adds `lie j h` to its value toward `h` and `cover j i` to its answers for
`i`. All keys and records are true. -/
def play (v : Values) (listed : Finset (Fin 25)) (lie cover : Fin 25 → Fin 25 → ZMod Q)
    (opened : Fin 25 → Fin 25 → Option (Option (Sym2 (Fin 25)))) : Dispute (ZMod Q) (Fin 48) (Bytes 32) (Bytes 64) 25 where
  S := signers
  listed := listed
  hash := v.hash
  key j i := v.key (some s(j, i))
  records j i := {v.hash (v.key (some s(j, i)))}
  χ := v.χ
  sent := v.sent
  veil := v.veil
  pc := v.pc
  ρ j h := v.χ ⬝ᵥ (v.sent j + signed signers j fun i => v.veil (v.key (some s(j, i)))) +
    (signed signers j fun i => v.pc (v.key (some s(j, i))) h) + lie j h
  answer j i h := v.q (some s(j, i)) h + cover j i
  opened a b := (opened a b).map v.key

/-- The value `c` at one ordered pair, and 0 elsewhere. -/
def only (a b : Fin 25) (c : ZMod Q) : Fin 25 → Fin 25 → ZMod Q := fun j i => if j = a ∧ i = b then c else 0

/-- No key opens. -/
def shut : Fin 25 → Fin 25 → Option (Option (Sym2 (Fin 25))) := fun _ _ => none

/-- Party `a` opens the key `e` toward `b`, and no other key opens. -/
def opens (a b : Fin 25) (e : Option (Sym2 (Fin 25))) : Fin 25 → Fin 25 → Option (Option (Sym2 (Fin 25))) :=
  fun j i => if j = a ∧ i = b then some e else none

section
variable {v : Values} {listed : Finset (Fin 25)} {lie cover : Fin 25 → Fin 25 → ZMod Q}
  {opened : Fin 25 → Fin 25 → Option (Option (Sym2 (Fin 25)))}

theorem clean : (play v listed lie cover opened).Clean := by
  have : ∀ k, (∃ a b, k = (play v listed lie cover opened).key a b ∨ (play v listed lie cover opened).opened a b = some k) →
      ∃ e, k = v.key e := by
    rintro k ⟨a, b, rfl | c⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 c
      exact ⟨e, rfl⟩
  intro k hk k' hk' c
  obtain ⟨e, rfl⟩ := this k hk
  obtain ⟨e', rfl⟩ := this k' hk'
  rw [v.apart c]

theorem d2_iff (j h : Fin 25) : (play v listed lie cover opened).D2 j h ↔ lie j h = signed signers j (cover j) := by
  have := signed_q (play v listed lie cover opened) j h
  unfold Dispute.D2
  simp only [play, Dispute.q, Dispute.pad, Values.q] at this ⊢
  rw [signed_add j _ (cover j), this, dotProduct_add]
  constructor <;> intro e <;> linear_combination e

theorem holds_iff {h : Fin 25} (hh : h ∈ signers) :
    (play v listed lie cover opened).Holds h ↔ ∑ j ∈ signers.erase h, lie j h = 0 := by
  have := cancelClaim _ _ _ _ 25 (play v listed 0 0 opened) h hh (fun j _ => (d2_iff j h).2 (by simp [signed]))
    (fun a _ b _ => by simp [play, Sym2.eq_swap]) fun i _ => by simp [play, Values.q, Dispute.q]
  unfold Dispute.Holds Dispute.target at this ⊢
  simp only [play, Dispute.pad, Pi.zero_apply, add_zero] at this ⊢
  rw [sum_add_distrib]
  exact ⟨fun e => by linear_combination e - this, fun e => by linear_combination e + this⟩

theorem differ_iff (a b : Fin 25) :
    (play v listed lie cover opened).Differ a b ↔ listed.Nonempty ∧ cover a b ≠ cover b a := by
  simp [Dispute.Differ, play, Sym2.eq_swap (a := a), Finset.Nonempty]

/-- Beside the lie the test fails at party 0 alone. -/
theorem holds_lie {h : Fin 25} (hh : h ∈ signers) : (play v listed (only 1 0 1) cover opened).Holds h ↔ h ≠ 0 := by
  rw [holds_iff hh]
  by_cases e : h = 0
  · subst e
    simp only [only, and_true, sum_ite_eq', if_pos (show (1 : Fin 25) ∈ signers.erase 0 by decide)]
    simp
  · simp [only, e]

theorem fails : ¬(play v listed (only 1 0 1) cover opened).Holds 0 := by simp [holds_lie (h := 0) (by decide)]

theorem signed_only {a b : Fin 25} (hb : b ∈ signers.erase a) (c : ZMod Q) :
    signed signers a (only a b c a) = if a < b then c else -c := by
  unfold signed
  rw [sum_eq_single_of_mem b hb fun k _ hk => by simp [only, hk]]
  simp [only]

/-- A party that does not lie and opens its key just where the partner differs does all that `Forms` asks. -/
theorem forms {j : Fin 25} (h1 : lie j = 0) (h2 : cover j = 0)
    (h3 : ∀ b, opened j b = if listed.Nonempty ∧ cover b j ≠ 0 then some (some s(j, b)) else none) :
    (play v listed lie cover opened).Forms j ∧
      ∀ b, (play v listed lie cover opened).Differ j b → (play v listed lie cover opened).opened j b ≠ none := by
  refine ⟨⟨fun h _ => by simp [play, h1, Dispute.claims, Dispute.pad], fun i _ h _ => by
    simp [play, h2, Values.q, Dispute.q], fun _ _ => rfl, fun b _ => by simp [play, Sym2.eq_swap], fun b _ k e => ?_⟩,
    fun b d => ?_⟩
  · rw [differ_iff]
    simp only [play, h3] at e
    split_ifs at e with c
    · exact ⟨⟨c.1, by simpa [h2] using c.2.symm⟩, by simpa [play] using e.symm⟩
    · simp at e
  · rw [differ_iff] at d
    simp only [play, h3]
    rw [if_pos ⟨d.1, by simpa [h2] using d.2.symm⟩]
    simp

theorem follows_lie {j : Fin 25} (hj : j ∈ signers) (h1 : j ≠ 1) (h2 : cover j = 0)
    (h3 : ∀ b, opened j b = if cover b j ≠ 0 then some (some s(j, b)) else none) :
    (play v {0} (only 1 0 1) cover opened).Follows j := by
  obtain ⟨f, g⟩ := forms (v := v) (listed := {0}) (lie := only 1 0 1) (opened := opened)
    (funext fun i => by simp [only, h1]) h2 (by simpa using h3)
  exact ⟨f, fun b _ => g b, by rw [holds_lie hj]; simp [play]⟩

theorem hidden_d2 (j : Fin 25) : (play v listed (only 1 0 1) (only 1 2 1) opened).D2 j 0 := by
  rw [d2_iff]
  by_cases e : j = 1
  · subst e
    rw [signed_only (by decide), if_pos (by decide)]
    simp [only]
  · simp [only, e, signed]

end

/-- In the play with true values and no report all signers follow the steps, and the test holds at each. -/
theorem honest_run (v : Values) :
    let t := play v ∅ 0 0 shut
    t.Clean ∧ ∀ j ∈ signers, t.Follows j ∧ t.Holds j := by
  intro t
  refine ⟨clean, fun j hj => ?_⟩
  have H : t.Holds j := (holds_iff hj).2 (by simp)
  obtain ⟨f, g⟩ := forms (v := v) (listed := ∅) (lie := 0) (cover := 0) (opened := shut) (j := j) rfl rfl
    (by simp [shut])
  exact ⟨⟨f, fun b _ => g b, iff_of_false (by simp [t, play]) (not_not.2 H)⟩, H⟩

/-- Party 1 lies and answers truly. All others follow the steps, the test fails, and D2 names party 1. -/
theorem named_by_sum (v : Values) :
    let t := play v {0} (only 1 0 1) 0 shut
    t.Clean ∧ (∀ j ∈ signers, j ≠ 1 → t.Follows j) ∧ ¬t.Holds 0 ∧ t.Named 1 := by
  intro t
  refine ⟨clean, fun j hj h1 => follows_lie hj h1 rfl (by simp [shut]), fails,
    .inl ⟨0, by simp [t, play], by decide, ?_⟩⟩
  simp [t, d2_iff, only, signed]

/-- Party 1 hides its lie in the answer for party 2, which opens their key. All others follow the steps, D2 passes for
all, the test fails, and D3 names party 1. -/
theorem named_by_key (v : Values) :
    let t := play v {0} (only 1 0 1) (only 1 2 1) (opens 2 1 (some s(2, 1)))
    t.Clean ∧ (∀ j ∈ signers, j ≠ 1 → t.Follows j) ∧ (∀ j, t.D2 j 0) ∧ ¬t.Holds 0 ∧ t.Named 1 := by
  intro t
  refine ⟨clean, fun j hj h1 => follows_lie hj h1 (funext fun i => by simp [only, h1]) fun b => ?_, hidden_d2, fails,
    .inr ⟨2, by simp only [t, play]; decide, v.key (some s(2, 1)), by simp [t, play, opens],
      by simp [t, play, Sym2.eq_swap (a := (1 : Fin 25))], 0, by simp [t, play], ?_⟩⟩
  · by_cases c : j = 2 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := c
      simp [only, opens]
    · have c' : ¬(b = 1 ∧ j = 2) := by tauto
      simp [only, opens, c, c']
  · simp [t, play, Values.q, Dispute.q, only, Sym2.eq_swap (a := (1 : Fin 25))]

/-- The sum needs one value at both ends. Here D2 holds for all, the answers of the verifier are true, and the test fails. -/
theorem ends_needed (v : Values) :
    let t := play v {0} (only 1 0 1) (only 1 2 1) shut
    (∀ j, t.D2 j 0) ∧ (∀ i, t.answer 0 i 0 = t.q (t.key 0 i) 0) ∧ ¬t.Holds 0 :=
  ⟨hidden_d2, fun i => by simp [play, Values.q, Dispute.q, only], fails⟩

/-- The sum needs true values at the verifier. Here it shares a false value with party 1, D2 holds for all others, both
ends of each pair agree, and the test fails. -/
theorem truth_needed (v : Values) :
    let t := play v {0} (only 1 0 1) (only 1 0 (-1) + only 0 1 (-1)) shut
    (∀ j, j ≠ 0 → t.D2 j 0) ∧ (∀ a b, t.answer a b 0 = t.answer b a 0) ∧ ¬t.Holds 0 := by
  intro t
  refine ⟨fun j hj => ?_, fun a b => ?_, fails⟩
  · rw [d2_iff, show (only 1 0 (-1) + only 0 1 (-1) : Fin 25 → Fin 25 → ZMod Q) j = only 1 0 (-1) j from
      funext fun i => by simp [only, hj]]
    by_cases e : j = 1
    · subst e
      rw [signed_only (by decide), if_neg (by decide)]
      simp [only]
    · simp [only, e, signed]
  · simp only [t, play, Sym2.eq_swap (a := a), Pi.add_apply, only, and_comm]
    ring

/-- The premise on hashes is needed. Let all keys have one hash. Party 3 opens the spare key toward party 2, which does all
that `Forms` asks and is named. -/
theorem clean_needed (v : Values) :
    let t := { play v {0} (only 1 0 1) 0 (opens 3 2 none) with hash := fun _ => 0, records := fun _ _ => {0} }
    t.Forms 2 ∧ t.Named 2 := by
  intro t
  obtain ⟨f, -⟩ := forms (v := v) (listed := {0}) (lie := only 1 0 1) (cover := 0) (opened := opens 3 2 none)
    (j := 2) (funext fun i => by simp [only]) rfl (by simp [opens])
  exact ⟨⟨f.opens, f.answers, fun _ _ => rfl, fun _ _ => rfl, f.only⟩, .inr ⟨3, by simp only [t, play]; decide,
    v.key none, by simp [t, play, opens], rfl, 0, by simp [t, play], by
      simpa [t, play, Values.q, Dispute.q] using v.spare s(2, 3) 0⟩⟩

/-- The test of records at the store is needed. Party 1 signed its record for party 2 on the spare key, and hides its lie
in the answer for party 2. This party opens its true key and is silent, and party 1 is not named. -/
theorem stored_needed (v : Values) :
    let t₀ := play v {0} (only 1 0 1) (only 1 2 1) (opens 2 1 (some s(2, 1)))
    let t := { t₀ with records := fun j i => if j = 1 ∧ i = 2 then {v.hash (v.key none)} else t₀.records j i }
    t.Clean ∧ t₀.Follows 2 ∧ ¬t.Holds 0 ∧ t.Mute 2 ∧ ¬t.Named 1 := by
  intro t₀ t
  have miss : v.hash (v.key (some s(2, 1))) ≠ v.hash (v.key none) := fun c => by simpa using v.apart c
  refine ⟨(named_by_key v).1, (named_by_key v).2.1 2 (by decide) (by decide), (named_by_key v).2.2.2.1,
    ⟨1, by simp only [t, t₀, play]; decide, .inl ⟨v.key (some s(2, 1)), by simp [t, t₀, play, opens], .inl ?_⟩⟩, ?_⟩
  · simpa [t, t₀, play] using miss
  · rintro (⟨h, hh, -, c⟩ | ⟨a, -, k, e, pass, -⟩)
    · obtain rfl : h = 0 := by simpa [t, t₀, play] using hh
      exact c ((named_by_key v).2.2.1 1)
    · by_cases c : a = 2
      · subst c
        obtain rfl : v.key (some s(2, 1)) = k := by simpa [t, t₀, play, opens] using e
        exact miss (by simpa [t, t₀, play] using pass)
      · simp [t, t₀, play, opens, c] at e

/-- A report with no cause is silent by D4. Party 0 reports where all values are true, and all others follow the steps. -/
theorem false_report (v : Values) :
    let t := play v {0} 0 0 shut
    t.Clean ∧ (∀ j ∈ signers, j ≠ 0 → t.Follows j) ∧ t.Holds 0 ∧ t.Silent 0 := by
  intro t
  have f := fun j => forms (v := v) (listed := {0}) (lie := 0) (cover := 0) (opened := shut) (j := j) rfl rfl
    (by simp [shut])
  have H : ∀ j ∈ signers, t.Holds j := fun j hj => (holds_iff hj).2 (by simp)
  refine ⟨clean, fun j hj h0 => ⟨(f j).1, fun b _ => (f j).2 b, iff_of_false (by simp [t, play, h0]) (not_not.2 (H j hj))⟩,
    H 0 (by decide), .inr ⟨by simp [t, play], fun b _ => ⟨(f b).1.not_named clean (by simp only [play]; decide), ?_⟩⟩⟩
  rintro ⟨a, -, ⟨k, e, -⟩ | ⟨d, -⟩⟩
  · simp [t, play, shut] at e
  · simp [t, differ_iff] at d

end Glaze.Lasting.Names.Witness

end
