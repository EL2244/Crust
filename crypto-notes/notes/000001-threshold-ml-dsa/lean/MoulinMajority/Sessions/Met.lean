import MoulinMajority.Sessions.Proof.Claims
import MoulinMajority.Sealed.Witness.Met
/-! # The premises of the compiled forms hold together -/
noncomputable section
namespace MoulinMajority.Sessions.Witness
open Common Common.Threshold Resets Finset Function

/-- Tasks with one string of 64 bytes from each party can be numbered, so the headers byTask exist, and their quorum is the set of signers. -/
def Numbered : Prop := ∀ (G : Setup) (V : Type), ∃ number : {t : Task G // t.Ok} × (MoulinMajority.Party G → Dig) ↪ ℕ,
  ∀ H, (byTask G V Dig number).quorum H ≤ #((byTask G V Dig number).signers H)
/-- Fits holds for each code of answers at 2^128 calls: with room for one step under a set-up that can end with a kept key beside a corrupt party, and
with room for 2^56 steps among 128 parties. -/
def Met : Prop :=
  (∃ (G : Setup) (D : Sealed.Form G Unit) (n₀ M₀ S₀ : ℕ), (∀ (Y : Type) (code : Out G → Y), Fits ⟨D.driver, D.level, code⟩ n₀ M₀ S₀ (2 ^ 128) 1) ∧
    ∃ o, ∃ y ∈ (fixed o (Sealed.layered D).setup).support, ∃ key ∈ y.1.1, (G.members key.committee ∩ G.corrupt).Nonempty) ∧
  ∃ (G : Setup) (D : Sealed.Form G Unit), G.n = 128 ∧ ∀ (Y : Type) (code : Out G → Y), Fits ⟨D.driver, D.level, code⟩ 0 0 0 (2 ^ 128) (2 ^ 56)
/-- In each compiled form, the adversary that calls H once and names f meets the premises on adversaries. -/
def Callers : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) (f : Forgery (types G V)),
  Within (S := (sessions D).guarded U) (fun _ => .ask (.oracle (.inl (.h []))) fun _ => .ret f) 1 0 ∧
  (∀ lead, let A : Threshold.Adversary ((sessions D).sealed U lead) _ := fun _ => .ask (.oracle (.inl (.inl (.h [])))) fun _ => .ret f
    Within A 1 0 ∧ Blind G.corrupt A) ∧
  ∀ (K T : Type) [AddCommGroup Y] [AddCommGroup T] [Fintype K] [Inhabited K] [Fintype T] [Fintype Y] lead tell,
    let A : Threshold.Adversary ((sessions D).padded U K T lead tell) _ := fun _ => .ask (.oracle (.inl (.inl (.h [])))) fun _ => .ret f
    Within A 1 0 ∧ Bounded A 0 0
/-- One committee of 17 parties at threshold 17, with 8 corrupt. -/
abbrev seventeen : Setup := ⟨17, 0, 0, 0, 0, 0, {j | j.1 < 8}, fun _ => 0, fun j => j.1 + 1, fun _ => 17, fun _ => .c32⟩
/-- A log in which each honest party starts on the header H, e of them are copied, and the last party runs a round. -/
def copies {V Y : Type} {D : Form seventeen V Y} {number} (e : ℕ) (pub : List KeyInfo × V) (H : (byTask seventeen V Dig number).Head) (y : Y) :
    Log ((sessions D).guarded (byTask seventeen V Dig number)) :=
  ⟨pub, .step (16 : Fin 17) 0 (.inr (.go 0)) (.ran H y) [] :: (List.finRange 17).flatMap fun j => if j.1 < 8 then [.corrupt j] else
    (if j.1 < 8 + e then [.step j 0 (.inr (.copy 0 1)) (.holds 1 (H.2 j)) []] else []) ++ [.step j 0 (.inr (.start 0 H)) (.holds 0 (H.2 j)) []]⟩
/-- A batch of all 17 parties has a header. On it, 8 copies beside the 8 corrupt parties meet the premise of BearsHits with 16 parties
that are not good, and 9 copies end the budget. -/
def Borne : Prop := seventeen.Ok ∧ #seventeen.corrupt = 8 ∧ ∀ (V Y : Type) (D : Form seventeen V Y) number pub (key : KeyInfo) (y : Y),
  key.committee = 0 → ∃ H : (byTask seventeen V Dig number).Head, H.1.1 = .batch univ key 4 ∧ FewHits D (copies 8 pub H y) ∧
    (∀ j : Fin 17, j.1 < 16 → ¬ Resets.Good (copies (D := D) 8 pub H y) j (H.2 j)) ∧ ¬ Budget (copies (D := D) 9 pub H y)

theorem numbered : Numbered := fun G V => by
  have : Countable KeyInfo := Injective.countable (f := fun k : KeyInfo => (k.runNo, k.keyNo, k.committee, k.rho, k.t)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable Size := Injective.countable (f := fun k : Size => (k.attempts, k.slots, k.signerCount)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable (Task G) := Injective.countable (β := ℕ ⊕ (Finset (MoulinMajority.Party G) × KeyInfo × Size) ⊕ Finset (MoulinMajority.Party G) × KeyInfo × ℕ)
    (f := fun | .keygen ρ => .inl ρ | .batch S k K => .inr (.inl (S, k, K)) | .reshare S k ρ => .inr (.inr (S, k, ρ))) (by rintro (_ | _ | _) (_ | _ | _) ⟨⟩ <;> rfl)
  obtain ⟨f, i⟩ := exists_injective_nat ({t : Task G // t.Ok} × (MoulinMajority.Party G → Dig))
  exact ⟨⟨f, i⟩, fun _ => le_rfl⟩
theorem met : Met := by
  obtain ⟨G, D, n₀, M₀, S₀, o, fit, y, my, key, mk, -, f, c, -⟩ := Sealed.met
  obtain ⟨G', D', n, fit', -⟩ := Sealed.roomy
  have less {G : Setup} {a b : ℕ} (h : Clean.Sizes G (Sealed.moves a b)) : Clean.Sizes G (moves a b) :=
    ⟨h.1, h.2.1, h.2.2.1, le_trans (by unfold moves Sealed.moves; omega) h.2.2.2⟩
  exact ⟨⟨G, D, n₀, M₀, S₀, fun _ _ => ⟨fit.1, fit.2.1, less fit.2.2.1, (Nat.le_add_right ..).trans fit.2.2.2⟩, o, y, my, key, mk, card_pos.1 (c ▸ f)⟩,
    G', D', n, fun _ _ => ⟨fit'.1, fit'.2.1, less fit'.2.2.1, (Nat.le_add_right ..).trans fit'.2.2.2⟩⟩
theorem callers : Callers := fun _ _ _ _ _ _ =>
  ⟨⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩⟩
section
variable {V Y : Type} {D : Form seventeen V Y} {number} {e : ℕ} {pub} {H : (byTask seventeen V Dig number).Head} {y : Y} {j : Fin 17}
theorem hit (h : j.1 < 8 + e) : ¬ Resets.Good (copies (D := D) e pub H y) j (H.2 j) := fun ⟨c, g⟩ => by
  by_cases low : j.1 < 8
  · exact c (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [low]⟩))
  · exact absurd (g 1 0 0 0 _ _ [] [] (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by
      rw [if_neg low, if_pos h]; exact List.mem_cons_self⟩)) (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by
      rw [if_neg low]; exact List.mem_append_right _ List.mem_cons_self⟩))) one_ne_zero
theorem spared (h : 8 + e ≤ j.1) (u) : Resets.Good (copies (D := D) e pub H y) j u := by
  have zero {p r x n} (a : (.step j r x (.holds p u) n : Event ((sessions D).guarded (byTask seventeen V Dig number))) ∈
      (copies (D := D) e pub H y).events) : p = 0 := by
    rcases List.mem_cons.1 a with a | a
    · cases a
    obtain ⟨k, -, a⟩ := List.mem_flatMap.1 a
    split_ifs at a with c d <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at a
    · cases a
    · rcases a with a | a <;> cases a <;> omega
    · cases a; rfl
  refine ⟨fun a => ?_, fun _ _ _ _ _ _ _ _ a b => (zero a).trans (zero b).symm⟩
  rcases List.mem_cons.1 a with a | a
  · cases a
  obtain ⟨k, -, a⟩ := List.mem_flatMap.1 a
  split_ifs at a with c d <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at a
  · cases a; omega
  · rcases a with a | a <;> cases a
  · cases a
end
open Classical in
theorem borne : Borne := by
  have all : seventeen.members 0 = univ := by ext j; simp [Setup.members]
  have none (ρ) (h : ρ ≠ 0) : seventeen.members ρ = ∅ := eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm
  refine ⟨⟨by decide, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h,
      (card_le_card inter_subset_right).trans (by show #seventeen.corrupt ≤ (17 - 1) / 2; decide), ?_⟩⟩, by decide,
    fun V Y D number pub key y home => ⟨(⟨.batch univ key 4, ?_⟩, Classical.arbitrary _), rfl, fun ρ some => ?_, fun _ => hit (e := 8), fun h => ?_⟩⟩
  · by_cases h : ρ = 0
    · exact .inr ⟨by show 3 ≤ 17; decide, by rw [h, all]; decide, rfl⟩
    · exact .inl (none ρ h)
  · exact ⟨by show univ ⊆ seventeen.members key.committee; rw [home, all], univ_nonempty, by show 17 ≤ #(univ : Finset (Fin 17)); decide,
      le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  · refine (card_le_card (t := univ.erase (16 : Fin 17)) fun j m => mem_erase.2 ⟨?_, mem_univ _⟩).trans_lt (by show _ < 17; decide)
    rintro rfl
    exact (mem_filter.1 m).2.elim fun u bad => bad (spared le_rfl u)
  · obtain ⟨j, -, g⟩ := (Forms.oneGoodParty _ _ _ _ _ _ _).1 h _ _ _ _ _ _ List.mem_cons_self
    exact hit j.2 g
end MoulinMajority.Sessions.Witness
