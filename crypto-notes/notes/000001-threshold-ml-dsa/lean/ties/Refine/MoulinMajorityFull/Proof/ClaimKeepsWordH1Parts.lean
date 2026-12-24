import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Agree
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Relay
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables}

theorem committeeIn_inj {a b : Bytes} (e : committeeIn a = committeeIn b) : a = b := by
  have mono : ∀ {m n : ℕ}, m ≤ n → Byte.lenBytes m ≤ Byte.lenBytes n := fun {m n} u => by
    unfold Byte.lenBytes
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.log_mono_right (by omega)))
  unfold committeeIn at e
  rw [Byte.encode_cons, Byte.encode_cons (label "cohort"), List.append_cancel_left_eq, Byte.encode_cons, Byte.encode_cons b] at e
  have len := congrArg List.length e
  simp only [Byte.encode_nil, List.append_nil, List.length_append, List.length_cons, List.length_reverse, Byte.le_length] at len
  have same : a.length = b.length := by
    rcases Nat.le_total a.length b.length with u | u <;> have := mono u <;> omega
  rw [same] at e
  simpa [Byte.encode_nil] using e
theorem asked_committee {hist asked : List Point} (hc : ¬ Collides X hist asked) {ws : List (ℕ × Bytes)} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist ws s d) {b : Bytes} (hb : (Sum.inr (Fun.hash (committeeIn b)) : Point) ∈ asked) :
    ∀ x ∈ s.committees, x.2.2 = X.hashed "cohort" [b] → x.2.1 = b := by
  intro x hx e
  rw [hR.hashes x hx] at e
  exact (committeeIn_inj (hash_apart hc hb (List.mem_append_left _ (hR.seen x hx)) (List.ofFn_injective e).symm)).symm
theorem committeeBy_of {s : St G} {y b : Bytes} (h : ∀ x ∈ s.committees, x.2.2 = y → x.2.1 = b) :
    ∀ ρ d', s.committeeBy y = some (ρ, d') → d' = b := by
  intro ρ d' e
  simp only [St.committeeBy, Option.map_eq_some_iff] at e
  obtain ⟨x, hx, ex⟩ := e
  have hk := List.find?_some hx
  simp only [decide_eq_true_eq] at hk
  rw [← h x (List.mem_of_find?_eq_some hx) hk]; exact (Prod.mk.inj ex).2.symm

theorem partyTie_reshare {s : St G} {h : Party G} {p : Proc G} {q : SignerQ B W} (hm : PartyTie X s h p q.party) {x : Report}
    (hx : x.Reads) (y new : Bytes) (n : ℕ) (hnew : ∀ ρ d', s.committeeBy (X.hashed "cohort" [new]) = some (ρ, d') → d' = new) :
    PartyTie X s h (reshareP X p false x y new n) (reshareQ X q x new n).party := by
  refine { hm with resharing := fun nm z l1 l2 => ?_ }
  have old := hm.resharing nm z l1 l2
  have pair := digPair_iff l1 l2 hx.2.1 (hashed_length X "cohort" [new])
  simp only [reshareP, reshareQ, Bool.false_eq_true, if_false, lookup_assoc', added, Function.update_apply]
  by_cases e : (nm, z) = (x.name, X.hashed "cohort" [new])
  · rw [if_pos (pair.2 e), if_pos e]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨?_, fun d m hd => ?_⟩
    · rw [← old.1]; rfl
    · cases hd; exact hnew
  · rw [if_neg (mt pair.1 e), if_neg e]; exact old
theorem partyTie_join {s : St G} {h : Party G} {p : Proc G} {q : SignerQ B W} (hm : PartyTie X s h p q.party) {x : Report}
    (hx : x.Reads) (old new : Bytes) (n : ℕ) (hnew : ∀ ρ d', s.committeeBy (X.hashed "cohort" [new]) = some (ρ, d') → d' = new)
    (hold : ∀ ρ d', s.committeeBy (X.hashed "cohort" [old]) = some (ρ, d') → d' = old) :
    PartyTie X s h (reshareP X p true x (X.hashed "cohort" [old]) new n) (joinQ X q x old new n).party := by
  refine { hm with joining := fun nm z l1 l2 => ?_ }
  have was := hm.joining nm z l1 l2
  have pair := digPair_iff l1 l2 hx.2.1 (hashed_length X "cohort" [new])
  simp only [reshareP, joinQ, if_true, lookup_assoc', added, Function.update_apply]
  by_cases e : (nm, z) = (x.name, X.hashed "cohort" [new])
  · rw [if_pos (pair.2 e), if_pos e]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨?_, fun jq m hd => ?_⟩
    · rw [← was.1]; rfl
    · cases hd; exact ⟨hnew, _, rfl, rfl, hold, keyOf_eq _ _⟩
  · rw [if_neg (mt pair.1 e), if_neg e]; exact was

theorem grantsAre_other {h h' : Party G} (ne : h' ≠ h) {gs : List (Grant G)} {s : ℕ} {a : ApprovalsQ}
    (H : GrantsAre X h' gs s a) (n : ℕ) (g : Grant G) (hg : g.host = h) : GrantsAre X h' (.replicate n g ++ gs) s a := by
  refine H.congr ?_
  rw [List.filter_append, List.filter_replicate_of_neg (by simp [hg, ne.symm]), List.nil_append]
theorem grants_replicate {Lg : List (Party G × ℕ × Grant')} {gs : List (Grant G)} {started : Party G → ℕ × Bytes}
    {h : Party G} (n : ℕ) (g : Grant G) (hg : g.host = h) (h' : Party G)
    (e : (Lg.filter fun x => x.1 = h' ∧ x.2.1 = (started h').1).map (·.2.2) =
      (gs.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant')) :
    ((List.replicate n (h, (started h).1, (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant')) ++ Lg).filter
        fun x => x.1 = h' ∧ x.2.1 = (started h').1).map (·.2.2) =
      ((List.replicate n g ++ gs).filter (·.host = h')).map
        fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant') := by
  rw [List.filter_append, List.filter_append, List.map_append, List.map_append, e]
  congr 1
  by_cases eh : h = h'
  · subst eh
    rw [List.filter_replicate_of_pos (by simp), List.filter_replicate_of_pos (by simp [hg]), List.map_replicate, List.map_replicate]
  · rw [List.filter_replicate_of_neg (by simp [eh]), List.filter_replicate_of_neg (by simp [hg, eh])]; rfl
end Refine.MoulinMajorityFull
