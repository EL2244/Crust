import RobustTables.Witness.RateRun
import RobustTables.Statement.Verified

/-! # A rule whose lists have one position

The coordinator lists the oldest attempt, kit and coin that all active parties have prepared. If one of them is missing, all active parties prepare a new batch, of which one attempt is
audited. A batch gives 35 attempts, so most steps are lists. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
variable {p : Profile} (X : Firm p) (B : Books p)

/-- The stock holds an attempt, a kit and a coin that all active parties have prepared. -/
def Present : Prop := serving X B .attempt (B.attempts.map (·.attempt)) ≠ [] ∧ serving X B .kit B.kits ≠ [] ∧ serving X B .coin B.coins ≠ []
/-- The list on the oldest such items, among the first `T` active parties. -/
def lone (msg : Bytes) : Listing p := let a := (serving X B .attempt (B.attempts.map (·.attempt))).headD 0
  ⟨panel B.active 0 p.T, msg, (serving X B .coin B.coins).headD 0, [⟨a, commitment B a, (serving X B .kit B.kits).headD 0⟩]⟩
/-- The rule, for any choice `msg` of the next message. -/
def single (msg : Books p → Bytes) (B : Books p) : Turn p := if Present X B then .list (lone X B (msg B)) [1] else .batch (fresh X B) 1

variable {X B} {Q : ℕ}
theorem Rows.head_mem {l : List Name} (h : l ≠ []) : l.headD 0 ∈ l := by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.mem_cons_self
/-- **The books admit the rule at each turn** while `T` active parties are left, and as long as a new batch fits under the cap. -/
theorem single_admitted (h : Laid X) (msg : Books p → Bytes) (B : Books p) (hT : p.T ≤ #B.active) (cap : ¬ Present X B → B.tries + 36 ≤ Q) :
    B.Admits X Q (single X msg B) := by
  unfold single
  split_ifs with e
  · have a := mem_serving.1 (head_mem e.1); have k := mem_serving.1 (head_mem e.2.1); have c := mem_serving.1 (head_mem e.2.2)
    have sub : (lone X B (msg B)).signers ⊆ B.active := filter_subset _ _
    refine ⟨sub, card_panel _ _ hT, fun y hy => sub.trans ?_, by simp [lone, Listing.items], by simp [lone], by simp [lone], c.1, fun x hx => ?_, rfl, by decide⟩
    · simp only [lone, Listing.items, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [c.2, a.2, k.2]
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨k.1, commitment_mem a.1⟩
  · have := fresh_mem h hT
    exact ⟨this.1, this.2.subset, by simp [h.attempts], by simpa [h.attempts] using cap e⟩
theorem Rows.single_batch {msg : Books p → Bytes} {b a} (e : single X msg B = .batch b a) : ¬ Present X B ∧ b = fresh X B ∧ a = 1 := by
  unfold single at e
  split_ifs at e with c
  cases e
  exact ⟨c, rfl, rfl⟩
theorem Rows.single_list {msg : Books p → Bytes} {l plan} (e : single X msg B = .list l plan) : l.positions.length = 1 := by
  unfold single at e
  split_ifs at e
  cases e
  rfl
/-- **The rule meets the premises on sizes and on the audit.** A batch has 200 items and audits one of its 36 attempts, and a list has one position. -/
theorem single_meets (h : Laid X) (msg : Books p → Bytes) : X.Sized (single X msg) 35 1 ∧ X.Audited (single X msg) 35 36 ∧
    ∀ B b a, single X msg B = .batch b a → a = 1 ∧ (X.items b).length ≤ 200 := by
  refine ⟨⟨fun B b a e => ?_, fun B l plan e => (single_list e).le⟩, fun B b a e => ?_, fun B b a e => ⟨(single_batch e).2.2, by simp [h.items]⟩⟩ <;>
    obtain ⟨-, -, rfl⟩ := single_batch e <;> norm_num [h.attempts]

namespace Rows
/-- What `t` steps of the rule leave in the books. -/
structure Steady (X : Firm p) (Q t : ℕ) (B : Books p) : Prop where
  stocked : Stocked X B
  kits : B.attempts.length ≤ B.kits.length
  coins : B.attempts.length ≤ B.coins.length
  left : B.attempts.length ≤ 35
  tries : B.tries ≤ 36 * t
  few : B.lists.length ≤ t
  many : 36 * t ≤ Q → p.T ≤ #B.active → 35 * t ≤ 36 * B.lists.length + B.attempts.length + 35 * B.events
theorem Steady.none {Q t} (h : Steady X Q t B) (e : ¬ Present X B) : B.attempts.length = 0 := by
  by_contra n
  have a := h.kits; have b := h.coins
  refine e ⟨?_, ?_, ?_⟩
  · rw [h.stocked.1.serving]; intro z; rw [List.map_eq_nil_iff] at z; simp [z] at n
  · rw [h.stocked.2.1.serving]; intro z; rw [z] at a; exact n (Nat.le_zero.1 a)
  · rw [h.stocked.2.2.serving]; intro z; rw [z] at b; exact n (Nat.le_zero.1 b)
theorem session_steady {ε : ℝ} (h : Laid X) (ok : X.Ok ε) (msg : Books p → Bytes) (key : Public) (Q n : ℕ) :
    Holds free (Steady X Q n) (session (X := X) key Q (single X msg) n {}) := by
  rw [← Nat.zero_add n]
  refine (Nat.zero_add n).symm ▸ session_keeps h (I := Steady X Q) (fun t B a i => ?_) (fun t B b size r e a i hr => ?_) (fun t B l plan r e a i => ?_) key n (t := 0) (B := {})
    ⟨⟨⟨List.nodup_nil, nofun⟩, ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩, le_rfl, le_rfl, Nat.zero_le _, le_rfl, le_rfl, fun _ _ => Nat.zero_le _⟩
  · have := i.tries
    exact ⟨i.stocked, i.kits, i.coins, i.left, by omega, i.few.trans (Nat.le_succ _), fun c hT => (a (single_admitted h msg B hT fun _ => by omega)).elim⟩
  · obtain ⟨short, rfl, rfl⟩ := single_batch e
    have zero := i.none short
    have st := i.stocked.afterBatch h ok a.1 (fresh_mem h ((ok.crews _).trans (card_le_card a.2.1))).2.ge fun x z => let ⟨K, _, _, y⟩ := hr x z; ⟨K, y⟩
    obtain ⟨-, a₁, a₂, a₃, a₄, a₅, a₆⟩ := i
    have len : (X.attempts (fresh X B)).length = 36 := by simp [h.attempts]
    rcases r with y | x
    · refine ⟨st, a₁, a₂, a₃, show B.tries + _ ≤ _ by omega, a₅.trans (Nat.le_succ _), fun c hT => ?_⟩
      have := a₆ (by omega) (hT.trans (card_le_card (suffer_active B y)))
      show _ ≤ 36 * B.lists.length + B.attempts.length + 35 * (B.events + 1)
      omega
    · obtain ⟨K, sub, one, y⟩ := hr x rfl
      have g := (length_gives h sub one y).2.2
      have att : (B.afterBatch X (fresh X B) (.ok x)).attempts.length = 35 := by simp [Books.afterBatch, g, zero]
      refine ⟨st, ?_, ?_, att.le, show B.tries + _ ≤ _ by omega, a₅.trans (Nat.le_succ _), fun c hT => ?_⟩
      · rw [att]; simp [Books.afterBatch, h.items, List.filterMap_append, List.filterMap_map]
      · rw [att]; simp [Books.afterBatch, h.items, List.filterMap_append, List.filterMap_map]
      · have := a₆ (by omega) hT
        rw [att]
        show _ ≤ 36 * B.lists.length + 35 + 35 * B.events
        omega
  · have len := single_list e
    obtain ⟨s, a₁, a₂, a₃, a₄, a₅, a₆⟩ := i
    have short (n : ℕ) (g : Position → Name) : ((l.positions.take n).map g).length ≤ 1 := by rw [List.length_map]; exact (List.length_take_le' ..).trans len.le
    have one (n : ℕ) : (B.attempts.filter fun y => y.attempt ∉ (l.positions.take (n + 1)).map (·.attempt)).length + 1 = B.attempts.length := by
      obtain ⟨x, rest, e⟩ := List.exists_cons_of_ne_nil a.2.2.2.2.1
      obtain ⟨-, y, hy, z, -⟩ := a.2.2.2.2.2.2.2.1 x (e ▸ List.mem_cons_self)
      have lt : (B.attempts.filter fun y => y.attempt ∉ (l.positions.take (n + 1)).map (·.attempt)).length < B.attempts.length :=
        List.length_filter_lt_length_iff_exists.2 ⟨y, hy, by simp [e, z]⟩
      have ge := length_le_filter s.1.1 ((l.positions.take (n + 1)).map (·.attempt))
      have := short (n + 1) (·.attempt)
      rw [List.filter_map, List.length_map, List.length_map] at ge
      have same : (B.attempts.filter ((fun a => decide (a ∉ (l.positions.take (n + 1)).map (·.attempt))) ∘ (·.attempt))) =
        B.attempts.filter fun y => y.attempt ∉ (l.positions.take (n + 1)).map (·.attempt) := rfl
      rw [same] at ge
      omega
    have two (n : ℕ) : B.kits.length ≤ (B.kits.filter (· ∉ (l.positions.take n).map (·.kit))).length + 1 :=
      (length_le_filter s.2.1.1 _).trans (Nat.add_le_add_left (short n _) _)
    have coin : B.coins.length ≤ (B.coins.filter (· ≠ l.coin)).length + 1 := by simpa using length_le_filter s.2.2.1 [l.coin]
    have act : (B.afterList l r).active ⊆ B.active := by
      cases r
      case event e _ => exact suffer_active { B with attempts := _, kits := _, coins := _, lists := _ } e
      all_goals exact Subset.rfl
    have ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ : (B.afterList l r).tries = B.tries ∧ (B.afterList l r).lists.length = B.lists.length + 1 ∧ B.events ≤ (B.afterList l r).events ∧
        (B.afterList l r).attempts.length + 1 = B.attempts.length ∧ B.kits.length ≤ (B.afterList l r).kits.length + 1 ∧
        B.coins.length ≤ (B.afterList l r).coins.length + 1 := by
      cases r with
      | signed i n | missed i n => exact ⟨rfl, rfl, le_rfl, one i, two n, coin⟩
      | event => exact ⟨rfl, rfl, Nat.le_succ _, one 15, two 16, coin⟩
      | _ => exact ⟨rfl, rfl, le_rfl, one 15, two 16, coin⟩
    refine ⟨s.afterList l r, by omega, by omega, by omega, by omega, by omega, fun c hT => ?_⟩
    have := a₆ (by omega) (hT.trans (card_le_card act))
    omega
end Rows

end RobustTables.Witness
