import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Common.Threshold.Proof.Serve
import Ml87.Glaze.Joined.Statement.Pool
-- A copy of `Glaze.Joined.Proof.Trials.Steps` at the constants of ML-DSA-87.
/-! # A step runs the test at most once, and then a block is spent -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_serve_fst {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact Witness.leaves_bind _ _ (Witness.leaves_all _ fun r => ih r.1 (h _) r.2)
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (H : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via H) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Witness.leaves_bind _ _ (Witness.leaves_all _ fun r => ih r (h _))
theorem leaves_then {β : Type} {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) :=
  Witness.leaves_bind _ _ (Witness.leaves_all _ h)
theorem calls_members {o : Q → Bool} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (h : ∀ l, (f l).Calls o 0) : (forMembers S d f).Calls o 0 :=
  Prog.Calls.each (a := 0) fun l => by split; exacts [h l, trivial]
theorem calls_then {β : Type} {o : Q → Bool} {p : Prog Q R α} {k : α → Prog Q R β} {m : ℕ} (h : p.Calls o 0) (h' : ∀ a, (k a).Calls o m) : (p >>= k).Calls o m :=
  h.bind_le h' (zero_add m).le
theorem calls_climb {δ : Type} {o : Q → Bool} {node : δ → δ → Prog Q R δ} (h : ∀ l r, (node l r).Calls o 0) :
    ∀ d p x s, (HashTree.climb node d p x s).Calls o 0
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, p, x, y :: s => calls_then (calls_climb h d _ x s) fun z => by
    cases z
    · trivial
    · exact Prog.Calls.map (by split <;> exact h ..)

/-! ## The ledger -/
def Spent : Stage Γ → Prop | .proved .. | .used => True | _ => False
/-- The count of spent blocks at a party. -/
def spent (U : Finset Sid) (l : Ledger Γ) : ℕ := ∑ id ∈ U, (l.pools id).elim 0 fun p => #{b ∈ range p.order.blocks | Spent (p.stage b)}
/-- Each pool was asked for at a listed row, and only its blocks move. -/
def Kept (J : Finset (Sid × Order Γ)) (l : Ledger Γ) : Prop :=
  ∀ id, ∀ p ∈ l.pools id, (id, p.order) ∈ J ∧ Γ.Δ.listed p.set p.order.row ∧ ∀ b, p.stage b ≠ .fresh → b < p.order.blocks
/-- The request calls an attempt of a scored block. -/
def Pending (id : Sid) (b n : ℕ) (l : Ledger Γ) : Prop := ∃ p ∈ l.pools id, (∃ v kept o, p.stage b = .scored v kept o) ∧ n < p.order.K
def cost (l : Ledger Γ) : Command (types Γ) ⊕ In Γ → ℕ | .inr (.prove id b n ..) => if Pending id b n l then 1 else 0 | _ => 0
def proving : Op Γ → Bool | .prove .. => true | _ => false
variable {U : Finset Sid} {J : Finset (Sid × Order Γ)} {l : Ledger Γ} {k : Public} {i : Party Γ.ρ} {run : ℕ}

theorem kept_update {id} {p : Held Γ} (h : Kept J l) (hp : (id, p.order) ∈ J ∧ Γ.Δ.listed p.set p.order.row ∧ ∀ b, p.stage b ≠ .fresh → b < p.order.blocks) :
    Kept J { l with pools := update l.pools id (some p) } := fun id' p' e => by
  by_cases q : id' = id
  · subst q; obtain rfl := Option.some_inj.1 ((update_self id' _ l.pools).symm.trans e); exact hp
  · exact h id' p' ((update_of_ne q ..).symm.trans e)
theorem spent_update (hU : ∀ id, id ∈ U) {id} {p : Held Γ} {c : ℕ} (h : (l.pools id).elim 0 (fun p => #{b ∈ range p.order.blocks | Spent (p.stage b)}) + c ≤
    #{b ∈ range p.order.blocks | Spent (p.stage b)}) : spent U l + c ≤ spent U { l with pools := update l.pools id (some p) } := by
  simp only [spent]
  rw [← add_sum_erase _ _ (hU id), ← add_sum_erase _ _ (hU id), update_self, add_right_comm]
  exact add_le_add h (sum_congr rfl fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]).le
/-- A move of one block. -/
theorem staged (hU : ∀ id, id ∈ U) {id b} {p : Held Γ} {s : Stage Γ} {c : ℕ} (h : Kept J l) (e : l.pools id = some p) (lt : b < p.order.blocks)
    (hc : c = 0 ∧ (Spent (p.stage b) → Spent s) ∨ c = 1 ∧ ¬ Spent (p.stage b) ∧ Spent s) : Kept J (l.staged id p b s) ∧ spent U l + c ≤ spent U (l.staged id p b s) := by
  refine ⟨kept_update h ⟨(h id p e).1, (h id p e).2.1, fun b' hb => ?_⟩, spent_update hU ?_⟩
  · by_cases q : b' = b
    · exact q ▸ lt
    · exact (h id p e).2.2 b' (by simpa only [update_of_ne q] using hb)
  · rw [e, Option.elim_some]
    have sub (up : Spent (p.stage b) → Spent s) : {b ∈ range p.order.blocks | Spent (p.stage b)} ⊆ {b' ∈ range p.order.blocks | Spent (update p.stage b s b')} :=
      fun b' hb => mem_filter.2 ⟨(mem_filter.1 hb).1, by
        by_cases q : b' = b
        · subst q; rw [update_self]; exact up (mem_filter.1 hb).2
        · rw [update_of_ne q]; exact (mem_filter.1 hb).2⟩
    obtain ⟨rfl, up⟩ | ⟨rfl, no, yes⟩ := hc
    · exact card_le_card (sub up)
    · exact card_lt_card ((ssubset_iff_of_subset (sub fun _ => yes)).2 ⟨b, mem_filter.2 ⟨mem_range.2 lt, by rwa [update_self]⟩, fun hb => no (mem_filter.1 hb).2⟩)

attribute [local irreducible] steer rebound forMembers in
theorem control_leaves (hU : ∀ id, id ∈ U) (h : Kept J l) {x} (room : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J) :
    Leaves (fun r => Kept J r.2 ∧ spent U l + cost l x ≤ spent U r.2) (control k i run x l) := by
  have still {y : Said Γ} {c : ℕ} (hc : c = 0) : Leaves (fun r => Kept J r.2 ∧ spent U l + c ≤ spent U r.2) (pure (y, l) : Code Γ _) := ⟨h, hc ▸ le_rfl⟩
  rcases x with x | x
  · cases x <;> try exact still rfl
    rw [control]; split <;> exact ⟨h, le_rfl⟩
  cases x with
  | join id S B =>
    rw [control]; split
    · next m =>
      refine leaves_then _ fun ok => ?_
      split
      · exact ⟨kept_update h ⟨room _ _ _ rfl, m.2.2, fun b hb => (hb rfl).elim⟩, spent_update hU (by rw [m.1]; exact Nat.zero_le _)⟩
      · exact still rfl
    · exact still rfl
  | ready id =>
    rw [control]; split
    · next p e =>
      refine leaves_then _ fun t => ?_
      show Kept J (ite _ _ _ : Said Γ × Ledger Γ).2 ∧ spent U l + 0 ≤ spent U (ite _ _ _ : Said Γ × Ledger Γ).2
      split
      · exact ⟨kept_update h (h id p e), spent_update hU (by rw [e]; exact le_rfl)⟩
      · exact ⟨h, le_rfl⟩
    · exact still rfl
  | commit id b =>
    rw [control]; split
    · next p e =>
      split
      · next m => exact leaves_then _ fun _ => staged hU h e m.2.1 (.inl ⟨rfl, by rw [m.2.2]; exact False.elim⟩)
      · exact still rfl
    · exact still rfl
  | reveal id b e' =>
    rw [control]; split
    · next p M e _ =>
      split
      · next m =>
        exact leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ =>
          staged hU h e ((h id p e).2.2 b (by rw [m]; nofun)) (.inl ⟨rfl, by rw [m]; exact False.elim⟩)
      · exact still rfl
    · exact still rfl
  | score id b picks =>
    rw [control]; split
    · next p e =>
      split
      · next v m => exact leaves_then _ fun _ => staged hU h e ((h id p e).2.2 b (by rw [m]; nofun)) (.inl ⟨rfl, by rw [m]; exact False.elim⟩)
      · exact still rfl
    · exact still rfl
  | prove id b n sum path seeds os =>
    rw [control]; split
    · next p e =>
      split
      · next v kept o m =>
        split
        · next lt =>
          have c : cost l (.inr (.prove id b n sum path seeds os)) = 1 := if_pos ⟨p, e, ⟨v, kept, o, m⟩, lt⟩
          have go {s : Stage Γ} (hs : Spent s) := staged (s := s) hU h e ((h id p e).2.2 b (by rw [m]; nofun)) (.inr ⟨c, by rw [m]; exact not_false, hs⟩)
          refine leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ?_
          cases kept n with
          | none => exact go trivial
          | some x =>
            rw [Option.elim_some]; split
            · exact Witness.leaves_map _ _ (Witness.leaves_all _ fun y => by cases y <;> exact go trivial)
            · exact go trivial
        · next lt => exact still (if_neg fun ⟨p', e', _, lt'⟩ => lt (by cases e.symm.trans e'; exact lt'))
      · next m => exact still (if_neg fun ⟨p', e', ⟨v, kept, o, m'⟩, _⟩ => by cases e.symm.trans e'; exact m v kept o m')
    · next e => exact still (if_neg fun ⟨p', e', _⟩ => by cases e.symm.trans e')
  | answer id b ls =>
    rw [control]; split
    · next p e =>
      split
      · next m =>
        have go := staged (s := .used) hU h e ((h id p e).2.2 b (by rw [m]; nofun)) (.inl ⟨rfl, fun _ => trivial⟩)
        refine leaves_then _ fun _ => leaves_then _ fun _ => ?_
        split
        · exact leaves_then _ fun _ => leaves_then _ fun _ => go
        · exact go
      · exact still rfl
    · exact still rfl

theorem control_calls (x) : (control k i run x l).Calls proving (cost l x) := by
  have one {y : Op Γ} (h : proving y = false) : (op y).Calls proving 0 := Prog.Calls.call_zero h 0
  rcases x with x | x
  · cases x <;> trivial
  cases x with
  | prove id b n sum path seeds os =>
    rw [control]; split
    · next p e =>
      split
      · next v kept o m =>
        split
        · next lt =>
          rw [show cost l (.inr (.prove id b n sum path seeds os)) = 1 from if_pos ⟨p, e, ⟨v, kept, o, m⟩, lt⟩]
          refine calls_then ?_ fun _ => calls_then (calls_members fun _ => one rfl) fun _ => calls_then ?_ fun _ => ?_
          · refine calls_then (calls_members fun _ => one rfl) fun _ => calls_then (one rfl) fun _ => calls_then (one rfl) fun _ =>
              calls_then (calls_climb (fun l r => one (y := .ora (.sumTree l r)) rfl) ..) fun r => ?_
            cases r
            · trivial
            · exact (one rfl).map
          · exact calls_then (Prog.Calls.each (a := 0) fun _ => one rfl) fun _ => calls_then (Prog.Calls.each (a := 0) fun _ => (one rfl).map) fun _ => trivial
          · cases kept n with
            | none => trivial
            | some x => rw [Option.elim_some]; split; exacts [(Prog.Calls.call_one _).map, trivial]
        · trivial
      · trivial
    · trivial
  | join id S B => rw [control]; split; exacts [calls_then (one rfl) fun _ => by split <;> trivial, trivial]
  | ready id => rw [control]; split; exacts [calls_then (one rfl) fun _ => trivial, trivial]
  | commit id b => rw [control]; split; exacts [by split; exacts [calls_then (one rfl) fun _ => trivial, trivial], trivial]
  | reveal id b e =>
    rw [control]; split
    · split
      · exact calls_then (Prog.Calls.digest (k := 0) (fun _ => one rfl) ..) fun _ => calls_then (one rfl) fun _ => calls_then (one rfl) fun _ => trivial
      · trivial
    · trivial
  | score id b picks =>
    rw [control]; split
    · split
      · exact calls_then (Prog.Calls.each (a := 0) fun _ => calls_then (one rfl) fun _ => by dsimp only; split; exacts [(one rfl).map, trivial]) fun _ => trivial
      · trivial
    · trivial
  | answer id b ls =>
    rw [control]; split
    · split
      · refine calls_then (one rfl) fun _ => calls_then (calls_members fun _ => one rfl) fun _ => ?_
        split
        · exact calls_then (one rfl) fun _ => calls_then (one rfl) fun _ => trivial
        · trivial
      · trivial
    · trivial

/-! ## Down to the board -/
def asking : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Bool | .inr (.prove ..) => true | _ => false
def posting : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Bool | .inr (.inr (.prove ..)) => true | _ => false
theorem operate_calls (x : Op Γ) (s : Vault Γ) : (operate k i x s).Calls asking (1 * (proving x).toNat) := by
  have a {y : Ask Γ} (h : asking (.inr y) = false) : (ask y).Calls asking 0 := Prog.Calls.call_zero (R := Two (Hashes Γ) Ask.Ans) h 0
  have o (z : Ora Γ) : (ora z).Calls asking 0 := Prog.Calls.call_zero (R := Two (Hashes Γ) Ask.Ans) rfl 0
  cases x with
  | hash x => exact (Prog.Calls.call_zero (R := Two (Hashes Γ) Ask.Ans) rfl 0).map
  | ora z => exact (o z).map
  | join id S B => exact calls_then (a rfl) fun _ => by split; exacts [.sample_bind fun _ => calls_then (a rfl) fun _ => trivial, trivial]
  | tag id => exact (a rfl).map
  | commit id S B b =>
    refine .sample_bind fun _ => calls_then (o _) fun _ => calls_then (a rfl) fun _ => calls_then (Prog.Calls.each (a := 0) fun _ => ?_) fun _ => trivial
    split
    · exact .sample_bind fun _ => calls_then (o _) fun _ => trivial
    · trivial
  | «open» => trivial
  | score id S B n c => exact calls_then (a rfl) fun _ => by split; exacts [(Prog.Calls.sample _ 0).map, trivial]
  | prove id n ct x o' => exact calls_then (a rfl) fun _ => (Prog.Calls.call_one (R := Two (Hashes Γ) Ask.Ans) _).map
  | link id g => exact (a rfl).map
  | check id x => exact (a rfl).map
  | respond id S n ct label => exact calls_then (Prog.Calls.map (calls_members fun l => o (.mask (s.pair l) label))) fun _ => trivial
section
variable {late : Bool} {pair : Party Γ.ρ → B32} {marked : Party Γ.ρ → Bool}
theorem ora₂_calls (z : Ora₂ Γ) : (ora₂ z).Calls posting 0 := Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) rfl 0
theorem run₂_calls (z : Run Γ) : (run₂ z).Calls posting 0 := Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) rfl 0
theorem post₂_calls {z : Post Γ} (h : posting (.inr (.inr z)) = false) : (post₂ z).Calls posting 0 := Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) h 0
theorem claim_calls (p : Round Γ) (x) : (p.claim ora₂ x).Calls posting 0 :=
  calls_then (ora₂_calls _) fun _ => calls_then (ora₂_calls _) fun _ => calls_then (ora₂_calls _) fun _ => trivial
theorem adapt_calls (x) (s : Rounds Γ) : (adapt late i pair marked x s).Calls posting (1 * (asking x).toNat) := by
  rcases x with (x | z) | x
  · exact (Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) rfl 0).map
  · exact (Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) rfl 0).map
  cases x
  case join id S B =>
    refine calls_then (run₂_calls _) fun u => ?_
    cases u
    · trivial
    · exact calls_then (Prog.Calls.each (a := 0) fun _ => calls_members fun _ => ora₂_calls _) fun _ => trivial
  case toss | name => trivial
  all_goals
    unfold adapt
    simp only [Ask.pool]
    generalize s _ = p
    cases p <;> first
      | trivial
      | exact .sample_bind fun _ => calls_then (post₂_calls rfl) fun _ => .sample_bind fun _ => calls_then (ora₂_calls _) fun _ => trivial
      | exact calls_then (ora₂_calls _) fun _ => calls_then (Prog.Calls.each (a := 0) fun _ => ora₂_calls _) fun _ => trivial
      | exact calls_then (claim_calls ..) fun _ => (Prog.Calls.call_one (R := Two (Hashes₂ Γ) Ask₂.Ans) _).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl
      | (dsimp only; split; exacts [trivial, calls_then (claim_calls ..) fun _ => (post₂_calls rfl).map])
theorem inner_calls (x) (s : State₂ Γ) : (inner late i run marked x s).Calls posting (cost s.1.2.1 x) := by
  rw [inner]
  simpa only [one_mul] using (Prog.Calls.serve adapt_calls (Prog.Calls.serve operate_calls (control_calls x) _).map _).map
theorem inner_leaves (hU : ∀ id, id ∈ U) {s : State₂ Γ} (h : Kept J s.1.2.1) {x} (room : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J) :
    Leaves (fun r => Kept J r.2.1.2.1 ∧ spent U s.1.2.1 + cost s.1.2.1 x ≤ spent U r.2.1.2.1) (inner late i run marked x s) :=
  Witness.leaves_map _ _ (leaves_serve_fst (P := fun r : (Said Γ × List _) × (scheme Γ).State => Kept J r.2.2.1 ∧ _ ≤ spent U r.2.2.1)
    (Witness.leaves_map _ _ (leaves_serve_fst (control_leaves hU h room) _ _)) _ _)
end
theorem next_calls (tr : Bytes) (p : Round Γ) (x) : (p.next tr i x).Calls posting 0 := by
  cases x
  case toss =>
    rw [Round.next]; split
    · exact calls_then (calls_members fun _ => post₂_calls rfl) fun _ => calls_then (run₂_calls _) fun _ => trivial
    · trivial
  case link =>
    rw [Round.next]
    refine calls_then (calls_members fun l => ora₂_calls _) fun _ => ?_
    split
    · refine calls_then (ora₂_calls _) fun _ => calls_then (ora₂_calls _) fun _ => calls_then (ora₂_calls _) fun _ => calls_then (post₂_calls rfl) fun _ => ?_
      split
      · exact calls_then (run₂_calls _) fun _ => trivial
      · trivial
    · trivial
  case check =>
    rw [Round.next]; split
    · refine calls_then (calls_members fun _ => ?_) fun _ => ?_
      · split
        · trivial
        · exact calls_then (ora₂_calls _) fun _ => post₂_calls rfl
      · split
        · exact calls_then (run₂_calls _) fun _ => trivial
        · trivial
    · trivial
  case ready =>
    rw [Round.next]; split
    · exact (run₂_calls _).map
    · trivial
  all_goals trivial
def cost₂ (l : Ledger Γ) : Command (types Γ) ⊕ In₂ Γ → ℕ | .inr (.prove id b n ..) => if Pending id b n l then 1 else 0 | _ => 0
/-- A step of a pool. -/
def poolStep (i : Party Γ.ρ) (s : State₂ Γ) (id : Sid) (x : In₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x
theorem pool_calls (s : State₂ Γ) (id x) : (poolStep i s id x).Calls posting 0 := by
  rw [poolStep]; cases s.2 id
  · trivial
  · exact calls_then (Prog.Calls.call_zero (R := Two (Hashes₂ Γ) Ask₂.Ans) rfl 0).map fun _ => (next_calls ..).map
theorem pool_leaves (s : State₂ Γ) (id x) : Leaves (fun r => r.2.1 = s.1) (poolStep i s id x) := by
  rw [poolStep]; cases s.2 id
  · rfl
  · exact leaves_then _ fun _ => Witness.leaves_map _ _ (Witness.leaves_all _ fun y => by cases y <;> rfl)
theorem step₂_both (hU : ∀ id, id ∈ U) {late : Bool} {s : State₂ Γ} (h : Kept J s.1.2.1) {x} (room : ∀ id S B, x = .inr (.list id S B) → (id, B) ∈ J) :
    (step₂ late i run x s).Calls posting (cost₂ s.1.2.1 x) ∧
    Leaves (fun r => Kept J r.2.1.2.1 ∧ spent U s.1.2.1 + cost₂ s.1.2.1 x ≤ spent U r.2.1.2.1) (step₂ late i run x s) := by
  have pool (id x) : (poolStep i s id x).Calls posting 0 ∧ Leaves (fun r => Kept J r.2.1.2.1 ∧ spent U s.1.2.1 + 0 ≤ spent U r.2.1.2.1) (poolStep i s id x) :=
    ⟨pool_calls .., Witness.leaves_mono _ (pool_leaves s id x) fun r e => by rw [e]; exact ⟨h, le_rfl⟩⟩
  have go (s : State₂ Γ) (h : Kept J s.1.2.1) (marked y) (f : Said Γ × State₂ Γ → Said₂ Γ) (room : ∀ id S B, y = .inr (.join id S B) → (id, B) ∈ J) :
      ((fun r => (f r, r.2)) <$> inner late i run marked y s).Calls posting (cost s.1.2.1 y) ∧
      Leaves (fun r : Said₂ Γ × State₂ Γ => Kept J r.2.1.2.1 ∧ spent U s.1.2.1 + cost s.1.2.1 y ≤ spent U r.2.1.2.1) ((fun r => (f r, r.2)) <$> inner late i run marked y s) :=
    ⟨(inner_calls ..).map, Witness.leaves_map _ _ (inner_leaves hU h room)⟩
  simp only [poolStep] at pool
  rcases x with x | x
  · simp only [step₂, outer, via_map, via_call]
    exact go s h _ (.inl x) _ nofun
  cases x
  case list id S B =>
    simp only [step₂, outer, via_ite, via_map, via_call, via_pure]
    split
    · exact ⟨trivial, h, le_rfl⟩
    · exact go s h _ (.inr (.join id S B)) _ fun _ _ _ e => by cases e; exact room _ _ _ rfl
  case ready id =>
    simp only [step₂, outer, via_bind, via_map, via_call, via_via, via_self]
    refine ⟨calls_then (pool ..).1 fun _ => (inner_calls (.inr (.ready id)) _).map, Witness.leaves_bind _ _ (Witness.leaves_mono _ (pool id _).2 fun r e => ?_)⟩
    exact Witness.leaves_mono _ (go r.2 e.1 _ (.inr (.ready id)) _ nofun).2 fun y e' => ⟨e'.1, e.2.trans e'.2⟩
  all_goals simp only [step₂, outer, via_map, via_call, via_via, via_self]
  case toss | link | check => exact pool ..
  case commit id b => exact go s h _ (.inr (.commit id b)) _ nofun
  case reveal id b e => exact go s h _ (.inr (.reveal id b e)) _ nofun
  case score id b e => exact go s h _ (.inr (.score id b e)) _ nofun
  case prove id b k sum path seeds os => exact go s h _ (.inr (.prove id b k sum path seeds os)) _ nofun
  case answer id b ls marked => exact go s h _ (.inr (.answer id b ls)) _ nofun

/-! ## The count -/
theorem spent_le {N Qa Qt : ℕ} (h : Kept J l) (tests : ∀ S r, Γ.Δ.listed S r → N * Qa ≤ Qt * (Γ.line r).K) (cap : ∑ p ∈ J, p.2.size ≤ Qa) : N * Qa * spent U l ≤ Qt * Qa := by
  rw [spent, mul_sum]
  calc _ ≤ ∑ id ∈ U, ∑ p ∈ J with p.1 = id, Qt * p.2.size := sum_le_sum fun id _ => by
        cases e : l.pools id with
        | none => exact Nat.zero_le _
        | some p =>
          refine le_trans ?_ (single_le_sum (f := fun p : Sid × Order Γ => Qt * p.2.size) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨(h id p e).1, rfl⟩))
          refine (Nat.mul_le_mul (tests _ _ (h id p e).2.1) ((card_filter_le ..).trans_eq (card_range _))).trans_eq ?_
          simp only [Order.size]; ring
    _ ≤ ∑ p ∈ J, Qt * p.2.size := by rw [sum_fiberwise_eq_sum_filter]; exact sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ cap
theorem pending_pos {Qa : ℕ} {x} (h : Kept J l) (cap : ∑ p ∈ J, p.2.size ≤ Qa) : cost₂ l x = 0 ∨ cost₂ l x = 1 ∧ 0 < Qa := by
  unfold cost₂
  split
  · split
    · next id b n _ _ _ _ c =>
      obtain ⟨p, e, ⟨_, _, _, m⟩, lt⟩ := c
      refine .inr ⟨rfl, lt_of_lt_of_le ?_ ((single_le_sum (f := fun p : Sid × Order Γ => p.2.size) (fun _ _ => Nat.zero_le _) (h id p e).1).trans cap)⟩
      exact Nat.mul_pos (Nat.zero_lt_of_lt ((h id p e).2.2 b (by rw [m]; nofun))) (Nat.zero_lt_of_lt lt)
    · exact .inl rfl
  · exact .inl rfl

end Glaze.Game.Joined.Trials
