import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Fallback.Witness.Count
import MoulinHelped.Fallback.Witness.Short
import MoulinHelped.Fallback.Witness.Statement
import MoulinHelped.Witness.Fast.VerSide
/-! One phase of either kind beside the coordinator, and the picks at the table of the witnesses. -/
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.CoordinatorWitness MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

attribute [local irreducible] least in
theorem picks_full {G : Setup} (v : Correct.Phase G) {τ wt} (h : τ < 32) (e : v.digits 0 τ = some wt) :
    Correct.picksAt Chain.table v τ = some ⟨least v.d.task.row 0 wt 0, take 48 Chain.full, 0⟩ := by
  simp only [Correct.picksAt, Ask.ans]
  rw [if_pos h, show Chain.table (.a v.key.rho) = (0 : Mat) from rfl, e, Option.bind_some, Up.Table.pick]
  simp only [Chain.table_h, Chain.ball_full, Chain.first_zero, Option.map_some]
theorem taken_all {G : Setup} (b : Fallback.BatchSeen G) (ts : List ℕ) (low : ∀ τ ∈ ts, τ < 32) (m l τ) :
    (b.four ts m l τ).taken (Correct.picksAt Chain.table (b.four ts m l 0)) = ts := by
  have e : ts.filter (Correct.picksAt Chain.table (b.four ts m l 0) · ≠ none) = ts := List.filter_eq_self.2 fun τ u => by
    obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 (mt List.idxOf?_eq_none_iff.1 (not_not.2 u))
    rw [picks_full (b.four ts m l 0) (low τ u) (by rw [Correct.Phase.digits, show (b.four ts m l 0).attempts = ts from rfl, e]; rfl)]; simp
  exact (congrArg (List.filter _) e).trans (List.filter_eq_self.2 fun _ _ => decide_eq_true rfl)
section
variable {G : Setup} {g : Oracles} {B : Cheaters G} {t : Task G} {b : Fallback.BatchSeen G} {i : Party G} {S : Finset (Party G)} {c : Party G → ℕ} {n : ℕ}
  {p : ReadyBatch} {signed : Bool} {M : Fallback.Memory G} {a : CorruptReply G} {m m₂ m₃ : CoordRuns G} {σ σ₁ σ₂ σ₃ : B.σ × GameState G} {ts ts' : List ℕ} {msg : Bytes}
  (hear : Goes g B (askCorrupt {}) m σ a m σ₁) (req : a.request = some (ts, msg)) (ok : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none)
include hear req ok
omit hear req ok in
theorem goes_map {α β : Type} {x : Coordinator G α} {r} (f : α → β) (h : Goes g B x m σ r m₂ σ₂) : Goes g B (f <$> x) m σ (f r) m₂ σ₂ := by
  rw [map_eq_pure_bind]; exact h.bind (Goes.pure _ _ _)
theorem goes_short {k l s y} (hk : Fallback.kind t M a ts msg = k) (k0 : k ≠ 0) (ht : ts.take k = ts')
    (go : Goes g B (Fallback.seenFourRounds t i S b.held (fastSigning t i p ts' msg) {}
      (fun j => move (.online (.fastSign (c j) ts' msg (Fallback.sharedPad t a j)))) true c) m σ₁ (none, l) m₂ σ₂)
    (count : fixed g (Fallback.validSignatures (b.four ts' msg l)) = .pure s)
    (next : Goes g B (Fallback.phases t b i S c n { p with image := fun τ => if τ ∈ ts' then none else p.image τ } (signed ∨ 0 < s)
      { M with log := Fallback.spent t M a msg k ts'.length false s, short := (b.four ts' msg l, s) :: M.short }) m₂ σ₂ y m₃ σ₃) : Goes g B (Fallback.phases t b i S c (n + 1) p signed M) m σ y m₃ σ₃ := by
  rw [Fallback.phases_succ]
  refine hear.bind ?_
  rw [req, Option.filter_some, if_pos (decide_eq_true ok)]
  dsimp only
  rw [hk, Fallback.taking, if_neg k0, ht, Fallback.onePhase, if_neg k0]
  refine Goes.bind (goes_map _ go) ?_
  dsimp only
  refine Goes.neg (by simp) (Goes.bind (a := s) (goes_oracles (walk_of (by rw [count]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) _ _) ?_)
  simpa only [if_neg k0, Option.isSome_none] using next
theorem goes_fails {x} (hk : Fallback.kind t M a ts msg = 0) (go : Goes g B (Fallback.seenAfterCommit t i S (signing t i p ts msg) {}
      (fun j => move (.online (.sign (c j) ts msg))) true true c none) m σ₁ (.inl x) m₂ σ₂) :
    Goes g B (Fallback.phases t b i S c (n + 1) p signed M) m σ ((some x, signed), { M with log := Fallback.spent t M a msg 0 ts.length true 0 }) m₂ σ₂ := by
  rw [Fallback.phases_succ]
  refine hear.bind ?_
  rw [req, Option.filter_some, if_pos (decide_eq_true ok)]
  dsimp only
  rw [hk, Fallback.taking, if_pos rfl, Fallback.onePhase, if_pos rfl]
  exact Goes.bind (goes_map _ go) (Goes.pure _ _ _)
end
theorem shown_zero {G : Setup} (l n x step own holds) : (briefSent (G := G) l n x step own holds).shown 0 = 0 := by
  funext k; exact Prod.ext (by simp [briefSent, MoulinMajority.cut]) (by simp [briefSent, MoulinMajority.cut])
theorem passive_listed {G : Setup} {xs : List (Move G)} {A : ℕ → CorruptReply G} (h : ∀ x ∈ xs, StartsBatch x = false) (h' : ∀ x ∈ xs, NoWave x) :
    Fallback.Witness.Passive (More.listed xs A) := fun x s => by
  simp only [More.listed]
  split
  · refine Law.calls_bind.2 (Law.calls_iff.1 (calls_listed_moves xs fun x u => ?_) |>.imp fun _ _ _ => trivial)
    have a := h' x u
    have b := h x u
    split; exacts [by simp [StartsBatch] at b, ((a _ _ _).1 rfl).elim, ((a _ _ _).2 _ rfl).elim, rfl]
  · trivial
end MoulinHelped.Witness.Beside
