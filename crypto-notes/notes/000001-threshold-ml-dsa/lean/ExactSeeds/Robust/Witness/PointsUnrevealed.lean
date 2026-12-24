import ExactSeeds.Robust.Witness.PointsSigned
import SeedEngine.Proof.CheckLevel
import RobustTools.Proof.FormsBase
import RobustTools.Proof.CommitsTools
/-! # Control: an entry that is not revealed stands in no account

The row of an entry holds the entry as a constant. So the form of the summary of an account on this row fixes the entry. The entry of an honest party
must stay hidden until the party has taken its root, and a party gives an account on an entry only after it has revealed it. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Quad Claim Checks)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-! ## A constant in one row -/

section Constant
variable {X : Checks} {S S' : X.Statement} {c : X.Rg} (t : X.Talk)
/-- The factor of the constant of row `p` after `n` levels. It reads coins and block counts only. -/
def carry (S : X.Statement) (c : X.Rg) (p n : ℕ) : X.K c :=
  (∏ i ∈ range n, SeedEngine.lag (X.node c) (2 * (S c).blocks.getD i 0 - 1) 0 (Checks.coin t c (i + 1))) * Checks.omega t c p
variable {q q' : Quad (X.η c × (ℕ → X.K c)) (X.K c)} {k : X.K c} (rows : (S c).rows = [q]) (rows' : (S' c).rows = [q'])
  (inner : (S' c).inner = (S c).inner) (prods : q'.prods = q.prods) (rest : ∀ v, q'.rest v = q.rest v - k)
include rows rows' inner prods
theorem products_eq : (S' c).products = (S c).products := by
  simp [Claim.products, Claim.all, rows, rows', inner, prods, List.zipIdx_append]
variable (blocks : ∀ c, (S' c).blocks = (S c).blocks)
include rest blocks
theorem folded_shift (h : X.Held c) (n : ℕ) : Checks.folded S' t c h n =
    { Checks.folded S t c h n with Z := fun _ => (Checks.folded S t c h n).Z () + carry t S c (S c).inner.length n * k } := by
  induction n with
  | zero =>
    simp only [Checks.folded, Claim.start, products_eq rows rows' inner prods, Claim.wires, inner]
    congr 1
    funext _
    simp [Claim.all, rows, rows', inner, rest, carry, List.zipIdx_append]
    ring
  | succ n ih =>
    simp only [Checks.folded, ih, blocks, SeedEngine.Triple.next]
    congr 1
    funext _
    simp only [carry, prod_range_succ]
    ring
/-- Two statements that differ in the constant of their one row have forms that differ by a multiple of this difference. -/
theorem delta_shift (h : X.Held c) :
    Checks.delta S' t c h = Checks.delta S t c h - carry t S c (S c).inner.length (S c).blocks.length * k := by
  have d : Checks.depth S' = Checks.depth S := by simp only [Checks.depth, blocks]
  have p : (S' c).Plain ↔ (S c).Plain := by rw [Claim.Plain, Claim.Plain, products_eq rows rows' inner prods]
  simp only [Checks.delta, p, d, blocks, folded_shift t rows rows' inner prods rest blocks]
  split_ifs <;> ring
end Constant

/-! ## The account on one entry -/

/-- The list with the one entry of round `n`, in the ring `c`. -/
def lone (c : Rg) (n : ℕ) : G.Items ℕ := fun c' => if c' = c then [(n, none)] else []
/-- The memory in which round `n` of party `j` holds the entry `e`. -/
def holds (m : G.Mem ρ) (j : G.H) (n : ℕ) (e : G.tallies.Entry) : G.Mem ρ :=
  { m with trail := update m.trail j ((m.trail j).modify n fun z => { z with entry := some e }) }
section Entry
variable (A : Mat) (t₀ : Vec 6 Fq) (m : G.Mem ρ) (j : G.H) (n : ℕ) (c : Rg) (st : G.Dg) (t : G.accounts.Talk)
/-- The statement of `j` on this entry, if the party takes it as the constant of its row. -/
def stated (e : G.tallies.Entry) : G.accounts.Statement := (holds m j n e).claim A t₀ j (lone c n)
/-- The factor of the entry in the form of the summary. It does not read the entry. -/
def entryWeight : G.K c := carry t (stated A t₀ m j n c 0) c (stated A t₀ m j n c 0 c).inner.length (stated A t₀ m j n c 0 c).blocks.length
variable {t₀ m j n} {z : G.Said} (hz : (m.trail j)[n]? = some z) {x : G.Test} (hx : z.u.check t₀ = some x)
include hz
theorem holds_at (e : G.tallies.Entry) : ((holds m j n e).trail j)[n]? = some { z with entry := some e } := by
  simp [holds, List.getElem?_modify, hz]
include hx
theorem stated_shape (e : G.tallies.Entry) : (stated A t₀ m j n c e c).inner = (stated A t₀ m j n c 0 c).inner ∧
    (stated A t₀ m j n c e c).small = (stated A t₀ m j n c 0 c).small ∧
    ∃ wire, ∀ e, (stated A t₀ m j n c e c).rows = [z.u.entryRow A t₀ Prod.fst wire j x e] := by
  simp only [stated, Mem.claim, lone, if_true, List.filterMap_cons, List.filterMap_nil, holds_at hz, Option.map_some, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, Option.elim, hx, Option.getD_some]
  exact ⟨trivial, trivial, _, fun _ => rfl⟩
theorem stated_blocks (e : G.tallies.Entry) (c' : Rg) : (stated A t₀ m j n c e c').blocks = (stated A t₀ m j n c 0 c').blocks := by
  by_cases k : c' = c
  · subst k
    obtain ⟨a, -, w, b⟩ := stated_shape A c' hz hx e
    have p := products_eq (X := G.accounts.toChecks) (b 0) (b e) a rfl
    have b (e) : (stated A t₀ m j n c' e c').blocks = if (stated A t₀ m j n c' e c').Plain then [] else
      G.cuts (stated A t₀ m j n c' e c').products.length := rfl
    simp only [b, Claim.Plain, p]
    congr
  · simp only [stated, Mem.claim, lone, if_neg k, List.filterMap_nil]
/-- **Control.** Let a party take the entry `e` of a tally as the constant of the one row of an account. For each message of the account, the form of
the summary differs from that for the entry zero by the entry times a factor that does not read it. -/
theorem summary_entry (e : G.tallies.Entry) (v) : (summary j st (stated A t₀ m j n c e) t).Δ c v =
    (summary j st (stated A t₀ m j n c 0) t).Δ c v - entryWeight A t₀ m j n c t * e c := by
  obtain ⟨a, a', w, b⟩ := stated_shape A c hz hx e
  have k : Engine.masks j st (stated A t₀ m j n c e) c v.2 = Engine.masks j st (stated A t₀ m j n c 0) c v.2 := by
    funext i; cases i <;> simp only [Engine.masks, a']
  simp only [summary, k]
  exact delta_shift (X := G.accounts.toChecks) t (b 0) (b e) a rfl (fun _ => by simp [Sight.entryRow]) (stated_blocks A c hz hx e) _
omit hz hx in
/-- The factor is not zero on a whole message whose coins meet no node, if the weight of the row is not zero. -/
theorem entryWeight_ne (V : G.Valid) (cap : Capped (stated A t₀ m j n c 0)) (len : t.length = Checks.depth (stated A t₀ m j n c 0) + 2)
    (go : ¬ Checks.Stops (stated A t₀ m j n c 0) t) (w : Checks.omega t c (stated A t₀ m j n c 0 c).inner.length ≠ 0) :
    entryWeight A t₀ m j n c t ≠ 0 := by
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i hi => ?_) w
  have hi := mem_range.1 hi
  have b := RobustTools.Proof.Form.blocks_ok cap.1 c hi
  have d := RobustTools.Proof.Form.le_depth (stated A t₀ m j n c 0) c
  exact (SeedEngine.Proof.Check.isUnit_lag (V.nodes c) (by omega) (by omega) fun k => go ⟨c, i, hi, by omega, k⟩).ne_zero
/-- **Control.** On a whole message whose coins meet no node and give the row a weight other than zero, the summary fixes the entry in the
ring of the row, if the statement lies within the caps. -/
theorem summary_fixes (V : G.Valid) (cap : Capped (stated A t₀ m j n c 0)) (len : t.length = Checks.depth (stated A t₀ m j n c 0) + 2)
    (go : ¬ Checks.Stops (stated A t₀ m j n c 0) t) (w : Checks.omega t c (stated A t₀ m j n c 0 c).inner.length ≠ 0) {e e' : G.tallies.Entry}
    (same : summary j st (stated A t₀ m j n c e) t = summary j st (stated A t₀ m j n c e') t) : e c = e' c := by
  have := congrArg (·.Δ c (⟨0, 0, 0, 0, 0⟩, 0)) same
  simp only [summary_entry A c st t hz hx e, summary_entry A c st t hz hx e', sub_right_inj] at this
  exact mul_left_cancel₀ (entryWeight_ne A c t V cap len go w) this
end Entry

/-- **Control.** Let an online party `i` know the entries of all other online parties before the root, and commit to minus their sum. Then the list
fits its root and sums to zero in each ring in use, for each function in place of the hash and whatever the tested wires are. -/
theorem early_entries_pass (h : G.tallies.Hash → G.Dg) (A : Mat) (d : Dealt G) (t : G.Streams) (u : G.Sight) (x : G.Test) (salt : G.H → G.Salt)
    {i : G.H} (hi : i ∈ u.O) :
    let E (l : G.H) : G.Shown := (if l = i then -∑ l' ∈ u.O.erase i, u.entry A x l' (d.own t l') else u.entry A x l (d.own t l), salt l)
    fixed h (RobustTools.Committing.fits u.g (u.frame x)
      (h (.root u.g fun l => if l ∈ u.O then some (h (.commit u.g l (E l).1 (E l).2)) else none)) E) = .pure True := by
  intro E
  have := RobustTools.Proof.trueLists G.H G.tallies h u.g (u.frame x) E fun c _ => by
    refine (add_sum_erase _ _ hi).symm.trans ?_
    rw [sum_congr rfl fun l hl => show (E l).1 c = u.entry A x l (d.own t l) c from congrFun (if_neg (ne_of_mem_erase hl)) c]
    simp [E]
  convert this
  rfl

/-! ## The rule -/

section Rule
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
  (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ) (m : G.Mem ρ) (x : τ) (j : G.H)
/-- **Contrast.** A party refuses an account on a list that holds an entry which it has not revealed. -/
theorem unrevealed_refused {l : G.Items ℕ} {c : Rg} {n : ℕ} (mem : (n, none) ∈ l c) (shut : ∀ z ∈ (m.trail j)[n]?, z.entry = none) :
    ¬ m.Has pk.2 j c (n, none) ∧ front up oracle hash pk side (.inr (.account j l)) (m, x) = pure (.refused, m, x) := by
  have no : ¬ m.Has pk.2 j c (n, none) := fun ⟨z, hz, k, _⟩ => k (shut z hz)
  refine ⟨no, ?_⟩
  simp only [front]; exact if_neg fun k => no (k.2.1 c _ mem)
/-- **Contrast.** The act in which a party sends a round, with its commitment if the round has one, leaves the entry of this round unrevealed. -/
theorem sent_unrevealed (n : ℕ) (u : G.Sight) (last root) :
    Leaves (fun r => ∀ z ∈ (r.2.1.trail j)[(m.trail j).length]?, z.entry = none) (speaks pk side m j n u last root x) := by
  have last' (l : List G.Said) (e : l.length = (m.trail j).length) (y) : ∀ z ∈ (update m.trail j (l ++ [⟨n, u, y, none⟩]) j)[(m.trail j).length]?,
      z.entry = none := fun z hz => by
    rw [update_self, ← e, List.getElem?_concat_length] at hz
    cases hz; rfl
  refine leaves_bind (leaves_all (fun _ => trivial) _) fun y _ => ?_
  dsimp only
  by_cases k : u.Reveals pk.2
  · rw [if_pos k]
    refine leaves_bind (leaves_all (fun _ => trivial) _) fun r _ => ?_
    split
    · exact last' _ (List.length_map ..) _
    · exact leaves_bind (k := fun _ => pure _) (leaves_all (fun _ => trivial) _) fun _ _ z hz => by simp [Mem.put] at hz
  · rw [if_neg k]
    exact leaves_bind (leaves_all (fun _ => trivial) _) fun r _ => last' _ rfl _
end Rule
end ExactSeeds.Robust.Witness.Controls
