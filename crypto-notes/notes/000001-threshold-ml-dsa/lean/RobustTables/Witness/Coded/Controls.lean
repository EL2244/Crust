import RobustTables.Statement.Coded.Sworn.Game
import RobustTables.Proof.Coded.Tests

/-! # Accounts on finite data: controls on values

The probes of the free search in the game on functions are no calls on data, the carried code is needed, rules reach the key, long folds stay short, and listed values are read. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting)
open Cost (Val)
open Firm Coded Coded.Sworn
namespace Uncoded
/-- A number for each tree. -/
def count : Val → ℕ | .num n => 2 * n | .pair a b => 2 * Nat.pair (count a) (count b) + 1
theorem count_inj : Injective count := by
  intro a
  induction a with
  | num n => rintro (m | ⟨c, d⟩) e <;> simp only [count] at e; exacts [congrArg _ (by omega), by omega]
  | pair a b ha hb =>
    rintro (m | ⟨c, d⟩) e <;> simp only [count] at e
    · omega
    · obtain ⟨x, y⟩ := Nat.pair_eq_pair.1 (show Nat.pair (count a) (count b) = Nat.pair (count c) (count d) by omega)
      rw [ha x, hb y]
/-- A type that holds all sets of numbers has no one-to-one code. -/
theorem none_of {α : Type} (g : Set ℕ → α) (hg : Injective g) : ¬ ∃ f : α → Val, Injective f :=
  fun ⟨_, hf⟩ => cantor_injective _ ((count_inj.comp hf).comp hg)
/-- The part that marks a set of places. -/
def marks (G : Checks) (s : Set ℕ) : G.Part := fun _ m => if m ∈ s then 1 else 0
theorem marks_inj (G : Checks) (c : G.Rg) : Injective (marks G) := fun s t e => Set.ext fun m => by
  have := congrFun (congrFun e c) m
  by_cases a : m ∈ s <;> by_cases b : m ∈ t <;> simp_all [marks]
theorem fold_le {K : Type} [CommRing K] (L : ℕ → K) (b B : ℕ) (X : List K) : (Coded.fold L b B X).length ≤ X.length := by
  simp [Coded.fold]
end Uncoded
open Uncoded
variable {p : Profile} {X : Firm p}

/-- **The game on functions has no code.** Its summaries and the inputs of its digests have no one-to-one map into trees of numbers, since parts are functions on all numbers. -/
theorem no_code (Y : X.Ledger) (C : Finset p.Party) (j : p.Party) :
    (¬ ∃ f : Y.Summary C → Val, Injective f) ∧ ¬ ∃ f : Y.More C → Val, Injective f := by
  let g : Y.Dg := Classical.arbitrary _
  refine ⟨none_of (fun s => ⟨j, ⟨[], []⟩, g, fun _ => ⟨[], 0, [], []⟩, [(marks _ s, 0)], fun _ => [], fun _ => (0, 0)⟩) fun s t e => ?_,
    none_of (fun s => .step 0 g (marks _ s)) fun s t e => ?_⟩
  · exact marks_inj (Y.accounting C).toChecks .key (congrArg Prod.fst (List.cons.inj (congrArg Ledger.Summary.talk e)).1)
  · exact marks_inj (Y.accounting C).toChecks .key (Ledger.More.step.inj e).2.2

variable [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
theorem Uncoded.free_zero {b : Brief Y C} (h : ∀ c, b.read.more c = []) (c : Ring) : b.read.free c = (0, 0) := by
  by_cases k : b.Plain
  · have e := (k.2.2 c).2
    refine Prod.ext (funext fun W => ?_) (show (b.free c).2 = 0 from congrArg Prod.snd e)
    show b.value c W = 0
    rw [Brief.value, e]; rfl
  · have := h c
    simp [Brief.read, k] at this

/-- **The three probes of the free search are no calls on data.** A summary with no multiple of a further mask and a free wire other than zero is the decoding of no data. So beside no such
multiple, the wire that is 1 where a property of worlds holds comes from data only if the property holds nowhere. A part that in some ring ends neither in zeros nor in ones is hashed for no list. A statement that
fails the test of degree is the reading of no lists. -/
theorem probe_uncoded :
    (∀ s : Y.Summary C, (∀ c, s.more c = []) → (∃ c, s.free c ≠ (0, 0)) → ∀ b : Brief Y C, b.read ≠ s) ∧
    (∀ (φ : X.World → Prop) (b : Brief Y C) (c : Ring), (∀ c, b.read.more c = []) → (b.read.free c).1 = (fun W => if φ W then 1 else 0) → ∀ W, ¬ φ W) ∧
    (∀ (e : (Y.accounting C).Part) (c : Ring), (¬ ∃ n, ∀ m ≥ n, e c m = 0) → (¬ ∃ n, ∀ m ≥ n, e c m = 1) → ∀ l : Part (Y.accounting C).toChecks, l.mark ≠ e) ∧
    (Y.Ok C → ∀ S : Y.Statement, ¬ Checks.Straight (G := (Y.accounting C).toChecks) S → ∀ S' : Statement Y, S'.read ≠ S) := by
  refine ⟨?_, fun φ b c h e W hW => ?_, ?_, ?_⟩
  · rintro s h ⟨c, k⟩ b rfl
    exact k (free_zero h c)
  · have := congrFun (e.symm.trans (congrArg Prod.fst (free_zero h c))) W
    simp [hW] at this
  · rintro e c h₀ h₁ l rfl
    by_cases k : (l c).getLast? = some 0
    · exact h₁ ⟨(l c).length, fun m hm => by simp [Part.mark, k, List.getD, List.getElem?_eq_none hm]⟩
    · exact h₀ ⟨(l c).length, fun m hm => by simp [Part.mark, k, List.getD, List.getElem?_eq_none hm]⟩
  · rintro ok S h S' rfl
    exact h ((codedTests (Y.accounting C).toChecks X.WireOf (fun _ => id) S' []).2.1 ok.fine.1 fun c y =>
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨y, rfl⟩))

/-- The summary with the rules `l`, each with the coefficient 1, as its free wire in the ring `c₀`. -/
def ruled (s : Brief Y C) (c₀ : Ring) (l : List (Rule (Cell X))) : Brief Y C := { s with free := fun c => (if c = c₀ then l.map (1, ·) else [], 0) }
omit [X.Letters] [Y.Letters] in
theorem ruled_ne (s : Brief Y C) (c₀ : Ring) (r : Rule (Cell X)) : ruled s c₀ [r] ≠ ruled s c₀ [] := fun e => by
  have := congrArg (fun b : Brief Y C => (b.free c₀).1) e
  simp [ruled] at this
/-- **The carried code is needed.** Take a summary with the rule `r` and the same with the rule 0. All decoded fields beside the multiples of further masks are equal just if `r` has the
value zero in its ring on all worlds. Without the code, one lookup of a digest would decide this property. -/
theorem carry_needed (s : Brief Y C) (c₀ : Ring) (r : Rule (Cell X)) :
    let a := (ruled s c₀ [r]).read; let b := (ruled s c₀ [.num 0]).read
    (a.prover = b.prover ∧ a.sources = b.sources ∧ a.st = b.st ∧ a.claim = b.claim ∧ a.talk = b.talk ∧ a.free = b.free) ↔
      ∀ W : X.World, ((r.eval (Cell.read W) : ℤ) : Y.carrier c₀) = 0 := by
  refine ⟨fun h W => ?_, fun h => ⟨rfl, rfl, rfl, rfl, rfl, funext fun c => Prod.ext (funext fun W => ?_) rfl⟩⟩
  · have := congrFun (congrArg Prod.fst (congrFun h.2.2.2.2.2 c₀)) W
    simpa [Brief.read, Brief.value, ruled, Rule.eval] using this
  · by_cases e : c = c₀
    · subst e; simp [Brief.read, Brief.value, ruled, Rule.eval, h]
    · simp [Brief.read, Brief.value, ruled, e]

/-- The rule of five nodes for bit `k` of a cell. -/
def bitRule {α : Type} (y : α) (k : ℕ) : Rule α := .mod (.div (.cell y) (.num (2 ^ k))) (.num 2)
omit [Y.Letters] in
/-- **Rules reach the secrets.** A rule of one cell gives a coefficient of the key, a rule of five nodes gives a bit of the number of a pair key, and a free wire of two rules gives any
function of this bit. -/
theorem rule_reaches (W : X.World) :
    (∀ key, W.key = some key → (∀ i, (Rule.cell (Cell.key₁ i)).eval (Cell.read W) = key.2.1 i) ∧ ∀ i, (Rule.cell (Cell.key₂ i)).eval (Cell.read W) = key.2.2 i) ∧
    ∀ e k, let bit := (Letters.K (W.pair e)).testBit k
      (bitRule (Cell.pair e) k).eval (Cell.read W) = bit.toNat ∧
      ∀ (c : Ring) (g : Bool → Y.carrier c) (s : Brief Y C), (s.free c).1 = [(g false, .num 1), (g true - g false, bitRule (.pair e) k)] → s.value c W = g bit := by
  refine ⟨fun key h => ⟨fun i => ?_, fun i => ?_⟩, fun e k => ?_⟩
  iterate 2 simp [Rule.eval, Cell.read, h]
  intro bit
  have v : (bitRule (Cell.pair e) k).eval (Cell.read W) = bit.toNat := by
    show ((Letters.K (W.pair e) : ℕ) : ℤ) / 2 ^ k % 2 = _
    rw [Nat.toNat_testBit]; push_cast; rfl
  refine ⟨v, fun c g s h => ?_⟩
  rw [Brief.value, h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v, Rule.eval]
  cases bit <;> simp

/-- The statement with one product and `n` levels of 8 blocks. -/
def long {W K : Type} (a b r : Lin (W ⊕ ℕ) K) (n : ℕ) : Sheet W K := ⟨[], 0, [⟨[(a, b)], r⟩], List.replicate n 8⟩
theorem long_ok {W K : Type} [CommRing K] (a b r : Lin (W ⊕ ℕ) K) {n : ℕ} (hn : n ≠ 0) : (long a b r n).ok 1 ∧ (long a b r n).blocks.prod = 8 ^ n := by
  simp [long, Sheet.ok, Sheet.all, Sheet.count, hn]
/-- **Long folds stay short.** A statement with one product and 1,000 levels of 8 blocks passes the test on rows and block counts. The fold on functions then starts from vectors of
`8^1000` places, and the lists have at most two entries after each number of levels. -/
theorem long_fold (G : Checks) (W : G.Rg → Type) (S : Sheets G W) (c : G.Rg) (a b r : Lin (W c ⊕ ℕ) (G.K c)) (e : S c = long a b r 1000) :
    (S c).ok 1 ∧ (S c).blocks.prod = 8 ^ 1000 ∧ ∀ t h n, (folded S t c h n).X.length ≤ 2 ∧ (folded S t c h n).Y.length ≤ 1 := by
  have k := long_ok a b r (n := 1000) (by decide)
  refine ⟨e ▸ k.1, e ▸ k.2, fun t h n => ?_⟩
  induction n with
  | zero =>
    have all : (S c).all = [⟨[(a, b)], r⟩] := by rw [e]; rfl
    simp [folded, Sheet.start, all]
  | succ n ih => exact ⟨(fold_le ..).trans ih.1, (fold_le ..).trans ih.2⟩

theorem Uncoded.lookup_none {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {z : α} (h : z ∉ l.map (·.1)) : l.lookup z = none :=
  List.lookup_eq_none_iff.2 fun x hx => bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨x, hx, e.symm⟩)
omit [X.Letters] [Y.Letters] in
/-- **Listed values are read.** The known streams have the first listed value at a listed label and the value of the table at each other label. The points of masks have the listed value at a
listed dispute and the common value at each other dispute. -/
theorem override_read (n : Names Y C) (T : Y.Streams C) :
    (∀ j st, (∀ v l, n.masks = ((j, st), v) :: l → (n.streams T).1 j st = v) ∧ ((j, st) ∉ n.masks.map (·.1) → (n.streams T).1 j st = T.1 j st)) ∧
    (∀ j sm, (∀ v l, n.veils = ((j, sm), v) :: l → (n.streams T).2 j sm = v) ∧ ((j, sm) ∉ n.veils.map (·.1) → (n.streams T).2 j sm = T.2 j sm)) ∧
    ∀ d, (∀ v l, n.listed = (d, v) :: l → n.side.mask d = v) ∧ (d ∉ n.listed.map (·.1) → n.side.mask d = n.mask) := by
  refine ⟨fun j st => ⟨fun v l e => ?_, fun h => ?_⟩, fun j sm => ⟨fun v l e => ?_, fun h => ?_⟩, fun d => ⟨fun v l e => ?_, fun h => ?_⟩⟩
  · simp only [Names.streams, e, List.lookup_cons_self, Option.getD_some]
  · simp only [Names.streams, lookup_none h, Option.getD_none]
  · simp only [Names.streams, e, List.lookup_cons_self, Option.getD_some]
  · simp only [Names.streams, lookup_none h, Option.getD_none]
  · simp only [Names.side, e, List.lookup_cons_self, Option.getD_some]
  · simp only [Names.side, lookup_none h, Option.getD_none]

end RobustTables.Witness
