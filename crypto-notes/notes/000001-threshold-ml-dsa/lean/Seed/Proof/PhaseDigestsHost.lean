import Seed.Proof.PhaseDigestsRound
/-! # The game that the translation plays, and what it has hashed -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}

def steps : Finset Step :=
  {.join, .deal, .state, .spread, .gather, .decide, .reveal, .digits, .spreadKeys, .gatherKeys, .show}
theorem mem_steps (s : Step) : s ∈ steps := by cases s <;> simp [steps]
/-- The digests that a call names. -/
def named : DCall w.toCore Hs → Finset Hs
  | .hash a => inner a | .hashStream δ .. => {δ}
  | .hashWeigh δ _ _ d => insert δ (w.base.committee.biUnion fun j => (d j).toFinset)
  | .act (.round _ y) => w.base.committee.biUnion fun i =>
      steps.biUnion fun s => ((y.1 s i).map fun a => namesC a.1 ∪ names a.2.1).getD ∅ ∪
        ((y.2 s i).map fun a => namesC a.1 ∪ names a.2).getD ∅
  | _ => ∅
variable (w Hs) in
/-- The state on objects, the inputs hashed so far, and the digests named before they had an input. -/
abbrev St := Scene F w.τ × Finset (In w.toCore Hs) × Finset Hs
variable (w Hs Sd Cn) in
abbrev Om := (Secrets F Bs Sd Cn EK f × Oracles w.toCore) × Hashes w.toCore Hs

section Game
variable (kem : Kem Sd Cn EK DK Ct K) (c : Code w.toCore Hs) (ω : Om Sd Cn Hs w) (a : St Hs w)
abbrev gOf : Host F w.τ := gO kem ω.1.1 ω.1.2
def upAct : Act F (τ w.toCore Hs) → Act F w.τ
  | .corrupt j => .corrupt j | .erase j => .erase j | .fix t => .fix t | .round j y => .round j (upX ω.2.1 c a.2.1 j y)
def inbox (j : F) (y : Inbox F (τ w.toCore Hs)) : Inbox F w.τ := (gOf kem ω).filtered a.1 (upX ω.2.1 c a.2.1 j y)
def outOf (j : F) (y : Inbox F (τ w.toCore Hs)) : Out F w.τ := (gOf kem ω).out a.1 j (upX ω.2.1 c a.2.1 j y)
def grown : DCall w.toCore Hs → Finset (In w.toCore Hs)
  | .hash t => insert t a.2.1
  | .act (.round j y) => a.2.1 ∪ (((outOf kem c ω a j y).map (·.2)).join.map (shown ω.2.1 c y)).getD ∅
  | _ => a.2.1
def barred (u : DCall w.toCore Hs) : Finset Hs := a.2.2 ∪ {δ ∈ named u | ¬ ∃ t ∈ a.2.1, ω.2.1 t = δ}
def hstep (u : DCall w.toCore Hs) : St Hs w :=
  (match u with | .act b => (gOf kem ω).step a.1 (upAct c ω a b) | _ => a.1, grown kem c ω a u, barred ω a u)
def hreply : (u : DCall w.toCore Hs) → u.Reply Sd Cn
  | .act (.round j y) => (outOf kem c ω a j y).map (·.2.map (dgPost ω.2.1 c))
  | .act (.corrupt _) => () | .act (.erase _) => () | .act (.fix _) => ()
  | .peek b => b.answer ω.1.1 ω.1.2.1 ((gOf kem ω).Read a.1) a.1.secret.join
  | .hash t => ω.2.1 t
  | .hashStream δ b i j v => ((pick ω.2.1 a.2.1 .run δ).map (ω.1.2.2.1 · b i j v)).getD (ω.2.2.1 δ b i j v)
  | .hashWeigh δ b i d => ((upWeigh ω.2.1 c a.2.1 δ d).map fun r => ω.1.2.2.2 r.1 b i r.2).getD (ω.2.2.2 δ b i d)
def hafter (xs : List (DCall w.toCore Hs)) : St Hs w :=
  xs.foldr (fun u a => hstep kem c ω a u) ({ mem := fun _ => { out := w.first } }, {.part none, .slice none}, ∅)
def hrep : Tree.Rep (Om Sd Cn Hs w) (DCall w.toCore Hs) (DCall.Reply Sd Cn) :=
  fun ω xs u => hreply kem c ω (hafter kem c ω xs) u
/-- The inputs that a call may hash and not show. -/
def unseen (n : ℕ) : DCall w.toCore Hs → Finset (In w.toCore Hs)
  | .act (.round j y) => hidden ω.2.1 c (gOf kem ω) (a.1.mem j) (inbox kem c ω a j y) n ∪
      if n = 0 then attached y .part .slice ∪ attached (upX ω.2.1 c a.2.1 j y) .part .slice else ∅
  | _ => ∅
def hid (n : ℕ) : List (DCall w.toCore Hs) → Finset (In w.toCore Hs)
  | [] => ∅ | u :: xs => hid n xs ∪ unseen kem c ω (hafter kem c ω xs) n u
def below (xs : List (DCall w.toCore Hs)) (n : ℕ) : Finset (In w.toCore Hs) :=
  (hafter kem c ω xs).2.1 ∪ (range n).biUnion (hid kem c ω · xs)
/-- No collision among the inputs that were shown, and none among all inputs. -/
def Fair (xs : List (DCall w.toCore Hs)) : Prop := Clear ω.2.1 (hafter kem c ω xs).2.1 (hafter kem c ω xs).2.2
def Fine (xs : List (DCall w.toCore Hs)) : Prop := Clear ω.2.1 (below kem c ω xs 4) (hafter kem c ω xs).2.2
end Game

section Tame
variable (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (q : Plan F w.τ) (L : Finset (In w.toCore Hs)) (J : Finset Hs)
structure Holds (m : Member F w.τ) : Prop where
  early : m.last = none ∨ m.last = some .join → m.joins = none
  bare : m.joins = none → (∀ i, m.held i = none) ∧ m.values = none
  dealt : m.last = some .deal ∨ m.last = some .state → m.joins.isSome ∧ m.values = none ∧ .run (runOf q m) ∈ L
  spread : m.last = some .spread ∨ m.last = some .gather → m.values.isSome
  went : m.went ↔ m.last = some .digits ∨ m.last = some .spreadKeys ∨ m.last = some .gatherKeys ∨ m.last = some .show
  held : ∀ i d, m.held i = some d → i ∈ w.base.committee ∧ BackP h c L d.1 ∧ inId h c (runOf q m, i, d) ∈ L
  seen : ∀ s i a, m.seen s i = some a → OkC h c L J a.1 ∧ OkB h c L J a.2
  neat : m.values.isSome → Neat h c L (countedOf q m) ∧ inCounted h c (countedOf q m) ∈ L
  go : m.went → m.values.isSome ∧ inGo h c (countedOf q m, m.squares.getD 0) ∈ L
/-- All that members, log and board hold is read back. -/
structure Lite (σ : Scene F w.τ) : Prop where
  mem : ∀ j, Holds h c q L J (σ.mem j)
  log : ∀ a ∈ σ.log, a.1 ∈ w.base.committee ∧ OkC h c L J a.2.1 ∧ OkB h c L J a.2.2
  board : ∀ n s b, σ.board n s = some b → ∀ i y, b i = some y → OkB h c L J y
  exposed : σ.exposed ⊆ w.base.committee
  final : ∀ n, ∀ u ∈ σ.final n, (∀ s i a, u.1 s i = some a → OkC h c L J a.1 ∧ OkB h c L J a.2.1) ∧
    ∀ s i a, u.2 s i = some a → OkC h c L J a.1 ∧ OkB h c L J a.2
structure Tame (σ : Scene F w.τ) : Prop extends Lite h c q L J σ where
  base : .part none ∈ L ∧ .slice none ∈ L
  closed : Closed h L J
end Tame

variable {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}
  {σ : Scene F w.τ} {ω ω' : (Secrets F Bs Sd Cn EK f × Oracles w.toCore) × Hashes w.toCore Hs} {xs ys : List (DCall w.toCore Hs)}
  {u : DCall w.toCore Hs} {q : Plan F w.τ} {a : St Hs w} {n : ℕ}
theorem hafter_cons : hafter kem c ω (u :: xs) = hstep kem c ω (hafter kem c ω xs) u := rfl
theorem le_grown : a.2.1 ⊆ grown kem c ω a u := by
  rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;>
    first | exact Subset.rfl | exact subset_union_left | exact subset_insert _ _
theorem dict_mono (hs : ys <:+ xs) : (hafter kem c ω ys).2.1 ⊆ (hafter kem c ω xs).2.1 ∧
    (hafter kem c ω ys).2.2 ⊆ (hafter kem c ω xs).2.2 ∧ ∀ n, hid kem c ω n ys ⊆ hid kem c ω n xs := by
  induction xs with
  | nil => rw [List.suffix_nil.1 hs]; exact ⟨Subset.rfl, Subset.rfl, fun _ => Subset.rfl⟩
  | cons u xs ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact ⟨Subset.rfl, Subset.rfl, fun _ => Subset.rfl⟩
    · exact ⟨(ih hs).1.trans le_grown, (ih hs).2.1.trans subset_union_left,
        fun n => ((ih hs).2.2 n).trans subset_union_left⟩
theorem known_named {δ} (hδ : δ ∈ named u) : Known ω.2.1 a.2.1 (barred ω a u) δ :=
  (Classical.em _).elim .inr fun b => .inl (mem_union_right _ (mem_filter.2 ⟨hδ, b⟩))
theorem unseen_below (hs : u :: ys <:+ xs) (hn : n < 4) :
    unseen kem c ω (hafter kem c ω ys) n u ⊆ below kem c ω xs 4 := fun _ b => mem_union_right _
  (mem_biUnion.2 ⟨n, mem_range.2 hn, (dict_mono hs).2.2 n (mem_union_right _ b)⟩)
theorem Fine.fair (hf : Fine kem c ω xs) : Fair kem c ω xs := hf.mono subset_union_left Subset.rfl
theorem Fair.mono (hf : Fair kem c ω xs) (hs : ys <:+ xs) : Fair kem c ω ys :=
  Clear.mono (dict_mono hs).1 (dict_mono hs).2.1 hf

section Mono
variable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hi : Closed h L J)
include hc hL hJ hi
theorem Holds.mono (b : Holds h c q L J m) : Holds h c q L' J' m :=
  ⟨b.early, b.bare, fun t => ⟨(b.dealt t).1, (b.dealt t).2.1, hL (b.dealt t).2.2⟩, b.spread, b.went,
    fun i d e => let ⟨a1, a2, a3⟩ := b.held i d e
      ⟨a1, a2.mono hc hL hJ fun δ t => hi _ a3 δ (mem_insert_of_mem t), hL a3⟩,
    fun s i y e => ⟨(b.seen s i y e).1.mono hc hL hJ hi, (b.seen s i y e).2.mono hc hL hJ hi⟩,
    fun t => ⟨(b.neat t).1.mono hc hL hJ hi, hL (b.neat t).2⟩, fun t => ⟨(b.go t).1, hL (b.go t).2⟩⟩
theorem Lite.mono (b : Lite h c q L J σ) : Lite h c q L' J' σ :=
  ⟨fun j => (b.mem j).mono hc hL hJ hi, fun t e => ⟨(b.log t e).1, (b.log t e).2.1.mono hc hL hJ hi,
    (b.log t e).2.2.mono hc hL hJ hi⟩, fun n s y e i t e' => (b.board n s y e i t e').mono hc hL hJ hi, b.exposed,
    fun n u e => ⟨fun s i a r => ((b.final n u e).1 s i a r).imp (·.mono hc hL hJ hi) (·.mono hc hL hJ hi),
      fun s i a r => ((b.final n u e).2 s i a r).imp (·.mono hc hL hJ hi) (·.mono hc hL hJ hi)⟩⟩
end Mono
theorem Holds.keeps (b : Holds h c q L J m) : Keeps h c L q m := 
  ⟨b.held, fun s i y e => ⟨(b.seen s i y e).1.1, (b.seen s i y e).2.1⟩⟩

/-! ## Bodies that honest parties post -/
section Bodies
variable (h0 : (0 : F) ∉ w.base.committee) (hc : Set.InjOn h L)
theorem known_of {t} (a : t ∈ L) : Known h L J (h t) := .inr ⟨t, a, rfl⟩
theorem known_plain {t : Option β → In w.toCore Hs} {rd} {y : F → Option β} (h1 : ∀ j ∉ w.base.committee, y j = none)
    (h2 : ∀ j ∈ w.base.committee, t (y j) ∈ L) : ∀ δ ∈ w.base.committee.image (dgList h c t rd y), Known h L J δ := by
  rw [dgList_plain h1]
  exact forall_mem_image.2 fun j hj => known_of (h2 j hj)
include hc
theorem okB_deal {d : Dealing F w.τ} (h1 : ∀ j ∉ w.base.committee, d.1 j = none)
    (h2 : ∀ j ∈ w.base.committee, .part (d.1 j) ∈ L) : OkB h c L J (.deal d) :=
  ⟨congrArg (fun t => Body.deal (τ := w.τ) (t, d.2)) (back_plain hc (fun _ _ => In.part.inj) h1 h2),
    fun _ => dgList_out, known_plain h1 h2⟩
theorem okB_spread {y : F → w.τ.SliceD} (h1 : ∀ j ∉ w.base.committee, y j = none)
    (h2 : ∀ j ∈ w.base.committee, .slice (y j) ∈ L) : OkB h c L J (.spread y) ∧ OkB h c L J (.spreadKeys (some y)) :=
  have b := back_plain (c := c) (lb := c.label') (rd := c.read') hc (fun _ _ => In.slice.inj) h1 h2
  ⟨⟨congrArg (Body.spread (τ := w.τ)) b, fun _ => dgList_out, known_plain h1 h2⟩,
    congrArg (fun t => Body.spreadKeys (τ := w.τ) (some t)) b, fun _ => dgList_out, known_plain h1 h2⟩
include h0
theorem okB_state {y : F → Option (Bool × w.τ.Id)} (h1 : ∀ i, ∀ t ∈ y i, i ∈ w.base.committee ∧ .run t.2.1 ∈ L ∧
    BackP h c L t.2.2.2.1 ∧ inId h c t.2 ∈ L) : OkB h c L J (.state y) := by
  refine ⟨congrArg (Body.state (τ := w.τ)) (funext fun i => ?_), fun i hi => ?_, fun δ m => ?_⟩
  · beta_reduce
    cases e : y i with
    | none => simp only [Option.map_none]
    | some t =>
      obtain ⟨-, a, b, d⟩ := h1 i t e
      simp only [Option.map_some, Prod.map, up_id h0 hc a b d, id]
  · cases e : y i with
    | none => simp only [e, Option.map_none]
    | some t => exact absurd (h1 i t e).1 hi
  · obtain ⟨i, -, m⟩ := mem_biUnion.1 m
    obtain ⟨_, m', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toFinset.1 m)
    obtain ⟨t, m'', rfl⟩ := Option.map_eq_some_iff.1 m'
    obtain ⟨-, -, b, d⟩ := h1 i t m''
    simpa only [Prod.map, dgId, b.zero h0, Option.map_none, Option.getD_none] using known_of d
theorem okB_gather {t : w.τ.Read} {r} (h1 : Neat h c L t.1) (h2 : inCounted h c t.1 ∈ L) (h3 : inRead h c t ∈ L)
    (h4 : ∀ j, ∀ y ∈ t.2 j, j ∈ w.base.committee ∧ BackS h c L y) : OkB h c L J (.gather (some (t, r))) :=
  ⟨congrArg (fun t => Body.gather (τ := w.τ) (some (t, r))) (up_read h0 hc h1 h2 h3 h4), trivial, fun δ m => by
    rw [mem_singleton.1 m]
    simpa only [Prod.map, dgRead, h1.zero h0, Option.map_none, Option.getD_none] using known_of h3⟩
theorem okB_go {t : w.τ.Go} (h1 : Neat h c L t.1) (h2 : inCounted h c t.1 ∈ L) (h3 : inGo h c t ∈ L) :
    OkB h c L J (.decide (some t)) :=
  ⟨congrArg (fun t => Body.decide (τ := w.τ) (some t)) (up_go h0 hc h1 h2 h3), trivial, fun δ m => by
    rw [mem_singleton.1 m]
    simpa only [dgGo, h1.zero h0, Option.map_none, Option.getD_none] using known_of h3⟩
end Bodies
/-- A body with no digest. -/
theorem okB_bare {b : Body F w.τ} (hb : match b with
    | .deal _ | .state _ | .spread _ | .gather (some _) | .decide (some _) | .spreadKeys (some _) => False
    | _ => True) : OkB h c L J b := by
  rcases b with _ | _ | _ | _ | (_ | _) | (_ | _) | _ | _ | (_ | _) | _ | _ | _ <;> first | exact hb.elim | skip
  all_goals exact ⟨by simp only [BackB, dgB, upB, Option.map_none], trivial, fun _ m => absurd m (notMem_empty _)⟩
end Seed.Phase.Real
