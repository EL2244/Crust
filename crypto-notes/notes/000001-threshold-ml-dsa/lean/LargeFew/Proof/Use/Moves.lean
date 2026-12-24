import LargeFew.Proof.Code
import LargeFew.Statement.Claims
import OutsideTables.Proof.Use.Order
import LargeTables.Proof.Signer.Use.Keeps

/-! # What one call does to the book -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit firstRank)
open LargeTables (Long)
open OutsideTables (After Runs anyReply anyReply_mono runs_any)
variable {p : Profile}

/-! ## Positions and requests -/
namespace Listing
variable {l : Listing p} {i i' : ℕ} {y : Item}
/-- The item stands at position i. -/
def At (l : Listing p) (i : ℕ) (y : Item) : Prop := i < l.positions.length ∧ (y = .attempt (l.at i).attempt ∨ y = .kit (l.at i).kit)
/-- The tests of List on the list alone. -/
structure Valid (l : Listing p) : Prop where
  (some : l.positions ≠ []) (short : l.positions.length ≤ p.longest) (nodup : l.items.Nodup) (pairs : ∀ x ∈ l.positions, l.coin.1.Pairs x.attempt x.kit)
theorem at_eq (h : i < l.positions.length) : l.at i = l.positions[i] := by simp [Listing.at, h]
theorem get_at (h : i < l.positions.length) : l.positions[i]? = some (l.at i) := by simp [at_eq h]
theorem at_of {x} (h : l.positions[i]? = some x) : i < l.positions.length ∧ l.at i = x := by
  have a := (List.getElem?_eq_some_iff.1 h).1; exact ⟨a, Option.some.inj ((get_at a).symm.trans h)⟩
theorem at_mem (h : i < l.positions.length) : l.at i ∈ l.positions := at_eq h ▸ List.getElem_mem h
theorem mem_items : y ∈ l.items ↔ ∃ i, l.At i y := by
  simp only [items, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, At]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨i, hi, e⟩ => ⟨l.at i, at_mem hi, e⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨i, (at_of hi).1, (at_of hi).2 ▸ e⟩
theorem At.mem (a : l.At i y) : y ∈ l.items := mem_items.2 ⟨i, a⟩
theorem at_attempt (h : i < l.positions.length) : l.At i (.attempt (l.at i).attempt) := ⟨h, .inl rfl⟩
theorem at_kit (h : i < l.positions.length) : l.At i (.kit (l.at i).kit) := ⟨h, .inr rfl⟩
theorem At.attempt {a} (h : l.At i (.attempt a)) : a = (l.at i).attempt := by rcases h.2 with e | e <;> cases e; rfl
theorem At.kit {a} (h : l.At i (.kit a)) : a = (l.at i).kit := by rcases h.2 with e | e <;> cases e; rfl
theorem At.unique (h : l.items.Nodup) (a : l.At i y) (b : l.At i' y) : i = i' := by
  have pw := (List.nodup_flatMap.1 h).2
  have m {k} (c : l.At k y) : y ∈ [Item.attempt (l.positions[k]'c.1).attempt, .kit (l.positions[k]'c.1).kit] := by simpa [← at_eq c.1] using c.2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  exacts [List.pairwise_iff_getElem.1 pw i i' a.1 b.1 lt (m a) (m b), List.pairwise_iff_getElem.1 pw i' i b.1 a.1 lt (m b) (m a)]
theorem mem_drop : (∃ x ∈ l.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) ↔ ∃ k, i < k ∧ l.At k y := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨k, lt, hk, e⟩ => ⟨l.at k, List.mem_iff_getElem?.2 ⟨k - (i + 1), ?_⟩, e⟩⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_drop] at hk
    exact ⟨_, by omega, (at_of hk).1, (at_of hk).2 ▸ e⟩
  · rw [List.getElem?_drop, show i + 1 + (k - (i + 1)) = k by omega, get_at hk]
theorem take_at {z} : z ∈ l.positions.take i ↔ ∃ k < i, l.positions[k]? = some z := by
  simp only [List.mem_iff_getElem?, List.getElem?_take]
  exact exists_congr fun k => by split_ifs <;> simp [*]
end Listing
theorem longest_le : p.longest ≤ 16 := by unfold Profile.longest; split_ifs <;> omega

/-- An item of a request lies in one of its groups or wires. -/
theorem has_iff {x : p.Req} {y : Item} : x.Has y ↔ ∃ z ∈ bundles x, ∃ s < x.slots, y = z.1.item (nameOf z.2.1 z.2.2 s) := by
  constructor
  · cases y with
    | attempt a =>
      intro h; obtain ⟨⟨g, s⟩, m, rfl⟩ := mem_image.1 h
      exact ⟨_, .inl ⟨g, (mem_product.1 m).1, rfl⟩, s, mem_range.1 (mem_product.1 m).2, rfl⟩
    | kit a =>
      intro h; obtain ⟨⟨g, s⟩, m, rfl⟩ := mem_image.1 h
      exact ⟨_, .inr ⟨g, (mem_product.1 m).1, rfl⟩, s, mem_range.1 (mem_product.1 m).2, rfl⟩
    | coin => exact False.elim
  · rintro ⟨_, ⟨g, m, rfl⟩ | ⟨g, m, rfl⟩, s, lt, rfl⟩ <;> exact mem_image.2 ⟨(g, s), mem_product.2 ⟨m, mem_range.2 lt⟩, rfl⟩
/-- Two requests with one item name one group or wire. -/
theorem common_bundle {x x' : p.Req} {y : Item} (a : x.Has y) (b : x'.Has y) : ∃ z, z ∈ bundles x ∧ z ∈ bundles x' := by
  obtain ⟨⟨k, c, g⟩, m, s, -, rfl⟩ := has_iff.1 a
  obtain ⟨⟨k', c', g'⟩, m', s', -, e⟩ := has_iff.1 b
  have : k = k' ∧ c = c' ∧ g = g' := by cases k <;> cases k' <;> simp_all [Kind.item, Nat.pair_eq_pair]
  obtain ⟨rfl, rfl, rfl⟩ := this
  exact ⟨_, m, m'⟩
theorem Fits.has {x : p.Req} (h : Fits x) {a κ} (e : x.Pairs a κ) : x.Has (.attempt a) ∧ x.Has (.kit κ) := by
  obtain ⟨z, m, s, lt, rfl, rfl⟩ := e
  have := mem_product.1 (h.2.2.2 m)
  exact ⟨mem_image.2 ⟨(z.1, s), mem_product.2 ⟨this.1, mem_range.2 lt⟩, rfl⟩, mem_image.2 ⟨(z.2, s), mem_product.2 ⟨this.2, mem_range.2 lt⟩, rfl⟩⟩
theorem code_inj {n m : Coin p} (h : n.1.code n.2 = m.1.code m.2) : n = m := code_injective h

/-! ## Views -/
/-- The view of List. -/
abbrev base (l : Listing p) : View p := { list := l }
namespace View
variable {v v' : View p}
/-- The view after one more request. -/
def next (v : View p) (s : Step p) : View p := { v with steps := v.steps ++ [s] }
/-- The view after the first k requests. -/
def upTo (v : View p) (k : ℕ) : View p := { v with steps := v.steps.take k }
@[simp] theorem next_list (s) : (v.next s).list = v.list := rfl
@[simp] theorem next_seeds (s) : (v.next s).seeds = v.seeds := rfl
@[simp] theorem next_steps (s) : (v.next s).steps = v.steps ++ [s] := rfl
theorem next_picks (s) : (v.next s).picks = v.picks ++ s.picks := by simp [picks]
theorem next_told (s) : (v.next s).told = v.told ++ s.numbers := by simp [told]
theorem next_answered (s) : (v.next s).answered = v.told.length := by simp [answered, told]
/-- v is an earlier view of the list of v'. -/
structure Before (v v' : View p) : Prop where (list : v.list = v'.list) (steps : v.steps <+: v'.steps) (seeds : v.steps ≠ [] → v.seeds = v'.seeds)
theorem Before.rfl : v.Before v := ⟨.refl _, List.prefix_refl _, fun _ => .refl _⟩
theorem Before.next (h : v.Before v') (s) : v.Before (v'.next s) := ⟨h.list, h.steps.trans (List.prefix_append ..), h.seeds⟩
theorem Before.picks (h : v.Before v') : v.picks <+: v'.picks := by obtain ⟨t, e⟩ := h.steps; simp [View.picks, ← e]
theorem Before.told (h : v.Before v') : v.told <+: v'.told := by obtain ⟨t, e⟩ := h.steps; simp [View.told, ← e]
theorem Before.pick (h : v.Before v') {i : ℕ} {π : Pick} (e : v.picks[i]? = some π) : v'.picks[i]? = some π := by
  obtain ⟨t, e'⟩ := h.picks; rw [← e', List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem answered_le : v.answered ≤ v.told.length := by
  rcases v.steps.eq_nil_or_concat with e | ⟨t, s, e⟩ <;> simp [answered, told, e]
/-- The counts of a view that a signer holds. -/
structure Paced (v : View p) : Prop where
  (told : v.told.length = (v.steps.dropLast.flatMap (·.picks)).length) (short : v.picks.length ≤ v.list.positions.length) (fit : ∀ π ∈ v.picks, Fit π.chal)
  seeds : v.steps ≠ [] → v.seeds ≠ none
theorem Paced.told_le (h : v.Paced) : v.told.length ≤ v.picks.length := by
  rw [h.told]; rcases v.steps.eq_nil_or_concat with e | ⟨t, s, e⟩ <;> simp [picks, e]
theorem Paced.answered_le (h : v.Paced) : v.answered ≤ v.picks.length := View.answered_le.trans h.told_le
theorem steps_ne {i} (h : i < v.picks.length) : v.steps ≠ [] := fun e => by simp [picks, e] at h
end View

namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (B : Book p)
/-! ## The book after a call that goes on -/
def filed (k : Kind) (b : Name) (y : Shape p) : Book p := { B with batches := update B.batches k (update (B.batches k) b (some y)) }
def holding (a : p.Helper) (k : Kind) (b : Name) : Book p := { B with
  passed := insert (a, k, b) B.passed, stock := update B.stock a (B.stock a ∪ {z | z.1 = k ∧ z.2.1 = b ∧ ∃ y ∈ B.batches k b, z.2.2 < y.size}) }
def handing (a : p.Helper) (x : p.Req) : Book p :=
  { B with stock := update B.stock a (B.stock a \ bundles x), handed := insert (a, x) B.handed, begun := B.begun ∪ x.allAttempts }
def drawn (j : p.Signer) (c : ℕ) : Book p := { B with salts := update B.salts j (B.salts j + 1), newest := update B.newest j (some (B.salts j + 1, c)) }
def forgot (j : p.Signer) : Book p := { B with newest := update B.newest j none }
def taken (j : p.Signer) (x : p.Req) (w : Name → Moulin.Digits) : Book p :=
  { (B.forgot j).setMarks j fun y => if x.Has y then .free else B.mark j y with
    coins := update B.coins j (B.coins j ∪ {n : Coin p | n.1 = x ∧ ∃ y ∈ B.newest j, n.2 < y.2})
    took := update B.took j fun a => if a ∈ x.allAttempts then w a else B.took j a }
/-- After the marks of List, before the seed. -/
def marked (j : p.Signer) (l : Listing p) : Book p :=
  { (B.setMarks j fun y => if y ∈ l.items then .listed l.coin else B.mark j y).send j (base l) with coins := update B.coins j (B.coins j \ {l.coin}) }
def listed (j : p.Signer) (l : Listing p) (e : Word) : Book p := { B.marked j l with shown := update B.shown l (update (B.shown l) j e) }
/-- The seeds of all but the last signer. -/
def known (l : Listing p) (named : Seeds p) : Seeds p := fun i => if i ∈ l.signers ∩ Cs then named i else B.shown l i
def completed (j : p.Signer) (l : Listing p) (e : Word) (named : Seeds p) : Book p :=
  { (B.listed j l e).note ⟨l, update (B.known Cs l named) j e, fun _ => none, 0, none⟩ with signed := l.msg :: B.signed }
def voided (j : p.Signer) (l : Listing p) (e : Word) : Book p := { B.listed j l e with signed := l.msg :: B.signed }
def barring (l : Listing p) (j : p.Signer) : Book p := { B with barred := update B.barred l (some j) }
def stepped (j : p.Signer) (n : Coin p) (v : View p) (count : ℕ) (s : Step p) : Book p :=
  (B.setMarks j fun y => if ∃ i < count, y = .kit (v.list.at (v.picks.length + i)).kit then .masked n else B.mark j y).send j (v.next s)
def freed (j : p.Signer) (n : Coin p) (v : View p) (i : ℕ) : Book p :=
  B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ v.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
def restarted (j : p.Signer) : Book p := { B.setMarks j fun _ => .spent with
  newest := update B.newest j none, coins := update B.coins j ∅, lists := update B.lists j fun _ => none }
def numbered (r : Record p) (i : ℕ) (π : Pick) (D : Long) : Book p := B.note { r with numbers := update r.numbers i (some (π, D)) }
def asked (r : Record p) (b : Bool) : Book p := B.note { r with asked := r.asked + 1, passed := if b then some r.asked else none }
/-- The tests of hold, Hand, Take, List, a step, Mask and Release. -/
def Holds (a : p.Helper) (k : Kind) (b : Name) : Prop := a ∉ C ∧ (a, k, b) ∉ B.passed ∧ ∃ y ∈ B.batches k b, a ∈ y.helpers ∧ p.admits #y.helpers y.slots ∧
  y.size ≤ p.most ∧ ∀ g < y.size, ∀ s < y.slots, k.item (nameOf b g s) ∈ B.made
def Hands (a : p.Helper) (x : p.Req) : Prop :=
  Fits x ∧ B.Matches .attempts x.attempts x ∧ B.Matches .kits x.kits x ∧ bundles x ⊆ B.stock a ∧ #(B.begun ∪ x.allAttempts) ≤ Q
structure Joins (j : p.Signer) (l : Listing p) : Prop where
  (valid : l.Valid) (coin : l.coin ∈ B.coins j) (items : ∀ y ∈ l.items, B.mark j y = .free) (took : ∀ x ∈ l.positions, x.commit = B.took j x.attempt)
structure Steps (j : p.Signer) (n : Coin p) (v : View p) (numbers : List Long) (count : ℕ) : Prop where
  (list : B.lists j n = some v) (seeds : v.seeds ≠ none) (told : v.told.length + numbers.length = v.picks.length) (few : count ≤ 16)
  (room : v.picks.length + count ≤ v.list.positions.length) (part : v.answered < v.picks.length ∨ 0 < count)
def Numbers (r : Record p) (i : ℕ) (π : Pick) : Prop :=
  r.numbers i = none ∧ ∀ j ∈ r.list.signers \ Cs, ∃ v ∈ B.called j, v.list = r.list ∧ v.picks[i]? = some π
def Asking (r : Record p) (v : View p) : Prop :=
  r.list = v.list ∧ B.Agreed Cs v ∧ r.asked < v.answered ∧ r.passed = none ∧ ∀ i < v.answered, (r.numbers i).map (·.2) = v.told[i]?

/-- The moves that call no ideal step. A move with a test needs G of its call. -/
inductive Quiet (G : Call p → Prop) (B : Book p) : Book p → Prop
  | same : Quiet G B B
  | batch {k b y} : B.batches k b = none → Quiet G B (B.filed k b y)
  | hold {a k b} : B.Holds C a k b → Quiet G B (B.holding a k b)
  | hand {a x} : B.Hands Q a x → Quiet G B (B.handing a x)
  | erase {a} : Quiet G B { B with stock := update B.stock a ∅ }
  | draw {j c} : j ∉ Cs → c ≤ p.most → Quiet G B (B.drawn j c)
  | forget {j} : Quiet G B (B.forgot j)
  | take {j x w} : B.Takes j x → G (.take j x w) → Quiet G B (B.taken j x w)
  | void {l j} : ¬ B.Agreed Cs (base l) → B.barred l = none → j ∈ l.signers \ Cs → Quiet G B (B.barring l j)
  | seeds {j n v e} : B.lists j n = some v → v.seeds = none → G (.seeds j n e) → Quiet G B (B.put j { v with seeds := some e })
  | close {j n} : Quiet G B (B.close j n)
  | free {j n v i} : B.lists j n = some v → p.chain → i < v.answered → G (.show j n i) → Quiet G B (B.freed j n v i)
  | spend {j y} : (∀ n, ¬ B.In j n y) → Quiet G B (B.setMarks j (update (B.mark j) y .spent))
  | restart {j} : Quiet G B (B.restarted j)
/-- All moves. -/
inductive Next (G : Call p → Prop) (B : Book p) : Book p → Prop
  | quiet {B'} : Quiet C Cs Q G B B' → Next G B B'
  | key {k} : B.key = none → Next G B { B with key := k, keyed := True }
  | made {y} : y ∉ B.made → Next G B { B with made := insert y B.made }
  | commit {x a} : (∃ h, (h, x) ∈ B.handed) → a ∈ x.allAttempts → (x, a) ∉ B.committed → Next G B { B with committed := insert (x, a) B.committed }
  | list {j l e} : B.Joins j l → ¬ (B.marked j l).Agreed Cs (base l) → Next G B (B.listed j l e)
  | complete {j l e named} : B.Joins j l → (B.marked j l).Agreed Cs (base l) → B.barred l = none → Next G B (B.completed Cs j l e named)
  | voided {j l e} : B.Joins j l → (B.marked j l).Agreed Cs (base l) → B.barred l ≠ none → Next G B (B.voided j l e)
  | step {j n v count s} : B.Steps j n v s.numbers count → s.picks.length = count → (∀ π ∈ s.picks, Fit π.chal) → G (.step j n s.numbers count s.said) →
      Next G B (B.stepped j n v count s)
  | number {n r i π D} : B.records n = some r → B.Numbers Cs r i π → Next G B (B.numbered r i π D)
  | ask {r v b} : B.records v.list.coin = some r → B.Asking Cs r v → Next G B (B.asked r b)

variable {B}
theorem onList_quiet {G j n f} (h : ∀ o B', B.lists j n = some o → f o = some B' → Quiet C Cs Q G B B') : Quiet C Cs Q G B (B.onList j n f).2 := by
  unfold onList
  rcases e : B.lists j n with _ | o
  · exact .same
  · rcases e' : f o with _ | B'
    · simp only [Option.elim, e']; exact .close
    · simp only [Option.elim, e']; exact h o B' e e'
/-- The calls that end in a quiet move, whatever the book holds. -/
def Still : Call p → Prop | .nonce .. | .kit .. | .commit .. | .plus .. | .list .. | .step .. | .number .. | .ask .. => False | _ => True
theorem act_quiet (gate : Prop) (k : Public) {x : Call p} (hx : Still x) :
    ∃ o, B.act C Cs Q gate k x = pure o ∧ Quiet C Cs Q (fun y => y = x ∧ gate) B o.2 := by
  cases x with
  | nonce | kit | commit | plus | list | step | number | ask => exact hx.elim
  | key => exact ⟨_, rfl, .same⟩
  | batch k b y => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.batch e, .same]
  | hold a k b => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.hold e, .same]
  | hand a x => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.hand e, .same]
  | erase a => exact ⟨_, rfl, .erase⟩
  | forget j => exact ⟨_, rfl, .forget⟩
  | draw j c => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.draw e.1 e.2, .same]
  | take j x w =>
    refine ⟨_, rfl, ?_⟩; split_ifs with e g; exacts [.take e ⟨rfl, g⟩, .forget, .same]
  | void l j => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.void e.1 e.2.1 e.2.2, .same]
  | seeds j n e =>
    refine ⟨_, rfl, onList_quiet C Cs Q fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .seeds ho a.1 ⟨rfl, a.2⟩
  | respond j n i =>
    refine ⟨_, rfl, onList_quiet C Cs Q fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .same
  | «show» j n i =>
    refine ⟨_, rfl, onList_quiet C Cs Q fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .free ho a.1 a.2.1 ⟨rfl, a.2.2⟩
  | close j n => exact ⟨_, rfl, .close⟩
  | spend j y =>
    refine ⟨_, rfl, ?_⟩
    dsimp only; split
    exacts [.close, .close, .spend fun n e => e.elim (‹∀ n, B.mark j y = .listed n → False› n) (‹∀ n, B.mark j y = .masked n → False› n)]
  | restart j => exact ⟨_, rfl, .restart⟩
end Book

/-! ## Pick -/
section Runs
variable {Z σ α β : Type} {V : Z → Type} {w : After V σ}
theorem runs_and (m : w.Mono) {Φ : α → σ → Prop} {P : α → Prop} {c : Prog Z V α} {s} (h : Runs w Φ c s) (l : Leaves P c) :
    Runs w (fun a s => Φ a s ∧ P a) c s := by
  induction c generalizing s with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact m _ _ _ _ (fun r s' a => ih r a (l r)) h
theorem runs_mapM (m : w.Mono) (f : α → Prog Z V β) (I : List α → List β → σ → Prop)
    (step : ∀ a l d s, I (a :: l) d s → Runs w (fun b s => I l (d ++ [b]) s) (f a) s) (l d s) (h : I l d s) :
    Runs w (fun bs s => I [] (d ++ bs) s) (l.mapM f) s := by
  induction l generalizing d s with
  | nil => show I [] (d ++ []) s; simpa using h
  | cons a l ih =>
    rw [List.mapM_cons]
    refine Runs.bind m ((step a l d s h).mono m fun b s h => Runs.bind m ((ih _ s h).mono m fun bs s h => ?_))
    show I [] (d ++ b :: bs) s; simpa using h
end Runs
variable {σ : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ}
/-- Pick, beside a host that lets the hash give the values Hs. -/
theorem pick_runs (m : w.Mono) (Hs : Bytes → Out → Prop) (hash : ∀ x s (Φ : Out → σ → Prop), (∀ r, Hs x r → Φ r s) → w (.inl x) s Φ)
    {k l e i s} {Φ : Option Pick → σ → Prop}
    (h : w (.inr (.plus e l i)) s fun y s => ∀ a b (o o' : Fin 16 → Out), Hs k.pk.encode a → Hs (take 64 a ++ l.msg) b →
      (∀ t, Hs (take 64 b ++ w1Encode (p.makers.base.candidate k.1.2 (l.at i).commit y t)) (o t) ∧ Hs (take 48 (o t)) (o' t)) →
      Φ ((firstRank fun t => sampleInBall (o' t)).map fun t => ⟨take 48 (o t), p.makers.base.chosen k.1.2 (l.at i).commit y t, sampleInBall (o' t)⟩) s) :
    Runs w Φ (pick k l e i) s := by
  refine m _ _ _ _ (fun y s z => hash _ _ _ fun a ha => hash _ _ _ fun b hb => ?_) h
  show Runs w Φ (each 16 (fun t => challengeOf LargeFew.hash (take 64 b) (p.makers.base.candidate k.1.2 (l.at i).commit y t)) >>= _) s
  refine Runs.bind m ?_
  refine (Runs.each m _ (fun t c => ∃ o o', c = (take 48 o, sampleInBall o') ∧
    Hs (take 64 b ++ w1Encode (p.makers.base.candidate k.1.2 (l.at i).commit y t)) o ∧ Hs (take 48 o) o') fun t => ?_).mono m fun c _ ⟨e, hc⟩ => ?_
  · exact hash _ _ _ fun o ho => hash _ _ _ fun o' ho' => ⟨rfl, o, o', rfl, ho, ho'⟩
  · choose o o' e₁ e₂ using hc
    subst e
    show Φ (Option.map (fun t => Pick.mk (c t).1 _ (c t).2) (firstRank fun t => (c t).2)) _
    simp only [e₁]; exact z a b o o' ha hb e₂
theorem picked {c : Fin 16 → MoulinCores.Chal} {g : Fin 16 → Pick} {π : Pick} (h : (firstRank c).map g = some π) (hg : ∀ t, (g t).chal = c t) :
    MoulinTables.firstAdmitted c = some π.chal := by
  obtain ⟨t, a, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [OutsideTables.admitted_eq, a, hg]; rfl
attribute [local irreducible] pick
theorem pick_fit (k l e i) : Runs (anyReply _) (fun c _ => ∀ π, c = some π → Fit (Pick.chal π)) (pick (p := p) k l e i) () := by
  refine pick_runs anyReply_mono (fun _ _ => True) (fun _ _ _ a r => a r trivial) fun y a b o o' _ _ _ π z => ?_
  exact LargeTables.Signer.Using.fit_first (o := o') (picked z fun _ => by dsimp only)
theorem picks_fit (k l e) (is : List ℕ) :
    Leaves (fun c => c.length = is.length ∧ ∀ π, some π ∈ c → Fit (Pick.chal π)) (is.mapM (pick (p := p) k l e)) := by
  refine Runs.leaves ((runs_mapM anyReply_mono _ (fun r d _ => d.length + r.length = is.length ∧ ∀ π, some π ∈ d → Fit (Pick.chal π))
    (fun a r d _ h => (pick_fit k l e a).mono anyReply_mono fun c _ hc => ⟨by simp at h ⊢; omega, fun π m => ?_⟩) is [] () (by simp)).mono anyReply_mono
    fun _ _ h => by simpa using h)
  rcases List.mem_append.1 m with m | m
  exacts [h.2 π m, hc π (List.mem_singleton.1 m).symm]
theorem length_filterMap {c : List (Option Pick)} (h : none ∉ c) : (c.filterMap id).map some = c := by
  induction c with
  | nil => rfl
  | cons a l ih => cases a with
    | none => simp at h
    | some a => simpa using ih (by simpa using h)

namespace Book
variable {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {B : Book p}
/-- What one call asks of the host, for the claim Φ on the book and the host's state after it. -/
structure Asks (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (G : Call p → Prop) (w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ)
    (Φ : Book p → σ → Prop) (B : Book p) (s : σ) : Prop where
  quiet : ∀ B', Quiet C Cs Q G B B' → Φ B' s
  key : B.key = none → ¬ B.keyed → w (.inr .key) s fun k s => Φ { B with key := k, keyed := True } s
  nonce : ∀ a, B.key ≠ none → .attempt a ∉ B.made → w (.inr (.nonce a)) s fun _ s => Φ { B with made := insert (.attempt a) B.made } s
  kit : ∀ κ, B.key ≠ none → .kit κ ∉ B.made → w (.inr (.kit κ)) s fun _ s => Φ { B with made := insert (.kit κ) B.made } s
  commit : ∀ x a (split : LargeTables.Split p.makers), B.key ≠ none → (∃ h, (h, x) ∈ B.handed) → a ∈ x.allAttempts → (x, a) ∉ B.committed →
    w (.inr (.commit x a (corrupt C x a) (split.fixed (corrupt C x a) a))) s fun _ s => Φ { B with committed := insert (x, a) B.committed } s
  plus : ∀ e l i, w (.inr (.plus e l i)) s fun _ s => Φ B s
  list : ∀ j l, B.key ≠ none → B.Joins j l → ¬ (B.marked j l).Agreed Cs (base l) → w (.inr .seed) s fun e s => Φ (B.listed j l e) s
  complete : ∀ j l named, B.key ≠ none → B.Joins j l → (B.marked j l).Agreed Cs (base l) → B.barred l = none →
    w (.inr (.complete l j (some (B.known Cs l named)))) s fun e s => Φ (B.completed Cs j l e named) s
  voided : ∀ j l, B.key ≠ none → B.Joins j l → (B.marked j l).Agreed Cs (base l) → B.barred l ≠ none →
    w (.inr (.complete l j none)) s fun e s => Φ (B.voided j l e) s
  step : ∀ k j n v e numbers count said, B.key = some k → B.Steps j n v numbers count → v.seeds = some e → G (.step j n numbers count said) →
    Runs w (fun c s => (none ∈ c → Φ (B.close j n) s) ∧ ∀ picks : List Pick, picks.map some = c → picks.length = count → (∀ π ∈ picks, Fit π.chal) →
      Φ (B.stepped j n v count ⟨numbers, picks, said⟩) s) ((List.range' v.picks.length count).mapM (pick k v.list e)) s
  number : ∀ n r i π, B.key ≠ none → B.records n = some r → B.Numbers Cs r i π →
    w (.inr (.number (r.list.at i).attempt (r.list.at i).kit π.chal)) s fun D s => Φ (B.numbered r i π D) s
  ask : ∀ r v y, B.key ≠ none → B.records v.list.coin = some r → r.numbers r.asked = some y → B.Asking Cs r v →
    w (.inr (.verdict r.list.coin.1 (r.list.at r.asked).attempt (r.list.at r.asked).kit y.1.chal y.2)) s fun z s => Φ (B.asked r z.isSome) s

theorem act_list (gate k j n msg root pairs named) : B.act C Cs Q gate k (.list j n msg root pairs named) = let l := B.listing j n msg root pairs
    if B.Lists j l then
      if (B.marked j l).Agreed Cs (base l) then
        if B.barred l = none then (fun e => (some e, B.completed Cs j l e named)) <$> vault (.complete l j (some (B.known Cs l named)))
        else (fun e => (some e, B.voided j l e)) <$> vault (.complete l j none)
      else (fun e => (some e, B.listed j l e)) <$> vault .seed
    else pure (none, B) := rfl
theorem lists_of {j n msg root pairs} (c : B.Lists j (B.listing j n msg root pairs)) : B.Joins j (B.listing j n msg root pairs) :=
  ⟨⟨c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.2⟩, c.1, c.2.2.2.2.1, List.forall_mem_map.2 fun _ _ => rfl⟩
theorem Asks.call (m : w.Mono) {gate x Φ s} (h : Asks C Cs Q (fun y => y = x ∧ gate) w Φ B s) : Runs w (fun o s => Φ o.2 s) (B.step C Cs Q gate x) s := by
  have same := h.quiet _ .same
  unfold Book.step
  split
  case h_2 e =>
    split
    · split_ifs with a
      exacts [same, h.key e a]
    · exact same
  case h_1 k e =>
  have hk : B.key ≠ none := by simp [e]
  by_cases hx : Still x
  · obtain ⟨o, a, b⟩ := act_quiet C Cs Q (B := B) gate k hx
    rw [a]; exact h.quiet _ b
  cases x with
  | nonce a => simp only [act]; split_ifs with c; exacts [same, h.nonce a hk c]
  | kit κ => simp only [act]; split_ifs with c; exacts [same, h.kit κ hk c]
  | commit x a split => simp only [act]; split_ifs with c; exacts [h.commit x a split hk c.1 c.2.1 c.2.2, same]
  | plus e l i => exact h.plus e l i
  | list j n msg root pairs named =>
    rw [act_list]; dsimp only
    split_ifs with c a b
    exacts [h.complete j _ named hk (lists_of c) a b, h.voided j _ hk (lists_of c) a b, h.list j _ hk (lists_of c) a, same]
  | step j n numbers count said =>
    simp only [act]
    rcases ho : B.lists j n with _ | o
    · exact same
    simp only [Option.elim]
    split
    case h_2 => exact h.quiet _ .close
    case h_1 c hc =>
    split_ifs with a
    swap; · exact h.quiet _ .close
    refine Runs.bind m ((runs_and m (h.step k j n o c numbers count said e ⟨ho, by simp [hc], a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ hc ⟨rfl, a.1⟩)
      (picks_fit ..)).mono m fun c s ⟨b, len, fit⟩ => ?_)
    split_ifs with z
    · exact b.1 z
    · have e := length_filterMap z
      exact b.2 _ e (by rw [← e] at len; simpa using len) fun π m => fit π (e ▸ List.mem_map_of_mem m)
  | number n i π =>
    simp only [act]
    rcases hr : B.records n with _ | r
    · exact same
    simp only [Option.elim]
    split_ifs with a
    exacts [h.number n r i π hk hr a, same]
  | ask v =>
    simp only [act]
    rcases hr : B.records v.list.coin with _ | r
    · exact same
    rcases hy : r.numbers r.asked with _ | y
    · simp only [Option.elim, hy]; exact same
    simp only [Option.elim, hy]
    split_ifs with a
    · refine m _ _ _ _ (fun z s b => ?_) (h.ask r v y hk hr hy a)
      cases z <;> exact b
    · exact same
  | _ => exact (hx trivial).elim
/-- **Each call ends in one of the moves,** on all replies. -/
theorem step_next (gate : Prop) (x : Call p) (B : Book p) : Leaves (fun o => Next C Cs Q (fun y => y = x ∧ gate) B o.2) (B.step C Cs Q gate x) :=
  Runs.leaves <| Asks.call (Φ := fun B' _ => Next C Cs Q _ B B') anyReply_mono
    ⟨fun _ => .quiet, fun a _ _ => .key a, fun _ _ a _ => .made a, fun _ _ a _ => .made a, fun _ _ _ _ a b c _ => .commit a b c,
      fun _ _ _ _ => .quiet .same, fun _ _ _ a b _ => .list a b, fun _ _ _ _ a b c _ => .complete a b c, fun _ _ _ a b c _ => .voided a b c,
      fun _ _ _ _ _ _ _ _ _ a _ g => (runs_any _).mono anyReply_mono fun _ _ _ => ⟨fun _ => .quiet .close, fun _ _ b c => .step (s := ⟨_, _, _⟩) a b c g⟩,
      fun _ _ _ _ _ a b _ => .number a b, fun _ _ _ _ a _ b _ => .ask a b⟩
end Book

end LargeFew
