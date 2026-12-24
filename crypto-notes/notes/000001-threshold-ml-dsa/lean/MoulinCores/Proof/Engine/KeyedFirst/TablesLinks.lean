import MoulinCores.Proof.Engine.KeyedFirst.TablesIdeal

/-! # First kind on keys: which rows and cells stand for which ideal tables -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- Some party got the last digest `g` at its pass of batch `n`. -/
def Dug (s : First.Home F C C') (n : ℕ) (g : F.Dg) : Prop := ∃ j, digests s j n = some g ∨ helps s j n = some g
/-- What the invariant gives for one state. -/
structure Facts (s : First.Home F C C') (t : Notes F C C') : Prop where
  agree : ∀ n g g', Dug s n g → Dug s n g' → g = g'
  apart : ∀ n n' g, Dug s n g → Dug s n' g → n = n'
  names : ∀ n n' rid, t.name n = some rid → t.name n' = some rid → n = n'
  marked : ∀ n x, s.more.named n = some x → x = t.points X n ∧ Known t n
theorem Kept.facts {key Inv} (k : Kept (RB := RB) panel X L opens Z w ν N key Inv) {u f} (h : Inv u f) : Facts X u.1 u.2.2 := by
  have e {n g} : Dug u.1 n g → Passed u.1 n g := by
    rintro ⟨j, e | e⟩ <;> obtain ⟨o, a, rfl⟩ := Option.map_eq_some_iff.1 e
    · exact ⟨j, o, by rw [got, a]; rfl, rfl⟩
    · exact ⟨j, o, by rw [got, k.alone u f j n h (by simp [a]), a]; rfl, rfl⟩
  exact ⟨fun n g g' a b => k.agree u f n g g' h (e a) (e b), fun n n' g a b => k.apart u f n n' g h (e a) (e b), fun n n' r => k.names u f n n' r h,
    fun n x => k.marked u f n x h⟩
/-- Two titles with one digest. -/
def Clash (log : List (Title F.rings F.Dg)) : Prop := ∃ t ∈ log, ∃ t' ∈ log, t ≠ t' ∧ L.digest t = L.digest t'
/-- The crew of a label. -/
def Crewed (s : First.Home F C C') (l : Label F.rings) (c : p.Crew) : Prop := ∃ r, s.base.desk.book.requests[l.attempt.1]? = some r ∧
  (Ends l → s.base.desk.book.requests[l.kit.1]? ≠ none) ∧ c = (desk s.base.toFront s.more).crew r l
/-- A signer has sent under the label, with this crew and digest. -/
def Labelled (s : First.Home F C C') (log : List (Title F.rings F.Dg)) (l : Label F.rings) (c : p.Crew) (d : F.Dg) : Prop :=
  Crewed s l c ∧ ∃ t ∈ log, Titled s l t ∧ d = L.digest t
/-- The row of hand pads of a lot. -/
def Sheeted (s : First.Home F C C') (y : Lot) (r : Sheet p F.Dg) : Prop := ∃ c g n, r = handSheet c g n y ∧ (∃ x, g n = some x ∧ Dug s n x) ∧
  (∃ q, s.base.desk.book.requests[n]? = some q ∧ q.crew = c) ∧
  match y with | .pool m => n = m | .kit κ => n = κ.1 | .nonce m => pooled s m.1 = some n ∧ ∃ x, g m.1 = some x ∧ Dug s m.1 x
def RowLink (s : First.Home F C C') (log : List (Title F.rings F.Dg)) (r : Sheet p F.Dg) : Table F.rings → Prop
  | .pads l => ∃ c d, r = .round (use l) c d ∧ Labelled L s log l c d
  | .keys a v e => ∃ c d, r = .own d ∧ Labelled L s log (.answer a v e) c d
  | .hands y => Sheeted s y r
  | _ => False
def RowDom : Table F.rings → Prop | .pads _ | .keys .. | .hands _ => True | _ => False
def rowConv : (r : Sheet p F.Dg) → Row (Seated F.rings F.Dg) r → (z : Table F.rings) → Option z.Val
  | .round .top .., ρ, .pads (.top ..) | .round (.stage _) .., ρ, .pads (.stage ..) | .round .open .., ρ, .pads (.open ..)
  | .round .answer .., ρ, .pads (.answer ..) => some fun a => ρ (.inl a)
  | .own _, ρ, .keys .. => some fun j => ρ (.inr (.inr j))
  | .hand _ _ _ (.pool _), ρ, .hands (.pool _) | .hand _ _ _ (.kit _), ρ, .hands (.kit _) | .hand _ _ _ (.nonce _), ρ, .hands (.nonce _) =>
    some fun i j => ρ (.inr (.inl (i, j)))
  | _, _, _ => none
def PartLink (t : Notes F C C') : Option F.Index × F.Dg → Table F.rings → Prop
  | (none, rid), .blinds n => t.name n = some rid ∧ Known t n
  | (some i, rid), .screens κ => κ.2 = i ∧ t.name κ.1 = some rid ∧ Known t κ.1
  | _, _ => False
def PartDom : Table F.rings → Prop | .blinds _ | .screens _ => True | _ => False
/-- The sums of the known pieces. -/
def blindSum (t : Notes F C C') (n : ℕ) : Twin F.rings := ∑ U, (knownPool X t n U).1
@[inherit_doc blindSum] def kitSum (t : Notes F C C') (κ : Name) : Twin F.rings × (p.Party → Twin F.rings) := ∑ U, (ofKit (knownPool X t κ.1 U) κ.2).2
def partConv (t : Notes F C C') : (z : Option F.Index × F.Dg) → Part F z → (y : Table F.rings) → Option y.Val
  | (none, _), (v : Twin F.rings), .blinds n => some (v + blindSum X t n)
  | (some _, _), (v : Twin F.rings × (p.Party → Twin F.rings)), .screens κ => some (v + kitSum X t κ)
  | _, _, _ => none

variable {X L Z} {s : First.Home F C C'} {t : Notes F C C'} {log log' : List (Title F.rings F.Dg)} {u u' : St Z}
theorem row_inside (r z) (h : RowLink L s log r z) : RowDom z := by cases z <;> first | trivial | exact h
theorem part_inside (r z) (h : PartLink t r z) : PartDom z := by rcases r with ⟨_ | _, _⟩ <;> cases z <;> first | trivial | exact h

/-! ## Links stay -/
theorem Stays.digests (k : Stays Z u u') {j n} (h : digests u.1 j n ≠ none) : digests u'.1 j n = digests u.1 j n := by
  unfold Keyed.digests at h ⊢
  rcases q : u.1.base.results j n with _ | o
  exacts [absurd (by rw [q]; rfl) h, by rw [k.results j n o q]]
theorem Dug.stays (k : Stays Z u u') {n g} : Dug u.1 n g → Dug u'.1 n g := by
  rintro ⟨j, e | e⟩
  · exact ⟨j, .inl ((k.digests (by simp [e])).trans e)⟩
  · obtain ⟨o, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨j, .inr (by rw [helps, k.helped j n o a]; rfl)⟩
/-- The title reads the pool of the kit. -/
def WithKit {R : Rings p} : Label R → Prop | .top .. => False | .stage _ n _ => n = p.last | _ => True
theorem title_congr {R : Rings p} {D : Type} {g g' : ℕ → Option D} (l : Label R) (a : g' l.attempt.1 = g l.attempt.1)
    (b : WithKit l → g' l.kit.1 = g l.kit.1) : title g' l = title g l := by
  cases l
  · exact congrArg (·, _) a
  · exact congrArg₂ (·, ·, _) a (ite_congr rfl b fun _ => rfl)
  all_goals exact congrArg₂ (·, ·, _) a (b trivial)
theorem titled_iff {l x} : Titled s l x ↔ ∃ j, x = title (digests s j) l ∧ digests s j l.attempt.1 ≠ none ∧ (WithKit l → digests s j l.kit.1 ≠ none) ∧
    (¬ WithKit l → l.kit.1 = 0) := by
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases l
  · exact ⟨fun _ => ⟨nofun, fun _ => rfl⟩, fun _ => trivial⟩
  · dsimp only [WithKit, Label.kit]
    split_ifs with q
    exacts [⟨fun a => ⟨fun _ => a, fun b => absurd q b⟩, fun a => a.1 q⟩, ⟨fun a => ⟨fun b => absurd b q, fun _ => a⟩, fun a => a.2 q⟩]
  all_goals exact ⟨fun a => ⟨fun _ => a, fun b => absurd trivial b⟩, fun a => a.1 trivial⟩
theorem Titled.stays (k : Stays Z u u') {l x} (h : Titled u.1 l x) : Titled u'.1 l x := by
  obtain ⟨j, rfl, a, b, c⟩ := titled_iff.1 h
  exact titled_iff.2 ⟨j, (title_congr l (k.digests a) fun q => k.digests (b q)).symm, (k.digests a).symm ▸ a, fun q => (k.digests (b q)).symm ▸ b q, c⟩
theorem Crewed.stays (k : Stays Z u u') {l c} (h : Crewed u.1 l c) : Crewed u'.1 l c := by
  obtain ⟨r, a, b, rfl⟩ := h
  have e (q : Ends l) : u'.1.base.desk.book.requests[l.kit.1]? = u.1.base.desk.book.requests[l.kit.1]? := by
    obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 (b q)
    rw [z, k.requests _ _ z]
  refine ⟨r, k.requests _ _ a, fun q => e q ▸ b q, ?_⟩
  cases l <;> try rfl
  all_goals exact congrArg (fun x : Option (MoulinCores.Request p) => ((x.map fun r => (r.program, r.crew)).map (·.2)).getD r.crew) (e trivial).symm
theorem RowLink.stays (k : Stays Z u u') (m : log ⊆ log') {r z} (h : RowLink L u.1 log r z) : RowLink L u'.1 log' r z := by
  have lab {l c d} : Labelled L u.1 log l c d → Labelled L u'.1 log' l c d := fun ⟨a, x, b, c, d⟩ => ⟨a.stays k, x, m b, c.stays k, d⟩
  cases z <;> try exact h
  · exact let ⟨c, d, a, b⟩ := h; ⟨c, d, a, lab b⟩
  · obtain ⟨c, g, n, a, ⟨x, b, b'⟩, ⟨q, d, d'⟩, e⟩ := h
    refine ⟨c, g, n, a, ⟨x, b, b'.stays k⟩, ⟨q, k.requests _ _ d, d'⟩, ?_⟩
    rename_i y
    cases y
    exacts [e, e, ⟨k.pooled _ _ e.1, let ⟨x, a, b⟩ := e.2; ⟨x, a, b.stays k⟩⟩]
  · exact let ⟨c, d, a, b⟩ := h; ⟨c, d, a, lab b⟩
theorem Known.stays (k : Stays Z u u') {n} (h : Known u.2.2 n) : Known u'.2.2 n ∧ knownPool X u'.2.2 n = knownPool X u.2.2 n := by
  obtain ⟨o, a⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨r, b⟩ := Option.ne_none_iff_exists'.1 h.2.1
  refine ⟨⟨by simp [k.orders _ _ a], by simp [k.name _ _ b], k.known h.2.2 ▸ h.2.2⟩, funext fun U => ?_⟩
  simp only [knownPool, a, b, k.orders _ _ a, k.name _ _ b, k.known h.2.2]
theorem PartLink.stays (k : Stays Z u u') (z y) (h : PartLink u.2.2 z y) :
    PartLink u'.2.2 z y ∧ ∀ v, partConv X u'.2.2 z v y = partConv X u.2.2 z v y := by
  rcases z with ⟨_ | i, rid⟩ <;> cases y <;> try exact h.elim
  · exact ⟨⟨k.name _ _ h.1, (h.2.stays (X := X) k).1⟩, fun v => by simp only [partConv, blindSum, (h.2.stays (X := X) k).2]⟩
  · exact ⟨⟨h.1, k.name _ _ h.2.1, (h.2.2.stays (X := X) k).1⟩, fun v => by simp only [partConv, kitSum, (h.2.2.stays (X := X) k).2]⟩

/-! ## Links are one to one -/
variable (h : Facts X s t)
include h
theorem Facts.same {j j' n} (a : digests s j n ≠ none) (b : digests s j' n ≠ none) : digests s j' n = digests s j n := by
  obtain ⟨g, a⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨g', b⟩ := Option.ne_none_iff_exists'.1 b
  rw [a, b, h.agree n g g' ⟨j, .inl a⟩ ⟨j', .inl b⟩]
theorem Facts.batch {j j' n n'} (a : digests s j n ≠ none) (e : digests s j n = digests s j' n') : n = n' := by
  obtain ⟨g, a⟩ := Option.ne_none_iff_exists'.1 a
  exact h.apart n n' g ⟨j, .inl a⟩ ⟨j', .inl (e ▸ a)⟩
theorem Facts.titled {l x x'} (a : Titled s l x) (b : Titled s l x') : x = x' := by
  obtain ⟨j, rfl, a, a', -⟩ := titled_iff.1 a
  obtain ⟨j', rfl, b, b', -⟩ := titled_iff.1 b
  exact title_congr l (h.same b a) fun q => h.same (b' q) (a' q)
theorem Facts.label {l l' x} (a : Titled s l x) (b : Titled s l' x) : l = l' := by
  obtain ⟨j, rfl, a, a'⟩ := a
  obtain ⟨j', e, -, b'⟩ := b
  have view {v v' : View} (e : { v with kit := (0, v.kit.2) } = { v' with kit := (0, v'.kit.2) }) (k : v.kit.1 = v'.kit.1) : v = v' := by
    cases v; cases v'
    simp only [View.mk.injEq, Prod.mk.injEq, true_and] at e ⊢
    exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, Prod.ext k e.2.2.2.2.1, e.2.2.2.2.2⟩
  cases l <;> cases l' <;> simp only [title, Prod.mk.injEq, Label.top.injEq, Label.stage.injEq, Label.open.injEq, Label.answer.injEq, reduceCtorEq,
    and_false, true_and] at e ⊢
  · exact ⟨Prod.ext (h.batch a e.1) e.2.1, e.2.2⟩
  · obtain ⟨e₁, e₂, e₃, rfl, e₅⟩ := e
    refine ⟨Prod.ext (h.batch a e₁) e₃, rfl, view e₅ ?_⟩
    dsimp only at a' b'
    split_ifs at a' b' e₂
    exacts [h.batch a' e₂, a'.trans b'.symm]
  · exact ⟨Prod.ext (h.batch a e.1) e.2.2.1, view e.2.2.2 (h.batch a' e.2.1)⟩
  · exact ⟨Prod.ext (h.batch a e.1) e.2.2.1, view e.2.2.2.1 (h.batch a' e.2.1), e.2.2.2.2⟩
theorem Facts.row_one (clean : ¬ Clash L log) (r a b) (ha : RowLink L s log r a) (hb : RowLink L s log r b) : a = b := by
  have lab {l l' c c' d} (a : Labelled L s log l c d) (b : Labelled L s log l' c' d) : l = l' := by
    obtain ⟨-, x, m, a, rfl⟩ := a
    obtain ⟨-, x', m', b, e⟩ := b
    obtain rfl : x = x' := by_contra fun q => clean ⟨x, m, x', m', q, e⟩
    exact h.label a b
  have hand {y r} (a : Sheeted s y r) : ∃ c g g' y', r = .hand c g g' y' := by obtain ⟨_, _, _, rfl, -⟩ := a; cases y <;> exact ⟨_, _, _, _, rfl⟩
  cases a <;> cases b <;> try first | exact ha.elim | exact hb.elim
  case pads.pads => obtain ⟨_, _, rfl, ha⟩ := ha; obtain ⟨_, _, e, hb⟩ := hb; cases (Sheet.round.inj e).2.2; rw [lab ha hb]
  case keys.keys => obtain ⟨_, _, rfl, ha⟩ := ha; obtain ⟨_, _, e, hb⟩ := hb; cases e; cases lab ha hb; rfl
  case hands.hands y y' =>
    obtain ⟨c, g, n, rfl, ⟨x, a, a'⟩, -, a''⟩ := ha
    obtain ⟨c', g', n', e, ⟨x', b, b'⟩, -, b''⟩ := hb
    cases y <;> cases y' <;> simp only [handSheet, Sheet.hand.injEq, Lot.kit.injEq, Lot.nonce.injEq, Prod.mk.injEq, reduceCtorEq, and_false, true_and] at e
    · cases a''; cases b''; rw [h.apart _ _ x a' (by cases a.symm.trans (e.2.1.trans b); exact b')]
    · cases a''; cases b''
      exact congrArg _ (congrArg _ (Prod.ext (h.apart _ _ x a' (by cases a.symm.trans (e.2.1.trans b); exact b')) e.2.2))
    · obtain ⟨z, d, d'⟩ := a''.2
      obtain ⟨z', f, f'⟩ := b''.2
      exact congrArg _ (congrArg _ (Prod.ext (h.apart _ _ z d' (by cases d.symm.trans (e.2.2.1.trans f); exact f')) e.2.2.2))
  all_goals first
    | (obtain ⟨_, _, rfl, -⟩ := ha; first | (obtain ⟨_, _, _, _, e⟩ := hand hb; cases e) | (obtain ⟨_, _, e, -⟩ := hb; cases e))
    | (obtain ⟨_, _, rfl, -⟩ := hb; obtain ⟨_, _, _, _, e⟩ := hand ha; cases e)
theorem Facts.row_one' (a b z) (ha : RowLink L s log a z) (hb : RowLink L s log b z) : a = b := by
  have lab {l c c' d d'} (a : Labelled L s log l c d) (b : Labelled L s log l c' d') : c = c' ∧ d = d' := by
    obtain ⟨⟨r, a₁, -, rfl⟩, x, -, a, rfl⟩ := a
    obtain ⟨⟨r', b₁, -, rfl⟩, x', -, b, rfl⟩ := b
    cases a₁.symm.trans b₁
    exact ⟨rfl, congrArg _ (h.titled a b)⟩
  cases z <;> try exact ha.elim
  · obtain ⟨_, _, rfl, ha⟩ := ha; obtain ⟨_, _, rfl, hb⟩ := hb; obtain ⟨rfl, rfl⟩ := lab ha hb; rfl
  · obtain ⟨c, g, n, rfl, ⟨x, a, a'⟩, ⟨q, a₁, rfl⟩, a''⟩ := ha
    obtain ⟨c', g', n', rfl, ⟨x', b, b'⟩, ⟨q', b₁, rfl⟩, b''⟩ := hb
    rename_i y
    obtain rfl : n = n' := by
      cases y
      exacts [a''.trans b''.symm, a''.trans b''.symm, Option.some.inj (a''.1.symm.trans b''.1)]
    cases a₁.symm.trans b₁
    cases h.agree _ _ _ a' b'
    cases y <;> simp only [handSheet, a, b]
    obtain ⟨z, d, d'⟩ := a''.2
    obtain ⟨z', f, f'⟩ := b''.2
    rw [d, f, h.agree _ _ _ d' f']
  · obtain ⟨_, _, rfl, ha⟩ := ha; obtain ⟨_, _, rfl, hb⟩ := hb; rw [(lab ha hb).2]
theorem Facts.part_one (r a b) (ha : PartLink t r a) (hb : PartLink t r b) : a = b := by
  rcases r with ⟨_ | i, rid⟩ <;> cases a <;> cases b <;> try first | exact ha.elim | exact hb.elim
  exacts [congrArg _ (h.names _ _ _ ha.1 hb.1), congrArg _ (Prod.ext (h.names _ _ _ ha.2.1 hb.2.1) (ha.1.trans hb.1.symm))]
omit h in
theorem part_one' (a b z) (ha : PartLink t a z) (hb : PartLink t b z) : a = b := by
  rcases a with ⟨_ | i, rid⟩ <;> rcases b with ⟨_ | i', rid'⟩ <;> cases z <;> try first | exact ha.elim | exact hb.elim
  · cases ha.1.symm.trans hb.1; rfl
  · cases ha.2.1.symm.trans hb.2.1; cases Fin.ext (ha.1.symm.trans hb.1); rfl

end MoulinCores.Run.First.Keyed
