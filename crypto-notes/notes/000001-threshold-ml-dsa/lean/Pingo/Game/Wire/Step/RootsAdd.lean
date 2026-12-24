import Pingo.Game.Wire.Support

/-! # Pingo: the calls of step 3 keep the invariant -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The calls of step 3, which no lookup reads. -/
def rootCall : Inner Γ → Prop | .coins _ | .kappa .. | .leaf .. => True | _ => False
/-- The state after such a call, with new secrets and digests of leaves. -/
def Mir.add (s : Mir Γ) (x : Inner Γ) (a : x.Ans) (att : Dig → Serial → Serial → Place Γ → Option (Secret Γ))
    (leaf : Dig → Serial → Serial → Place Γ → Dig) : Mir Γ :=
  ⟨{ s.book with leaf := leaf }, ⟨x, a⟩ :: s.ledger, s.foul, { s.truth with att := att }⟩

namespace rootCall
variable {x : Inner Γ} {a : x.Ans} {l : Ledger Γ} (E : rootCall x)
include E
theorem layout : Ledger.layout (⟨x, a⟩ :: l) = l.layout := by cases x <;> first | rfl | cases E
theorem place : Ledger.place (⟨x, a⟩ :: l) = l.place := by cases x <;> first | rfl | cases E
theorem listed : Ledger.listed (⟨x, a⟩ :: l) = l.listed := by cases x <;> first | rfl | cases E
theorem scene : Ledger.scene (⟨x, a⟩ :: l) = l.scene := by cases x <;> first | rfl | cases E
theorem twist : Ledger.twist (⟨x, a⟩ :: l) = l.twist := by cases x <;> first | rfl | cases E
theorem scored : Ledger.scored (⟨x, a⟩ :: l) = l.scored := by cases x <;> first | rfl | cases E
theorem tossed : Ledger.tossed (⟨x, a⟩ :: l) = l.tossed := by cases x <;> first | rfl | cases E
theorem proved : Ledger.proved (⟨x, a⟩ :: l) = l.proved := by cases x <;> first | rfl | cases E
theorem weighed : Ledger.weighed (⟨x, a⟩ :: l) = l.weighed := by cases x <;> first | rfl | cases E
theorem folded : Ledger.folded (⟨x, a⟩ :: l) = l.folded := by cases x <;> first | rfl | cases E
theorem has (y : Inner Γ) (hy : ¬ rootCall y) : Ledger.Has (⟨x, a⟩ :: l) y ↔ l.Has y :=
  Ledger.has_cons.trans (or_iff_right fun e => hy (e ▸ E))
theorem others : (∀ c j, Ledger.Has (⟨x, a⟩ :: l) (.point c j) ↔ l.Has (.point c j)) ∧
    (∀ c j y, Ledger.Has (⟨x, a⟩ :: l) (.opens c j y) ↔ l.Has (.opens c j y)) ∧
    (∀ c b j, Ledger.Has (⟨x, a⟩ :: l) (.commit c b j) ↔ l.Has (.commit c b j)) ∧
    (∀ c j, Ledger.Has (⟨x, a⟩ :: l) (.bind c j) ↔ l.Has (.bind c j)) ∧
    (∀ c j i, Ledger.Has (⟨x, a⟩ :: l) (.gate c j i) ↔ l.Has (.gate c j i)) ∧
    (∀ c j y, Ledger.Has (⟨x, a⟩ :: l) (.reply c j y) ↔ l.Has (.reply c j y)) ∧
    (∀ c j, Ledger.Has (⟨x, a⟩ :: l) (.respond c j) ↔ l.Has (.respond c j)) ∧
    (∀ c j p, Ledger.Has (⟨x, a⟩ :: l) (.part c j p) ↔ l.Has (.part c j p)) ∧
    (∀ c k j, Ledger.Has (⟨x, a⟩ :: l) (.prove c k j) ↔ l.Has (.prove c k j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact E.has _ id
theorem about (y) : Ledger.about (⟨x, a⟩ :: l) y = Ledger.about l y := by
  cases y <;> simp only [Ledger.about, E.listed, E.place, E.scene]
theorem opened (p b j) : Ledger.Opened (⟨x, a⟩ :: l) p b j ↔ l.Opened p b j := by
  simp only [Ledger.Opened, E.place, E.others]
theorem isTossed {C} (lst) : Ledger.Tossed C (⟨x, a⟩ :: l) lst ↔ l.Tossed C lst := by
  simp only [Ledger.Tossed, E.listed, E.layout, E.others]
end rootCall

section Add
variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}
  {x : Inner Γ} {a : x.Ans} {att : Dig → Serial → Serial → Place Γ → Option (Secret Γ)} {leaf : Dig → Serial → Serial → Place Γ → Dig}
theorem kappa_kept {T pick} {l : Ledger Γ} (ok : l.Allows C T pick x) {p n j κ} (e : l.got (.kappa p n j) = some κ) :
    Ledger.got (⟨x, a⟩ :: l) (.kappa p n j) = some κ := by
  rw [Ledger.got_skip, e]
  rintro rfl; exact ok.1 (.of_mem (Ledger.got_mem e))
/-- The answer is the true value of the coins, if the call asks for them. -/
def TrueCoins (s : Mir Γ) (x : Inner Γ) (a : x.Ans) : Prop := ∀ pid d, (⟨x, a⟩ : Σ x : Inner Γ, x.Ans) = ⟨.coins pid, d⟩ →
  ∃ Y ∈ s.ledger.layout pid, d = Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y
theorem coins_kept (N : Names g C key s L h) (t : TrueCoins s x a) {p d} (e : s.ledger.got (.coins p) = some d) :
    Ledger.got (⟨x, a⟩ :: s.ledger) (.coins p) = some d := by
  by_cases c : .coins p = x
  · subst c
    obtain ⟨Y, hY, rfl⟩ := N.coins p d (Ledger.got_mem e)
    obtain ⟨Z, hZ, rfl⟩ := t p a rfl
    cases (Option.mem_def.1 hY).symm.trans hZ
    exact Ledger.got_hit
  · rw [Ledger.got_skip c, e]
variable (E : rootCall x)
include E
theorem own_add (ok : s.ledger.Allows C s.truth.tapes s.truth.pick x) {p b ct k j y} (o : s.ledger.Own p b ct k j y) :
    Ledger.Own (⟨x, a⟩ :: s.ledger) p b ct k j y := by
  simp only [Ledger.Own, E.twist, E.scored, E.proved, E.weighed, E.folded] at o ⊢
  exact ⟨o.1, kappa_kept ok o.2.1, o.2.2⟩
theorem names_add (N : Names g C key s L h) (ok : s.ledger.Allows C s.truth.tapes s.truth.pick x)
    (own : ∀ y ∈ Ledger.about s.ledger x, h.owner y.1 y.2 ≠ none) (t : TrueCoins s x a)
    (kept : ∀ p b k j, ∀ u ∈ s.truth.att p b k j, u ∈ att p b k j) : Names g C key (s.add x a att leaf) L h where
  clean := N.clean
  started := by simp only [Mir.add, E.layout]; exact N.started
  layout := by simp only [Mir.add, E.layout]; exact N.layout
  owner := by simp only [Mir.add, E.layout]; exact N.owner
  about e he y hy := by
    rcases List.mem_cons.1 he with rfl | he
    · exact own y (E.about _ ▸ hy)
    · exact N.about e he y (E.about _ ▸ hy)
  passed := by simp only [Mir.add, E.layout]; exact N.passed
  coins p d e := by
    simp only [Mir.add, E.layout]
    rcases List.mem_cons.1 e with e | e
    · exact t p d e.symm
    · exact N.coins p d e
  held p j y e := coins_kept N t (N.held p j y e)
  listed := by simp only [Mir.add, E.layout, E.listed]; exact N.listed
  point := by simp only [Mir.add, E.layout, E.listed, E.others]; exact N.point
  ready := by simp only [Mir.add, E.layout, E.listed, E.others]; exact N.ready
  late := by simp only [Mir.add, E.layout]; exact N.late
  live := by simp only [Mir.add, E.layout, E.listed, E.tossed, E.others]; exact N.live
  tossed := by simp only [Mir.add, E.layout, E.tossed]; exact N.tossed
  quiet := by simp only [Mir.add, E.others]; exact N.quiet
  content := by simp only [Mir.add, E.place]; exact N.content
  bound := by simp only [Mir.add, E.place, E.others]; exact N.bound
  gated := by simp only [Mir.add, E.others]; exact N.gated
  replied := by simp only [Mir.add, E.place, E.others]; exact N.replied
  opened := by simp only [Mir.add, E.place, E.others]; exact N.opened
  closed := by simp only [Mir.add, E.place, E.others]; exact N.closed
  picks := by simp only [Mir.add, E.place, E.others]; exact N.picks
  msgs := N.msgs
  scored := by simp only [Mir.add, E.place, E.layout, E.scored]; exact N.scored
  viewed vw := by
    simp only [Mir.add, E.place, E.scene]
    refine ⟨(N.viewed vw).1, fun z hz => ?_⟩
    obtain ⟨y, hy, v, tr, m, a1, a2, a3, a4, a5, a6, ⟨d, hd, w⟩, r⟩ := (N.viewed vw).2 z hz
    exact ⟨y, hy, v, tr, m, a1, a2, a3, a4, a5, a6, ⟨d, coins_kept N t hd, w⟩, r⟩
  respond vw j e := by
    simp only [Mir.add, E.place, E.scene, E.others] at e ⊢
    obtain ⟨z, hz, y, hy, p, e, o⟩ := N.respond vw j e
    exact ⟨z, hz, y, hy, p, e, own_add E ok o⟩
  part := by simp only [Mir.add, E.place, E.scene, E.others]; exact N.part
  lawful e l he := by
    rcases List.suffix_cons_iff.1 he with e' | e'
    · cases e'; exact ⟨_, ok⟩
    · exact N.lawful e l e'
  vals ct j k y e z hz := by
    simp only [Mir.add, E.place, E.proved] at e hz ⊢
    obtain ⟨u, hu, r⟩ := N.vals ct j k y e z hz
    exact ⟨u, kept _ _ _ _ u hu, r⟩
theorem shut_add (S : Shut C s) : Shut C (s.add x a att leaf) := by
  intro ct j; simp only [Mir.add, E.place]; exact S ct j
theorem block_add (kept : ∀ p b k j, s.ledger.Has (.leaf p b k j) → leaf p b k j = s.book.leaf p b k j) {Z j p tr b u}
    (B : BlockOk g s L Z j p tr b u) : BlockOk g (s.add x a att leaf) L Z j p tr b u := by
  have V {y} (v : Leaves s Z j p b y) : Leaves (s.add x a att leaf) Z j p b y :=
    ⟨v.1, fun k hk => ⟨(v.2 k hk).1.cons, (v.2 k hk).2.trans (kept _ _ _ _ (v.2 k hk).1).symm⟩⟩
  cases u <;> first | refine ⟨V B.1, ?_⟩ | skip
  all_goals simp only [BlockOk, Unbound, Twisted, Bound, Mute, Mir.add, E.place, E.scene, E.twist, E.scored, E.proved,
    E.weighed, E.folded, E.others] at B ⊢
  all_goals first | exact B.2 | exact B
theorem stage_add (ok : s.ledger.Allows C s.truth.tapes s.truth.pick x)
    (kept : ∀ p b k j, s.ledger.Has (.leaf p b k j) → leaf p b k j = s.book.leaf p b k j) {n Z j u}
    (off : ∀ p, u = .started p → Ledger.about s.ledger x ≠ some (p, j)) (S : StageOk g s L h n Z j u) :
    StageOk g (s.add x a att leaf) L h n Z j u := by
  have K {p j m} (k : Kappas s p j m) : Kappas (s.add x a att leaf) p j m := fun n κ e => kappa_kept ok (k n κ e)
  have Y {p} (e : s.ledger.layout p = some Z) : (s.add x a att leaf).ledger.layout p = some Z := (congrFun E.layout p).trans e
  cases u with
  | named x => exact S
  | ended => trivial
  | started p =>
    obtain ⟨a, b, c, d, e⟩ := S
    refine ⟨a, Y b, c, d, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact fun c => off p rfl (E.about _ ▸ c)
    · exact fun c => e y hy (E.about _ ▸ c)
  | rooted x own =>
    obtain ⟨a, b, c, d, e, f, r⟩ := S
    exact ⟨a, Y b, c, d, K e, by simpa only [Mir.add, E.listed, E.others] using f,
      fun b hb => ⟨block_add E kept (r b hb).1, (r b hb).2⟩⟩
  | tossed x m lst y =>
    obtain ⟨a, b, c, d, e, f, f1, f2, f3, f4, r⟩ := S
    exact ⟨a, Y b, c, d, K e, f, f1, (congrFun E.listed lst).trans f2, f3.cons, f4, fun b hb => ⟨block_add E kept (r b hb).1, (r b hb).2⟩⟩
  | ready x m tr =>
    obtain ⟨a, b, c, d, e, f, f1, r⟩ := S
    exact ⟨a, Y b, c, d, K e, f, f1, fun b hb => block_add E kept (r b hb)⟩
theorem released_add (vw p) : (s.add x a att leaf).Released C vw p ↔ s.Released C vw p := by
  simp only [Mir.Released, Mir.add, E.scene, E.place, E.others]
theorem waits_add (y) : (s.add x a att leaf).Waits C y ↔ s.Waits C y := by
  cases y <;> simp only [Mir.Waits, released_add E]
  simp only [Mir.add, E.scene, E.place]
theorem hit_add (y) (hy : ∀ p b k i salt v, y = .digest (.leaf p b k i salt v) → att p b k = s.truth.att p b k) :
    (s.add x a att leaf).Hit C y ↔ s.Hit C y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Hit, released_add E] <;>
    simp only [Mir.add, E.scene, E.place, E.proved, E.opened, E.layout, E.listed, E.isTossed, E.others]
  rw [hy _ _ _ _ _ _ rfl]
theorem made_add {y} (m : s.Made y) : (s.add x a att leaf).Made y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp only [Mir.Made] at m ⊢ <;>
    simp only [Mir.add, E.scene, E.place, E.listed, E.layout] <;>
    first | exact m | (obtain ⟨Z, hZ, j, r, r'⟩ := m; exact ⟨Z, hZ, j, r, r'.cons⟩)
/-- A call that makes no secret keeps the tables. -/
theorem tabs_add (T : Tabs g C key s L) (plain : ∀ p b k j, x ≠ .leaf p b k j) :
    Tabs g C key (s.add x a s.truth.att s.book.leaf) L := by
  have H y : (s.add x a s.truth.att s.book.leaf).Hit C y ↔ s.Hit C y := hit_add E y fun _ _ _ _ _ _ _ => rfl
  exact {
    mints := T.mints
    hashes := T.hashes
    once := T.once
    table := T.table
    covered z a e := by simp only [H, waits_add E]; exact T.covered z a e
    missed y e := T.missed y ((H y).1 e)
    calls y e := (T.calls y e).imp_right (made_add E)
    att p b k j := (T.att p b k j).trans (Ledger.has_cons.trans (or_iff_right (plain p b k j).symm)).symm
    leaf := by simp only [Mir.add, E.layout]; exact T.leaf
    leafOnly := by simp only [H]; simp only [Mir.add, E.layout]; exact T.leafOnly
    cm := by simp only [Mir.add, E.layout, E.others]; exact T.cm
    pad := by simp only [Mir.add, E.layout, E.twist]; exact T.pad
    padOnly := by simp only [H]; simp only [Mir.add, E.layout, E.twist]; exact T.padOnly
    cover := by simp only [Mir.add, E.place]; exact T.cover
    gate := by simp only [Mir.add, E.others]; exact T.gate
    coverOnly := by simp only [H]; simp only [Mir.add, E.place]; exact T.coverOnly
    lock := by simp only [Mir.add, E.place, E.scene, E.others]; exact T.lock
    lockOnly := by simp only [H]; simp only [Mir.add, E.place, E.scene]; exact T.lockOnly
    turnOnly := by simp only [H]; exact T.turnOnly }
end Add
end Pingo.Game
