import HelpersCores.Proof.Base
/-! # The invariant of the records of this form -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Block Name Hold View Request)
open NunatakCores.Plain (Widths Ask Seen Safe Inv truly chalOf)
variable {p : Profile} {Γ : Parties} {L : Locks} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {c : Cells Γ L} {s : Seen p} {V : Vault p}

theorem common_some {β : Type} {S : Finset Γ.Party} {f : Γ.Party → Option β} {v} (h : Book.common S f = some v) : ∀ l ∈ S, f l = some v := by
  unfold Book.common at h; split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
theorem common_none {β : Type} {S : Finset Γ.Party} {f : Γ.Party → Option β} (h : Book.common S f = none) : ¬ ∃ v, ∀ l ∈ S, f l = some v := by
  unfold Book.common at h; split_ifs at h with e
  exact e

variable (ω g key B s) in
/-- The facts on the new records. -/
structure Extra : Prop where
  quiet : B.opens = fun _ _ _ => none
  taken : ∀ l n, B.status l n = .passed → n ∈ B.passed
  passed : ∀ n ∈ B.passed, ∃ r, B.At n r ∧ B.On n r ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧ ∀ i < r.size, B.rounds (n, i) ≠ none
  replies : ∀ a j v, B.replies a j = some v → B.tops a j = some v.msg ∧ v.chal = chalOf g key.pub.pk v.msg v.top ∧
    ∀ x v', B.phase j a = some (x, v') → x = .before 0
  before : ∀ j a st v, B.phase j a = some (.before st, v) → B.replies a j = some v
  spent : ∀ a j, ∀ y ∈ B.spentFor a j, B.replies a j ≠ none ∧ B.Dead j y ∧ ∃ r, B.At a.1 r ∧ r.Names a.1 a.2 y
  shut : ∀ l n r y a, B.At n r → B.Pending l n → r.Has n y → y ∉ B.spentFor a l
  once : ∀ a a' j, ∀ y ∈ B.spentFor a j, y ∈ B.spentFor a' j → a = a'
  held : ∀ a j, ∀ y ∈ B.spentFor a j, y ∉ B.opened a → a ∉ B.bared → s.hold y = .held a
  opened : ∀ a, ∀ y ∈ B.opened a, ∃ r v, B.At a.1 r ∧ (∀ l ∈ Γ.honest r.crew, B.replies a l = some v) ∧ s.hold y = .read a v.chal
  third : ∀ a, ∀ j ∈ B.third a, ∃ r, B.At a.1 r ∧ a.2 < r.size ∧ ∀ y, r.Names a.1 a.2 y → y ∈ B.spentFor a j
  bared : ∀ a ∈ B.bared, ∃ r, B.At a.1 r ∧ (∀ l ∈ Γ.honest r.crew, B.replies a l ≠ none) ∧ ¬ ∃ v, ∀ l ∈ Γ.honest r.crew, B.replies a l = some v
  answered : ∀ a j, B.answers a j ≠ none → j ∈ B.third a
  answers : ∀ a j u, B.answers a j = some u → ∃ v κ, B.replies a j = some v ∧ B.rounds a = some κ ∧ κ.Test ω key.pub.2 v.chal (v.top, u.2, u.1)
variable (ω Q key B c s V) in
/-- A cover is bare only after true values that passed Test. -/
structure Ripe : Prop where
  cells : ∀ a j x γ, (c (a, j)).shut = some (some (x, x), γ) → Safe ω Q key (.release a) s V
  uncovered : ∀ a, ∀ j ∈ B.uncovered a, Safe ω Q key (.release a) s V
variable (ω Q g key B c s V) in
structure Whole : Prop where
  base : Inv ω Q g key B.toBook s V
  extra : Extra ω g key B s
  ripe : Ripe ω Q key B c s V

variable (B s) in
/-- A change of the book of `NunatakCores/Plain` and of the record that keeps the facts on the new records. -/
structure Keeps (B' : NunatakCores.Plain.Book p Γ) (s' : Seen p) : Prop where
  quiet : B'.opens = B.opens := by rfl
  «at» : ∀ n r, B.At n r → B'.At n r := by exact fun _ _ => id
  idle : ∀ l n, B.status l n ≠ .idle → B'.status l n ≠ .idle := by exact fun _ _ => id
  taken : ∀ l n, B'.status l n = .passed → B.status l n = .passed ∨ n ∈ B.passed := by exact fun _ _ => .inl
  spoiled : ∀ n ∈ B'.spoiled, n ∈ B.spoiled ∨ n ∉ B.passed := by exact fun _ => .inl
  made : ∀ y ∈ B.made, y ∈ B'.made := by exact fun _ => id
  rounds : ∀ a κ, B.rounds a = some κ → B'.rounds a = some κ := by exact fun _ _ => id
  tops : ∀ a j m, B.tops a j = some m → B'.tops a j = some m := by exact fun _ _ _ => id
  phase : ∀ j a x v, B'.phase j a = some (x, v) → B.phase j a = some (x, v) ∨ B.replies a j = none ∧ ∀ st, x ≠ .before st := by
    exact fun _ _ _ _ => .inl
  dead : ∀ a j, ∀ y ∈ B.spentFor a j, B.Dead j y → B'.Dead j y := by exact fun _ _ _ _ => id
  shut : ∀ l n r y a, B'.At n r → B'.Pending l n → r.Has n y → y ∉ B.spentFor a l
  held : ∀ a j, ∀ y ∈ B.spentFor a j, s.hold y = .held a → s'.hold y = .held a := by exact fun _ _ _ _ => id
  read : ∀ y a c, s.hold y = .read a c → s'.hold y = .read a c := by exact fun _ _ _ => id

theorem Extra.keeps (e : Extra ω g key B s) {B' s'} (k : Keeps B s B' s') : Extra ω g key { B with toBook := B' } s' where
  quiet := k.quiet.trans e.quiet
  taken l n h := (k.taken l n h).elim (e.taken l n) id
  passed n h := by
    obtain ⟨r, a, b, c, d, f⟩ := e.passed n h
    refine ⟨r, k.at n r a, fun j hj => k.idle j n (b j hj), fun z => (k.spoiled n z).elim c fun u => u h, fun y hy => k.made y (d y hy), fun i hi => ?_⟩
    obtain ⟨κ, z⟩ := Option.ne_none_iff_exists'.1 (f i hi)
    rw [show B'.rounds (n, i) = _ from k.rounds _ κ z]; nofun
  replies a j v h := by
    obtain ⟨x, y, z⟩ := e.replies a j v h
    exact ⟨k.tops a j _ x, y, fun x v' u => (k.phase j a x v' u).elim (z x v') fun u => absurd (u.1.symm.trans h) nofun⟩
  before j a st v h := (k.phase j a _ v h).elim (e.before j a st v) fun u => absurd rfl (u.2 st)
  spent a j y h := by
    obtain ⟨x, z, r, u, w⟩ := e.spent a j y h
    exact ⟨x, k.dead a j y h z, r, k.at _ r u, w⟩
  shut := k.shut
  once := e.once
  held a j y h x z := k.held a j y h (e.held a j y h x z)
  opened a y h := by
    obtain ⟨r, v, x, z, u⟩ := e.opened a y h
    exact ⟨r, v, k.at _ r x, z, k.read y a _ u⟩
  third a j h := by obtain ⟨r, x, z⟩ := e.third a j h; exact ⟨r, k.at _ r x, z⟩
  bared a h := by obtain ⟨r, x, z⟩ := e.bared a h; exact ⟨r, k.at _ r x, z⟩
  answered := e.answered
  answers a j u h := by obtain ⟨v, κ, x, z, w⟩ := e.answers a j u h; exact ⟨v, κ, x, k.rounds a κ z, w⟩
theorem Ripe.later (h : Ripe ω Q key B c s V) {B' : Book p Γ} {s' V'} (safe : ∀ a, Safe ω Q key (.release a) s V → Safe ω Q key (.release a) s' V')
    (e : B'.uncovered = B.uncovered := by rfl) : Ripe ω Q key B' c s' V' :=
  ⟨fun a j x γ u => safe a (h.cells a j x γ u), fun a j u => safe a (h.uncovered a j (e ▸ u))⟩
theorem Whole.keeps (i : Whole ω Q g key B c s V) {B' s' V'} (base : Inv ω Q g key B' s' V') (k : Keeps B s B' s')
    (safe : ∀ a, Safe ω Q key (.release a) s V → Safe ω Q key (.release a) s' V' := by exact fun _ => id) :
    Whole ω Q g key { B with toBook := B' } c s' V' := ⟨base, i.extra.keeps k, i.ripe.later safe⟩

namespace Whole
variable (i : Whole ω Q g key B c s V)
include i
theorem replied {a j} (h : B.replies a j ≠ none) : B.status j a.1 = .passed := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 h
  exact i.base.sound.tops a j (by rw [(i.extra.replies a j v e).1]; nofun)
/-- While no honest signer has taken a batch that goes on, nobody has spent its items. -/
theorem unspent (ok : Γ.Ok) {n r y} (hr : B.At n r) (hon : B.On n r) (np : ∀ l, B.status l n ≠ .passed) (hy : r.Has n y) (a j) :
    y ∉ B.spentFor a j := fun h =>
  have hj := i.base.sound.holder hr (hon _ (ok.hidden _)) hy (i.extra.spent a j y h).2.1.1
  i.extra.shut j n r y a hr (NunatakCores.Plain.Book.pending_of (hon j hj) (np j)) hy h
/-- An item that all honest signers have spent is used no more. -/
theorem loose (ok : Γ.Ok) {a r y} (hr : B.At a.1 r) (all : ∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l) : Loose B.toBook y := fun l => by
  obtain ⟨x, -, r', hr', names⟩ := i.extra.spent a _ y (all _ (ok.hidden _))
  cases hr.unique hr'
  have idle : B.status (Γ.hidden r.crew) a.1 ≠ .idle := by rw [i.replied x]; nofun
  have dead (e : B.kept l y ≠ none) := (i.extra.spent a l y (all l (i.base.sound.holder hr idle names.has (i.base.sound.kept l y e)))).2.1.2
  refine ⟨fun e => by simpa [e] using dead (by simp [e]), fun a' e => by simpa [e] using dead (by simp [e]), fun n r' u w z => ?_⟩
  have hl : l ∈ Γ.honest r.crew := i.base.sound.crew u w.ne_idle z hr idle names.has ▸ i.base.sound.honest u w.ne_idle
  exact i.extra.shut l n r' y a u w z (all l hl)
/-- All honest signers hold one reply, so the attempt is settled on its plan. -/
theorem agreed (ok : Γ.Ok) {a r v} (hr : B.At a.1 r) (hi : a.2 < r.size) (all : ∀ l ∈ Γ.honest r.crew, B.replies a l = some v) :
    (s.tries a).plan = r.plan a.1 a.2 ∧ (s.tries a).chal = some (chalOf g key.pub.pk v.msg (B.truth a).1) ∧ a ∉ B.bared := by
  have tops (l hl) := (i.extra.replies a l v (all l hl)).1
  refine ⟨i.base.plan hr (i.replied (by rw [all _ (ok.hidden _)]; nofun)) hi, ?_, fun z => ?_⟩
  · obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (i.base.linked.settles a r v.msg hr tops)
    obtain ⟨r', m, x1, x2, x3⟩ := i.base.linked.settled a c e
    cases hr.unique x1
    rw [e, x3, Option.some.inj ((x2 _ (ok.hidden _)).symm.trans (tops _ (ok.hidden _)))]
  · obtain ⟨r', x, -, u⟩ := i.extra.bared a z
    cases hr.unique x; exact u ⟨v, all⟩
/-- After step 4 on one digest all honest signers have spent each item. -/
theorem spentAll {a r y} (hr : B.At a.1 r) (hy : (r.plan a.1 a.2).Names y)
    (h : (∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l) ∨ Book.common (Γ.honest r.crew) (B.answers a) ≠ none) : ∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l :=
  h.elim id fun h l hl => by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨r', x, d, z⟩ := i.extra.third a l (i.extra.answered a l (by rw [common_some e l hl]; nofun))
    cases hr.unique x; exact z y ⟨d, hy⟩
end Whole
theorem Whole.start : Whole ω Q g key ({} : Book p Γ) (fun _ => ({} : Cell L)) {} {} := by
  refine ⟨.start, ?_, ?_⟩ <;> constructor <;> simp [NunatakCores.Plain.Book.At]
end HelpersCores
