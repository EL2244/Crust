import LargeTables.Proof.Wire.Ends.Loc
import LargeTables.Proof.Wire.Ends.Outcomes

/-! # Jobs stay as they are once their items are named -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinTables.Listing (at_attempt at_kit)
open LargeTables.Signer.Using (baseOf tossed Valid Bound mem_all)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {s s' : State R} {B : Rec R}

theorem only_ext {P : Item → Prop} {m m' : Mine R} (hk : m.key = m'.key) (h : ∀ y, P y → only (· = y) m = only (· = y) m') : only P m = only P m' := by
  have at' {y} (e : P y) {β} (f : Mine R → β) := congrArg f (h y e)
  simp only [only, Mine.mk.injEq]
  refine ⟨hk, funext fun a => ?_, funext fun a => ?_, funext fun a => ?_, funext fun a => ?_, funext fun a => ?_⟩ <;> split_ifs with e <;> try rfl
  · simpa [only] using at' e (·.attempt a)
  · simpa [only] using at' e (·.places a)
  · simpa [only] using at' e (·.kit a)
  · simpa [only] using at' e (·.lane a)
  · simpa [only] using at' e (·.coin a)
theorem only_key {y} {m m' : Mine R} (h : only (· = y) m = only (· = y) m') : m.key = m'.key := (congrArg Mine.key h :)
/-- A pass on one item leaves the points of all others. -/
theorem only_learn (m : Named R) {y} (hy : y ≠ m.item) (s V d c) (M : Mine R) : only (· = y) (m.learn C' s V d c M) = only (· = y) M := by
  cases m <;> simp only [Named.learn, only, Mine.mk.injEq, true_and, and_true] <;> simp only [Named.item] at hy
  · refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;> split_ifs with e <;> first | rfl | exact update_of_ne (by rintro rfl; exact hy e.symm) ..
  · refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;> split_ifs with e <;> first | rfl | exact update_of_ne (by rintro rfl; exact hy e.symm) ..
  · refine funext fun a => ?_; split_ifs with e <;> first | rfl | exact update_of_ne (by rintro rfl; exact hy e.symm) ..
theorem learn_key (m : Named R) (s V d c) (M : Mine R) : (m.learn C' s V d c M).key = M.key := by cases m <;> rfl
/-- On its own item a pass reads nothing of the earlier points but the key. -/
theorem only_learn_self (m : Named R) (s V d c) {M M' : Mine R} (h : M.key = M'.key) :
    only (· = m.item) (m.learn C' s V d c M) = only (· = m.item) (m.learn C' s V d c M') := by
  cases m with
  | attempt b | kit b =>
    simp only [Named.learn, only, Mine.mk.injEq, Named.item, h, true_and, reduceCtorEq, if_false, and_true]
    refine ⟨funext fun a => ?_, funext fun a => ?_⟩ <;> by_cases e : a = b <;> simp [e]
  | coin b =>
    simp only [Named.learn, only, Mine.mk.injEq, Named.item, h, true_and, reduceCtorEq, if_false]
    refine funext fun a => ?_; by_cases e : a = b <;> simp [e]

/-- What a move leaves of named items, drawn values and noises. -/
structure Frame (s s' : State R) : Prop where
  key : s.desk.book.key ≠ none → s'.desk.book.key = s.desk.book.key
  named : ∀ y, s.named y ≠ none → s'.named y = s.named y ∧ ∀ c, only (· = y) (s'.desk.mine c) = only (· = y) (s.desk.mine c)
  nonces : ∀ a, .attempt a ∈ s.desk.book.made → s'.vault.nonces a = s.vault.nonces a ∧ s'.vault.masks a = s.vault.masks a
  kits : ∀ κ, .kit κ ∈ s.desk.book.made → s'.vault.kits κ = s.vault.kits κ
  coins : ∀ n, .coin n ∈ s.desk.book.made → s'.vault.coins n = s.vault.coins n
  noise : ∀ a ∈ s.desk.book.committed, s'.noise a = s.noise a
  shifts : Grown s.desk.shifts s'.desk.shifts
theorem Frame.book (hk : s.desk.book.key ≠ none → s'.desk.book.key = s.desk.book.key) (h₁ : s'.named = s.named) (h₂ : s'.desk.mine = s.desk.mine)
    (h₃ : s'.vault = s.vault) (h₄ : ∀ a ∈ s.desk.book.committed, s'.noise a = s.noise a) (h₅ : Grown s.desk.shifts s'.desk.shifts) : Frame s s' :=
  ⟨hk, fun _ _ => ⟨by rw [h₁], fun _ => by rw [h₂]⟩, fun _ _ => by rw [h₃]; exact ⟨rfl, rfl⟩, fun _ _ => by rw [h₃], fun _ _ => by rw [h₃], h₄, h₅⟩

theorem Kept.of_named (h : Kept g C C' key s) {y} (e : s.named y ≠ none) : y ∈ s.desk.book.made ∧ s.shared ∧ s.desk.book.key ≠ none := by
  obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨-, -, a, b, c, -⟩ := h.named y m seen e
  exact ⟨b a, c, (h.shared c).1⟩
theorem Kept.called_named (h : Kept g C C' key s) {j v} (e : v ∈ s.desk.book.called j) : ∀ y ∈ v.list.all, s.named y ≠ none :=
  fun y hy => h.marks j y ((h.loc.called j v e).2.2.2.2.2.1 y hy)
theorem mem_all_at {l : Listing p} {i : ℕ} (h : i < l.positions.length) :
    Item.attempt (position (baseOf l) i).attempt ∈ l.all ∧ Item.kit (position (baseOf l) i).kit ∈ l.all := by
  have e : l.positions[i]? = some (position (baseOf l) i) := by rw [position, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]
  exact ⟨mem_all.2 (.inr ⟨i, at_attempt e⟩), mem_all.2 (.inr ⟨i, at_kit e⟩)⟩

section
variable (h : Kept g C C' key s) (f : Frame s s')
include h f
theorem Frame.masked {a κ} (ha : s.named (.attempt a) ≠ none) (hκ : s.named (.kit κ) ≠ none) (c) :
    (s'.values key).masked a κ c = (s.values key).masked a κ c := by
  have e₁ : (s'.values key).attempt a = (s.values key).attempt a ∧ (s'.values key).places a = (s.values key).places a := by
    simp only [State.values, (f.named _ ha).1]
    obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 ha
    have : cutNonces seen s'.vault.nonces = cutNonces seen s.vault.nonces :=
      funext fun b => if_ctx_congr Iff.rfl (fun hb => (f.nonces b ((h.named _ m seen e).2.2.2.1 hb)).1) fun _ => rfl
    rw [e]; cases m <;> simp only [this, and_self]
  have e₂ : (s'.values key).kit κ = (s.values key).kit κ ∧ (s'.values key).lane κ = (s.values key).lane κ := by
    simp only [State.values, (f.named _ hκ).1]
    obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 hκ
    have : cutKits seen s'.vault.kits = cutKits seen s.vault.kits :=
      funext fun b => if_ctx_congr Iff.rfl (fun hb => f.kits b ((h.named _ m seen e).2.2.2.1 hb)) fun _ => rfl
    rw [e]; cases m <;> simp only [this, and_self]
  simp only [Mine.masked, e₁.1, e₁.2, e₂.1, e₂.2]
  rfl
theorem Frame.listJob {l : Listing p} (hl : ∀ y ∈ l.all, s.named y ≠ none) : s'.listJob key l = s.listJob key l := by
  have coin := hl _ (mem_all.2 (.inl rfl))
  simp only [State.listJob, Job.mk.injEq, true_and]
  refine ⟨by simp only [Desk.matrix, f.key (h.of_named coin).2.2], funext fun c => only_ext (only_key ((f.named _ coin).2 c)) fun y hy => (f.named y (hl y hy)).2 c,
    f.coins _ (h.of_named coin).1, funext₂ fun i c => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl, funext₂ fun i b => propext (and_congr_right fun hi => ?_),
    funext₂ fun i c => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl⟩
  · exact f.masked h (hl _ (mem_all_at hi).1) (hl _ (mem_all_at hi).2) c
  · rw [f.kits _ (h.of_named (hl _ (mem_all_at hi).2)).1]
  · rw [(f.nonces _ (h.of_named (hl _ (mem_all_at hi).1)).1).2]
theorem Frame.commitJob {a} (ha : s.named (.attempt a) ≠ none) (y) : s'.commitJob y a = s.commitJob y a := by
  simp only [State.commitJob, Desk.matrix, f.key (h.of_named ha).2.2, (f.named _ ha).2, (f.nonces _ (h.of_named ha).1).2]
end

/-- The labels under which a party has sent name views of the book. -/
theorem Follows.sent (F : Follows g key s B) {l} (e : B.who l ≠ ∅) : ∃ j, j ∈ B.who l ∧ match l with
    | .commit a => (j, a) ∈ s.desk.committed | .list l => baseOf l ∈ s.desk.book.called j | .number v | .release v => v ∈ s.desk.book.called j := by
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 e
  refine ⟨j, hj, ?_⟩
  cases l with
  | commit a => exact (F.commits j a).1 hj
  | list l => exact (F.lists j l).1 hj
  | number v => exact ((F.numbers j v).1 hj).1
  | release v => exact ((F.releases j v).1 hj).1
/-- The jobs of the record, read on a later state. -/
theorem Follows.jobs_frame (F : Follows g key s B) (h : Kept g C C' key s) (f : Frame s s') (l) : ∀ y ∈ B.jobs l, match l with
    | .commit a => y = (s'.commitJob (s'.noise a) a, [])
    | .list l => y = (s'.listJob key l, [])
    | .number v | .release v => y.1 = s'.listJob key v.list ∧ ∀ t, v.toss = some t → Picked g key s'.desk.shifts v.list t y.2 := fun y hy => by
  obtain ⟨j, -, hj⟩ := F.sent (l := l) fun e => by rw [(F.jobs l).1.2 e] at hy; cases hy
  have := (F.jobs l).2 y hy
  cases l with
  | commit a =>
    obtain ⟨c, m⟩ := h.committed.1 j a hj
    simp only [f.noise a c, f.commitJob h (h.marks j _ m)]; exact this
  | list l => simp only [f.listJob h (h.called_named hj)]; exact this
  | number v | release v => exact ⟨(f.listJob h (h.called_named hj)).symm ▸ this.1, fun t e => (this.2 t e).grown f.shifts⟩
theorem Follows.bases_frame (F : Follows g key s B) (h : Kept g C C' key s) (f : Frame s s') (l) : ∀ J ∈ B.bases l, J = s'.listJob key l := fun J hJ => by
  obtain ⟨j, -, hj⟩ := F.sent (l := .list l) fun e => by rw [(F.bases l).1.2 e] at hJ; cases hJ
  rw [f.listJob h (h.called_named hj)]; exact (F.bases l).2 J hJ
/-- A move that sends nothing. -/
theorem Follows.frame (F : Follows g key s B) (h : Kept g C C' key s) (f : Frame s s') (hc : s'.desk.book.called = s.desk.book.called)
    (hm : s'.desk.committed = s.desk.committed) (hl : ∀ j n o, s'.desk.book.lists j n = some o → s.desk.book.lists j n = some o) : Follows g key s' B :=
  ⟨hm ▸ F.commits, hc ▸ F.lists, hc ▸ F.numbers, hc ▸ F.releases, fun j n => ⟨hc ▸ (F.last j n).1, fun o e => (F.last j n).2 o (hl j n o e)⟩,
    fun l => ⟨(F.jobs l).1, F.jobs_frame h f l⟩, fun l => ⟨(F.bases l).1, F.bases_frame h f l⟩, F.cleared⟩

/-- A move of the book alone keeps the state. -/
theorem Kept.book (h : Kept g C C' key s) {W : Desk R} (loc : Loc C (fun _ _ => True) W.book) (hk : W.book.key = s.desk.book.key) (hmine : W.mine = s.desk.mine)
    (hmade : W.book.made = s.desk.book.made) (hmark : ∀ j y, W.book.mark j y ≠ none ↔ s.desk.book.mark j y ≠ none)
    (hm : W.committed = s.desk.committed) (hm' : W.book.committed = s.desk.book.committed)
    (picks : (∀ j, ∀ v ∈ W.book.called j, ∀ t, v.toss = some t → ∃ chals, Picked g key W.shifts v.list t chals) ∧
      ∀ j n o t, W.book.lists j n = some o → o.view.toss = some t → Picked g key W.shifts o.view.list t o.chals) : Kept g C C' key (s.onDesk W) :=
  ⟨loc, by simpa only [State.onDesk, hk] using h.keyed, fun j y e => h.marks j y ((hmark j y).1 e), by simpa only [State.onDesk, hk, hmine] using h.shared,
    by simpa only [State.onDesk, hmade, hmine] using h.named, by simpa only [State.onDesk, hmade] using h.unmade,
    by simpa only [State.onDesk, hm, hm', hmark] using h.committed, picks⟩
theorem Kept.picks_fade (h : Kept g C C' key s) {W : Desk R} (hc : W.book.called = s.desk.book.called)
    (hl : ∀ j n o, W.book.lists j n = some o → s.desk.book.lists j n = some o) (gr : Grown s.desk.shifts W.shifts) :
    (∀ j, ∀ v ∈ W.book.called j, ∀ t, v.toss = some t → ∃ chals, Picked g key W.shifts v.list t chals) ∧
      ∀ j n o t, W.book.lists j n = some o → o.view.toss = some t → Picked g key W.shifts o.view.list t o.chals :=
  ⟨fun j v e t a => (h.picks.1 j v (hc ▸ e) t a).imp fun _ b => b.grown gr, fun j n o t e a => (h.picks.2 j n o t (hl j n o e) a).grown gr⟩
/-- Marks fade, and the table of H₊ grows. -/
theorem Inv.fades (h : Inv g C C' key s B) {W : Desk R} (f : Fades C (fun _ _ => True) s.desk.book W.book) (hk : W.book.key = s.desk.book.key)
    (hmine : W.mine = s.desk.mine) (hmade : W.book.made = s.desk.book.made) (hmark : ∀ j y, W.book.mark j y ≠ none → s.desk.book.mark j y ≠ none)
    (hm : W.committed = s.desk.committed) (hm' : W.book.committed = s.desk.book.committed) (gr : Grown s.desk.shifts W.shifts) :
    Inv g C C' key (s.onDesk W) B :=
  ⟨h.1.book (h.1.loc.fades f) hk hmine hmade (fun j y => ⟨hmark j y, f.kept j y⟩) hm hm' (h.1.picks_fade f.called (fun j n o e => (f.lists j n o e).1) gr),
    h.2.frame h.1 (.book (fun _ => hk) rfl hmine rfl (fun _ _ => rfl) gr) f.called hm fun j n o e => (f.lists j n o e).1⟩

end LargeTables.Wire.Ends
