import MoulinTables.Proof.Engine.Opened.Plan
import MoulinTables.Proof.Engine.Opened.NearTools
import Common.Tools.Prog

/-! # The good states of the binder -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Near
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

variable (G) in
/-- The entries of the table of known streams that were laid out. -/
abbrev Shown := G.Dg × G.Sets → Option G.Stream
/-- The places of the pages of a cell under the keys. -/
def place (c : Cell S P) (κ : Fin (S.reach (.inl (.seed c.2.2.1 c.2.2.2))).keys → G.Dg)
    (x : Σ k, Fin ((S.reach (.inl (.seed c.2.2.1 c.2.2.2))).count k)) : G.Dg × Y.No := (κ x.1, (S.reach (.inl (.seed c.2.2.1 c.2.2.2))).number x.1 x.2)
/-- The notes after a stream is laid out. -/
def laid (n : Notes S P) (c : Cell S P) (κ : Fin (S.reach (.inl (.seed c.2.2.1 c.2.2.2))).keys → G.Dg) (w : S.long.Ans c.label) : Notes S P :=
  { n with fn := update n.fn c (some (κ, w.2)), book := overlay (place c κ) (fun x => w.1 x.1 x.2) n.book }
theorem lay_open {Q : Type} {R : Q → Type} {n : Notes S P} {c : Cell S P} {p} (hp : n.noted c.2.2.1 = some p) (o : n.Open c) (v) :
    (n.lay c v : Prog Q R _) = sample (unif _) >>= fun κ => sample (given (unif (S.long.Ans c.label))
      fun w => (S.read p (.seed c.2.2.1 c.2.2.2) w).1 = v) >>= fun w => pure (laid n c κ w) := by
  simp only [Notes.lay, hp, if_pos o]
  refine congrArg _ (funext fun κ => congrArg _ (funext fun w => congrArg pure ?_))
  unfold laid overlay
  congr!
theorem lay_shut {Q : Type} {R : Q → Type} {n : Notes S P} {c : Cell S P} (o : ¬ n.Open c) (v) : (n.lay c v : Prog Q R _) = pure n := by
  simp only [Notes.lay, if_neg o]; split <;> rfl
/-- The cell and its pages hold the stream. -/
def Holds (n : Notes S P) (c : Cell S P) (w : S.long.Ans c.label) : Prop :=
  ∃ κ, n.fn c = some (κ, w.2) ∧ ∀ x, n.book (place c κ x) = some (w.1 x.1 x.2)

section Reads
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
theorem serve_each {m : ℕ} {β : Type} {f : Fin m → Prog Q R β} {v : Fin m → β} (e : ∀ i, (f i).serve h s = pure (v i, s)) :
    (each m f).serve h s = pure (v, s) := by
  induction m with
  | zero => exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Subsingleton.elim _ _)
  | succ m ih => simp only [each, serve_seq, e, pure_bind, ih (fun i => e i.succ), serve_pure]; exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Fin.cons_self_tail v)
theorem serve_every {m : ℕ} {β : Fin m → Type} {f : (i : Fin m) → Prog Q R (β i)} {v : (i : Fin m) → β i} (e : ∀ i, (f i).serve h s = pure (v i, s)) :
    (Keyed.every m f).serve h s = pure (v, s) := by
  induction m with
  | zero => exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Subsingleton.elim _ _)
  | succ m ih => simp only [Keyed.every, serve_seq, e, pure_bind, ih (fun i => e i.succ), serve_pure]; exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Fin.cons_self_tail v)
end Reads
theorem cell_some {Q : Type} {R : Q → Type} {n : Notes S P} {c : Cell S P} {a} (h : n.fn c = some a) : (n.cell c : Prog Q R _) = pure (a, n) := by
  simp only [Notes.cell, Keyed.fetch, h]; rfl
theorem cell_none {Q : Type} {R : Q → Type} {n : Notes S P} {c : Cell S P} (h : n.fn c = none) :
    (n.cell c : Prog Q R _) = sample (unif _) >>= fun a => pure (a, { n with fn := update n.fn c (some a) }) := by
  simp only [Notes.cell, Keyed.fetch, h]; rfl
theorem leaf_some {Q : Type} {R : Q → Type} {n : Notes S P} {y a} (h : n.book y = some a) : (n.leaf y : Prog Q R _) = pure (a, n) := by
  simp only [Notes.leaf, Keyed.fetch, h]; rfl
theorem leaf_none {Q : Type} {R : Q → Type} {n : Notes S P} {y} (h : n.book y = none) :
    (n.leaf y : Prog Q R _) = sample (unif _) >>= fun a => pure (a, { n with book := update n.book y (some a) }) := by
  simp only [Notes.leaf, Keyed.fetch, h]
  refine congrArg (Prog.draw _) (funext fun a => congrArg Prog.ret ?_)
  dsimp only
  congr!
theorem Holds.stream {Q : Type} {R : Q → Type} {n : Notes S P} {c : Cell S P} {w} (h : Holds n c w) : (n.stream c : Prog Q R _) = pure (w, n) := by
  obtain ⟨κ, a, b⟩ := h
  rw [Notes.stream, cell_some a, pure_bind]
  refine (serve_map _ (Y.pages _ κ) (fun x => (x, w.2)) n).trans ?_
  rw [Hashing.pages, serve_every (v := w.1) fun k => serve_each fun j => (serve_call ..).trans (leaf_some (b ⟨k, j⟩))]
  rfl
theorem Holds.read {n : Notes S P} {c : Cell S P} {w} (h : Holds n c w) (f τ) :
    S.lengthened (fill n.book τ) c.label (fill n.fn f c) = w := by
  obtain ⟨κ, a, b⟩ := h
  rw [fill_some a]
  exact Prod.ext (funext fun k => funext fun j => fill_some (b ⟨k, j⟩) τ) rfl

/-- The name was given for a request of the program that holds a salt which was drawn. -/
def Live (X : G.Profile) (H : Tab (Hash.Ans G)) (m : Memo G) (rid : G.Dg) (p : G.Program) : Prop :=
  ∃ x y i, H (.name x) = some rid ∧ X.parse x = some y ∧ y.prog = p ∧ (i, y.salt i) ∈ m.salts
/-- No bad event has come, and at most `u` digests are in use. -/
structure Good (X : G.Profile) (n : Notes S P) (H : Tab (Hash.Ans G)) (T : Shown G) (m : Memo G) (u : ℕ) : Prop where
  admitted : m.admitted ↔ n.keys.isSome
  salted : ∀ a ∈ m.salts, m.admitted ∧ n.salted
  names : ∀ a ∈ m.names, H (.name a.1) = some a.2
  noted : ∀ x rid, H (.name x) = some rid → n.noted rid = (X.parse x).map (·.prog)
  parsed : ∀ rid p, n.noted rid = some p → ∃ x y, X.parse x = some y ∧ y.prog = p
  shown : ∀ rid U, T (rid, U) ≠ none → ∃ k, n.keys = some k ∧ n.fn (k.1, k.2 U, rid, U) ≠ none
  live : ∀ rid p, Live X H m rid p → ∀ k, n.keys = some k → ∀ U, U ≠ G.plus → n.fn (k.1, k.2 U, rid, U) = none ∨
    ∃ w, Holds n (k.1, k.2 U, rid, U) w ∧ T (rid, U) = some (S.read p (.seed rid U) w).1
  inputs : ∃ N : Finset G.Name, #N ≤ u ∧ ∀ x, H (.name x) ≠ none → x ∈ N
  used : ∃ C : Finset G.Dg, #C ≤ u ∧ (∀ x rid, H (.name x) = some rid → rid ∈ C) ∧ ∀ c, n.fn c ≠ none → c.2.2.1 ∈ C
  keys : ∃ K : Finset G.Dg, #K ≤ u ∧ ∀ y, n.book y ≠ none → y.1 ∈ K

namespace Good
variable {X : G.Profile} {n : Notes S P} {H : Tab (Hash.Ans G)} {T : Shown G} {m : Memo G} {u u' : ℕ} (g : Good X n H T m u)
include g
theorem mono (h : u ≤ u') : Good X n H T m u' :=
  { g with
    inputs := g.inputs.imp fun _ a => ⟨a.1.trans h, a.2⟩, used := g.used.imp fun _ a => ⟨a.1.trans h, a.2⟩
    keys := g.keys.imp fun _ a => ⟨a.1.trans h, a.2⟩ }
/-- A call of the hash beside names. -/
theorem other {H' : Tab (Hash.Ans G)} (e : ∀ x, H' (.name x) = H (.name x)) : Good X n H' T m u :=
  { g with
    names := fun a h => (e _).trans (g.names a h), noted := fun x rid h => g.noted x rid ((e x).symm.trans h)
    live := fun rid p ⟨x, y, i, h⟩ => g.live rid p ⟨x, y, i, (e x).symm.trans h.1, h.2⟩
    inputs := g.inputs.imp fun _ a => ⟨a.1, fun x h => a.2 x (e x ▸ h)⟩
    used := g.used.imp fun _ a => ⟨a.1, fun x rid h => a.2.1 x rid ((e x).symm.trans h), a.2.2⟩ }
/-- A name that was given before. -/
theorem again {x rid} (h : H (.name x) = some rid) : { n with noted := update n.noted rid ((X.parse x).map (·.prog)) } = n ∧
    Good X n H T (m.after (S := S) (P := P) (.hash (.name x)) rid) u :=
  ⟨by rw [← g.noted x rid h, update_eq_self], { g with
    names := by
      rintro a (rfl | ha)
      exacts [h, g.names a ha] }⟩
/-- A new name. -/
theorem name {x rid} (h : H (.name x) = none) (new : (∀ x', H (.name x') ≠ some rid) ∧ ∀ c, n.fn c ≠ none → c.2.2.1 ≠ rid) :
    Good X { n with noted := update n.noted rid ((X.parse x).map (·.prog)) } (update H (.name x) (some rid)) T
      (m.after (S := S) (P := P) (.hash (.name x)) rid) (u + 1) := by
  have cases' {x' r} (e : update H (.name x) (some rid) (.name x') = some r) : x' = x ∧ r = rid ∨ H (.name x') = some r ∧ r ≠ rid := by
    by_cases d : x' = x
    · subst d; rw [update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · rw [update_of_ne (fun c => d (by cases c; rfl))] at e; exact .inr ⟨e, fun c => new.1 x' (c ▸ e)⟩
  have keep {x' r} (e : H (.name x') = some r) : update H (.name x) (some rid) (.name x') = some r := by
    rw [update_of_ne (fun c => by cases c; rw [h] at e; cases e), e]
  refine { g with names := ?_, noted := ?_, parsed := ?_, live := ?_, inputs := ?_, used := ?_, keys := g.keys.imp fun _ a => ⟨a.1.trans (Nat.le_succ _), a.2⟩ }
  · rintro a (rfl | ha)
    exacts [update_self .., keep (g.names a ha)]
  · intro x' r e
    rcases cases' e with ⟨rfl, rfl⟩ | ⟨e, d⟩
    exacts [update_self (f := n.noted) .., (update_of_ne (f := n.noted) d _).trans (g.noted x' r e)]
  · intro r p e
    by_cases d : r = rid
    · subst d
      obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 ((update_self (f := n.noted) r _).symm.trans e)
      exact ⟨x, y, a, b⟩
    · exact g.parsed r p ((update_of_ne (f := n.noted) d _).symm.trans e)
  · rintro r p ⟨x', y, i, e, l⟩ k hk U hU
    rcases cases' e with ⟨rfl, rfl⟩ | ⟨e, -⟩
    exacts [.inl (by_contra fun c => new.2 _ c rfl), g.live r p ⟨x', y, i, e, l⟩ k hk U hU]
  · obtain ⟨N, a, b⟩ := g.inputs
    refine ⟨insert x N, (card_insert_le ..).trans (Nat.succ_le_succ a), fun x' e => ?_⟩
    by_cases d : x' = x
    · exact d ▸ mem_insert_self ..
    · exact mem_insert_of_mem (b x' (by rwa [update_of_ne (fun c => d (by cases c; rfl))] at e))
  · obtain ⟨C, a, b, c⟩ := g.used
    refine ⟨insert rid C, (card_insert_le ..).trans (Nat.succ_le_succ a), fun x' r e => ?_, fun y e => mem_insert_of_mem (c y e)⟩
    rcases cases' e with ⟨-, rfl⟩ | ⟨e, -⟩
    exacts [mem_insert_self .., mem_insert_of_mem (b x' r e)]
/-- A new salt. -/
theorem salt {i a} (h : m.admitted) (new : ∀ x y, H (.name x) ≠ none → X.parse x = some y → y.salt i ≠ a) :
    Good X { n with salted := True } H T (m.after (S := S) (P := P) (.salt i) a) u :=
  { g with
    salted := fun _ _ => ⟨h, trivial⟩
    live := by
      rintro r p ⟨x, y, j, e, l, l', (c | c)⟩
      · cases c; exact absurd rfl (new x y (by rw [e]; nofun) l)
      · exact g.live r p ⟨x, y, j, e, l, l', c⟩ }
/-- The admission. -/
theorem admit {x κ} (h : ¬ m.admitted) : Good X { n with keys := some (x, κ) } H T (m.after (S := S) (P := P) (.admit x κ) ()) u :=
  { g with
    admitted := ⟨fun _ => rfl, fun _ => trivial⟩
    salted := fun a ha => (h (g.salted a ha).1).elim
    shown := fun rid U e => let ⟨_, a, _⟩ := g.shown rid U e; (h (g.admitted.2 (by rw [a]; rfl))).elim
    live := fun _ _ ⟨_, _, _, _, _, _, c⟩ => (h (g.salted _ c).1).elim }
/-- A new page. -/
theorem page {y a} (h : n.book y = none) : Good X { n with book := update n.book y (some a) } H T m (u + 1) :=
  { g.mono (Nat.le_succ u) with
    live := fun rid p l k hk U hU => (g.live rid p l k hk U hU).imp id fun ⟨w, ⟨κ, a, b⟩, c⟩ =>
      ⟨w, ⟨κ, a, fun x => (update_of_ne (fun d => by have := b x; rw [d, h] at this; cases this) ..).trans (b x)⟩, c⟩
    keys := by
      obtain ⟨K, a, b⟩ := g.keys
      refine ⟨insert y.1 K, (card_insert_le ..).trans (Nat.succ_le_succ a), fun y' e => ?_⟩
      by_cases d : y' = y
      · exact d ▸ mem_insert_self ..
      · exact mem_insert_of_mem (b y' fun z => e ((update_of_ne d _ n.book).trans z)) }
omit g in
theorem filled {c c' : Cell S P} {a} (e : n.fn c' ≠ none) : update n.fn c (some a) c' ≠ none := by
  by_cases d : c' = c
  · subst d; rw [update_self]; nofun
  · rwa [update_of_ne d]
/-- A new answer that is not laid out. -/
theorem seed {c : Cell S P} {a} (h : n.fn c = none) (no : ¬ (n.salted ∧ (n.noted c.2.2.1).isSome ∧ n.Open c)) :
    Good X { n with fn := update n.fn c (some a) } H T m (u + 1) :=
  { g.mono (Nat.le_succ u) with
    shown := fun rid U e => (g.shown rid U e).imp fun _ a => ⟨a.1, filled a.2⟩
    live := fun rid p l k hk U hU => by
      have d : (k.1, k.2 U, rid, U) ≠ c := by
        rintro rfl
        obtain ⟨x, y, i, e, l, -, s⟩ := l
        exact no ⟨(g.salted _ s).2, by rw [g.noted x rid e, l]; rfl, ⟨k.2, hk, rfl⟩, hU, h⟩
      exact (g.live rid p l k hk U hU).imp (fun e => (update_of_ne d ..).trans e) fun ⟨w, ⟨κ, a, b⟩, c⟩ => ⟨w, ⟨κ, (update_of_ne d ..).trans a, b⟩, c⟩
    used := by
      obtain ⟨C, a, b, e⟩ := g.used
      refine ⟨insert c.2.2.1 C, (card_insert_le ..).trans (Nat.succ_le_succ a), fun x r h => mem_insert_of_mem (b x r h), fun c' h => ?_⟩
      by_cases d : c' = c
      · exact d ▸ mem_insert_self ..
      · exact mem_insert_of_mem (e c' fun z => h ((update_of_ne d _ n.fn).trans z)) }
theorem unshown {c : Cell S P} (o : n.Open c) : T (c.2.2.1, c.2.2.2) = none := by_contra fun e => by
  obtain ⟨k, a, b⟩ := g.shown _ _ e
  obtain ⟨⟨κ, h, h'⟩, -, z⟩ := o
  cases a.symm.trans h
  exact b (by rw [← z]; congr)
end Good

theorem place_inj {c : Cell S P} {κ} (inj : Injective κ) : Injective (place c κ) := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ e
  obtain rfl := inj (congrArg Prod.fst e)
  exact congrArg _ ((Reach.number _ k).injective (congrArg Prod.snd e))
theorem holds_laid (n : Notes S P) {c : Cell S P} {κ} (inj : Injective κ) (w) : Holds (laid n c κ w) c w :=
  ⟨κ, update_self c _ n.fn, fun x => overlay_at (place_inj inj) (fun x => w.1 x.1 x.2) n.book x⟩
/-- A stream is laid out under new keys. The name counts among those in use. -/
theorem Good.lay {X : G.Profile} {n : Notes S P} {H T m u u' most} (g : Good X n H T m u) {c : Cell S P} {p} (hp : n.noted c.2.2.1 = some p)
    (o : n.Open c) {κ} (inj : Injective κ) (new : ∀ x, n.book (place c κ x) = none) (hm : (S.reach (.inl (.seed c.2.2.1 c.2.2.2))).keys ≤ most)
    (hu : u + most ≤ u') (C : (∃ x, H (.name x) = some c.2.2.1) ∨ u + 1 ≤ u') (w) :
    Good X (laid n c κ w) H (update T (c.2.2.1, c.2.2.2) (some (S.read p (.seed c.2.2.1 c.2.2.2) w).1)) m u' := by
  obtain ⟨⟨κ₀, hk, hκ⟩, hU, z⟩ := o
  refine { g.mono (by omega : u ≤ u') with shown := ?_, live := ?_, used := ?_, keys := ?_ }
  · intro rid U e
    by_cases d : (rid, U) = (c.2.2.1, c.2.2.2)
    · cases d
      refine ⟨_, hk, ?_⟩
      rw [show ((c.1, κ₀).1, (c.1, κ₀).2 c.2.2.2, c.2.2.1, c.2.2.2) = c from Prod.ext rfl (Prod.ext hκ rfl)]
      exact (update_self c _ n.fn).trans_ne (Option.some_ne_none _)
    · exact (g.shown rid U (by rwa [update_of_ne d] at e)).imp fun _ a => ⟨a.1, Good.filled a.2⟩
  · intro rid p' l k hk' U hU'
    cases hk.symm.trans hk'
    by_cases d : (rid, U) = (c.2.2.1, c.2.2.2)
    · obtain ⟨x, κ', r, V⟩ := c
      cases d
      obtain rfl : κ₀ V = κ' := hκ
      obtain ⟨x', y, i, e, l, rfl, -⟩ := l
      have : some p = some y.prog := hp.symm.trans (by rw [g.noted x' _ e, l]; rfl)
      cases this
      exact .inr ⟨w, holds_laid n inj w, update_self ..⟩
    · have d' : (c.1, κ₀ U, rid, U) ≠ c := fun e => d (by rw [← e])
      refine (g.live rid p' l _ hk U hU').imp (fun e => (update_of_ne d' ..).trans e) fun ⟨w', ⟨κ', a, b⟩, e⟩ =>
        ⟨w', ⟨κ', (update_of_ne d' ..).trans a, fun x => ?_⟩, (update_of_ne d ..).trans e⟩
      refine (dif_neg fun ⟨x', h⟩ => ?_).trans (b x)
      have := b x
      rw [h, new] at this
      cases this
  · obtain ⟨C', a, b, e⟩ := g.used
    have k (D : Finset G.Dg) (s : C' ⊆ D) (r : c.2.2.1 ∈ D) (c' : Cell S P) (h : (laid n c κ w).fn c' ≠ none) : c'.2.2.1 ∈ D := by
      by_cases d : c' = c
      · exact d ▸ r
      · exact s (e c' fun z => h ((update_of_ne d _ n.fn).trans z))
    rcases C with ⟨x, hx⟩ | C
    · exact ⟨C', by omega, b, k C' (Subset.refl _) (b x _ hx)⟩
    · exact ⟨insert c.2.2.1 C', (card_insert_le ..).trans (by omega), fun x r h => mem_insert_of_mem (b x r h),
        k _ (subset_insert ..) (mem_insert_self ..)⟩
  · obtain ⟨K, a, b⟩ := g.keys
    refine ⟨K ∪ univ.image κ, (card_union_le ..).trans ?_, fun y e => ?_⟩
    · have := (card_image_le (s := univ) (f := κ)).trans (card_fin _).le
      omega
    · by_cases d : ∃ x, y = place c κ x
      · obtain ⟨x, rfl⟩ := d
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · exact mem_union_left _ (b y fun z => e ((dif_neg d).trans z))

end MoulinTables.Opened.Near
