import RobustTables.Proof.Coded.Plan

/-! # Accounts on finite data: lemmas that the game and the simulator share -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
set_option linter.unusedSectionVars false

section General
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem via_foldlM (f : β → α → Prog Q R β) (l : List α) (b : β) : (l.foldlM f b).via g = l.foldlM (fun b a => (f b a).via g) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_mapM (f : α → Prog Q R β) (l : List α) : (l.mapM f).via g = l.mapM fun a => (f a).via g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem via_elim (o : Option α) (x : Prog Q R β) (f : α → Prog Q R β) : (o.elim x f).via g = o.elim (x.via g) fun a => (f a).via g := by
  cases o <;> rfl
theorem mapM_pure' (f : α → β) (l : List α) : (l.mapM fun a => (pure (f a) : Prog Q R β)) = pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ih, pure_bind, List.map_cons]
theorem lookup_map [BEq α] [LawfulBEq α] (f : α → β) {l : List α} {z : α} (h : z ∈ l) : (l.map fun a => (a, f a)).lookup z = some (f z) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : z = a
    · subst e; simp
    · have : (z == a) = false := by simpa using e
      simp only [List.map_cons, List.lookup, this]
      exact ih ((List.mem_cons.1 h).resolve_left e)
end General

section Acts
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {W : G.Rg → Type} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
/-- What `reads` gives on a table. -/
def readOf (v : H × G.Dg → Pieces G) (L : List (H × G.Dg)) : H × G.Dg → Pieces G := fun z => ((L.map fun a => (a, v a)).lookup z).getD 0
theorem readOf_mem (v : H × G.Dg → Pieces G) {L : List (H × G.Dg)} {z} (h : z ∈ L) : readOf v L z = v z := by
  simp only [readOf, lookup_map v h, Option.getD_some]
theorem reads_via (g : (x : Q) → Prog Q' R' (R x)) (ask : H × G.Dg → Prog Q R (Pieces G)) (L) : (reads ask L).via g = reads (fun z => (ask z).via g) L := by
  simp only [reads, via_map, via_mapM]
theorem reads_pure (v : H × G.Dg → Pieces G) (L) : (reads (fun z => pure (v z)) L : Prog Q R _) = pure (readOf v L) := by
  simp only [reads, map_pure, mapM_pure']; rfl
theorem masked_eq (pt : ∀ c, G.η c → W c → G.K c) (w : G.Masks) (j : H) (st : G.Dg) (S : Sheets G.toChecks W) (l : H) (h : G.Hand) :
    Accounting.masked w j st (S.read pt) l h = fun c => ((h c).1, (h c).2 + maskAt G.hidden (w j st) (S c).small l c) := by
  funext c
  refine Prod.ext rfl (funext fun a => ?_)
  cases a <;> rfl
end Acts

namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party} {Q Q' : Type} {A : Q → Type} {A' : Q' → Type}
theorem withKnown_eq (K : Y.Streams C) (j : p.Party) (st : Y.Dg) (S : Statement Y) (l : p.Party) (h : (c : Ring) → X.WireOf c → Y.carrier c) :
    withKnown K j st S.read l h = fun r => (h r, maskAt (G := Y.accounting C) (holding p.f C)ᶜ (K.1 j st) (S r).small l r) := by
  funext c
  refine Prod.ext rfl (funext fun a => ?_)
  cases a <;> exact zero_add _
variable (g : (x : Q) → Prog Q' A' (A x)) {E : Ports Y C Q A} {T : Y.Streams C}
theorem masksAt_via (h : ∀ z, (E.known z).via g = pure (tab T z)) (n : Names Y C) (z) : (masksAt E n z).via g = pure ((n.streams T).1 z.1 z.2) := by
  simp only [masksAt, Names.streams]
  cases n.masks.lookup z with
  | none => exact h (.inl z)
  | some v => rfl
theorem veilAt_via (h : ∀ z, (E.known z).via g = pure (tab T z)) (n : Names Y C) (z) : (veilAt E n z).via g = pure ((n.streams T).2 z.1 z.2) := by
  simp only [veilAt, Names.streams]
  cases n.veils.lookup z with
  | none => exact h (.inr z)
  | some v => rfl
theorem reads_masksAt (h : ∀ z, (E.known z).via g = pure (tab T z)) (n : Names Y C) (L) :
    (reads (G := Y.accounting C) (masksAt E n) L).via g = pure (readOf (G := Y.accounting C) (fun z => (n.streams T).1 z.1 z.2) L) := by
  rw [reads_via, ← reads_pure]
  exact congrArg (reads · L) (funext fun z => masksAt_via g h n z)
theorem statement_via (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (F : X.Front) (j c) :
    (statement (Y := Y) early late F j c).via g = statement (fun z => (early z).via g) (fun z => (late z).via g) F j c := by
  rcases c with (_ | _) | (_ | _) <;> simp only [statement, via_map, via_pure]
theorem old_statement_via (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (F : X.Front) (j c) :
    (Ledger.statement (Y := Y) early late F j c).via g = Ledger.statement (fun z => (early z).via g) (fun z => (late z).via g) F j c := by
  rcases c with (_ | _) | (_ | _) <;> simp only [Ledger.statement, via_map, via_pure]
/-- An honest summary is read as the honest summary of the game on functions. -/
theorem read_plain {S : Statement Y} (hS : S.tidy = S) {t : Said Y C} {n} (ht : Talk.Short n t) (j src st) :
    Brief.read (⟨j, src, st, S, t, fun _ => [], fun _ => ([], 0)⟩ : Brief Y C) = ⟨j, src, st, S.read, t.read, fun _ => [], fun _ => (0, 0)⟩ := by
  have : Brief.Plain (⟨j, src, st, S, t, fun _ => [], fun _ => ([], 0)⟩ : Brief Y C) := ⟨hS, fun y hy c => (ht y hy c).1, fun _ => ⟨rfl, rfl⟩⟩
  simp only [Brief.read, this, if_true]
  rfl
/-- The tests of step 4 on functions and on lists. -/
theorem admits_iff (tests : CodedTests) (ok : Y.Ok C) (s : Brief Y C) : let G := (Y.accounting C).toChecks
    (Checks.Valid (G := G) s.read.claim ∧ Checks.Straight (G := G) s.read.claim ∧ s.read.talk.length = Checks.depth (G := G) s.read.claim + 2) ↔
      (∀ c, (s.claim c).ok Y.cap) ∧ s.talk.length = depth (G := G) s.claim + 2 := by
  obtain ⟨a, b, c, -⟩ := tests (Y.accounting C).toChecks X.WireOf (fun _ u => u) s.claim s.talk
  have b' := b ok.fine.1 fun r y => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨y, rfl⟩)
  have e : s.read.talk.length = s.talk.length := List.length_map ..
  intro G
  rw [e]
  exact ⟨fun h => ⟨a.1 h.1, c ▸ h.2.2⟩, fun h => ⟨a.2 h.1, b', h.2.trans (congrArg (· + 2) c.symm)⟩⟩
theorem read_fixed (O : Oath Y C) : (O.read T).fixed = O.fixed.map fun n => (n.side, n.streams T) := rfl
theorem read_proved (O : Oath Y C) (j c) : (O.read T).proved j c = (O.proved j c).map (Option.map (Prod.map Talk.read id)) := rfl
theorem read_note (O : Oath Y C) (j c) (r : Option (Said Y C × Option Y.Γ.Sig)) :
    Oath.read T { O with proved := update O.proved j (update (O.proved j) c (some r)) } =
      { O.read T with proved := update (O.read T).proved j (update ((O.read T).proved j) c (some (r.map (Prod.map Talk.read id)))) } := by
  simp only [Oath.read]
  congr 1
  funext i d
  by_cases e : i = j
  · subst e
    by_cases e' : d = c
    · subst e'; simp
    · simp [update_of_ne e']
  · simp [update_of_ne e]
theorem read_fix (O : Oath Y C) (n : Names Y C) :
    Oath.read T { O with fixed := some (O.fixed.getD n) } = { O.read T with fixed := some ((O.read T).fixed.getD (n.side, n.streams T)) } := by
  rcases O with ⟨_ | _, _⟩ <;> rfl
theorem good_note {O : Oath Y C} (h : O.Good) (j c) {r : Option (Said Y C × Option Y.Γ.Sig)} (hr : ∀ y ∈ r, Talk.Short 16 y.1) :
    Oath.Good { O with proved := update O.proved j (update (O.proved j) c (some r)) } := by
  intro i d t σ e
  by_cases a : i = j
  · subst a
    by_cases b : d = c
    · subst b
      simp only [update_self, Option.some.injEq] at e
      exact hr _ e
    · simp only [update_self, update_of_ne b] at e
      exact h _ _ _ _ e
  · simp only [update_of_ne a] at e
    exact h _ _ _ _ e
/-- A short reply is read back. -/
theorem write_read (talks : Talks) {r : Option (Said Y C × Option Y.Γ.Sig)} (hr : ∀ y ∈ r, Talk.Short 16 y.1) :
    (r.map (Prod.map Talk.read id)).map (Prod.map (Talk.write 16) id) = r := by
  rcases r with _ | ⟨t, σ⟩
  · rfl
  · simp only [Option.map_some, Prod.map, id, talks.1 _ 16 t (hr _ rfl)]
end Sworn
end RobustTables.Coded
