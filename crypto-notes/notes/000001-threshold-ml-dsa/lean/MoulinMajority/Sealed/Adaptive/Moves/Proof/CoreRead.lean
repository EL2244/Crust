import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFormed
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFrame
/-! # What a seat reads from bytes, and what its steps leave alone -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (spreadOn auditOn Mum Quiet' readAt reads_reply)
variable {g : Fix G} {i : Party G} {a : Seat G} {s : Mid G} {b : Books W} {σ : Under G}

/-! ## Steps that leave the log of hashes alone -/
def logs : Wish G → Bool | .old _ x => OnBytes.Core.logs x | .cts _ => true | _ => false
def Silent : Acts G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ y, Silent (k y)
  | .ask x k => logs x = false ∧ ∀ y, Silent (k y)
structure Hush (p : Acts G α) : Prop where out : Silent p
theorem Hush.ret (x : α) : Hush (pure x : Acts G α) := ⟨trivial⟩
theorem Hush.wish {x : Wish G} (h : logs x = false) : Hush (wish x) := ⟨h, fun _ => trivial⟩
theorem Hush.bind {p : Acts G α} {f : α → Acts G β} (h : Hush p) (h' : ∀ x, Hush (f x)) : Hush (p >>= f) := by
  refine ⟨show Silent (p.bind f) from ?_⟩
  obtain ⟨h⟩ := h
  induction p with
  | ret x => exact (h' x).1
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Hush.map {p : Acts G α} (f : α → β) (h : Hush p) : Hush (f <$> p) := h.bind fun _ => .ret _
theorem Hush.each {n : ℕ} {f : Fin n → Acts G β} (h : ∀ x, Hush (f x)) : Hush (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .ret _
theorem Hush.mapM {f : α → Acts G β} (h : ∀ x, Hush (f x)) (l : List α) : Hush (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => .ret _
theorem Hush.via {Q : Type} {R : Q → Type} {r : (x : Q) → Acts G (R x)} (h : ∀ x, Hush (r x)) (p : Prog Q R α) : Hush (p.via r) := by
  induction p with
  | ret x => exact .ret _
  | draw q k ih => exact ⟨fun y => (ih y).1⟩
  | ask x k ih => exact (h x).bind ih
theorem Hush.old (κ : Ring G) {p : Steps G α} (h : Mum p) : Hush (old κ p) := by
  obtain ⟨h⟩ := h
  induction p with
  | ret x => exact .ret _
  | draw q k ih => exact ⟨fun y => (ih y (h y)).1⟩
  | ask x k ih => exact ⟨h.1, fun y => (ih y (h.2 y)).1⟩
theorem hush_needs (u) (x : Need G) : Hush (a.needs W i u x) := by
  rcases x with _ | _ | _ | _
  exacts [.wish rfl, .wish rfl, .ret _, .wish rfl]
theorem hush_context (t : Task G) (pt) : Hush (contextOf t pt) := by
  unfold contextOf; split_ifs
  exacts [(Hush.wish (x := .context ..) rfl).map _, .ret _]
theorem hush_tags (f v y) : Hush (a.tags W i f v y) := by
  unfold Seat.tags; split
  exacts [Hush.each fun _ => by exact .wish (x := .old _ (.tag ..)) rfl, .ret _]
theorem sends_does (x : Wish G) : s.sends ⊆ (does W g true true true i x s).2.sends ∧ (logs x = false → (does W g true true true i x s).2.seen = s.seen) := by
  have r {s' : Mid G} (e : s'.sends = s.sends ∧ s'.seen = s.seen) {P : Prop} : s.sends ⊆ s'.sends ∧ (P → s'.seen = s.seen) := ⟨e.1 ▸ fun _ => id, fun _ => e.2⟩
  cases x with
  | old κ x => cases x with
    | hash | nonce => exact ⟨fun _ => id, nofun⟩
    | ora => exact r ⟨rfl, rfl⟩
    | pub => rw [does_pub]; exact r ⟨rfl, rfl⟩
    | tag => rw [does_tag]; exact r ⟨rfl, rfl⟩
    | seeds => rw [does_seeds]; split <;> exact r ⟨rfl, rfl⟩
    | runKey => rw [does_runKey]; unfold Mid.listed; split_ifs <;> exact r ⟨rfl, rfl⟩
    | check => rw [does_check]; exact r ⟨rfl, rfl⟩
    | due => rw [does_due]; exact r ⟨rfl, rfl⟩
    | expects => rw [does_expects]; exact r ⟨rfl, rfl⟩
    | close l v S last m =>
      rw [does_close]; split
      · exact r ⟨rfl, rfl⟩
      · unfold Mid.closed; split <;> exact r ⟨rfl, rfl⟩
  | cts c => exact ⟨fun _ => id, nofun⟩
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _
    exacts [⟨List.subset_cons_self .., fun _ => rfl⟩, r ⟨rfl, rfl⟩]
  | flow j h rid out R =>
    obtain ⟨n, t, e⟩ := s.toChest.enter_eq W i j h
    obtain ⟨a, b, e'⟩ := (s.entered W i j h rid R).toChest.judge_eq i j h rid
    rw [does_flow]; dsimp only; rw [e']; unfold Mid.entered; rw [e]
    split_ifs <;> exact r ⟨rfl, rfl⟩
  | wide u th => rw [does_wide]; split <;> exact r ⟨rfl, rfl⟩
  | context => exact r ⟨rfl, rfl⟩
theorem sends_runs (p : Acts G α) (s : Mid G) : s.sends ⊆ (lefts W g i p s).2.sends := by
  induction p generalizing s with
  | ret x => exact fun _ => id
  | draw q k ih => exact ih _ s
  | ask x k ih => rw [lefts, runs_ask]; exact List.Subset.trans (sends_does x).1 (ih _ _)
theorem Hush.seen {p : Acts G α} (h : Hush p) (s : Mid G) : (lefts W g i p s).2.seen = s.seen := by
  obtain ⟨h⟩ := h
  induction p generalizing s with
  | ret x => rfl
  | draw q k ih => exact ih _ s (h _)
  | ask x k ih => rw [lefts, runs_ask]; exact (ih _ _ (h.2 _)).trans ((sends_does x).2 h.1)
theorem leaves_runs {P : α → Prop} {p : Acts G α} (h : Leaves P p) (s : Mid G) : P (lefts W g i p s).1 := by
  induction p generalizing s with
  | ret x => exact h
  | draw q k ih => exact ih _ (h _) s
  | ask x k ih => rw [lefts, runs_ask]; exact ih _ (h _) _
/-- The named shares grow at their end. -/
theorem named_step (d : Desk G) (x) : Leaves (fun y => d.named <+: y.2.named) (d.step W i x) := by
  have any {γ δ} {P : δ → Prop} {p : Acts G γ} {f : γ → Acts G δ} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have give (p x) : Leaves (fun y => d.named <+: y.2.named) (d.give W i p x) := by
    unfold Desk.give; split
    swap; · exact List.prefix_refl _
    refine any fun y => ?_
    split
    exacts [List.prefix_append .., List.prefix_refl _]
  unfold Desk.step
  split
  · exact List.prefix_refl _
  · exact List.prefix_refl _
  · split
    · have ite {c : Prop} [Decidable c] {p q : Acts G (Said G × Desk G)} {P} (h : Leaves P p) (h' : Leaves P q) : Leaves P (if c then p else q) := by split_ifs; exacts [h, h']
      exact ite (any fun _ => ite (List.prefix_refl _) (any fun _ => any fun _ => List.prefix_refl _)) (List.prefix_refl _)
    · exact List.prefix_refl _
  · show d.named <+: _; split <;> exact List.prefix_refl _
  · exact give ..
  · exact any fun _ => Rule.leaves_bind (give ..) fun _ u => u

theorem leaves_old {P : α → Prop} (κ : Ring G) {p : Steps G α} (h : Leaves P p) : Leaves P (old κ p) := by
  induction p with
  | ret x => exact h
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact fun y => ih y (h y)
/-- A step keeps the task and its parts. -/
theorem take_keeps (armed x) : Leaves (fun y => ∀ z ∈ y, z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.parts = a.proc.parts) (a.take W i armed x) := by
  let P (y : Result G) : Prop := ∀ z ∈ y, z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.parts = a.proc.parts
  have any {γ} {p : Acts G γ} {f : γ → Acts G (Result G)} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have ite {c : Prop} [Decidable c] {p q : Acts G (Result G)} (h : Leaves P p) (h' : Leaves P q) : Leaves P (if c then p else q) := by split_ifs; exacts [h, h']
  have one {z : Word G × Seat G × Option (Record G)} (h : z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.parts = a.proc.parts) : Leaves P (pure (some z) : Acts G _) :=
    fun _ m => by cases m; exact h
  have no : Leaves P (pure none : Acts G (Result G)) := nofun
  show Leaves P _
  rcases x with x | _ <;> unfold Seat.take <;> dsimp only
  swap; · exact ite (any fun _ => ite (one ⟨rfl, rfl⟩) (any fun _ => any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩)) no
  refine ite (Rule.leaves_bind (leaves_old _ (OnBytes.Core.take_keeps armed x)) fun y u z m => ?_) ?_
  · obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact u y e
  split
  · refine ite ?_ no
    unfold Seat.reply Seat.drop Seat.ends; dsimp only
    repeat' first | exact one ⟨rfl, rfl⟩ | refine any fun _ => ?_ | split
  · exact ite (one ⟨rfl, rfl⟩) no
  · exact no

/-! ## The input that a seat reads -/
variable (W i) in
/-- A reply of a key run on the task t after d replies, where e is the last own entry. -/
def keyForm (t : Task G) (d : ℕ) (rid : Dig) (e : Vals) (y : Bytes) : Given G :=
  let s := placed t (everyone t); let m := if d ≤ 1 then 0 else 48
  if y.length < 64 * s.length + m then .layer .drop else
    let n := y.length - 64 * s.length - m; let row := (List.range s.length).map (block 64 (y.drop (n + m)))
    let c := unframe (y.take n); let sum := (y.drop n).take m
    let list : Listing G := ⟨fun j => row.getD (s.idxOf j) 0, c.1, row⟩
    if d = 0 then match W.nonces t c.1, W.cts (bare t) i c.2 with | some u, some x => .greet u x list c.2 | _, _ => .layer .drop else
    match W.common t d rid 0 c.1, W.own t d i e c.2 with
      | some r, some x => .layer (.reply r x.1 x.2 (if m = 0 then none else some (block 48 sum 0)) list (c.2 ++ sum))
      | _, _ => .layer .drop
variable (W i a) in
def keyRead : Feed → Given G
  | .reply y => keyForm W i a.proc.t a.proc.depth a.proc.rid (lastEntry i a.proc.memory) y
  | _ => .layer .pass
/-- The share as the steps of a batch read it. -/
abbrev recsOf (i : Party G) (a : Seat G) : Shares G := (keyIn a.proc.t).toList.map (i, ·, a.share)
variable (W g i a) in
def seatRead (y : Feed) : Given G := if isBatch a.proc.t then .layer (filed W a.proc y (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y)) else keyRead W i a y
theorem reads_batch (bt : isBatch a.proc.t) (y) : a.reads W i y = (.layer <| filed W a.proc y ·) <$> old a.ring (a.proc.reads i (formOf W) (recsOf i a) y) :=
  if_pos (isBatch_iff.symm.trans bt)
theorem reads_key (kb : ¬ isBatch a.proc.t) (y) : a.reads W i y = pure (keyRead W i a y) := by
  refine (if_neg fun u => kb (isBatch_iff.trans u)).trans ?_
  cases y <;> rfl
theorem left_reads (y) : lefts W g i (a.reads W i y) s = (seatRead W g i a y, s) := by
  unfold seatRead
  split_ifs with bt
  swap; · rw [reads_key bt]; rfl
  rw [reads_batch bt, lefts, runs_map]
  cases y with
  | reply y =>
    rw [reads_reply, readAt, auditOn]
    split_ifs
    · rfl
    · rfl
    · rfl
    · rw [old_bind, runs_bind, old_want, runs_wish, does_pub]; rfl
    · rfl
  | _ => rfl
theorem right_reads (c y) : mocks g b i (a.reads W i y) c σ = .pure ((seatRead W g i a y, c), σ) := by
  unfold seatRead
  split_ifs with bt
  swap; · rw [reads_key bt]; exact mocks_pure ..
  rw [reads_batch bt]
  refine mocks_map _ ?_
  cases y with
  | reply y =>
    rw [reads_reply, readAt, auditOn]
    split_ifs
    · exact mocks_pure ..
    · exact mocks_pure ..
    · exact mocks_pure ..
    · rw [old_bind, old_want]; exact (mocks_then _ ((mocks_wish _).trans (rights_map _ (rights_cell ..)))).trans (mocks_pure ..)
    · exact mocks_pure ..
  | _ => exact mocks_pure ..
variable (W g i a) in
/-- What an input that was read meets. -/
def Legible : Given G → Prop
  | .greet _ _ list _ => only (everyone a.proc.t) list.of = spreadBy a.proc.t (everyone a.proc.t) list.row
  | .layer (.reply r h tags sm list own) => let p := a.proc
      only (tagging p.t p.depth) list.of = spreadBy p.t (tagging p.t p.depth) list.row ∧
      W.common p.t p.depth p.rid (auditAt W g p.t p.depth p.rid list.common) list.common = some r ∧
      ∃ y, W.own p.t p.depth i (lastEntry i p.memory) y = some (h, tags) ∧
        (p.depth ≤ 1 ∧ sm = none ∧ own = y ∨ ¬ p.depth ≤ 1 ∧ ∃ z : Bytes, z.length = 48 ∧ sm = some (block 48 z 0) ∧ own = y ++ z)
  | .layer x => OnBytes.Core.Legible (formOf W) (narrow g) i a.proc x
theorem legible_read (y) : Legible W g i a (seatRead W g i a y) := by
  unfold seatRead
  split_ifs with bt
  · have := OnBytes.Core.legible_read (D := formOf W) (g := narrow g) (i := i) (l := recsOf i a) (a := a.proc) y
    replace this : OnBytes.Core.Legible (formOf W) (narrow g) i a.proc (filed W a.proc y (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y)) := by
      unfold filed; split
      · split
        · dsimp only; split_ifs; exacts [trivial, this]
        · exact this
      · exact this
    generalize filed W a.proc y (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y) = x at this
    cases x <;> try exact this
    simp only [Legible, tagging_batch bt, auditAt, if_pos bt, spreadBy_batch bt]; exact this
  cases y with
  | reply y =>
    rw [keyRead, keyForm]
    generalize em : (if a.proc.depth ≤ 1 then 0 else 48) = n
    dsimp only
    by_cases c₂ : y.length < 64 * (placed a.proc.t (everyone a.proc.t)).length + n
    · rw [if_pos c₂]; trivial
    rw [if_neg c₂]
    by_cases c₃ : a.proc.depth = 0
    · rw [if_pos c₃]; split
      · show _ = _
        rw [spreadBy, if_neg bt]
      · trivial
    · rw [if_neg c₃]; split
      swap; · trivial
      rename_i r x e₁ e₂
      refine ⟨by rw [spreadBy, if_neg bt], by rw [auditAt, if_neg bt]; exact e₁, _, e₂, ?_⟩
      by_cases c : a.proc.depth ≤ 1
      · rw [if_pos c] at em; subst em; exact .inl ⟨c, rfl, by simp⟩
      · rw [if_neg c] at em; subst em
        refine .inr ⟨c, _, ?_, rfl, rfl⟩
        simp only [List.length_take, List.length_drop]; omega
  | _ => trivial
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
