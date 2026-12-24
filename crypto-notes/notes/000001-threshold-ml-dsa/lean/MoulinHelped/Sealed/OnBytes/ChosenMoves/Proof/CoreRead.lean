import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFormed
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFrame
/-! # What a seat reads from bytes, and what its steps leave alone -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (spreadOn auditOn Mum Quiet' readAt reads_reply)
variable {g : Fix G} {i : Party G} {a : Seat G} {s : Mid G} {b : Books W} {σ : Under G}

/-! ## Steps that leave the log of hashes alone -/
def logs : Wish G → Bool | .old _ x => OnBytes.Core.logs x | .cts _ | .cohort .. => true | _ => false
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
theorem hush_needs (u) (x : Need G) : Hush (a.needs i W u x) := by
  rcases x with _ | _ | _ | _
  exacts [.wish rfl, .wish rfl, .ret _, .wish rfl]
theorem hush_context (t : Task G) (pt) : Hush (contextOf t pt) := by
  unfold contextOf; split_ifs
  exacts [(Hush.wish (x := .context ..) rfl).map _, .ret _]
theorem hush_tags (f v y) : Hush (a.tags i W f v y) := by
  unfold Seat.tags; split
  exacts [Hush.each fun _ => by exact .wish (x := .old _ (.tag ..)) rfl, .ret _]
/-- What the service keeps when it grows. -/
structure Grown (s s' : Mid G) : Prop where
  (keys : s'.keys = s.keys) (seen : s.seen ⊆ s'.seen) (sends : s.sends ⊆ s'.sends) (truth : Extends s.truth s'.truth) (offs : s.offs ⊆ s'.offs)
  off : ∀ (k : Dig × Party G × Party G) h, (k.1, k.2, h) ∈ s.offs → s.truth.lookup k ≠ some h → s'.truth.lookup k ≠ some h
  early : s'.early = false → s.early = false
theorem Grown.refl : Grown s s := ⟨rfl, fun _ => id, fun _ => id, fun _ _ => id, fun _ => id, fun _ _ _ => id, id⟩
theorem Grown.trans {s' s'' : Mid G} (h : Grown s s') (h' : Grown s' s'') : Grown s s'' :=
  ⟨h'.keys.trans h.keys, fun _ u => h'.seen (h.seen u), fun _ u => h'.sends (h.sends u), fun _ _ u => h'.truth _ _ (h.truth _ _ u), fun _ u => h'.offs (h.offs u),
    fun k c u v => h'.off k c (h.offs u) (h.off k c u v), fun u => h.early (h'.early u)⟩
theorem grown_does (x : Wish G) : Grown s (does g true true true true i x s).2 ∧ (logs x = false → (does g true true true true i x s).2.seen = s.seen) := by
  have r {s' : Mid G} (e : (s'.keys, s'.seen, s'.sends, s'.truth, s'.offs, s'.early) = (s.keys, s.seen, s.sends, s.truth, s.offs, s.early)) {P : Prop} :
      Grown s s' ∧ (P → s'.seen = s.seen) := by
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    exact ⟨⟨e₁, e₂ ▸ fun _ => id, e₃ ▸ fun _ => id, e₄ ▸ fun _ _ => id, e₅ ▸ fun _ => id, e₄ ▸ fun _ _ _ => id, e₆ ▸ id⟩, fun _ => e₂⟩
  cases x with
  | old κ x => cases x with
    | hash | nonce => exact ⟨{ Grown.refl (s := s) with keys := rfl, seen := List.subset_cons_self .. }, nofun⟩
    | ora => exact r (by rfl)
    | pub => rw [does_pub]; exact r (by rfl)
    | tag => rw [does_tag]; exact r (by rfl)
    | seeds => rw [does_seeds]; split <;> exact r (by rfl)
    | runKey => rw [does_runKey]; split <;> exact r (by rfl)
    | check => rw [does_check]; exact r (by rfl)
    | due => rw [does_due]; exact r (by rfl)
    | expects => rw [does_expects]; exact r (by rfl)
    | verdict => rw [does_verdict]; split <;> exact r (by rfl)
    | deposit => rw [does_deposit]; split <;> exact r (by rfl)
    | padded =>
      rw [does_padded]; split
      · exact r (by rfl)
      · unfold Mid.paddedAt; dsimp only; split <;> exact r (by rfl)
    | close l v S last m =>
      rw [does_close]; split
      · exact r (by rfl)
      · unfold Mid.closed; split <;> exact r (by rfl)
  | cts c | cohort c _ => exact ⟨{ Grown.refl (s := s) with keys := rfl, seen := List.subset_cons_self .. }, nofun⟩
  | send u t j => exact ⟨{ Grown.refl (s := s) with keys := rfl, sends := List.subset_cons_self .., early := fun e => (Bool.or_eq_false_iff.1 e).1 }, fun _ => rfl⟩
  | flow j h rid out R =>
    rw [does_flow]; dsimp only
    split
    · exact r (by rfl)
    split
    swap; · exact r (by rfl)
    split
    swap; · exact ⟨{ Grown.refl (s := s) with keys := rfl, offs := List.subset_cons_self .. }, fun _ => rfl⟩
    rename_i t
    refine ⟨{ Grown.refl (s := s) with keys := rfl, truth := fun k v u => List.lookup_append.trans (by rw [u]; rfl), off := fun k c u v => ?_ }, fun _ => rfl⟩
    show List.lookup k (s.truth ++ _) ≠ _
    rw [List.lookup_append]
    rcases e : s.truth.lookup k with _ | z
    · by_cases q : k = (rid, pairOf i j)
      · subst q
        rw [Option.none_or, OnBytes.Core.lookup_at]
        exact fun x => (t.resolve_left (by rw [e]; nofun)).2.1 (Option.some.inj x ▸ u)
      · rw [Option.none_or, OnBytes.Core.lookup_ne q]; nofun
    · rw [e] at v; exact v
  | wide u th => rw [does_wide]; split <;> exact r (by rfl)
  | context => exact r (by rfl)
theorem grown_runs (p : Acts G α) (s : Mid G) : Grown s (lefts g i p s).2 := by
  induction p generalizing s with
  | ret x => exact .refl
  | draw q k ih => exact ih _ s
  | ask x k ih => rw [lefts, runs_ask]; exact (grown_does x).1.trans (ih _ _)
theorem Hush.seen {p : Acts G α} (h : Hush p) (s : Mid G) : (lefts g i p s).2.seen = s.seen := by
  obtain ⟨h⟩ := h
  induction p generalizing s with
  | ret x => rfl
  | draw q k ih => exact ih _ s (h _)
  | ask x k ih => rw [lefts, runs_ask]; exact (ih _ _ (h.2 _)).trans ((grown_does x).2 h.1)
theorem leaves_runs {P : α → Prop} {p : Acts G α} (h : Leaves P p) (s : Mid G) : P (lefts g i p s).1 := by
  induction p generalizing s with
  | ret x => exact h
  | draw q k ih => exact ih _ (h _) s
  | ask x k ih => rw [lefts, runs_ask]; exact ih _ (h _) _
/-- The named shares grow at their end. -/
theorem named_step (d : Desk G) (x) : Leaves (fun y => d.named <+: y.2.named) (d.step i W x) := by
  have any {γ δ} {P : δ → Prop} {p : Acts G γ} {f : γ → Acts G δ} (h : ∀ y, Leaves P (f y)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have give (p x) : Leaves (fun y => d.named <+: y.2.named) (d.give i W p x) := by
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
  · exact any fun _ => Rule.leaves_bind (give ..) fun _ u => by show d.named <+: _; split <;> exact u

theorem leaves_old {P : α → Prop} (κ : Ring G) {p : Steps G α} (h : Leaves P p) : Leaves P (old κ p) := by
  induction p with
  | ret x => exact h
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact fun y => ih y (h y)
/-- A step keeps the task and its parts. -/
theorem take_keeps (armed x) : Leaves (fun y => ∀ z ∈ y, z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.parts = a.proc.parts) (a.take i W armed x) := by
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
    if Departs i t ∧ 3 ≤ d then .layer (.reply ((W.common t d rid 0 c.1).getD {}) 0 0 (some (block 48 sum 0)) list (c.2 ++ sum)) else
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
theorem reads_batch (bt : isBatch a.proc.t) (y) : a.reads i W y = (.layer <| filed W a.proc y ·) <$> old a.ring (a.proc.reads i (formOf W) (recsOf i a) y) :=
  if_pos (isBatch_iff.symm.trans bt)
theorem reads_key (kb : ¬ isBatch a.proc.t) (y) : a.reads i W y = pure (keyRead W i a y) := by
  refine (if_neg fun u => kb (isBatch_iff.trans u)).trans ?_
  cases y <;> rfl
theorem left_reads (y) : lefts g i (a.reads i W y) s = (seatRead W g i a y, s) := by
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
theorem right_reads (t n y) : rights g ((a.reads i W y).via (b.mock i t n)) σ = .pure (seatRead W g i a y, σ) := by
  unfold seatRead
  split_ifs with bt
  swap; · rw [reads_key bt]; exact rights_pure ..
  rw [reads_batch bt, Hop.via_map]
  refine rights_map _ ?_
  cases y with
  | reply y =>
    rw [reads_reply, readAt, auditOn]
    split_ifs
    · exact rights_pure ..
    · exact rights_pure ..
    · exact rights_pure ..
    · exact (rights_then _ (rights_cell ..)).trans (rights_pure ..)
    · exact rights_pure ..
  | _ => exact rights_pure ..
variable (W g i a) in
/-- What an input that was read meets. -/
def Legible : Given G → Prop
  | .greet _ _ list _ => only (everyone a.proc.t) list.of = spreadBy a.proc.t (everyone a.proc.t) list.row
  | .layer (.reply r h tags sm list own) => let p := a.proc
      only (tagging p.t p.depth) list.of = spreadBy p.t (tagging p.t p.depth) list.row ∧
      (W.common p.t p.depth p.rid (auditAt W g p.t p.depth p.rid list.common) list.common).getD {} = r ∧
      ∃ y, ownAt W p.t p.depth i (lastEntry i p.memory) y = some (h, tags) ∧
        (p.depth ≤ 1 ∧ sm = none ∧ own = y ∨ ¬ p.depth ≤ 1 ∧ ∃ z : Bytes, z.length = 48 ∧ sm = some (block 48 z 0) ∧ own = y ++ z)
  | .layer x => OnBytes.Core.Legible (formOf W) (narrow g) i a.proc x
theorem legible_read (y) : Legible W g i a (seatRead W g i a y) := by
  unfold seatRead
  split_ifs with bt
  · have := OnBytes.Core.legible_read (D := formOf W) (g := narrow g) (i := i) (l := recsOf i a) (a := a.proc) y
    replace this : OnBytes.Core.Legible (formOf W) (narrow g) i a.proc (filed W a.proc y (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y)) := by
      unfold filed; split
      · split
        · split_ifs; exacts [trivial, this]
        · exact this
      · exact this
    generalize filed W a.proc y (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y) = x at this
    cases x <;> try exact this
    have nd : ¬ (Departs i a.proc.t ∧ 3 ≤ a.proc.depth) := fun u => by have := u.1.1; revert this bt; cases a.proc.t <;> simp [isBatch]
    simp only [Legible, tagging_batch bt, auditAt, if_pos bt, spreadBy_batch bt, ownAt, if_neg nd]
    exact ⟨this.1, congrArg (·.getD {}) this.2.1, this.2.2⟩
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
    · rw [if_neg c₃]
      by_cases c₄ : Departs i a.proc.t ∧ 3 ≤ a.proc.depth
      · rw [if_pos c₄]
        have c : ¬ a.proc.depth ≤ 1 := by omega
        rw [if_neg c] at em; subst em
        refine ⟨by rw [spreadBy, if_neg bt], by rw [auditAt, if_neg bt], _, if_pos c₄, .inr ⟨c, _, ?_, rfl, rfl⟩⟩
        simp only [List.length_take, List.length_drop]; omega
      rw [if_neg c₄]; split
      swap; · trivial
      rename_i r x e₁ e₂
      refine ⟨by rw [spreadBy, if_neg bt], by rw [auditAt, if_neg bt]; exact congrArg (·.getD {}) e₁, _, (if_neg c₄).trans e₂, ?_⟩
      by_cases c : a.proc.depth ≤ 1
      · rw [if_pos c] at em; subst em; exact .inl ⟨c, rfl, by simp⟩
      · rw [if_neg c] at em; subst em
        refine .inr ⟨c, _, ?_, rfl, rfl⟩
        simp only [List.length_take, List.length_drop]; omega
  | _ => trivial
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
