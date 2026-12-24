import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreFormed
import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreFrame
/-! # What a seat reads from bytes, and what its steps leave alone -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (spreadOn auditOn Mum Quiet' readAt reads_reply)
variable {g : Fix G} {i : Party G} {a : Seat G} {s : Mid G} {b : Books W} {σ : Under G}

/-! ## Steps that leave the log of hashes alone -/
def logs : Wish G → Bool | .old _ x => OnBytes.Core.logs x | .cts _ | .cohort _ => true | _ => false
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
theorem grown_does (x : Wish G) : Grown s (does g true true true i x s).2 ∧ (logs x = false → (does g true true true i x s).2.seen = s.seen) := by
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
    | close l v S last m =>
      rw [does_close]; split
      · exact r (by rfl)
      · unfold Mid.closed; split <;> exact r (by rfl)
  | cts c | cohort c => exact ⟨{ Grown.refl (s := s) with keys := rfl, seen := List.subset_cons_self .. }, nofun⟩
  | send u t j => exact ⟨{ Grown.refl (s := s) with keys := rfl, sends := List.subset_cons_self .., early := fun e => (Bool.or_eq_false_iff.1 e).1 }, fun _ => rfl⟩
  | flow j h rid out =>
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
    · split_ifs
      swap; · exact List.prefix_refl _
      refine any fun _ => ?_
      beta_reduce; split_ifs
      exacts [List.prefix_refl _, any fun _ => any fun _ => List.prefix_refl _]
    · exact List.prefix_refl _
  · show d.named <+: _; split <;> exact List.prefix_refl _
  · exact give ..
  · exact any fun _ => Rule.leaves_bind (give ..) fun _ u => u

/-! ## The input that a seat reads -/
variable (W i) in
/-- A reply of a key run on the task t after d replies, where e is the last own entry. -/
def keyForm (t : Task G) (d : ℕ) (rid : Dig) (e : Vals) (y : Bytes) : Given G :=
  let s := (tagging t d).sort (· ≤ ·); let m := if d ≤ 1 then 0 else 48
  if y.length < 64 * s.length + m then .layer .drop else
    let n := y.length - 64 * s.length - m; let row := (List.range s.length).map (block 64 (y.drop (n + m)))
    let c := unframe (y.take n); let sum := (y.drop n).take m
    let list : Listing G := ⟨fun j => row.getD (s.idxOf j) 0, c.1, row⟩
    if d = 0 then match W.nonces t c.1, W.cts t i c.2 with | some u, some x => .greet u x list c.2 | _, _ => .layer .drop else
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
def seatRead (y : Feed) : Given G := if isBatch a.proc.t then .layer (readAt (formOf W) (narrow g) i (recsOf i a) a.proc y) else keyRead W i a y
theorem reads_batch (bt : isBatch a.proc.t) (y) : a.reads i W y = .layer <$> old a.ring (a.proc.reads i (formOf W) (recsOf i a) y) :=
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
  | .greet _ _ list _ => only (everyone a.proc.t) list.of = spreadOn (everyone a.proc.t) list.row
  | .layer (.reply r h tags sm list own) => let p := a.proc
      only (tagging p.t p.depth) list.of = spreadOn (tagging p.t p.depth) list.row ∧
      W.common p.t p.depth p.rid (auditAt W g p.t p.depth p.rid list.common) list.common = some r ∧
      ∃ y, W.own p.t p.depth i (lastEntry i p.memory) y = some (h, tags) ∧
        (p.depth ≤ 1 ∧ sm = none ∧ own = y ∨ ¬ p.depth ≤ 1 ∧ ∃ z : Bytes, z.length = 48 ∧ sm = some (block 48 z 0) ∧ own = y ++ z)
  | .layer x => OnBytes.Core.Legible (formOf W) (narrow g) i a.proc x
theorem legible_read (y) : Legible W g i a (seatRead W g i a y) := by
  unfold seatRead
  split_ifs with bt
  · have := OnBytes.Core.legible_read (D := formOf W) (g := narrow g) (i := i) (l := recsOf i a) (a := a.proc) y
    generalize readAt (formOf W) (narrow g) i (recsOf i a) a.proc y = x at this
    cases x <;> try exact this
    simp only [Legible, tagging_batch bt, auditAt, if_pos bt]; exact this
  cases y with
  | reply y =>
    rw [keyRead, keyForm]
    generalize em : (if a.proc.depth ≤ 1 then 0 else 48) = n
    dsimp only
    by_cases c₂ : y.length < 64 * ((tagging a.proc.t a.proc.depth).sort (· ≤ ·)).length + n
    · rw [if_pos c₂]; trivial
    rw [if_neg c₂]
    by_cases c₃ : a.proc.depth = 0
    · rw [if_pos c₃]; split
      · show _ = _
        rw [c₃, tagging_early bt (by omega)]; rfl
      · trivial
    · rw [if_neg c₃]; split
      swap; · trivial
      rename_i r x e₁ e₂
      refine ⟨rfl, by rw [auditAt, if_neg bt]; exact e₁, _, e₂, ?_⟩
      by_cases c : a.proc.depth ≤ 1
      · rw [if_pos c] at em; subst em; exact .inl ⟨c, rfl, by simp⟩
      · rw [if_neg c] at em; subst em
        refine .inr ⟨c, _, ?_, rfl, rfl⟩
        simp only [List.length_take, List.length_drop]; omega
  | _ => trivial
end MoulinMajority.Sealed.OnBytes.Chosen.Core
