import Refine.Freshet.Proof.Carry.Hidden.Relink
import Refine.Freshet.Proof.Carry.Forged
/-! # Other hidden values give the same replies -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Frame
open _root_.RangeKeys (leaves_any leaves_map)

/-- The seed and the salts of one dealing, and of all dealings. -/
abbrev Secret (Y : Setting) := Dig × (Party Y → Lot Y → Fin 32 → Fin 256)
abbrev Store (Y : Setting) := Fin Y.U → Party Y → Secret Y
def resalt (v : Lot Y → Fin 32 → Fin 256) (sh : Lot Y → Prop) (e : Link Y) : Link Y := { e with grain := fun b => if sh b then e.grain b else v b }
/-- The seeds, and the salts that are not shown, come from S. -/
def fill (S : Store Y) (sh : Salts Y) (t : Kept Y) : Kept Y :=
  relink (fun κ i m => ((t.notes κ i).links m).map (resalt ((S κ i).2 m) (sh κ i m))) (fun κ i => (t.notes κ i).seed.map fun _ => (S κ i).1) t
def put (κ : Fin Y.U) (l : Party Y) (h : Secret Y) (S : Store Y) : Store Y := update S κ (update (S κ) l h)
def _root_.Refine.Freshet.Whole.Fresh.with (R : Fresh Y) (h : Secret Y) : Fresh Y := { R with seed := h.1, grain := h.2 }
variable {L : Links Y} {D : Fin Y.U → Party Y → Option Dig} {g : Group} {κ : Fin Y.U} {l : Party Y} {R R' : Fresh Y} {t t' : Kept Y} {S : Store Y}
  {sh : Salts Y} {c : Ask} {x x' : Local} {a : Rho × Mat} {pub : Party Y → Bytes}

/-- The step is a dealing that passes. -/
def Deals (x : Local) (c : Ask) (x' : Local) : Prop := ∃ z req w, x = .joined z ∧ c = .deal req ∧ x' = .dealt w
theorem after_keeps (h : ¬ Deals x c x') (n : Notes Y) (got y) : (n.after g l R got x c x' y).links = n.links ∧
    (n.after g l R got x c x' y).seed = n.seed ∧ ∀ A B, Notes.after g { n with links := A, seed := B } l R' got x c x' y =
      { n.after g l R got x c x' y with links := A, seed := B } := by
  unfold Notes.after
  split
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact (h ⟨_, _, _, rfl, rfl, rfl⟩).elim
  · split
    · split <;> exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  all_goals exact ⟨rfl, rfl, fun _ _ => rfl⟩
/-- The links and seeds of t' are those of t. -/
def Same (t t' : Kept Y) : Prop := ∀ κ i, (t'.notes κ i).links = (t.notes κ i).links ∧ (t'.notes κ i).seed = (t.notes κ i).seed
theorem relayed_same {v : Served Y} (h : ¬ Deals x c v.1) : Same t (relayed g κ l R t x c v) := fun κ' j => by
  by_cases e : (κ', j) = (κ, l)
  · cases e; rw [relayed_notes]; exact ⟨(after_keeps (R' := R) h ..).1, (after_keeps (R' := R) h ..).2.1⟩
  · rw [show (relayed g κ l R t x c v).notes κ' j = _ from update_away _ _ e]; exact ⟨rfl, rfl⟩
def fillNote (h : Secret Y) (sh : Party Y → Lot Y → Prop) (n : Notes Y) : Notes Y :=
  { n with links := fun m => (n.links m).map (resalt (h.2 m) (sh m)), seed := n.seed.map fun _ => h.1 }
theorem fill_notes (κ i) : (fill S sh t).notes κ i = fillNote (S κ i) (sh κ i) (t.notes κ i) := rfl
theorem relayed_away {v : Served Y} {κ' j} (e : (κ', j) ≠ (κ, l)) : (relayed g κ l R t x c v).notes κ' j = t.notes κ' j := update_away _ _ e
theorem relayed_ext {v : Served Y} {S'} (own : (fillNote (S κ l) (sh κ l) (t.notes κ l)).after g l R' v.2.2.2.1 x c v.1 (replyOf v.2.1) =
      fillNote (S' κ l) (sh κ l) ((t.notes κ l).after g l R v.2.2.2.1 x c v.1 (replyOf v.2.1))) (away : ∀ κ' j, (κ', j) ≠ (κ, l) → S' κ' j = S κ' j) :
    relayed g κ l R' (fill S sh t) x c (onKept (relink L D) v) = fill S' sh (relayed g κ l R t x c v) := by
  have : (relayed g κ l R' (fill S sh t) x c (onKept (relink L D) v)).notes = (fill S' sh (relayed g κ l R t x c v)).notes := funext₂ fun κ' j => by
    rw [fill_notes]
    by_cases e : (κ', j) = (κ, l)
    · cases e; rw [relayed_notes, relayed_notes]; exact own
    · rw [relayed_away e, relayed_away e, away _ _ e]; rfl
  exact congrArg (fun N => ({ relayed g κ l R t x c v with notes := N } : Kept Y)) this
theorem relayed_fill {v : Served Y} (h : ¬ Deals x c v.1) :
    relayed g κ l R (fill S sh t) x c (onKept (relink L D) v) = fill S sh (relayed g κ l R t x c v) := by
  refine relayed_ext ?_ fun _ _ _ => rfl
  obtain ⟨h1, h2, h3⟩ := after_keeps (g := g) (l := l) (R := R) (R' := R) h (t.notes κ l) v.2.2.2.1 (replyOf v.2.1)
  rw [fillNote, h3, fillNote, h1, h2]
variable (g κ l R t c) in
/-- A request, once its fresh values are drawn. -/
def answer : Below Y ((Said × More Y) × Kept Y) := let x := t.hall.enter id .idle .gone κ l c
  serves g κ l R t x c >>= fun v => if ¬ t.hall.Admits κ c v.1 then pure ((none, none), t) else
    (fun said => ((said, v.2.2.1), relayed g κ l R t x c v)) <$> signed (askSign l) v.2.1
theorem relay_answer {mb} (hm : t.members = some mb) (h : ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits)) :
    relay a pub (.ask κ l c) t = sample (Fresh.law Y) >>= fun R => answer (Y.group mb a) κ l R t c := relay_ask hm h
theorem answer_fill (hd : ∀ req z, c = .deal req → t.hall.proc κ l ≠ .joined z) (hs : ∀ z d, t.hall.proc κ l = .spared z → c = .show d →
      (filledIn t κ l z).show (shower (fun j => ((fill S sh t).notes κ j).links l) l) g (bytes d.val) =
        (filledIn t κ l z).show (shower (fun j => (t.notes κ j).links l) l) g (bytes d.val)) :
    answer g κ l R (fill S sh t) c = (fun r => (r.1, fill S sh r.2)) <$> answer g κ l R t c := by
  unfold answer
  dsimp only
  have := serves_relink (g := g) (κ := κ) (l := l) (R := R) (t := t) (t.hall.enter id .idle .gone κ l c) c
    (L := fun κ i => ((fill S sh t).notes κ i).links) (D := fun κ i => ((fill S sh t).notes κ i).seed) fun z d e e' => hs z d (by subst e'; exact e) e'
  rw [show (fill S sh t).hall = t.hall from rfl, show serves g κ l R (fill S sh t) _ c = _ from this, bind_map_left]
  refine comm_bind fun v => comm_ite (fun _ => rfl) fun _ => ?_
  rw [Functor.map_map]
  refine congrArg (· <$> _) (funext fun said => congrArg (Prod.mk _) ?_)
  exact relayed_fill fun ⟨z, req, _, e, e', _⟩ => hd req z e' (by subst e'; exact e)
/-- The move asks a party that has joined for its dealing. -/
def Asks (t : Kept Y) (y : Move Y) : Prop := ∃ κ l req z, ∃ mb ∈ t.members, y = .ask κ l (.deal req) ∧
  ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ (Ask.deal req).Fits) ∧ t.hall.proc κ l = .joined z
theorem relay_fill (y : Move Y) (hd : ¬ Asks t y)
    (hs : ∀ κ l z d, ∀ mb ∈ t.members, ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ (Ask.show d).Fits) → t.hall.proc κ l = .spared z → y = .ask κ l (.show d) →
      (filledIn t κ l z).show (shower (fun j => ((fill S sh t).notes κ j).links l) l) (Y.group mb a) (bytes d.val) =
        (filledIn t κ l z).show (shower (fun j => (t.notes κ j).links l) l) (Y.group mb a) (bytes d.val)) :
    relay a pub y (fill S sh t) = (fun r => (r.1, fill S sh r.2)) <$> relay a pub y t := by
  cases y with
  | point z => rw [relay, relay]; exact comm_ite (fun _ => by rw [Functor.map_map]) fun _ => rfl
  | parcel κ i l pc =>
    rw [relay, relay, show (fill S sh t).members = t.members from rfl]
    split
    · exact comm_ite (fun _ => comm_bind fun _ => comm_bind fun _ => rfl) fun _ => rfl
    · rfl
  | enrol keys =>
    rw [relay, relay, show (fill S sh t).members = t.members from rfl]
    split
    · split <;> rfl
    · rfl
  | sign i b => rw [relay, relay]; exact comm_ite (fun _ => by rw [Functor.map_map]; rfl) fun _ => rfl
  | guess x => rfl
  | ask κ l c =>
    cases hm : t.members with
    | none => rw [relay, relay, show (fill S sh t).members = t.members from rfl, hm]; rfl
    | some mb =>
      by_cases run : t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits
      · rw [relay, relay, show (fill S sh t).members = t.members from rfl, hm]
        dsimp only
        rw [if_pos run, if_pos (show (fill S sh t).Stopped ∨ _ from run)]; rfl
      rw [relay_answer hm run, relay_answer (t := fill S sh t) hm run]
      exact comm_bind fun R => answer_fill (fun req z e c => hd ⟨κ, l, req, z, mb, hm, e ▸ rfl, e ▸ run, c⟩) fun z d e e' =>
        hs κ l z d mb hm (e' ▸ run) e (e' ▸ rfl)
/-- Each other move leaves links and seeds. -/
theorem relay_same (y : Move Y) (hd : ¬ Asks t y) : Leaves (fun r => Same t r.2) (relay a pub y t) := by
  have same : Same t t := fun _ _ => ⟨rfl, rfl⟩
  cases y with
  | point z => rw [relay]; split; exacts [leaves_map _ fun _ => same, same]
  | parcel κ i l pc =>
    rw [relay]; split
    · split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => same, same]
    · exact same
  | enrol keys =>
    rw [relay]; split
    · split <;> exact same
    · exact same
  | sign i b => rw [relay]; split; exacts [leaves_map _ fun _ => same, same]
  | guess x => exact same
  | ask κ l c =>
    cases hm : t.members with
    | none => rw [relay, hm]; exact same
    | some mb =>
      by_cases run : t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits
      · rw [relay, hm]; dsimp only; rw [if_pos run]; exact same
      rw [relay_answer hm run]
      refine leaves_any _ fun R => leaves_any _ fun v => ?_
      split
      · exact same
      · exact leaves_map _ fun _ => relayed_same fun ⟨z, req, _, e, e', _⟩ => hd ⟨κ, l, req, z, mb, hm, e' ▸ rfl, e' ▸ run, by subst e'; exact e⟩
variable (κ l R t t') in
/-- Only the notes of l change, and they stay or get the links and the seed of a dealing. -/
def Dealt : Prop := (∀ κ' j, (κ', j) ≠ (κ, l) → t'.notes κ' j = t.notes κ' j) ∧ (t'.notes κ l = t.notes κ l ∨
  ∀ m, ∃ e, (t'.notes κ l).links m = some e ∧ e.sid = (t.notes κ l).sid ∧ e.grain = R.grain m)
theorem answer_dealt {z : Joined} {req} (hz : t.hall.proc κ l = .joined z) : Leaves (fun r => Dealt κ l R t r.2) (answer g κ l R t (.deal req)) := by
  unfold answer
  dsimp only
  rw [show t.hall.enter id .idle .gone κ l (.deal req) = .joined z from hz]
  refine leaves_any _ fun v => ?_
  split
  · exact ⟨fun _ _ _ => rfl, .inl rfl⟩
  refine leaves_map _ fun _ => ⟨fun _ _ e => relayed_away e, ?_⟩
  rw [relayed_notes]
  obtain ⟨w, _⟩ := v
  cases w <;> first | exact .inl rfl | exact .inr fun m => ⟨_, rfl, rfl, rfl⟩
/-- A dealing with other hidden values. -/
theorem answer_deal {z : Joined} {req} {h : Secret Y} (hz : t.hall.proc κ l = .joined z) (none : ∀ m, (t.notes κ l).links m = none)
    (seed : (t.notes κ l).seed = .none) (new : ∀ m b, ¬ sh κ l m b) (hl : ∀ m ∉ Y.C, ∀ u,
      leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], u, h.2 m, R.leaf m⟩ l m)) g z.session.shape
          (sieve Y.O z.session.sid z.session.me (m.val + 1) u) [] =
        leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], u, R.grain m, R.leaf m⟩ l m)) g z.session.shape
          (sieve Y.O z.session.sid z.session.me (m.val + 1) u) []) :
    answer g κ l (R.with h) (fill S sh t) (.deal req) = (fun r => (r.1, fill (put κ l h S) sh r.2)) <$> answer g κ l R t (.deal req) := by
  unfold answer
  dsimp only
  rw [show (fill S sh t).hall = t.hall from rfl, show t.hall.enter id .idle .gone κ l (.deal req) = .joined z from hz,
    show serves g κ l (R.with h) (fill S sh t) (.joined z) (.deal req) = _ from joins_relink (deals_relink _ _ _ _ hl), bind_map_left]
  refine comm_bind fun v => comm_ite (fun c => (c trivial).elim) fun _ => ?_
  rw [Functor.map_map]
  refine congrArg (· <$> _) (funext fun said => congrArg (Prod.mk _) ?_)
  refine relayed_ext ?_ fun _ _ e => update_away _ _ e
  rw [put, update_at]
  obtain ⟨w, r, _, _, _⟩ := v
  have nil (u : Secret Y) : fillNote u (sh κ l) (t.notes κ l) = t.notes κ l := by
    rw [fillNote, seed, show (fun m => ((t.notes κ l).links m).map (resalt (u.2 m) (sh κ l m))) = (t.notes κ l).links from
      funext fun m => by rw [none]; rfl, Option.map_none, ← seed]
  rw [nil]
  cases w
  case dealt => simp only [Notes.after, fillNote, resalt, new, if_false, Option.map_some]; rfl
  all_goals exact (nil h).symm

end Refine.Freshet.Whole.Hid
