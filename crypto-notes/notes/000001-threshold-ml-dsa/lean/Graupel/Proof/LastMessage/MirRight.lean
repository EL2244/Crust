import Graupel.Proof.LastMessage.MirLeft
import Graupel.Proof.LastMessage.QuietTracks
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the games below the layer, with the record of last messages -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α β Q Z : Type} {R : Q → Type} {V : Z → Type}
open Graupel.Proof.Up (beside avg_under)
open Graupel.LastMessage (Stays Does Watched Tracks sideOk sideNote onLeft watch waveOf)

/-! ## Programs whose calls are known -/
abbrev Makes (c : Q → Prop) (P : α → Prop) (p : Prog Q R α) : Prop := Does (fun _ _ => True) c P p
theorem Makes.via {Q' : Type} {R' : Q' → Type} {c : Q → Prop} {c' : Q' → Prop} {P : α → Prop} {p : Prog Q R α}
    {g : (x : Q) → Prog Q' R' (R x)} (h : Makes c P p) (u : ∀ x, c x → Makes c' (fun _ => True) (g x)) : Makes c' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (u x h.1).then fun r => ih r (h.2 r trivial)
theorem Makes.stays {σ : Type} {c : Q → Prop} {P : α → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {note : (x : Q) → R x → σ → σ}
    {J : σ → Prop} (h : Makes (onLeft c) P p) (keep : ∀ x r s, c x → J s → J (note x r s)) :
    ∀ s, J s → Stays (fun _ _ => True) (sideNote note) (fun a s => P a ∧ J s) p s := by
  induction p with
  | ret a => exact fun s j => ⟨h, j⟩
  | draw _ k ih => exact fun s j b => ih b (h b) s j
  | ask x k ih => exact fun s j r _ => ih r (h.2 r trivial) _ (by cases x; exacts [keep _ _ _ h.1 j, j])
def Open : Call E ⊕ Below (E := E) T N C → Prop | .inr (.close ..) => False | _ => True
theorem makes_along {c} {L : ByAttempt α} {f : Attempt → α → Mixed (E := E) T N C (Option β)}
    (h : ∀ a v, L a = some v → Makes c (fun _ => True) (f a v)) : Makes c (fun _ => True) (along L f) :=
  Does.each fun a => by
    cases e : L a
    exacts [trivial, h a _ e]
theorem makes_own (p : Code E α) : Makes Open (fun _ => True) (own (T := T) (N := N) (C := C) p) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask z k ih => exact ⟨trivial, fun r _ => ih r⟩
/-- Step W3 alone sends last messages. -/
theorem thin_closes (s : State E) (g : Numbers) (r : ℕ) (x : Input) :
    Makes Open (fun _ => True) (thin (T := T) (N := N) (C := C) F s g r x) ∨ ∃ t rid v live v', s.run r = .told t rid v live ∧
      x = .values v' ∧ s.Alive rid ∧ Makes (fun y => ∃ a, (live a).isSome ∧ y = .inr (.close (g.batch rid) a v'))
        (fun y => ∃ z, y.1 = .responseShares z) (thin (T := T) (N := N) (C := C) F s g r x) := by
  unfold thin
  dsimp only
  split
  case h_7 e =>
    split_ifs with a b
    · exact .inr ⟨_, _, _, _, _, e, rfl, a, Does.over (makes_along fun a _ u => ⟨⟨a, by rw [u]; rfl, rfl⟩, fun _ _ => trivial⟩) fun _ => ⟨_, rfl⟩⟩
    all_goals exact .inl trivial
  all_goals
    left
    repeat' first
      | exact trivial
      | (with_reducible first | apply Does.then | apply Does.over
         · first
           | exact makes_own _
           | exact makes_along fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩
           | exact ⟨trivial, fun _ _ => trivial⟩
         intro _)
      | split

/-! ## The games -/
namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
def beneathOn (R : Two.Up.Held.Rosters S) (N : Wide.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) (v : Up.Held.Ends E Sign.Output) :=
  (((streams' S true).fix stream).under (Two.Whole.store C R N H (fun (a : Sign.Output) _ _ => a) v) g).under
    (Reductions.control R N C Sign.Output) fun e => e.elim
/-- The games below the layer, with the last step that reads no list. -/
def blindOn (R : Two.Up.Held.Rosters S) (N : Wide.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :
    Up.Fix (Two.Up.Given S) (Wide.Call.Reply (C := C) (S := S)) Sign.Output :=
  let B := beneathOn R N H stream g Up.Held.forging
  ⟨B.σ, B.first, B.host, (beneathOn R N H stream g valid).fin⟩
def blind := blindOn G.R G.N G.H G.stream G.cells
def watched := G.blind.under (watch G.R C) fun e => e.elim
end Low
namespace Ground
variable (G : Ground F T N C)
/-- The ideal game for the later moment differs from the first in its last step alone. -/
def finLate (f : Forgery types) (s : Config (scheme F T N) × Seen E) : ℝ≥0∞ :=
  ((ideal F T N .answered C true).fix G.cells).fin f s
def rightLate := G.low.watched.under (toWide F T N C) G.side
def pk : PK := LastMessage.key G.keys.table.rho G.keys.table.T
def noting (y : Below (E := E) T N C) (r : y.Reply) (s : Watched) : Watched := s.next G.mu y r
variable {G}
theorem gives_mu (pk : PK) (m : Bytes) (u : G.low.beneath.σ) : Gives (Up.beside (V := Nothing) (fun e => e.elim)
    G.low.beneath.host) u (muBelow pk m) (muOf (hashOf G.low.top) pk m) := fun _ _ =>
  Sign.yields_digest (v := hashOf G.low.top) (fun _ _ => (val_bind ..).trans ((val_call _ (Sum.inl (Wide.Call.ora _)) ..).trans
    (below_ora ..))) pk m
theorem watched_ask (pk : PK) (y : Below (E := E) T N C) (s : Watched) (u : G.low.beneath.σ) (Φ) :
    avg (G.low.watched.host y ((pk, s), u)) Φ =
      avg (G.low.beneath.host y u) fun r => Φ (r.1, (pk, s.next (muOf (hashOf G.low.top) pk) y r.1), r.2) := by
  refine (avg_under ..).trans ((val_bind ..).trans ((val_call _ (Sum.inl y) ..).trans (congrArg _ (funext fun r => (val_map ..).trans ?_))))
  obtain e | ⟨m, e, e'⟩ := s.after_eq (muOf (hashOf G.low.top) pk) pk y r.1 <;> refine (congrArg (Hop.val _ _ · _) e).trans ?_
  · exact val_pure ..
  · rw [e']; exact (gives_mu pk m r.2 _ _ _).trans (val_pure ..)
theorem ops_ora (z) (Φ) (o : G.low.ops.σ) : avg (G.low.ops.host (.ora z) o) Φ = Φ (G.below z, o) := by
  obtain ⟨⟨⟨κ, st, inputs⟩, lots, drawn⟩, read⟩ := o
  refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
  exact (Low.val_seal (G := G.low) (.ora z) _).trans (avg_pure ..)
theorem eq_of_avg {p : PMF α} {a : α} (h : ∀ Φ, avg p Φ = Φ a) : ∀ r ∈ p.support, r = a := fun r m => by_contra fun n => by
  have := (h fun x => if x = a then 0 else 1).trans (if_pos rfl)
  exact m (by simpa [n] using ENNReal.tsum_eq_zero.1 this r)
/-- The record follows the memory below. -/
def Follows (G : Ground F T N C) (s : Watched) (u : G.low.beneath.σ) : Prop :=
  Tracks G.low.R G.low.N G.mu s u.1.2 ∧ u.1.1.pk.encode = G.pk.encode
theorem Follows.step {s u} (h : G.Follows s u) (y) : ∀ r ∈ (G.low.beneath.host y u).support, G.Follows (G.noting y r.1 s) r.2 := by
  intro r m
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have d := (answer_step G.low.R G.low.N (hashOf G.low.top) G.pk (T := Up.Held.added u.1.1 (u.1.2.e.getD 0)) h.2 y u.1.2).map
    (f := fun r => (r.1, u.1.1, r.2)) (P' := fun r => r.2.1 = u.1.1 ∧ Step G.low.R G.low.N G.mu y u.1.2 r.1 r.2.2)
    fun _ a => ⟨rfl, by exact a.2⟩
  obtain ⟨a, b⟩ := Does.support (h := G.low.above) (fun x o r m => by
    rcases x with x | e
    swap; · exact e.elim
    cases x
    case ora z =>
      cases eq_of_avg (ops_ora z · o) r m
      rcases z with (((z | z) | z) | z) | z
      · cases z; exacts [fun _ => rfl, trivial]
      all_goals trivial
    all_goals trivial) d u.2 v hv
  exact ⟨tracks_next h.1 b, (congrArg (·.pk.encode) a).trans h.2⟩
/-- The record changes nothing below, and it meets what holds of all runs. -/
theorem watched_ge {P : α → Watched → Prop} {p : Lower (E := E) T N C α} (X) : ∀ s u,
    Stays (fun _ _ => True) (sideNote G.noting) P p s → G.Follows s u →
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ s, ⨅ _ : P a s ∧ G.Follows s u, X a ((G.pk, s), u)) p u ≤
      Hop.val (Up.beside G.side G.low.watched.host) X p ((G.pk, s), u) := by
  induction p with
  | ret a => exact fun s u h f => (val_ret ..).trans_le ((iInf₂_le s ⟨h, f⟩).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun s u h f => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s u (h b) f).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun s u h f => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact (avg_le_avg fun r m => ih r.1 (G.noting y r.1 s) r.2 (h _ trivial) (f.step y r m)).trans_eq (watched_ask ..).symm
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ s u (h _ trivial) f
/-- A last message that a move adds to the record. -/
def Added (H H' : Holding F T N) (s : Watched) (d : Party × Last) : Prop := ∃ i run v' z t rid v live a e,
  ¬ H.log.Corrupt i ∧ (H.state i).run run = .told t rid v live ∧ (H.state i).Alive rid ∧ (live a).isSome ∧
  Event.step (S := scheme F T N) i run (.inr (Input.values v')) (Output.responseShares z) [] ∈ H'.log.events ∧
  s.signing ((H.numbers i).batch rid) a = some e ∧ d = (e.1, e.2, s.seeds ((H.numbers i).batch rid) a, v', a)
theorem thinning_adds (x : Move (scheme F T N)) (H : Holding F T N) (s : Watched) :
    Stays (fun _ _ => True) (sideNote G.noting) (fun r s' => H.log.events ⊆ r.2.log.events ∧
      ∀ d ∈ s'.closed, d ∈ s.closed ∨ Added H r.2 s d) (thinning F T N C x H) s := by
  have shut {α : Type} {P : α → Prop} {p : Lower (E := E) T N C α} (h : Makes (onLeft fun y => Open (.inr y)) P p) :=
    h.stays (note := G.noting) (J := fun s' => s'.closed = s.closed) (fun y r s' c j => by
      obtain e | ⟨_, _, _, rfl, -⟩ := s'.next_closed G.mu y r
      exacts [e.trans j, c.elim]) s rfl
  have rel (z) : Makes (onLeft fun y => Open (.inr y)) (fun _ => True) (relay (E := E) T N C z) := by
    cases z <;> exact ⟨trivial, fun _ _ => trivial⟩
  have same : H.log.events ⊆ H.log.events ∧ ∀ d ∈ s.closed, d ∈ s.closed ∨ Added H H s d := ⟨List.Subset.refl _, fun _ => .inl⟩
  cases x with
  | oracle z => exact .bind ((shut (rel z)).mono fun _ _ u => ⟨same.1, fun d m => .inl (u.2 ▸ m)⟩)
  | corrupt i => exact same
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [thinning]
    split_ifs with ok
    swap; · exact same
    cases e : input (H.state i).secrets x with
    | none => exact ⟨List.subset_cons_self .., fun _ => .inl⟩
    | some x' =>
      obtain h | ⟨t, rid, v, live, v', a, rfl, b, h⟩ := thin_closes (F := F) (T := T) (N := N) (C := C) (H.state i) (H.numbers i) run x'
      · refine .bind ((shut (h.via ?_)).mono fun _ _ u => ⟨List.subset_cons_self .., fun d m => .inl (u.2 ▸ m)⟩)
        rintro ((z | z | ⟨j, z⟩) | y) c
        · exact rel z
        · trivial
        · show Makes _ _ (if _ then _ else _); split_ifs; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
        · exact ⟨c, fun _ _ => trivial⟩
      let n := (H.numbers i).batch rid
      refine .bind (((h.via (c' := onLeft fun y => ∃ a, (live a).isSome ∧ y = .close n a v') ?_).stays (note := G.noting)
        (J := fun s' => s'.signing = s.signing ∧ s'.seeds = s.seeds ∧ ∀ d ∈ s'.closed, d ∈ s.closed ∨ ∃ a e, (live a).isSome ∧
          s.signing n a = some e ∧ d = (e.1, e.2, s.seeds n a, v', a)) ?_ s ⟨rfl, rfl, fun _ => .inl⟩).mono ?_)
      · rintro _ ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
      · rintro _ r s' ⟨a, c, rfl⟩ j
        cases r
        · exact j
        refine ⟨j.1, j.2.1, fun d m => (List.mem_append.1 m).elim (fun m => .inr ?_) (j.2.2 d)⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
        exact ⟨a, e, c, j.1 ▸ Option.mem_toList.1 he, by rw [j.2.1]⟩
      · rintro y s' ⟨⟨z, out⟩, -, -, j⟩
        refine ⟨List.subset_cons_self .., fun d m => (j d m).imp_right fun ⟨k, e', c, w, q⟩ =>
          ⟨i, run, v', z, t, rid, v, live, k, e', ok.1, a, b, c, List.mem_cons.2 (.inl ?_), w, q⟩⟩
        rw [input_values e, out]; rfl
end Ground
end Graupel.Mirror
