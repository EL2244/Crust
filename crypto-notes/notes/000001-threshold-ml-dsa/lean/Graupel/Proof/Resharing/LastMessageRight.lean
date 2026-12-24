import Graupel.Proof.LastMessage.MirRight
import Graupel.Proof.Resharing.LastMessageLeft
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel across resharing: the games below the layer, with the record of last messages -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under hashOf val_call)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Reshare.Runs
open Graupel.Mirror (Under)
open Graupel.Mirror (Makes Low Gives thin_closes)
open Graupel.LastMessage (Stays Does Watched Tracks sideNote onLeft watch)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β : Type}

/-! ## Step W3 alone sends last messages -/
def Open : Ask E L kem.CT ⊕ Below E C → Prop | .inr (.close ..) => False | _ => True
theorem makes_own (p : Steps E L kem.CT α) : Makes Open (fun _ => True) (own (C := C) p) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask z k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem makes_hand (x) : Makes Open (fun _ => True) (hand (E := E) (kem := kem) (C := C) x) := ⟨trivial, fun _ _ => trivial⟩
theorem makes_lean (c g u r x) : Makes Open (fun _ => True) (lean F C c g u r x) := by
  unfold lean
  dsimp only
  repeat' first
    | exact trivial
    | (with_reducible first | apply Does.then | apply Does.over
       · first | exact makes_own _ | exact makes_hand _ | exact Does.over (makes_own _) fun _ => trivial | exact ⟨trivial, fun _ _ => trivial⟩
       intro _)
    | split
theorem steer_closes (f : Flags L) (c : Core E L) (g u r) (x : In L kem) :
    Makes Open (fun _ => True) (steer F C f c g u r x) ∨ ∃ st t rid v live v', f.Holds c.seat ∧ c.held = some st ∧
      st.run r = .told t rid v live ∧ x = .inr (.inl (.values v')) ∧ st.Alive rid ∧
      Makes (fun y => ∃ a, (live a).isSome ∧ y = .inr (.close ((u.numbers c.seat).batch rid) a v'))
        (fun y => ∃ z, y.1 = .inl (.responseShares z)) (steer F C f c g u r x) := by
  unfold steer
  split_ifs with boxed
  swap; · exact .inl (Does.over (makes_own _) fun _ => trivial)
  unfold slim
  dsimp only
  split
  · exact .inl trivial
  next y e =>
    cases held : c.held with
    | none => exact .inl trivial
    | some st =>
      obtain h | ⟨t, rid, v, live, v', a, rfl, b, h⟩ := thin_closes (F := F.base) (T := L.t 0) (N := L.n 0) (C := bad C 0) st
        (u.numbers c.seat) r y
      · refine .inl (Does.over (h.via ?_ |>.mono fun _ _ => trivial) fun _ => trivial)
        rintro (y | y) o
        · exact makes_own _
        · cases y <;> first | exact o.elim | exact ⟨trivial, fun _ _ => trivial⟩
      · refine .inr ⟨st, t, rid, v, live, v', by simpa only [Boxed, e] using boxed, rfl, a, action_input e ⟨nofun, nofun⟩, b,
          Does.bind (h.via ?_) fun _ ⟨z, o⟩ => ⟨z, congrArg _ o⟩⟩
        rintro _ ⟨a, m, rfl⟩
        exact ⟨⟨a, m, rfl⟩, fun _ _ => trivial⟩
  · refine .inl (Does.ite (fun _ => ?_) fun _ => trivial)
    cases c.role _
    · trivial
    refine Does.then (makes_own _) fun _ => Does.ite (fun _ => ?_) fun _ => ?_ <;>
      exact Does.then (Does.over (makes_hand _) fun _ => trivial) fun _ => trivial
  · exact .inl (Does.over (makes_lean ..) fun _ => trivial)
theorem makes_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Prop} {c' : Q' → Prop} {P : α → Prop} {p : Prog Q R α}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (a : Makes c P p) (u : ∀ x s, c x → Makes c' (fun _ => True) (h x s)) :
    ∀ s, Makes c' (fun y => P y.1) (p.serve h s) := by
  induction p with
  | ret y => exact fun _ => a
  | draw _ k ih => exact fun s b => ih b (a b) s
  | ask x k ih => exact fun s => (u x s a.1).then fun r => ih r.1 (a.2 r.1 trivial) r.2
theorem makes_relay {c} (h : ∀ z, c (Wide.Call.ora z)) (z : Oracles) :
    Makes (onLeft c) (fun _ => True) (relay (E := E) (kem := kem) C z) := by
  rcases z with z | z
  · cases z <;> first | exact ⟨h _, fun _ _ => trivial⟩ | exact ⟨trivial, fun _ _ => trivial⟩
  · exact ⟨trivial, fun _ _ => trivial⟩
theorem makes_key {c} (k : Setting L kem) (s x v) : Makes (onLeft c) (fun _ => True) (answering F C k s (.inl (.key x)) v) := by
  have e : answering F C k s (.inl (.key x)) v = (vault F C 6 true (means (V := Spot.Ans) k.1 fun n o x =>
      if (x matches .base _) ∧ k.2.Holds s then call (.inr o, x) else steered k.2 s call n o x) (s, x) v).via
      fun c => call (R := Two Wide.Call.Reply Side.Ans) (Sum.inr (Sum.inr c)) := by
    rw [Keys.vault_via, means_via]
    unfold steered
    simp only [via_ite, hidden_via, via_call]
    rfl
  rw [e]
  exact Does.via (fun z => Does.ask (x := Sum.inr (Sum.inr z)) trivial) _
/-- A last message that a move adds to the record. -/
def Added (H H' : Holding F) (s : Watched) (d : Party × Last) : Prop := ∃ i run v' z st t rid v live a e,
  let n := (H.ghost.numbers (H.core i).seat).batch rid
  ¬ H.log.Corrupt i ∧ H.flags.Holds (H.core i).seat ∧ (H.core i).held = some st ∧ st.run run = .told t rid v live ∧ st.Alive rid ∧
  (live a).isSome ∧ Event.step (S := scheme F) i run (.inr (.inl (Input.values v'))) (Sum.inl (Output.responseShares z)) [] ∈
    H'.log.events ∧ s.signing n a = some e ∧ d = (e.1, e.2, s.seeds n a, v', a)
theorem layer_adds (μ : Bytes → Bytes) (x : Move (scheme F)) (k : Lasting L kem) (H : Holding F) (s : Watched) :
    Stays (fun _ _ => True) (sideNote fun y r s => Watched.next μ s y r) (fun r s' => H.log.events ⊆ r.2.2.log.events ∧
      ∀ d ∈ s'.closed, d ∈ s.closed ∨ Added H r.2.2 s d) ((toWide F C).host x (k, H)) s := by
  have shut {α : Type} {P : α → Prop} {p : Lower E L kem C α} (h : Makes (onLeft fun y => Open (kem := kem) (.inr y)) P p) :=
    h.stays (note := fun y r s => Watched.next μ s y r) (J := fun s' => s'.closed = s.closed) (fun y r s' c j => by
      obtain e | ⟨_, _, _, rfl, -⟩ := s'.next_closed μ y r
      exacts [e.trans j, c.elim]) s rfl
  have same : H.log.events ⊆ H.log.events ∧ ∀ d ∈ s.closed, d ∈ s.closed ∨ Added H H s d := ⟨List.Subset.refl _, fun _ => .inl⟩
  cases x with
  | oracle z => exact .bind ((shut (makes_relay (fun _ => trivial) z)).mono fun _ _ u => ⟨same.1, fun d m => .inl (u.2 ▸ m)⟩)
  | corrupt i => exact same
  | ideal _ x => exact x.elim
  | step i run x =>
    show Stays _ _ _ (if _ then _ <$> Prog.serve (answering F C (k, H.flags) i) _ _ else _) _
    by_cases ok : Allowed F H.log i run x
    swap; · exact (congrArg (Stays _ _ _ · s) (if_neg ok)).mpr same
    refine (congrArg (Stays _ _ _ · s) (if_pos ok)).mpr ?_
    obtain h | ⟨st, t, rid, v, live, v', holds, held, a, rfl, b, h⟩ :=
      steer_closes (F := F) (C := C) H.flags (H.core i) (H.vault.ring i) H.ghost run x
    · refine .bind ((shut (makes_serve h ?_ _)).mono fun _ _ u => ⟨List.subset_cons_self .., fun d m => .inl (u.2 ▸ m)⟩)
      rintro ((z | z | z) | y) w c
      exacts [Does.over (makes_relay (fun _ => trivial) z) fun _ => trivial, trivial, makes_key .., ⟨c, fun _ _ => trivial⟩]
    let n := (H.ghost.numbers (H.core i).seat).batch rid
    refine .bind (((makes_serve (c' := onLeft fun y => ∃ a, (live a).isSome ∧ y = .close n a v') h ?_ _).stays
      (note := fun y r s => Watched.next μ s y r) (J := fun s' => s'.signing = s.signing ∧ s'.seeds = s.seeds ∧ ∀ d ∈ s'.closed,
        d ∈ s.closed ∨ ∃ a e, (live a).isSome ∧ s.signing n a = some e ∧ d = (e.1, e.2, s.seeds n a, v', a)) ?_ s
      ⟨rfl, rfl, fun _ => .inl⟩).mono ?_)
    · rintro _ w ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
    · rintro _ r s' ⟨a, c, rfl⟩ j
      cases r
      · exact j
      refine ⟨j.1, j.2.1, fun d m => (List.mem_append.1 m).elim (fun m => .inr ?_) (j.2.2 d)⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
      exact ⟨a, e, c, j.1 ▸ Option.mem_toList.1 he, by rw [j.2.1]⟩
    · rintro y s' ⟨⟨z, out⟩, -, -, j⟩
      refine ⟨List.subset_cons_self .., fun d m => (j d m).imp_right fun ⟨k, e', c, w, q⟩ =>
        ⟨i, run, v', z, st, t, rid, v, live, k, e', ok.1, holds, held, a, b, c, List.mem_cons.2 (.inl ?_), w, q⟩⟩
      rw [out]; rfl

/-! ## The games -/
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine)
def rightLate := (g.bare κ).low.watched.under (toWide F C) g.side
def pk (κ : Up.Keys engine) : PK := LastMessage.key κ.table.rho κ.table.T
def mu : Bytes → Bytes := muOf (hashOf (g.bare κ).low.top) (pk κ)
variable {g κ}
theorem gives_mu (p : PK) (m : Bytes) (u : (g.bare κ).low.beneath.σ) : Gives (Up.beside (V := Nothing) (fun e => e.elim)
    (g.bare κ).low.beneath.host) u (muBelow p m) (muOf (hashOf (g.bare κ).low.top) p m) := fun _ _ =>
  Sign.yields_digest (v := hashOf (g.bare κ).low.top) (fun _ _ => (val_bind ..).trans
    ((val_call _ (Sum.inl (Wide.Call.ora _)) ..).trans (g.below_ora ..))) p m
theorem watched_ask (p : PK) (y : Below E C) (s : Watched) (u : (g.bare κ).low.beneath.σ) (Φ) :
    avg ((g.bare κ).low.watched.host y ((p, s), u)) Φ = avg ((g.bare κ).low.beneath.host y u) fun r =>
      Φ (r.1, (p, s.next (muOf (hashOf (g.bare κ).low.top) p) y r.1), r.2) := by
  refine (avg_under ..).trans ((val_bind ..).trans ((val_call _ (Sum.inl y) ..).trans (congrArg _ (funext fun r => (val_map ..).trans ?_))))
  obtain e | ⟨m, e, e'⟩ := s.after_eq (muOf (hashOf (g.bare κ).low.top) p) p y r.1 <;> refine (congrArg (Hop.val _ _ · _) e).trans ?_
  · exact val_pure ..
  · rw [e']; exact (gives_mu p m r.2 _ _ _).trans (val_pure ..)
theorem ops_ora (z) (Φ) (o : (g.bare κ).low.ops.σ) : avg ((g.bare κ).low.ops.host (.ora z) o) Φ = Φ (g.below z, o) := by
  obtain ⟨⟨⟨κ', st, inputs⟩, lots, drawn⟩, read⟩ := o
  refine (avg_under ..).trans ((val_map ..).trans ((Graupel.Mirror.val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
  exact (Low.val_seal (G := (g.bare κ).low) (.ora z) _).trans (avg_pure ..)
variable (g κ) in
/-- The record follows the memory below. -/
def Follows (s : Watched) (u : (g.bare κ).low.beneath.σ) : Prop :=
  Tracks (rosters E C) (links F C) (g.mu κ) s u.1.2 ∧ u.1.1.pk.encode = (pk κ).encode
theorem Follows.step {s u} (h : g.Follows κ s u) (y) :
    ∀ r ∈ ((g.bare κ).low.beneath.host y u).support, g.Follows κ (s.next (g.mu κ) y r.1) r.2 := by
  intro r m
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have d := (answer_step (rosters E C) (links F C) (hashOf (g.bare κ).low.top) (pk κ)
    (T := Up.Held.added u.1.1 (u.1.2.e.getD 0)) h.2 y u.1.2).map (f := fun r => (r.1, u.1.1, r.2))
    (P' := fun r => r.2.1 = u.1.1 ∧ Step (rosters E C) (links F C) (g.mu κ) y u.1.2 r.1 r.2.2) fun _ a => ⟨rfl, by exact a.2⟩
  obtain ⟨a, b⟩ := Does.support (h := (g.bare κ).low.above) (fun x o r m => by
    rcases x with x | e
    swap; · exact e.elim
    cases x
    case ora z =>
      cases Graupel.Mirror.Ground.eq_of_avg (ops_ora z · o) r m
      rcases z with (((z | z) | z) | z) | z
      · cases z; exacts [fun _ => rfl, trivial]
      all_goals trivial
    all_goals trivial) d u.2 v hv
  exact ⟨tracks_next h.1 b, (congrArg (·.pk.encode) a).trans h.2⟩
/-- The record changes nothing below, and it meets what holds of all runs. -/
theorem watched_ge {P : α → Watched → Prop} {p : Lower E L kem C α} (X) : ∀ s u,
    Stays (fun _ _ => True) (sideNote fun y r s => Watched.next (g.mu κ) s y r) P p s → g.Follows κ s u →
    Hop.val (Up.beside g.side (g.bare κ).low.beneath.host) (fun a u => ⨅ s, ⨅ _ : P a s ∧ g.Follows κ s u, X a ((pk κ, s), u)) p u ≤
      Hop.val (Up.beside g.side (g.bare κ).low.watched.host) X p ((pk κ, s), u) := by
  induction p with
  | ret a => exact fun s u h f => (val_ret ..).trans_le ((iInf₂_le s ⟨h, f⟩).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun s u h f => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s u (h b) f).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun s u h f => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact (avg_le_avg fun r m => ih r.1 (s.next (g.mu κ) y r.1) r.2 (h _ trivial) (f.step y r m)).trans_eq (watched_ask ..).symm
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ s u (h _ trivial) f
end Tables
end Graupel.Reshare.Mirror
