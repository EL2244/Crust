import Graupel.Proof.Release.MirrorRight
import Graupel.Proof.Strong.Box
import Graupel.Proof.Strong.Release.Upward
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the games below the layer, with the last messages and the picked points -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals hashOf avg_under first_under)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Commit (passes)
open Graupel.LastMessage (Does Step onLeft)
open Graupel.Release (Closing closings)
open Graupel.Release.Marks (Book Note Rooted Outruns freed answering answering_fst answering_step yields_steerAt)
open Graupel.OneMore (unpack)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}

namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
/-- The games below the layer, with the record and the last step that reads the released attempts. -/
def listingOn (R : Two.Up.Held.Rosters S) (N : Wide.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :=
  let B := ((streams' S true).fix stream).under (Two.Whole.store C R N H (fun (a : Sign.Output) _ _ => a) Up.Held.forging) g
  Up.Fix.under ⟨B.σ, B.first, B.host, (((streams' S true).fix stream).under (Release.Marks.store R N C H) g).fin⟩
    (Release.Marks.control R N C) fun e => e.elim
def listing := listingOn G.R G.N G.H G.stream G.cells
def booked (u : G.beneath.σ) (l : Book S) : G.listing.σ := ((u.1, l), u.2)
theorem listing_first (Φ) : avg G.listing.first Φ = avg G.beneath.first fun y => Φ (y.1, G.booked y.2 ([], [])) :=
  (first_under ..).trans (Eq.trans (congrArg _ (funext fun _ => val_map ..))
    (first_under G.ops _ _ fun y => Φ (y.1, G.booked y.2 ([], []))).symm)
theorem listing_fin (w : Floor C S) (o l) (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) : G.listing.fin o (G.booked (G.up w) l) = PMF.pure (decide (∃ f ∈ o,
      Outruns (freed G.R G.N G.keys G.T l) (muOf (hashOf G.top) G.keys.table.pk f.1) (unpack f.2.ct))) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (Release.Marks.fixed_against ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)

/-- Oracle calls and tests of openers get the answers of the tables. -/
def exactly : (y : Wide.Op C S ⊕ Empty) → Two Wide.Op.Reply Nothing y → Prop
  | .inl (.ora z), o => o = G.ora z
  | .inl (.test st c x), o => o = passes (S := seals C E) c (G.lot st x)
  | _, _ => True
theorem above_exact (y) (o : G.ops.σ) : ∀ r ∈ (G.above y o).support, G.exactly y r.1 := fun r m => by
  obtain ⟨⟨⟨κ, s, inputs⟩, lots, drawn⟩, read⟩ := o
  rcases y with x | e
  swap; · exact e.elim
  cases x <;> try trivial
  · next z =>
    refine congrArg Prod.fst (Ground.eq_of_avg (a := (G.ora z, ((κ, s, inputs), lots, drawn), read)) (fun _ => ?_) r m)
    refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
    exact (val_seal (G := G) (.ora z) _).trans (avg_pure ..)
  · next st c x =>
    refine congrArg Prod.fst (Ground.eq_of_avg (a := (passes (S := seals C E) c (G.lot st x), ((κ, s, inputs), lots, drawn), read))
      (fun _ => ?_) r m)
    refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
    exact (val_seal (G := G) (.test st c x) _).trans (avg_pure ..)
theorem yields_tested {δ X : Type} {ev : Wide.Above C S δ → X}
    (h : ∀ st c x, Yields ev (Wide.op (.test st c x)) (passes (S := seals C E) c (G.lot st x))) (P st L x) :
    Yields ev (Wide.tested P st L x) (G.opening P st L x) := by
  have := Yields.map (ev := ev)
    (fun y : Party → Option (Dig × Rounded) => if ∀ k ∈ P, (y k).isSome then some fun k => (y k).getD 0 else none)
    (.each (w := fun k => if k ∈ P then passes (S := seals C E) ((L k).getD 0) (G.lot (st k) ((x k).getD 0)) else none)
      (f := fun k => if k ∈ P then Wide.op (.test (st k) ((L k).getD 0) ((x k).getD 0)) else pure none) fun k => by
      split_ifs; exacts [h _ _ _, .pure _])
  refine (?_ : _ = G.opening P st L x) ▸ this
  by_cases a : ∀ k ∈ P, (G.lot (st k) ((x k).getD 0)).1 = (L k).getD 0
  · rw [opening, if_pos a, if_pos fun k m => by simp [m, passes, a k m]]
    congr 1; funext k
    by_cases m : k ∈ P <;> simp [m, passes, a k]
  · rw [opening, if_neg a, if_neg fun b => a fun k m => by simpa [m, passes] using b k m]
/-- The point of attempt i on the content c and the openers s. -/
def pointAt (A : Mat) (c : Wide.Content S) (s : Up.Seeds) (i : Fin 56) : Option Bytes := Release.Marks.spotOf G.top A c.mu
  ((c.reply i).1 - ∑ k ∈ c.task.set, (G.lot (.w (c.rid G.N) i k) ((s i k).getD 0)).2.2)
/-- The notes hold the points that the tables give, and only a request to pick a challenge writes one. -/
def Writes (A : Mat) (y : Wide.Call C S) (l : List (Note S)) : Prop :=
  (∀ n ∈ l, G.pointAt A n.1 n.2.1 n.2.2.1 = some n.2.2.2) ∧ ((∀ n i x, y ≠ .steer n i x) → l = [])
theorem answering_writes (T y m) :
    Does G.exactly (fun _ => True) (fun r => G.Writes T.A y r.2) (answering G.R G.N T y m) := by
  cases y
  case steer n i x =>
    have one {δ : Type} (P : δ → Prop) (z : Wide.Op C S) {a} (e : ∀ o, G.exactly (.inl z) o ↔ o = a) :
        Yields (Does G.exactly (fun _ => True) P) (Wide.op z) a :=
      fun k => propext ⟨fun u => u.2 _ ((e _).2 rfl), fun u => ⟨trivial, fun _ v => (e _).1 v ▸ u⟩⟩
    simp only [answering]; split
    swap; · exact ⟨nofun, fun _ => rfl⟩
    next a W _ =>
    refine (G.yields_tested (fun _ _ _ => one _ _ fun _ => Iff.rfl) _ _ _ _ _).mpr ?_
    rcases e : G.opening W.task.set (.w (W.rid G.N) i) (W.reply i).2 (x i) with _ | y
    · exact ⟨nofun, fun _ => rfl⟩
    refine (yields_steerAt (g := G.top) (fun z => one _ (.ora (.inl z)) fun _ => Iff.rfl) _ _ _ _).mpr ⟨fun d u => ?_, fun u => (u _ _ _ rfl).elim⟩
    obtain ⟨z, v, rfl⟩ := List.mem_map.1 u
    refine Eq.trans (congrArg (fun t => Release.Marks.spotOf G.top T.A W.mu ((W.reply i).1 - t))
      (sum_congr rfl fun k (m : k ∈ W.task.set) => ?_)) (Option.mem_toList.1 v)
    unfold opening at e
    split_ifs at e
    cases e
    exact congrArg Prod.snd (if_pos m).symm
  all_goals exact .over (Wide.Ground.does_any _) fun _ => ⟨nofun, fun _ => rfl⟩
/-- The request y leads from u to u' with the reply r, and it writes the notes l. -/
def Moves (y : Wide.Call C S) (u : G.beneath.σ) (r : y.Reply) (u' : G.beneath.σ) (l : List (Note S)) : Prop :=
  u'.1.1 = u.1.1 ∧ Step G.R G.N (muOf (hashOf G.top) u.1.1.pk) y u.1.2 r u'.1.2 ∧ G.Writes u.1.1.A y l
variable {G}
theorem listing_step (y) (u : G.beneath.σ) (l : Book S) {Ψ Φ} (le : ∀ r u' l', G.Moves y u r u' l' →
    Ψ (r, u') ≤ Φ (r, G.booked u' (closings u.1.2 y ++ l.1, l' ++ l.2))) :
    avg (G.beneath.host y u) Ψ ≤ avg (G.listing.host y (G.booked u l)) Φ := by
  let p := answering G.R G.N (Up.Held.added u.1.1 (u.1.2.e.getD 0)) y u.1.2
  have left : avg (G.beneath.host y u) Ψ = Hop.val G.above (fun r o => Ψ (r.1.1, (u.1.1, r.1.2), o)) p u.2 :=
    (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (answering_fst ..).symm).trans (val_map ..)))
  have right : avg (G.listing.host y (G.booked u l)) Φ = Hop.val G.above (fun r o => Φ (r.1.1, G.booked ((u.1.1, r.1.2), o)
      (closings u.1.2 y ++ l.1, r.2 ++ l.2))) p u.2 := (avg_under ..).trans (val_map ..)
  rw [left, right]
  refine avg_le_avg fun r m => le _ _ _ ⟨rfl, (Does.support (h := G.above) (fun x o r m => ?_) (answering_step G.R G.N
    (hashOf G.top) u.1.1.pk (T := Up.Held.added u.1.1 (u.1.2.e.getD 0)) rfl y u.1.2) u.2 r m).1,
    Does.support G.above_exact (G.answering_writes (Up.Held.added u.1.1 (u.1.2.e.getD 0)) y u.1.2) u.2 r m⟩
  have e := G.above_exact x o r m
  rcases x with (((((z | z) | z) | z) | z) | z) | _ | _ | _ | _ | _ | _ | _ | _ | e <;> try trivial
  cases z; exacts [fun _ => e, trivial]
variable (G) in
/-- What the memory and the notes keep. -/
def Fair (u : G.beneath.σ) (l : List (Note S)) : Prop := Rooted u.1.2 ∧ ∀ n ∈ l, G.pointAt u.1.1.A n.1 n.2.1 n.2.2.1 = some n.2.2.2
theorem Fair.next {u u' : G.beneath.σ} {l l' y r} (h : G.Fair u l) (m : G.Moves y u r u' l') : G.Fair u' (l' ++ l) :=
  ⟨h.1.next m.2.1, fun n v => m.1 ▸ (List.mem_append.1 v).elim (m.2.2.1 n) (h.2 n)⟩
end Low

namespace Ground
variable {G : Ground F T N C}
/-- The record changes nothing below, and it keeps what each request keeps. -/
theorem listing_ge {c : Below (E := E) T N C → Prop} {P : α → Prop} {J : G.low.beneath.σ → Book (setup E T N C) → Prop}
    {Q : α → G.low.beneath.σ → Book (setup E T N C) → Prop} {p : Lower (E := E) T N C α} (h : Makes (onLeft c) P p)
    (keep : ∀ y u l r u' l', c y → J u l → G.low.Moves y u r u' l' → J u' (closings u.1.2 y ++ l.1, l' ++ l.2))
    (fin : ∀ a u l, P a → J u l → Q a u l) (X) : ∀ u l, J u l →
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a u l, X a (G.low.booked u l)) p u ≤
      Hop.val (Up.beside G.side G.low.listing.host) X p (G.low.booked u l) := by
  induction p with
  | ret a => exact fun u l j => (val_ret ..).trans_le ((iInf₂_le l (fin _ _ _ h j)).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun u l j => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u l j).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u l j => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact Low.listing_step y u l fun r u' l' m => ih r (h.2 _ trivial) u' _ (keep y u l r u' l' h.1 j m)
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u l j
theorem thinning_lists (x : Move (scheme F T N)) (H : Holding F T N) (X u l) (f : G.low.Fair u l.2) :
    Hop.val (Up.beside G.side G.low.beneath.host) (fun r u' => ⨅ l' : Book (setup E T N C), ⨅ _ : (H.log.events ⊆ r.2.log.events ∧
      ∀ d ∈ l'.1, d ∈ l.1 ∨ Closes H r.2 u.1.2 x r.1 d) ∧ G.low.Fair u' l'.2, X r (G.low.booked u' l')) (thinning F T N C x H) u ≤
      Hop.val (Up.beside G.side G.low.listing.host) X (thinning F T N C x H) (G.low.booked u l) := by
  suffices Makes (onLeft fun y => Open (.inr y)) (fun r => H.log.events ⊆ r.2.log.events) (thinning F T N C x H) ∨ _ from
    this.elim (fun h => listing_ge (J := fun u' l' => l'.1 = l.1 ∧ G.low.Fair u' l'.2) h
      (fun y _ _ _ _ _ c j m => ⟨by cases y <;> first | exact j.1 | exact c.elim, j.2.next m⟩)
      (fun _ _ _ p j => ⟨⟨p, fun _ m => .inl (j.1 ▸ m)⟩, j.2⟩) X u l ⟨rfl, f⟩) id
  cases x with
  | oracle z => exact .inl ((makes_relay z).over fun _ => List.Subset.refl _)
  | corrupt i => exact .inl (List.Subset.refl _)
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [thinning]
    split_ifs with ok
    swap; · exact .inl (List.Subset.refl _)
    cases e : input (H.state i).secrets x with
    | none => exact .inl (List.subset_cons_self ..)
    | some x' =>
      obtain h | ⟨t, rid, v, live, v', a, rfl, b, h⟩ := thin_closes (F := F) (T := T) (N := N) (C := C) (H.state i) (H.numbers i) run x'
      · refine .inl (Does.over (h.via ?_) fun _ => List.subset_cons_self ..)
        rintro ((z | z | ⟨j, z⟩) | y) c
        · exact makes_relay z
        · trivial
        · show Makes _ _ (if _ then _ else _); split_ifs; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
        · exact ⟨c, fun _ _ => trivial⟩
      obtain rfl := input_values e
      let n := (H.numbers i).batch rid
      refine .inr (listing_ge (c := fun y => ∃ a, (live a).isSome ∧ y = .close n a v')
        (P := fun r => ∃ z, r.1 = some (Output.responseShares z, []) ∧ r.2.log.events =
          .step i run (.inr (Input.values v')) (Output.responseShares z) [] :: H.log.events)
        (J := fun w l' => ((∀ a A W r o, w.1.2.tries n a = .told A W r o → u.1.2.tries n a = .told A W r o) ∧ ∀ d ∈ l'.1, d ∈ l.1 ∨
          d.ls = v' ∧ ∃ a, (live a).isSome ∧ u.1.2.tries n a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l') ∧ G.low.Fair w l'.2)
        (Does.map (h.via ?_) ?_) ?_ ?_ X u l ⟨⟨fun _ _ _ _ _ => id, fun _ => .inl⟩, f⟩)
      · rintro _ ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
      · rintro y ⟨z, out⟩; exact ⟨z, by rw [out]; rfl, by rw [out]; rfl⟩
      · rintro _ w l' r w' _ ⟨a, c, rfl⟩ ⟨⟨old, j⟩, f⟩ m
        refine ⟨⟨fun b A W q o z => old b A W q o ?_, fun d hd => (List.mem_append.1 hd).elim (fun hd => .inr ?_) (j d)⟩, f.next m⟩
        · obtain ⟨-, y, -⟩ | ⟨_, _, _, _, _, -, -, -, y⟩ := m.2.1 <;> rw [y] at z
          · exact z
          by_cases q : b = a
          · subst q; cases (LastMessage.put_same ..).symm.trans z
          · exact (LastMessage.put_ne _ fun y => q y.2).symm.trans z
        · simp only [closings] at hd
          split at hd
          · next A W q o l₁ y z => obtain rfl := List.mem_singleton.1 hd; exact ⟨rfl, a, c, old _ _ _ _ _ y, z⟩
          · cases hd
      · rintro r _ l' ⟨z, out, ev⟩ ⟨⟨-, j⟩, f⟩
        refine ⟨⟨ev ▸ List.subset_cons_self .., fun d m => (j d m).imp_right fun ⟨same, k, c, w, q⟩ =>
          ⟨i, run, z, t, rid, v, live, k, by rw [same, out]; rfl, ok.1, a, b, c, ?_, w, q⟩⟩, f⟩
        rw [same, ev]; exact List.mem_cons_self
end Ground
end Graupel.Mirror
