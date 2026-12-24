import Graupel.Proof.Strong.Box
import Graupel.Proof.Strong.Release.Upward
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.MirrorRight
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, the strong forms with tokens: the games below the layer, with the locks and the picked points -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals hashOf avg_under first_under)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Commit (passes)
open Graupel.LastMessage (Does onLeft)
open Graupel.Mirror (Makes)
open Graupel.Mirror.Ground (eq_of_avg)
open Graupel.Release.Marks (Outruns against yields_steerAt steerAt_fst)
open Graupel.Turns.Whole.Pass (closings)
open Graupel.Turns.Keys.Strong.Tokens (Book Ended answering booking freed)
open Graupel.OneMore (unpack)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type}

namespace Booked
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S) {C : Sign.Caps}
theorem answering_eq (T) {y : Wide.Tokens.Call C S} (hy : ∀ n i x, y ≠ .steer n i x) (s) :
    answering R N T y s = (·, []) <$> Wide.Tokens.answer R N T y s := by
  cases y <;> first | rfl | exact (hy _ _ _ rfl).elim
theorem answering_fst (T) (x : Wide.Tokens.Call C S) (s) : Prod.fst <$> answering R N T x s = Wide.Tokens.answer R N T x s := by
  cases x
  case steer n i y =>
    simp only [answering, Wide.Tokens.answer]
    cases s.tries n i <;> try rfl
    refine (Text.then_map ..).trans (congrArg _ (funext fun o => ?_))
    cases o
    · rfl
    · dsimp only; rw [← steerAt_fst, Text.map_twice, Text.map_twice]
  all_goals exact (Text.map_twice ..).trans (id_map _)
variable (C) in
/-- The steps on secrets over the store of draws, with the last step that reads the passed attempts. -/
def store (H : ℕ) := Graupel.Release.relast (Wide.Tokens.store C R N H (fun a _ _ => a) (against [])) fun (y : Ended S) s =>
  (Wide.Tokens.store C R N H (fun a _ _ => a) (against (freed R N s.1.1 (Up.Held.added s.1.1.table s.1.2.1.1.e) y.1.2))).last (y.1.1, y.2) s
theorem mem_freed {κ T} {L : Book S} {x} (m : x ∈ freed R N κ T L) : ∃ c ∈ L.1, ∃ z, (c.W, c.r, c.a.i, z) ∈ L.2 ∧
    (∀ k ∈ c.W.task.hon R, ∃ d ∈ L.1, d.a.party = k ∧ d.lock T = c.lock T ∧ d.Holds κ T) ∧ (c.W.mu, (c.W.rid N, c.a.i), z) = x := by
  simp only [freed, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
  obtain ⟨⟨c, n⟩, ⟨m, a, -, e⟩, u⟩ := m
  exact ⟨c, (List.mem_product.1 m).1, _, e ▸ (List.mem_product.1 m).2, a, u⟩
/-- An oracle call changes nothing, and a request for a lock moves the attempt on or changes nothing. -/
def Shifts : Wide.Tokens.Call C S → Wide.Tokens.Memory S → Wide.Tokens.Memory S → Prop
  | .ora _, m, m' => m' = m
  | .close n i ls, m, m' => m' = m ∨ ∃ a W x o, m' = m.put n i (.locked a W x o ls)
  | _, _, _ => True
end Booked

namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
/-- The games below the layer, with the record and the last step that reads it. -/
def ledgerOn (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :=
  let B := ((streams' S true).fix stream).under (Wide.Tokens.store C R N H (fun (a : Sign.Output) _ _ => a) LastMessage.valid) g
  Up.Fix.under ⟨B.σ, B.first, B.host, (((streams' S true).fix stream).under (Booked.store R N C H) g).fin⟩
    (booking R N C) fun e => e.elim
def ledger := ledgerOn G.R G.N G.H G.stream G.cells
def booked (u : G.beneath.σ) (l : Book S) : G.ledger.σ := ((u.1, l), u.2)
theorem ledger_first (Φ) : avg G.ledger.first Φ = avg G.beneath.first fun y => Φ (y.1, G.booked y.2 ([], [])) :=
  (first_under ..).trans (Eq.trans (congrArg _ (funext fun _ => val_map ..))
    (first_under G.ops _ _ fun y => Φ (y.1, G.booked y.2 ([], []))).symm)
theorem ledger_ask {y} (hy : ∀ n i x, y ≠ .steer n i x) (u) (l : Book S) (Φ) : avg (G.ledger.host y (G.booked u l)) Φ =
    avg (G.beneath.host y u) fun r => Φ (r.1, G.booked r.2 (closings u.1.2 y ++ l.1, l.2)) :=
  (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (Booked.answering_eq _ _ _ hy _)).trans ((val_map ..).trans
    (Eq.symm ((avg_under ..).trans (val_map ..))))))
theorem ledger_fin (w : Floor C S) (o l) (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Tokens.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.Tokens.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) : G.ledger.fin o (G.booked (G.up w) l) = PMF.pure (decide (∃ f ∈ o,
      Outruns (freed G.R G.N G.keys G.T l) (muOf (hashOf G.top) G.keys.table.pk f.1) (unpack f.2.ct))) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.Tokens.sealing (.ora (.inl z)) := fun y u => by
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
def exactly : (y : Wide.Tokens.Op C S ⊕ Empty) → Two Wide.Tokens.Op.Reply Nothing y → Prop
  | .inl (.ora z), o => o = G.ora z
  | .inl (.test st c x), o => o = passes (S := seals C E) c (G.lot st x)
  | _, _ => True
theorem above_exact (y) (o : G.ops.σ) : ∀ r ∈ (G.above y o).support, G.exactly y r.1 := fun r m => by
  obtain ⟨⟨⟨κ, s, inputs⟩, lots, drawn⟩, read⟩ := o
  rcases y with x | e
  swap; · exact e.elim
  cases x <;> try trivial
  · next z =>
    refine congrArg Prod.fst (eq_of_avg (a := (G.ora z, ((κ, s, inputs), lots, drawn), read)) (fun _ => ?_) r m)
    refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
    exact (val_seal (G := G) (.ora z) _).trans (avg_pure ..)
  · next st c x =>
    refine congrArg Prod.fst (eq_of_avg (a := (passes (S := seals C E) c (G.lot st x), ((κ, s, inputs), lots, drawn), read))
      (fun _ => ?_) r m)
    refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
    exact (val_seal (G := G) (.test st c x) _).trans (avg_pure ..)
theorem yields_tested {δ X : Type} {ev : Wide.Tokens.Above C S δ → X}
    (h : ∀ st c x, Yields ev (Wide.Tokens.op (.test st c x)) (passes (S := seals C E) c (G.lot st x))) (P st L x) :
    Yields ev (Wide.Tokens.tested P st L x) (G.opening P st L x) := by
  have := Yields.map (ev := ev)
    (fun y : Party → Option (Dig × Rounded) => if ∀ k ∈ P, (y k).isSome then some fun k => (y k).getD 0 else none)
    (.each (w := fun k => if k ∈ P then passes (S := seals C E) ((L k).getD 0) (G.lot (st k) ((x k).getD 0)) else none)
      (f := fun k => if k ∈ P then Wide.Tokens.op (.test (st k) ((L k).getD 0) ((x k).getD 0)) else pure none) fun k => by
      split_ifs; exacts [h _ _ _, .pure _])
  refine (?_ : _ = G.opening P st L x) ▸ this
  by_cases a : ∀ k ∈ P, (G.lot (st k) ((x k).getD 0)).1 = (L k).getD 0
  · rw [opening, if_pos a, if_pos fun k m => by simp [m, passes, a k m]]
    congr 1; funext k
    by_cases m : k ∈ P <;> simp [m, passes, a k]
  · rw [opening, if_neg a, if_neg fun b => a fun k m => by simpa [m, passes] using b k m]
/-- The openers s of attempt i pass their tests on the data W, and they give the point z. -/
def Noted (A : Mat) : Keys.Strong.Tokens.Picked S → Prop
  | (W, s, i, z) => let lot (k : Party) := G.lot (.w (W.rid G.N) i k) ((s i k).getD 0)
    (∀ k ∈ W.task.set, (lot k).1 = ((W.reply i).2 k).getD 0) ∧
      Release.Marks.spotOf G.top A W.mu (widen (drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (lot k).2.2)) = some z
theorem answering_writes (T y m) : Does G.exactly (fun _ => True)
    (fun r => Booked.Shifts y m r.1.2 ∧ ∀ n ∈ r.2, G.Noted T.A n) (answering G.R G.N T y m) := by
  have any {δ : Type} (p : Wide.Tokens.Above C S δ) := Two.Whole.Wide.Ground.does_any (ok := G.exactly) p
  cases y
  case steer n i x =>
    have one {δ : Type} (P : δ → Prop) (z : Wide.Tokens.Op C S) {a} (e : ∀ o, G.exactly (.inl z) o ↔ o = a) :
        Yields (Does G.exactly (fun _ => True) P) (Wide.Tokens.op z) a :=
      fun k => propext ⟨fun u => u.2 _ ((e _).2 rfl), fun u => ⟨trivial, fun _ v => (e _).1 v ▸ u⟩⟩
    simp only [answering]; split
    swap; · exact ⟨trivial, nofun⟩
    next a W _ =>
    refine (G.yields_tested (fun _ _ _ => one _ _ fun _ => Iff.rfl) _ _ _ _ _).mpr ?_
    rcases e : G.opening W.task.set (.w (W.rid G.N) i) (W.reply i).2 (x i) with _ | y
    · exact ⟨trivial, nofun⟩
    refine (yields_steerAt (g := G.top) (fun z => one _ (.ora (.inl z)) fun _ => Iff.rfl) _ _ _ _).mpr ⟨trivial, fun d u => ?_⟩
    obtain ⟨z, v, rfl⟩ := List.mem_map.1 u
    unfold opening at e
    split_ifs at e with pass
    cases e
    exact ⟨pass, Eq.trans (congrArg (fun t => Release.Marks.spotOf G.top T.A W.mu (widen _ ((W.reply i).1 - t)))
      (sum_congr rfl fun k (m : k ∈ W.task.set) => congrArg Prod.snd (if_pos m).symm)) (Option.mem_toList.1 v)⟩
  case ora z => exact .map (P := fun r : _ × Wide.Tokens.Memory S => r.2 = m) (.over (any _) fun _ => rfl) fun _ u => ⟨u, nofun⟩
  case close n i ls =>
    refine .map (P := fun r => Booked.Shifts (C := C) (.close n i ls) m r.2) ?_ fun _ u => ⟨u, nofun⟩
    simp only [Wide.Tokens.answer]; split
    exacts [.over (any _) fun _ => .inr ⟨_, _, _, _, rfl⟩, .inl rfl]
  all_goals exact .over (any _) fun _ => ⟨trivial, nofun⟩
/-- The request y leads from u to u', and it writes the notes l. -/
def Moves (y : Wide.Tokens.Call C S) (u u' : G.beneath.σ) (l : List (Keys.Strong.Tokens.Picked S)) : Prop :=
  u'.1.1 = u.1.1 ∧ Booked.Shifts y u.1.2 u'.1.2 ∧ ∀ n ∈ l, G.Noted u.1.1.A n
def Fair (u : G.beneath.σ) (l : List (Keys.Strong.Tokens.Picked S)) : Prop := ∀ n ∈ l, G.Noted u.1.1.A n
variable {G}
theorem ledger_step (y) (u : G.beneath.σ) (l : Book S) {Ψ Φ} (le : ∀ r u' l', G.Moves y u u' l' →
    Ψ (r, u') ≤ Φ (r, G.booked u' (closings u.1.2 y ++ l.1, l' ++ l.2))) :
    avg (G.beneath.host y u) Ψ ≤ avg (G.ledger.host y (G.booked u l)) Φ := by
  let p := answering G.R G.N (Up.Held.added u.1.1 (u.1.2.e.getD 0)) y u.1.2
  have left : avg (G.beneath.host y u) Ψ = Hop.val G.above (fun r o => Ψ (r.1.1, (u.1.1, r.1.2), o)) p u.2 :=
    (avg_under ..).trans ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (Booked.answering_fst ..).symm).trans (val_map ..)))
  have right : avg (G.ledger.host y (G.booked u l)) Φ = Hop.val G.above (fun r o => Φ (r.1.1, G.booked ((u.1.1, r.1.2), o)
      (closings u.1.2 y ++ l.1, r.2 ++ l.2))) p u.2 := (avg_under ..).trans (val_map ..)
  rw [left, right]
  exact avg_le_avg fun r m => le _ _ _ ⟨rfl, Does.support G.above_exact
    (G.answering_writes (Up.Held.added u.1.1 (u.1.2.e.getD 0)) y u.1.2) u.2 r m⟩
theorem Fair.next {u u' : G.beneath.σ} {l l' y} (h : G.Fair u l) (m : G.Moves y u u' l') : G.Fair u' (l' ++ l) :=
  fun n v => m.1 ▸ (List.mem_append.1 v).elim (m.2.2 n) (h n)
end Low

namespace Ground
variable {G : Ground F Z C}
/-- The record changes nothing below, and it keeps what each request keeps. -/
theorem ledger_ge {c : Below (E := E) Z C → Prop} {P : α → Prop} {J : G.low.beneath.σ → Book (setup E Z C) → Prop}
    {Q : α → G.low.beneath.σ → Book (setup E Z C) → Prop} {p : Lower (E := E) Z C α} (h : Makes (onLeft c) P p)
    (keep : ∀ y u l u' l', c y → J u l → G.low.Moves y u u' l' → J u' (closings u.1.2 y ++ l.1, l' ++ l.2))
    (fin : ∀ a u l, P a → J u l → Q a u l) (X) : ∀ u l, J u l →
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a u l, X a (G.low.booked u l)) p u ≤
      Hop.val (Up.beside G.side G.low.ledger.host) X p (G.low.booked u l) := by
  induction p with
  | ret a => exact fun u l j => (val_ret ..).trans_le ((iInf₂_le l (fin _ _ _ h j)).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun u l j => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u l j).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u l j => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact Low.ledger_step y u l fun r u' l' m => ih r (h.2 _ trivial) u' _ (keep y u l u' l' h.1 j m)
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u l j
theorem thinning_books (x : Move (scheme F Z)) (H : Holding F Z) (X u l) (f : G.low.Fair u l.2) :
    Hop.val (Up.beside G.side G.low.beneath.host) (fun r u' => ⨅ l' : Book (setup E Z C), ⨅ _ : (H.log.events ⊆ r.2.log.events ∧
      ∀ d ∈ l'.1, d ∈ l.1 ∨ Closes H r.2 u.1.2 x r.1 d) ∧ G.low.Fair u' l'.2, X r (G.low.booked u' l')) (thinning F Z C x H) u ≤
      Hop.val (Up.beside G.side G.low.ledger.host) X (thinning F Z C x H) (G.low.booked u l) := by
  suffices Makes (onLeft fun y => Open (.inr y)) (fun r => H.log.events ⊆ r.2.log.events) (thinning F Z C x H) ∨ _ from
    this.elim (fun h => ledger_ge (J := fun u' l' => l'.1 = l.1 ∧ G.low.Fair u' l'.2) h
      (fun y _ _ _ _ c j m => ⟨by cases y <;> first | exact j.1 | exact c.elim, j.2.next m⟩)
      (fun _ _ _ p j => ⟨⟨p, fun _ m => .inl (j.1 ▸ m)⟩, j.2⟩) X u l ⟨rfl, f⟩) id
  cases x with
  | oracle z => exact .inl ((makes_relay (fun _ => trivial) z).over fun _ => List.Subset.refl _)
  | corrupt i => exact .inl (List.Subset.refl _)
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [thinning]
    split_ifs with ok
    swap; · exact .inl (List.Subset.refl _)
    cases e : input Z (H.state i).secrets x with
    | none => exact .inl (List.subset_cons_self ..)
    | some x' =>
      obtain h | ⟨t, rid, v, live, v', a, rfl, b, h⟩ := thin_closes (F := F) (Z := Z) (C := C) (H.state i) (H.numbers i) run x'
      · refine .inl (Does.over (h.via ?_) fun _ => List.subset_cons_self ..)
        rintro (z | y) c
        exacts [makes_routed (fun _ => trivial) _ z, ⟨c, fun _ _ => trivial⟩]
      obtain rfl := input_values e
      let n := (H.numbers i).batch rid
      refine .inr (ledger_ge (c := fun y => (∃ z, y = .ora z) ∨ ∃ a, (live a).isSome ∧ y = .close n a v')
        (P := fun r => ∃ z, r.1 = some (Output.locks z, []) ∧ r.2.log.events =
          .step i run (.inr (Input.values v')) (Output.locks z) [] :: H.log.events)
        (J := fun w l' => ((∀ a A W r o, w.1.2.tries n a = .told A W r o → u.1.2.tries n a = .told A W r o) ∧ ∀ d ∈ l'.1, d ∈ l.1 ∨
          d.ls = v' ∧ ∃ a, (live a).isSome ∧ u.1.2.tries n a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l') ∧ G.low.Fair w l'.2)
        (Does.map (h.via ?_) ?_) ?_ ?_ X u l ⟨⟨fun _ _ _ _ _ => id, fun _ => .inl⟩, f⟩)
      · rintro (z | y) c
        exacts [makes_routed (fun z => .inl ⟨z, rfl⟩) _ z, ⟨.inr c, fun _ _ => trivial⟩]
      · rintro y ⟨z, out⟩; exact ⟨z, by rw [out]; rfl, by rw [out]; rfl⟩
      · rintro _ w l' w' _ (⟨z, rfl⟩ | ⟨a, c, rfl⟩) ⟨⟨old, j⟩, f⟩ m
        · exact ⟨⟨(m.2.1 : w'.1.2 = w.1.2) ▸ old, j⟩, f.next m⟩
        refine ⟨⟨fun b A W q o z => old b A W q o ?_, fun d hd => (List.mem_append.1 hd).elim (fun hd => .inr ?_) (j d)⟩, f.next m⟩
        · obtain y | ⟨_, _, _, _, y⟩ := m.2.1 <;> rw [y] at z
          · exact z
          by_cases q : b = a
          · subst q; cases (Wide.Tokens.put_same ..).symm.trans z
          · exact (Wide.Tokens.put_ne _ fun y => q y.2).symm.trans z
        · simp only [closings] at hd
          split at hd
          · next A W q o l₁ y z => obtain rfl := List.mem_singleton.1 hd; exact ⟨rfl, a, c, old _ _ _ _ _ y, z⟩
          · cases hd
      · rintro r _ l' ⟨z, out, ev⟩ ⟨⟨-, j⟩, f⟩
        refine ⟨⟨ev ▸ List.subset_cons_self .., fun d m => (j d m).imp_right fun ⟨same, k, c, w, q⟩ =>
          ⟨i, run, z, t, rid, v, live, k, by rw [same, out]; rfl, ok.1, a, b, c, ?_, w, q⟩⟩, f⟩
        rw [same, ev]; exact List.mem_cons_self
end Ground
end Graupel.Turns.Whole.Mirror
