import Graupel.Turns.Whole.Proof.MirLast
import Graupel.Turns.Whole.Proof.Pass.Plan
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel with tokens, the count at a pass: the games below the layer, with the list of locks -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Does onLeft)
open Graupel.Mirror (Makes yields_then yields_loop fixed_inl)
open Graupel.Turns.Whole.Pass (Closing Entry closings entries freed)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α : Type}

namespace Low
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S)
/-- The games below the layer, with the list of locks and the last step that reads it. -/
def freeingOn (R : Two.Up.Held.Rosters S) (N : Wide.Tokens.Links S) (H : ℕ)
    (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point S) (g : (z : Beside C E) → z.Ans C) :=
  let B := ((streams' S true).fix stream).under (Wide.Tokens.store C R N H (fun (a : Sign.Output) _ _ => a) LastMessage.valid) g
  Up.Fix.under ⟨B.σ, B.first, B.host, (((streams' S true).fix stream).under (Pass.store R N C H) g).fin⟩
    (Pass.control R N C) fun e => e.elim
def freeing := freeingOn G.R G.N G.H G.stream G.cells
def beside (u : G.beneath.σ) (l : List (Closing S)) : G.freeing.σ := ((u.1, l), u.2)
variable {G}
theorem freeing_ask (y u l Φ) : avg (G.freeing.host y (G.beside u l)) Φ =
    avg (G.beneath.host y u) fun r => Φ (r.1, G.beside r.2 (closings u.1.2 y ++ l)) :=
  (avg_under ..).trans ((val_map ..).trans (avg_under G.ops _ _ y u.1 u.2 fun r => Φ (r.1, G.beside r.2 (closings u.1.2 y ++ l))).symm)
theorem freeing_first (Φ) : avg G.freeing.first Φ = avg G.beneath.first fun y => Φ (y.1, G.beside y.2 []) :=
  (first_under ..).trans (Eq.trans (congrArg _ (funext fun _ => val_map ..))
    (first_under G.ops _ _ fun y => Φ (y.1, G.beside y.2 [])).symm)
/-- A request for a lock moves the attempt on or changes nothing. -/
theorem close_locks (n i ls) (u : G.beneath.σ) : ∀ r ∈ (G.beneath.host (.close n i ls) u).support,
    r.2.1.2 = u.1.2 ∨ ∃ a W x o, r.2.1.2 = u.1.2.put n i (.locked a W x o ls) := by
  intro r m
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine Does.support (ok := fun _ _ => True) (c := fun _ => True) (h := G.above)
    (P := fun r => r.2.2 = u.1.2 ∨ ∃ a W x o, r.2.2 = u.1.2.put n i (.locked a W x o ls)) (fun _ _ _ _ => trivial) (Does.map
      (P := fun r => r.2 = u.1.2 ∨ ∃ a W x o, r.2 = u.1.2.put n i (.locked a W x o ls)) ?_ fun _ => id) u.2 v hv
  simp only [Wide.Tokens.answer]; split
  exacts [.over ⟨trivial, fun _ _ => trivial⟩ fun _ => .inr ⟨_, _, _, _, rfl⟩, .inl rfl]
/-- The last step below reads the list. -/
theorem freeing_fin (G : Low C S) (w : Floor C S) (o l) (apart : ∀ x ∈ w.inputs, ∀ y ∈ w.inputs, ¬ Wide.Tokens.Clash G.N x y)
    (fine : G.R.Short G.keys G.T ∧ G.store.1.lists ≤ G.H ∧ (Wide.Tokens.opened G.N w.mem.log).ncard ≤ C.tries)
    (matched : Hop.Rename.Matched G.reads) : G.freeing.fin o (G.beside (G.up w) l) =
      PMF.pure (Sign.forgesOf (hashOf G.top) G.keys.table.pk o (freed G.R G.keys G.T l)) true := by
  have reads : Up.Reads G.top G.inner fun z => Wide.Tokens.sealing (.ora (.inl z)) := fun y u => by
    refine (PMF.bind_pure _).trans ?_
    show PMF.map _ (PMF.bind (PMF.pure _) _) = _
    rw [PMF.pure_bind]; exact PMF.pure_map ..
  have value (pk mus) : fixed G.top (Up.Held.forging o pk mus) = .pure (Sign.forgesOf (hashOf G.top) pk o mus) := by
    have hash (y) : Yields (fixed G.top : Prog _ _ Bool → _) (Up.hashing call y) (hashOf G.top y) := fun _ => rfl
    refine Yields.fixed ?_
    cases o
    exacts [.pure _, (Sign.yields_verify hash _ _ _).bind (yields_then (Sign.yields_digest hash _ _) _)]
  refine Eq.trans (val_pure ..) (Eq.trans (val_map ..) (Eq.trans (val_serve ..) (Eq.trans (val_map ..)
    (Eq.trans (val_map ..) (Eq.trans (Up.val_via reads ..) ?_)))))
  refine (congrArg (avg · _) (value ..)).trans ((avg_pure ..).trans ((Up.fin_on ..).trans ?_))
  have yes {y : Bool} {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (a : p) (b : q) (c : r) :
      ((y && decide p && decide q) && decide r) = y := by simp [a, b, c]
  exact congrArg (PMF.pure · true) (yes fine apart matched)
end Low
namespace Ground
variable {G : Ground F Z C}
abbrev Closings (E : Evaluator) (Z : Sizes) (C : Finset Party) := List (Closing (setup E Z C))
/-- The list changes nothing below, and it keeps what each request keeps. -/
theorem freeing_ge {c : Below (E := E) Z C → Prop} {P : α → Prop} {J : Wide.Tokens.Memory (setup E Z C) → Closings E Z C → Prop}
    {Q : α → Closings E Z C → Prop} {p : Lower (E := E) Z C α} (h : Makes (onLeft c) P p)
    (keep : ∀ y (u : G.low.beneath.σ) l, c y → J u.1.2 l → ∀ r ∈ (G.low.beneath.host y u).support, J r.2.1.2 (closings u.1.2 y ++ l))
    (fin : ∀ a m l, P a → J m l → Q a l) (X) : ∀ u l, J u.1.2 l →
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a l, X a (G.low.beside u l)) p u ≤
      Hop.val (Up.beside G.side G.low.freeing.host) X p (G.low.beside u l) := by
  induction p with
  | ret a => exact fun u l j => (val_ret ..).trans_le ((iInf₂_le l (fin _ _ _ h j)).trans_eq (val_ret ..).symm)
  | draw q k ih => exact fun u l j => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) u l j).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun u l j => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact (avg_le_avg fun r m => ih r.1 (h.2 _ trivial) r.2 _ (keep y u l h.1 j r m)).trans_eq (Low.freeing_ask ..).symm
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ (h.2 _ trivial) u l j
theorem freeing_open {P : α → Prop} {Q : α → Closings E Z C → Prop} {p : Lower (E := E) Z C α}
    (h : Makes (onLeft fun y => Open (.inr y)) P p) (X u l) (fin : ∀ a, P a → Q a l) :
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ l, ⨅ _ : Q a l, X a (G.low.beside u l)) p u ≤
      Hop.val (Up.beside G.side G.low.freeing.host) X p (G.low.beside u l) :=
  freeing_ge (J := fun _ l' => l' = l) h (fun y _ _ c j _ _ => by cases y <;> first | exact j | exact c.elim)
    (fun a _ _ p j => j ▸ fin a p) X u l rfl
theorem makes_relay {c : Below (E := E) Z C → Prop} (h : ∀ z, c (.ora z)) (z) :
    Makes (onLeft c) (fun _ => True) (relay (E := E) Z C z) := by
  rcases z with z | _
  · cases z <;> first | exact ⟨h _, fun _ _ => trivial⟩ | exact ⟨trivial, fun _ _ => trivial⟩
  · exact ⟨trivial, fun _ _ => trivial⟩
theorem makes_routed {c : Below (E := E) Z C → Prop} (h : ∀ z, c (.ora z)) (p x) : Makes (onLeft c) (fun _ => True)
    (routed F C (relay Z C) (fun c => call (Sum.inr (Sum.inr c))) (approving F fun c => call (Sum.inr (Sum.inr c))) p x :
      Lower (E := E) Z C _) := by
  rcases x with (z | z | ⟨j, z⟩) | (z | z | ⟨j, z⟩ | ⟨j, z⟩)
  case inl.oracle => exact makes_relay h (.inl z)
  case inr.mask => exact makes_relay h (.inr z)
  case inl.hash => trivial
  case inr.hash => trivial
  all_goals show Makes _ _ (if _ then _ else _); split_ifs; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
/-- A lock that the move x with the reply r adds to the list, from the memory m below. -/
def Closes (H H' : Holding F Z) (m : Wide.Tokens.Memory (setup E Z C)) (x : Move (scheme F Z)) (r : x.Reply)
    (d : Closing (setup E Z C)) : Prop := ∃ i run z t rid v live a,
  (⟨x, r⟩ : (x : Move (scheme F Z)) × x.Reply) = ⟨.step i run (.inr (Input.values d.ls)), some (Output.locks z, [])⟩ ∧
  ¬ H.log.Corrupt i ∧ (H.state i).run run = .told t rid v live ∧ (H.state i).Alive rid ∧ (live a).isSome ∧
  Event.step (S := scheme F Z) i run (.inr (Input.values d.ls)) (Output.locks z) [] ∈ H'.log.events ∧
  m.tries ((H.numbers i).batch rid) a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l'
theorem thinning_ge (x : Move (scheme F Z)) (H : Holding F Z) (X u l) :
    Hop.val (Up.beside G.side G.low.beneath.host) (fun r u' => ⨅ l', ⨅ _ : H.log.events ⊆ r.2.log.events ∧
      ∀ d ∈ l', d ∈ l ∨ Closes H r.2 u.1.2 x r.1 d, X r (G.low.beside u' l')) (thinning F Z C x H) u ≤
      Hop.val (Up.beside G.side G.low.freeing.host) X (thinning F Z C x H) (G.low.beside u l) := by
  suffices Makes (onLeft fun y => Open (.inr y)) (fun r => H.log.events ⊆ r.2.log.events) (thinning F Z C x H) ∨ _ from
    this.elim (fun h => freeing_open h X u l fun _ p => ⟨p, fun _ => .inl⟩) id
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
      refine .inr (freeing_ge (c := fun y => (∃ z, y = .ora z) ∨ ∃ a, (live a).isSome ∧ y = .close n a v')
        (P := fun r => ∃ z, r.1 = some (Output.locks z, []) ∧ r.2.log.events =
          .step i run (.inr (Input.values v')) (Output.locks z) [] :: H.log.events)
        (J := fun m l' => (∀ a A W r o, m.tries n a = .told A W r o → u.1.2.tries n a = .told A W r o) ∧ ∀ d ∈ l', d ∈ l ∨
          d.ls = v' ∧ ∃ a, (live a).isSome ∧ u.1.2.tries n a = .told d.a d.W d.r d.o ∧ d.ls a = some d.l')
        (Does.map (h.via ?_) ?_) ?_ ?_ X u l ⟨fun _ _ _ _ _ => id, fun _ => .inl⟩)
      · rintro (z | y) c
        exacts [makes_routed (fun z => .inl ⟨z, rfl⟩) _ z, ⟨.inr c, fun _ _ => trivial⟩]
      · rintro y ⟨z, out⟩; exact ⟨z, by rw [out]; rfl, by rw [out]; rfl⟩
      · rintro _ w l' (⟨z, rfl⟩ | ⟨a, c, rfl⟩) ⟨old, j⟩ r m
        · cases Graupel.Mirror.Ground.eq_of_avg (below_ora z · w) r m
          exact ⟨old, j⟩
        refine ⟨fun b A W q o z => old b A W q o ?_, fun d hd => (List.mem_append.1 hd).elim (fun hd => .inr ?_) (j d)⟩
        · obtain y | ⟨_, _, _, _, y⟩ := Low.close_locks _ _ _ _ r m <;> rw [y] at z
          · exact z
          simp only [Wide.Tokens.Memory.put, update_self] at z
          by_cases q : b = a
          · subst q; cases (update_self ..).symm.trans z
          · exact (update_of_ne q ..).symm.trans z
        · simp only [closings] at hd
          split at hd
          · next A W q o l₁ y z => obtain rfl := List.mem_singleton.1 hd; exact ⟨rfl, a, c, old _ _ _ _ _ y, z⟩
          · cases hd
      · rintro r - l' ⟨z, out, ev⟩ ⟨-, j⟩
        refine ⟨ev ▸ List.subset_cons_self .., fun d m => (j d m).imp_right fun ⟨same, k, c, w, q⟩ =>
          ⟨i, run, z, t, rid, v, live, k, by rw [same, out]; rfl, ok.1, a, b, c, ?_, w, q⟩⟩
        rw [same, ev]; exact List.mem_cons_self
end Ground
end Graupel.Turns.Whole.Mirror
