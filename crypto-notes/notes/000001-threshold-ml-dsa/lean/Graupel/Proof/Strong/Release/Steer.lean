import Graupel.Proof.LastMessage.QuietTracks
import Graupel.Proof.Strong.Release.Plan
import Graupel.Proof.TextBase
import Graupel.Proof.UpCountBase
import Graupel.Proof.UpSumBase
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the layer control with the picked points, and what its record follows -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Yields ballsOf)
open Graupel.LastMessage (Does Step Made sideOk onLeft exactOp answer_step signing waved put_same put_ne)
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood

section
variable {Q δ X : Type} {V : Q → Type} {E : Proof.Sign.Engine} {up : (z : Sign.Top) → Prog Q V (z.Ans E)}
/-- The picked point at the table g. -/
def spotOf (g : (z : Sign.Top) → z.Ans E) (A : Mat) (mu : Bytes) (wt : Rounded) : Option Bytes :=
  (firstGood (ballsOf (hashOf g) (cellsOf g A mu wt))).map (Signer.points Sign.row A mu wt)
theorem yields_steerAt {g} {ev : Prog Q V δ → X} (h : ∀ z, Yields ev (up z) (g z)) (A mu wt) :
    Yields ev (steerAt up A mu wt) (steerOf g A mu wt, spotOf g A mu wt) :=
  (Yields.each (w := cellsOf g A mu wt) fun _ => yields_hash h _).bind ((Sign.yields_balls (yields_hash h) _).map _)
theorem steerAt_fst (A mu wt) : Prod.fst <$> steerAt up A mu wt = Up.steer up A mu wt :=
  (Text.then_map ..).trans (congrArg _ (funext fun _ => Text.map_twice ..))
end

variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (R : Rosters S) (N : Links S)
theorem answering_fst (T) (x : Wide.Call C S) (s) : Prod.fst <$> answering R N T x s = Wide.answer R N T x s := by
  cases x
  case steer n i y =>
    simp only [answering, Wide.answer]
    cases s.tries n i <;> try rfl
    refine (Text.then_map ..).trans (congrArg _ (funext fun o => ?_))
    cases o
    · rfl
    · dsimp only; rw [← steerAt_fst, Text.map_twice, Text.map_twice]
  all_goals exact (Text.map_twice ..).trans (id_map _)
variable {R N}
theorem mem_freed {κ T} {L : Book S} {x} : x ∈ freed R N κ T L ↔ ∃ c ∈ L.1, ∃ z, (c.W, c.r, c.a.i, z) ∈ L.2 ∧
    (∀ k ∈ c.W.task.hon R, ∃ d ∈ L.1, d.a.party = k ∧ d.lock T = c.lock T ∧ d.z T = c.z T ∧ d.Holds κ T) ∧ c.Holds κ T ∧
      (c.W.mu, (c.W.rid N, c.a.i), z) = x := by
  simp only [freed, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨c, n⟩, ⟨m, a, b, e⟩, u⟩ => ⟨c, (List.mem_product.1 m).1, _, e ▸ (List.mem_product.1 m).2, a, b, u⟩,
    fun ⟨c, m, z, n, a, b, u⟩ => ⟨(c, _), ⟨List.mem_product.2 ⟨m, n⟩, a, b, rfl⟩, u⟩⟩
theorem freed_mono {κ T} {L L' : Book S} (a : L.1 ⊆ L'.1) (b : L.2 ⊆ L'.2) : freed R N κ T L ⊆ freed R N κ T L' := fun _ m =>
  let ⟨c, u, z, n, all, e⟩ := mem_freed.1 m
  mem_freed.2 ⟨c, a u, z, b n, fun k v => let ⟨d, p, q⟩ := all k v; ⟨d, a p, q⟩, e⟩

/-! ## What a request does to the memory and the record -/
/-- A request that picks a challenge notes a point. -/
def Wrote : (x : Wide.Call C S) → Memory S → x.Reply → List (Note S) → Prop
  | .steer n i y, m, some (some _), l => ∀ a W, m.tries n i = .opened a W → ∃ z, (W, y, i, z) ∈ l
  | _, _, _, _ => True
variable (R N) in
theorem answering_step (g : Bytes → Out) (pk : PK) {T : Up.Table E} (e : T.pk.encode = pk.encode) (x : Wide.Call C S) (m) :
    Does (sideOk (exactOp g pk)) (onLeft (Made x m)) (fun r => Step R N (muOf g pk) x m r.1.1 r.1.2 ∧ Wrote x m r.1.1 r.2)
      (answering R N T x m) := by
  cases x
  case steer n i y =>
    have ask (z : Op C S) (h : Made (.steer n i y) m z) :
      Does (sideOk (exactOp g pk)) (onLeft (Made (.steer n i y) m)) (fun _ => True) (op z) := .ask h
    simp only [answering]; split
    swap; · exact ⟨.inl ⟨rfl, rfl⟩, trivial⟩
    next a W t =>
    refine Does.then (.over (.each fun k => by split_ifs; exacts [ask _ trivial, trivial]) fun _ => trivial) fun
      | none => ⟨.inl ⟨rfl, rfl⟩, trivial⟩
      | some _ => Does.map (P := fun o => o.1.isSome → o.2.isSome) (Does.then (.each fun _ => ask _ trivial) fun _ =>
          .over (.each fun _ => .over (ask _ trivial) fun _ => trivial) fun c => by cases firstGood c <;> simp) ?_
    rintro ⟨_ | o, z⟩ u
    · exact ⟨.inr ⟨_, _, _, t, rfl, rfl⟩, trivial⟩
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (u rfl)
    exact ⟨.inr ⟨_, _, _, t, rfl, rfl⟩, fun _ _ t' => by cases t.symm.trans t'; exact ⟨z, .head _⟩⟩
  all_goals exact (answer_step R N g pk e _ m).map fun _ u => ⟨u.2, trivial⟩
/-- The data of step W1 and the openers of a try that has picked its challenge. -/
def holding : Try S → Option (Content S × Up.Seeds) | .steered _ W x _ | .told _ W x _ => some (W, x) | _ => none
/-- Each try that has picked its challenge has a noted point. -/
def Noted (m : Memory S) (l : List (Note S)) : Prop := ∀ n i W x, holding (m.tries n i) = some (W, x) → ∃ z, (W, x, i, z) ∈ l
/-- The run of a try after step W1 holds the reply to step B4 that the try has. -/
def Rooted (m : Memory S) : Prop := (∀ n, m.next ≤ n → m.run n = .none) ∧
  ∀ n i a W, signing (m.tries n i) = some (a, W) → ∃ j B, m.run n = .ready j B W.reply
variable {μ : Bytes → Bytes} {x : Wide.Call C S} {m m' : Memory S} {r : x.Reply}
theorem waved_tries (n j) (W : Content S) (msg k i) :
    (waved m n j W msg).tries k i = m.tries k i ∨ k = n ∧ ∃ a, (waved m n j W msg).tries k i = .marked a W msg := by
  by_cases u : k = n
  swap; · exact .inl (congrFun (update_of_ne u ..) i)
  subst u
  simp only [waved, update_self]
  split
  · next e => split_ifs; exacts [.inr ⟨trivial, _, rfl⟩, .inl e.symm]
  · exact .inl rfl
theorem Noted.next {l l'} (h : Noted m l) (step : Step R N μ x m r m') (wrote : Wrote x m r l') : Noted m' (l' ++ l) := by
  have old : Noted m (l' ++ l) := fun n i W y e => (h n i W y e).imp fun _ => List.mem_append_right _
  have put {n i t} (at' : ∀ W y, holding t = some (W, y) → ∃ z, (W, y, i, z) ∈ l' ++ l) : Noted (m.put n i t) (l' ++ l) :=
    fun n' i' W y e => by
      by_cases u : n' = n ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := u; rw [put_same] at e; exact at' W y e
      · rw [put_ne t u] at e; exact old _ _ _ _ e
  cases x with
  | ora z => exact (step : m' = m) ▸ old
  | pass y => obtain ⟨e, rfl⟩ := step; exact old
  | b1 j U u => obtain ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩ := step <;> exact old
  | b2 n L => obtain rfl | ⟨_, _, _, -, rfl⟩ := step <;> exact old
  | b3 n L => obtain rfl | ⟨_, _, _, _, _, -, rfl⟩ := step <;> exact old
  | bind n k I => obtain rfl | ⟨_, _, _, _, _, _, -, -, rfl⟩ := step <;> exact old
  | b4 n i => obtain rfl | ⟨_, _, _, _, -, -, -, -, rfl⟩ := step; exacts [old, put nofun]
  | ready n y => obtain ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ := step <;> exact old
  | w1 n I msg =>
    obtain ⟨-, rfl⟩ | ⟨j, B, y, -, -, -, rfl⟩ := step
    · exact old
    intro k i W y e
    obtain u | ⟨-, _, u⟩ := waved_tries (m := m) n j _ msg k i <;> rw [u] at e
    exacts [old _ _ _ _ e, nomatch e]
  | opens n i => obtain rfl | ⟨_, _, _, -, rfl⟩ := step; exacts [old, put nofun]
  | steer n i y =>
    obtain ⟨-, rfl⟩ | ⟨a, W, o, t, rfl, rfl⟩ := step
    · exact old
    cases o
    · exact put nofun
    · exact put fun _ _ e => by cases e; exact (wrote a W t).imp fun _ => List.mem_append_left _
  | tell n i =>
    obtain rfl | ⟨a, W, y, o, e, rfl⟩ := step
    exacts [old, put fun _ _ q => old n i _ _ (by rw [e]; exact q)]
  | close n i ls => obtain ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ := step; exacts [old, put nofun]
theorem Rooted.next (h : Rooted m) (step : Step R N μ x m r m') : Rooted m' := by
  have put {n i t} (at' : ∀ u, signing t = some u → signing (m.tries n i) = some u) : Rooted (m.put n i t) :=
    ⟨h.1, fun n' i' a W e => by
      by_cases u : n' = n ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := u; rw [put_same] at e; exact h.2 _ _ a W (at' _ e)
      · rw [put_ne t u] at e; exact h.2 _ _ a W e⟩
  have keep {n y} (no : ∀ j B x, m.run n ≠ .ready j B x) (k i a W) (e : signing (m.tries k i) = some (a, W)) :
      ∃ j B, update m.run n y k = .ready j B W.reply :=
    let ⟨j, B, u⟩ := h.2 k i a W e; ⟨j, B, (update_of_ne (fun v => no _ _ _ (v ▸ u)) ..).trans u⟩
  have run {n y t} (e : m.run n = t) (old : t ≠ .none) (no : ∀ j B x, t ≠ .ready j B x) :
      Rooted { m with run := update m.run n y } :=
    ⟨fun k u => (update_of_ne (by rintro rfl; exact old (e.symm.trans (h.1 _ u))) ..).trans (h.1 k u), keep (e ▸ no)⟩
  cases x with
  | ora z => exact (step : m' = m) ▸ h
  | pass y => obtain ⟨e, rfl⟩ := step; exact h
  | b1 j U u =>
    obtain ⟨-, rfl⟩ | ⟨-, c, -, rfl⟩ := step
    · exact h
    exact ⟨fun k u => (update_of_ne (by dsimp only at u; omega) ..).trans (h.1 k (by dsimp only at u; omega)),
      keep fun _ _ _ => (h.1 _ le_rfl).trans_ne nofun⟩
  | b2 n L => obtain rfl | ⟨_, _, _, e, rfl⟩ := step; exacts [h, run e nofun nofun]
  | b3 n L => obtain rfl | ⟨_, _, _, _, _, e, rfl⟩ := step; exacts [h, run e nofun nofun]
  | bind n k I => obtain rfl | ⟨_, _, _, _, _, _, e, -, rfl⟩ := step; exacts [h, run e nofun nofun]
  | b4 n i => obtain rfl | ⟨_, _, _, _, -, -, -, -, rfl⟩ := step; exacts [h, put nofun]
  | ready n y => obtain ⟨-, rfl⟩ | ⟨-, _, _, e, rfl⟩ := step; exacts [h, run e nofun nofun]
  | w1 n I msg =>
    obtain ⟨-, rfl⟩ | ⟨j, B, y, t, -, -, rfl⟩ := step
    · exact h
    refine ⟨h.1, fun k i a W e => ?_⟩
    obtain u | ⟨rfl, _, u⟩ := waved_tries (m := m) n j _ msg k i <;> rw [u] at e
    · exact h.2 _ _ _ _ e
    · cases e; exact ⟨j, B, t⟩
  | opens n i => obtain rfl | ⟨_, _, _, e, rfl⟩ := step; exacts [h, put fun _ u => by rw [e]; exact u]
  | steer n i y =>
    obtain ⟨-, rfl⟩ | ⟨a, W, o, t, -, rfl⟩ := step
    · exact h
    cases o; exacts [put nofun, put fun _ u => by rw [t]; exact u]
  | tell n i => obtain rfl | ⟨a, W, y, o, e, rfl⟩ := step; exacts [h, put fun _ u => by rw [e]; exact u]
  | close n i ls => obtain ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, -, -, -, rfl⟩ := step; exacts [h, put nofun]
end Graupel.Release.Marks
