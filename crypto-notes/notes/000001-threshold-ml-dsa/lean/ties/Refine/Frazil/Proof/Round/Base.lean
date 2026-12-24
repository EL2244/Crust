import Refine.Frazil.Statement.Round
import Refine.Frazil.Proof.Honest
import Refine.Frazil.Proof.List.Keeps
import Refine.Frazil.Proof.Party.Rules.Store
/-! # Loops, memory and picks of an honest list -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

instance : Inhabited Opened := ⟨⟨default, [], 0, [], [], [], 0, [], [], [], [], [], [], false, 0, false, []⟩⟩

theorem inTurn_from {α : Type} (f : Opened → α → Try (Opened × Bytes)) : ∀ (l : List α) (o : Opened) (a : Bytes),
    (l.foldlM (init := (o, a)) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2) : Try (Opened × Bytes)) =
      (o.inTurn f l >>= fun c => pure (c.1, a ++ c.2))
  | [], o, a => by simp [Opened.inTurn]
  | x :: l, o, a => by
    simp only [Opened.inTurn, List.foldlM_cons, bind_assoc, pure_bind, List.nil_append]
    refine bind_congr fun b => ?_
    rw [inTurn_from f l, inTurn_from f l b.1 b.2]
    simp only [bind_assoc, pure_bind, List.append_assoc]
theorem inTurn_cons {α : Type} (f : Opened → α → Try (Opened × Bytes)) (o : Opened) (x : α) (l : List α) :
    o.inTurn f (x :: l) = (f o x >>= fun b => b.1.inTurn f l >>= fun c => pure (c.1, b.2 ++ c.2)) := by
  simp only [Opened.inTurn, List.foldlM_cons, bind_assoc, pure_bind, List.nil_append]
  exact bind_congr fun b => inTurn_from f l b.1 b.2
theorem inTurn_nil {α : Type} (f : Opened → α → Try (Opened × Bytes)) (o : Opened) : o.inTurn f [] = pure (o, []) := rfl
theorem inTurn_map {α β : Type} (f : Opened → α → Try (Opened × Bytes)) (g : β → α) (o : Opened) (l : List β) :
    o.inTurn f (l.map g) = o.inTurn (fun o x => f o (g x)) l := by simp [Opened.inTurn, List.foldlM_map]

/-! ## Masked kits keep what a list reads -/
theorem attempt_markKit (m : Store) (x y : Ident) (k) :
    ((m.markKit x k).attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) =
      (m.attempt y).map fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val) := by
  have e (m : Store) : (m.attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) =
      ((m.held y.1).map fun h => (h.attempts.val, h.turn.val, nats h.steps.val.val)).bind fun r => r.1[y.2]?.join.map (·, r.2) := by
    unfold Store.attempt; cases m.held y.1 <;> simp [Function.comp_def]
  rw [e, e, Store.markKit, Holder.held_change_keep _ m _ _ (by intro; rfl) (by intro; rfl)]
theorem kit_markKit (m : Store) (x y : Ident) (k) :
    ((m.markKit x (some k)).kit y).map (fun h => (h.1.1, bytes h.2.rid.val)) = (m.kit y).map fun h => (h.1.1, bytes h.2.rid.val) := by
  have e (m : Store) : (m.kit y).map (fun h => (h.1.1, bytes h.2.rid.val)) =
      ((m.held y.1).map fun h => (h.kits.val.map (·.map (·.1)), bytes h.rid.val)).bind fun r => r.1[y.2]?.join.map (·, r.2) := by
    unfold Store.kit
    cases m.held y.1 with
    | none => rfl
    | some h => simp only [Option.bind_some, Option.map_some, List.getElem?_map]; rcases h.kits.val[y.2]? with _ | _ | _ <;> rfl
  rw [e, e, Store.markKit, Holder.held_change_keep _ m _ _ (by intro; rfl) fun h => ?_]
  refine Prod.ext (List.ext_getElem? fun i => ?_) rfl
  simp only [kitTo, Shelf.alter_val, List.getElem?_map, List.getElem?_modify]
  by_cases c : x.2 = i
  · rcases h.kits.val[i]? with _ | _ | _ <;> simp [c]
  · simp [c]
theorem marked_keeps (o : Opened) (m : Store) (i c : ℕ) (y : Ident) :
    ((o.marked m i c).attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) =
      (m.attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) ∧
    ((o.marked m i c).kit y).map (fun h => (h.1.1, bytes h.2.rid.val)) = (m.kit y).map fun h => (h.1.1, bytes h.2.rid.val) := by
  unfold Opened.marked
  induction (o.positions.drop i).take c generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => exact ⟨(ih _).1.trans (attempt_markKit ..), (ih _).2.trans (kit_markKit ..)⟩

namespace Scene
variable {x : Scene}
theorem Holds.congr {m m' : ℕ → Store} {i : ℕ} (h : x.Holds m i) (e : ∀ j ∈ members x.S, ∀ y,
    ((m' j).attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) =
      ((m j).attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) ∧
    ((m' j).kit y).map (fun h => (h.1.1, bytes h.2.rid.val)) = ((m j).kit y).map fun h => (h.1.1, bytes h.2.rid.val)) : x.Holds m' i := by
  obtain ⟨a, k, st, μ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, k, st, μ, fun j hj => ⟨(e j hj _).1.trans (h1 j hj).1, (h1 j hj).2⟩, h2, h3, h4, h5, ?_⟩
  split
  · rename_i c
    rw [if_pos c] at h6
    exact ⟨h6.1, h6.2.1, fun j hj => ⟨(h6.2.2.1 j hj).1, (h6.2.2.1 j hj).2.1, (e j hj _).2.trans (h6.2.2.1 j hj).2.2⟩, h6.2.2.2⟩
  · rename_i c; rwa [if_neg c] at h6

variable (x) in
/-- The number that signer j forms at position i. -/
def own (m : Store) (j i : ℕ) (y : Chosen) : ℕ := ((m.attempt x.positions[i]!.1).bind fun a =>
  (a.1.kit <|> (m.kit x.positions[i]!.2).map (·.1.1)).map fun kit => maskedPoint (m₀ x.p) y.pick.c (nats a.1.data.u.val)
    (nats (if Three x.p then (x.s j).share.gamma else a.1.data.gamma).val) kit.mask.val).getD 0
theorem found {m : Store} {y : Ident} {a : stock.Ready} {t : ℕ × List ℕ}
    (e : (m.attempt y).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) = some (a, t)) :
    ∃ h, m.attempt y = some (a, h) ∧ h.turn.val = t.1 ∧ nats h.steps.val.val = t.2 := by
  obtain ⟨⟨a', h⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2; exact ⟨h, e1, rfl, rfl⟩
theorem foundKit {m : Store} {y : Ident} {k : items.Kit} {r : Bytes} (e : (m.kit y).map (fun h => (h.1.1, bytes h.2.rid.val)) = some (k, r)) :
    ∃ t h, m.kit y = some ((k, t), h) ∧ bytes h.rid.val = r := by
  obtain ⟨⟨⟨k', t⟩, h⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  cases e2; exact ⟨t, h, e1, rfl⟩
theorem Holds.kit {m : ℕ → Store} {i : ℕ} (h : x.Holds m i) {j : ℕ} (hj : j ∈ members x.S) : ∃ a k, (m j).attempt x.positions[i]!.1 = some a ∧
    IsDigits a.1.w.val (x.shared i).held.w ∧ (a.1.kit <|> ((m j).kit x.positions[i]!.2).map (·.1.1)) = some k := by
  obtain ⟨a, k, st, μ, h1, -, -, -, -, h6⟩ := h
  obtain ⟨H, e, -⟩ := found (h1 j hj).1
  refine ⟨_, k j, e, (h1 j hj).2.1, ?_⟩
  split at h6
  · obtain ⟨t, H', e', -⟩ := foundKit (h6.2.2.1 j hj).2.2
    rw [(h6.2.2.1 j hj).1, e']; rfl
  · simp [h6.1 j hj]
theorem Holds.number {m : ℕ → Store} {i : ℕ} (h : x.Holds m i) (y : Chosen) :
    SharesM (m₀ x.p) x.p.f.val x.S (fun j => x.own (m j) j i y) (x.number i y) := by
  obtain ⟨a, k, st, μ, h1, h2, h3, h4, -, h6⟩ := h
  have pos : 0 < m₀ x.p := by have := m₀_le x.p; omega
  have : NeZero (m₀ x.p) := ⟨pos.ne'⟩
  refine (masked_shares (pointM (m₀ x.p)) x.p.f.val x.S y.pick.c (fun j => nats (a j).data.u.val)
    (fun j => nats (if Three x.p then (x.s j).share.gamma else (a j).data.gamma).val) (fun j => (k j).mask.val)
    (fun l => ((x.shared i).u[l.val]! : ℕ)) (fun l => ((x.shared i).γ[l.val]! : ℕ)) (x.shared i).mask pos
    (fun l => h2 l l.isLt) (fun l => h3 l l.isLt) h4).congr (fun j hj => ?_) ?_
  · obtain ⟨H, e, -⟩ := found (h1 j hj).1
    have ek : ((a j).kit <|> ((m j).kit x.positions[i]!.2).map (·.1.1)) = some (k j) := by
      split at h6
      · obtain ⟨t, H', e', -⟩ := foundKit (h6.2.2.1 j hj).2.2
        rw [(h6.2.2.1 j hj).1, e']; rfl
      · simp [h6.1 j hj]
    simp only [own, e, Option.bind_some, ek, Option.map_some, Option.getD_some]
  · simp only [Scene.number, maskedPoint, ZMod.natCast_zmod_val]
theorem number_lt (i : ℕ) (y : Chosen) : x.number i y < m₀ x.p := by
  have := m₀_le x.p
  have : NeZero (m₀ x.p) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem digits_eq {l : List U16} {w : _root_.Moulin.Digits} (h : IsDigits l w) : (fun k : Fin (6 * 256) => ((nats l)[k.val]! : ZMod (2 ^ 14))) = w := by
  funext k
  rw [h, getElem!_pos _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn, ZMod.natCast_zmod_val]
theorem at_eq (o : Opened) (h : o.positions = x.positions) {i : ℕ} (hi : i < x.positions.length) :
    o.attemptAt i = x.positions[i]!.1 ∧ o.kitAt i = x.positions[i]!.2 := by
  simp [Opened.attemptAt, Opened.kitAt, h, hi]
/-- The coordinator's pick at position i. -/
def Picked (i : ℕ) (y : Chosen) : Prop := ∃ s ∈ shiftOf x.shown x.first i, chosen (matrix x.g) x.μ (x.shared i).held.w s = some y
theorem pick_one {m : ℕ → Store} {i j : ℕ} {y : Chosen} {o : Opened} (h : x.Holds m i) (hi : i < x.positions.length) (hj : j ∈ members x.S)
    (g : (x.s j).share.group = x.g) (al : (x.s j).second = none) (hy : x.Picked i y) (e : o.positions = x.positions ∧ o.mu = x.μ ∧ o.first = x.first ∧ o.shown = x.shown) :
    o.pickAt (x.s j) (m j) i = some (.ok ({ o with picks := o.picks ++ [y.taken], numbers := o.numbers ++ [x.own (m j) j i y] }, challengeBytes y.pick)) := by
  obtain ⟨a, k, e1, e2, e3⟩ := h.kit hj
  obtain ⟨s, s1, s2⟩ := hy
  obtain ⟨a1, a2⟩ := at_eq o e.1 hi
  simp only [Opened.pickAt, Lists.bind_ok, must_ok, drawn_ok, pure_ok, a1, a2, working_none al, g, e.2.1, e.2.2.1, e.2.2.2]
  refine ⟨a, e1, s, s1, y, by rw [digits_eq e2]; exact s2, k, e3, ?_⟩
  simp only [own, e1, Option.bind_some, e3, Option.map_some, Option.getD_some]
theorem pick_all {m : ℕ → Store} {j : ℕ} (hj : j ∈ members x.S) (g : (x.s j).share.group = x.g) (al : (x.s j).second = none)
    (held : ∀ i < x.positions.length, x.Holds m i) :
    ∀ (ys : List Chosen) (n : ℕ) (o : Opened), n + ys.length ≤ x.positions.length → (∀ c ∈ ys.zipIdx n, x.Picked c.2 c.1) →
    o.positions = x.positions ∧ o.mu = x.μ ∧ o.first = x.first ∧ o.shown = x.shown →
    o.inTurn (Opened.pickAt (x.s j) (m j)) (List.range' n ys.length) = some (.ok
      ({ o with picks := o.picks ++ ys.map (·.taken), numbers := o.numbers ++ (ys.zipIdx n).map fun c => x.own (m j) j c.2 c.1 },
        ys.flatMap (challengeBytes ·.pick)))
  | [], n, o, _, _, _ => by simp [inTurn_nil]; rfl
  | y :: ys, n, o, hn, hy, e => by
    simp only [List.length_cons] at hn
    rw [List.length_cons, List.range'_succ, inTurn_cons, pick_one (held n (by omega)) (by omega) hj g al (hy (y, n) (by simp)) e]
    refine Lists.bind_ok.2 ⟨_, rfl, Lists.bind_ok.2 ⟨_, pick_all hj g al held ys (n + 1) _ (by omega) (fun c hc => hy c (by simp [hc])) e, ?_⟩⟩
    simp [pure_ok]
end Scene

end Refine.Frazil.Honest
