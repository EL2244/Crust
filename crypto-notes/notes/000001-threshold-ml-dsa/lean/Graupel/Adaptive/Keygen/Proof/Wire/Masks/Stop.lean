import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Base
/-! # The layer hides the secrets of h: larger tables, an order in both games, and a party that stops -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Peer)
open Graupel.Keygen.Links.Trim (Near Calm)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P : Stand} {k k' : Desk Λ} {z z' : Solo} {n n' : Notes Λ} {g g' : Config (scheme F T N)} {l l' : List Entry} {i : Party}
  {x y : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ}

/-! ## Larger tables -/
section
variable (grows : ∀ z y, n z = some y → n' z = some y)
include grows
theorem Sync.holds (o : Sync h P k z n) : Sync h P k z n' :=
  { o with last := fun y e => ⟨(o.last y e).1, (o.last y e).2.1, grows _ _ (o.last y e).2.2⟩ }
theorem Keyed.holds {j i κ} (o : Keyed P k n j i κ) : Keyed P k n' j i κ := by
  unfold Keyed at *
  split_ifs at o ⊢
  exacts [let ⟨y, a, b⟩ := o; ⟨y, grows _ _ a, b⟩, o]
theorem Games.holds (o : Games T N F P k n g g') : Games T N F P k n' g g' :=
  { o with after := fun d e => let ⟨v, p, all⟩ := o.after d e; ⟨v, p, fun j hj => let ⟨a1, a2, a3, a4, a5, a6⟩ := all j hj
      ⟨a1, a2, a3, a4, fun i hi => (a5 i hi).holds grows, a6⟩⟩ }
theorem Tied.holds {a b} (o : Tied T N h F P a k b n) : Tied T N h F P a k b n' :=
  { o with sync := o.sync.holds grows, games := o.games.holds grows }
end

/-! ## The fields of the layer's states -/
section
variable (j : Party) (a : Seat Λ) (u : Point)
@[simp] theorem veil_me : (veil h j a u).me = a.me := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_round : (veil h j a u).round = a.round := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_hist : (veil h j a u).hist = a.hist := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_dealt : (veil h j a u).dealt = a.dealt := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_view : (veil h j a u).view = a.view := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_points : (veil h j a u).points = u := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_vow : (veil h j a u).vow = a.vow := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_vows : (veil h j a u).vows = a.vows := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_opening : (veil h j a u).opening = a.opening := by unfold veil; split_ifs <;> rfl
@[simp] theorem veil_group : (veil h j a u).group = a.group := by unfold veil; split_ifs <;> rfl
theorem veil_hear (t p) : (veil h j a u).hear N t p = a.hear N t p := by unfold veil; split_ifs <;> cases p <;> rfl
theorem veil_stop : { veil h j a u with round := 0 } = veil h j { a with round := 0 } u := by unfold veil; split_ifs <;> rfl
end
theorem veiled_seats (j) : (veiled h k x y L).seats j = veil h j (k.seats j) (x j) := rfl
/-- The seats of the layer after party i has moved to b. -/
theorem veiled_update (b : Seat Λ) (u : Point) : update (veiled h k x y L).seats i (veil h i b u) =
    fun j => veil h j (update k.seats i b j) (update x i u j) := funext fun j => by
  by_cases q : j = i
  · subst q; simp only [update_self]
  · simp only [update_of_ne q]; rfl
/-- The guard reads no field that the layer hides. -/
theorem sound_veiled (o b b') (y') (eq : b'.group = b.group) : (veiled h k x y L).Sound N h i o b' (regive y' w) ↔ k.Sound N h i o b w := by
  unfold Desk.Sound
  simp only [veiled_seats, veil_round, veil_hist, veil_view, veil_vow, veil_opening, veil_vows, eq]
  rfl
theorem mem_honest {C : Finset Party} {j : Party} : j ∈ honest N C ↔ j.val < N ∧ j ∉ C := Plays.mem_honest
theorem Tied.lead {a b} (fit : Plays.Fit T N h) (o : Tied T N h F P a k b n) : h ∈ honest N a.1.fallen := Plays.lead_honest fit o.safe
/-- A party has not sent in a round that lies before it. -/
theorem Orderly.unsent (o : Orderly N h k) {j ι} (r : (k.seats j).round ≠ 0) (r' : (k.seats j).round < ι) : k.said j ι = none := by
  rcases q : k.said j ι with _ | v
  · rfl
  · have := (o.range j ι v q).2; omega
/-- No party has stored while an honest party is before its last message. -/
theorem not_stored (o : Orderly N h k) (G : Games T N F P k n g g') (hi : i ∈ honest N k.fallen)
    (r : (k.seats i).round ≠ 0) (r' : (k.seats i).round ≤ 30) : k.handle = none := by
  rcases q : k.handle with _ | d
  · rfl
  · obtain ⟨v, -, all⟩ := G.after d q
    obtain ⟨⟨u, s⟩, -⟩ := all i hi
    rw [o.unsent r (by omega)] at s; cases s

/-! ## The calls in the parts of a step -/
section
variable {G : Asked Λ → Prop} (a : Seat Λ)
theorem calm_tags (tag : ∀ i j e d, G (.inr (.tag i j e d))) (e) : Calm G (a.tagsTo N e) :=
  Near.each fun _ => calm_ite (Near.call (tag ..)) trivial
theorem calm_hear (test : ∀ i j e d t, G (.inr (.test i j e d t))) (hash : ∀ x, G (.inr (.G x))) (t p) : Calm G (a.hear N t p) := by
  have tested (e t) : Calm G (a.tested N e t) := calm_map _ (Near.each fun _ => calm_ite (calm_map _ (Near.call (test ..))) trivial)
  cases p <;> first | trivial | exact tested .. | exact calm_map _ (tested ..) | skip
  exact Near.seq (tested ..) fun _ => Near.seq (Near.each fun _ => calm_ite (calm_map _ (Near.call (hash _))) trivial) fun _ => trivial
end

/-! ## A party stops -/
/-- The desk after party i has stopped with the store w. -/
abbrev stopped (k : Desk Λ) (i : Party) (w : Vault Λ) : Desk Λ := { k with seats := update k.seats i { k.seats i with round := 0 }, vault := w }
theorem tied_stop (o : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
    (r : 22 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31) (names : Same k.vault w .names) (given : Same k.vault w .given)
    (pad : Same k.vault w .pad) {u : Point} (hu : u = x i ∨ i = h ∧ L h = none) (y')
    (hz : z' = z ∨ i = h ∧ (k.seats h).round ≠ 31 ∧ z' = { z with round := 0 }) :
    Tied T N h F P (stopped k i w, g, l) (veiled h (stopped k i w) (update x i u) y' L) (m, K, z', g', l') n := by
  have other {j} (q : j ≠ i) : (stopped k i w).seats j = k.seats j := update_of_ne q ..
  have self : (stopped k i w).seats i = { k.seats i with round := 0 } := update_self ..
  have field {β : Type} (f : Seat Λ → β) (s : f { k.seats i with round := 0 } = f (k.seats i)) (j) : f ((stopped k i w).seats j) = f (k.seats j) := by
    by_cases q : j = i
    · rw [q, self, s]
    · rw [other q]
  have ne {j} (q : ((stopped k i w).seats j).round ≠ 0) : j ≠ i := by rintro rfl; exact q (by rw [self])
  have ne' {j m} (q : m ≤ ((stopped k i w).seats j).round) (p : 0 < m := by omega) : j ≠ i := ne (by omega)
  have fixed : z'.given = z.given ∧ z'.draw = z.draw ∧ z'.held = z.held ∧ z'.lift = z.lift ∧ z'.sent = z.sent ∧ z'.changed = z.changed := by
    rcases hz with rfl | ⟨-, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixed
  have order := o.order; have sync := o.sync; have G := o.games
  dsimp only at order sync G
  have named (q : k.named = false) : h ≠ i := by rintro rfl; have := order.waits q; omega
  have same (j) : ((stopped k i w).seats j).round = 32 ↔ (k.seats j).round = 32 := by
    by_cases q : j = i
    · rw [q, self]; dsimp only; omega
    · rw [other q]
  have xs {j} (q : j ≠ h ∨ L j ≠ none) : update x i u j = x j := by
    by_cases s : j = i
    · rw [s, update_self]; exact hu.resolve_right fun a => by rw [s, a.1] at q; simp [a.2] at q
    · exact update_of_ne s ..
  refine ⟨o.safe, o.fallen, o.named, o.keys, o.record, ⟨fun j => (field (·.me) rfl j).trans (order.me j), fun q => by rw [other (named q)]; exact order.waits q,
      fun j ι v q => ⟨(order.range j ι v q).1, ?_⟩, fun j a b => ?_, fun j q => order.stored j ((same j).1 q), fun j hj q => ?_, order.dealt,
      fun j => (congrFun (congrArg (·.2.2) names) j).le.trans (order.out j), order.later⟩,
    ⟨_, y', L, rfl, fun j a b => ?_, points.late, fun j v q => ?_, fun j a b => ?_, fun a b => ?_, f1 ▸ points.before, fun d j hj => ?_⟩,
    ⟨f2 ▸ sync.draw, f3 ▸ sync.held.trans (field (·.held) rfl h).symm, f4 ▸ sync.lift, fun q => by rw [other (named q), f5]; exact sync.fresh q, f6 ▸ sync.changed,
      fun q => ?_, fun q => ?_, fun a b => ?_, fun a b => ?_, f5 ▸ sync.list, fun v q => ?_⟩,
    G.log, fun j q => G.idle j (mt (same j).2 q), G.before, fun d q => ?_⟩
  · by_cases s : j = i
    · exact .inl (by rw [s, self])
    · rw [other s]; exact (order.range j ι v q).2
  · have s := ne' a; rw [other s] at a b ⊢; exact order.now j a b
  · have s := ne' q.ge; rw [field (·.vow) rfl h]; rw [other s] at q ⊢; exact order.listed j hj q
  · have s := ne a; rw [other s] at a b; exact points.early j a b
  · obtain ⟨a1, a2, a3, a4⟩ := points.got j v q
    rw [f1, field (·.points) rfl j, xs (.inr (by simp [q]))]
    exact ⟨a1, a2, a3, fun s => by have t := ne' s.ge; rw [other t] at s ⊢; exact a4 s⟩
  · rw [field (·.points) rfl j, xs (.inl a)]; exact points.other j a b
  · have s := ne' b; rw [other s] at b ⊢; rw [f1]; exact points.own a b
  · rw [f1]; exact (congrFun given j).trans (points.after d j hj)
  · have s := ne' q.ge; rw [other s] at q ⊢; exact sync.masks q
  · have s := ne' q; rw [other s] at q ⊢; exact sync.errors q
  · have s := ne a; rw [other s] at a b ⊢
    rcases hz with rfl | ⟨t, -⟩; exacts [sync.round a b, absurd t.symm s]
  · have s := ne a; rw [other s] at a b ⊢
    rcases hz with rfl | ⟨t, -⟩; exacts [sync.view a b, absurd t.symm s]
  · obtain ⟨a1, a2, a3⟩ := sync.last v q
    rw [field (·.opening) rfl h, field (·.vow) rfl h, field (·.held) rfl h, f5, show (stopped k i w).vault.pad = k.vault.pad from pad]
    refine ⟨?_, a2, a3⟩
    rcases hz with rfl | ⟨rfl, t, -⟩
    · exact a1
    · have := (order.range i 31 v q).2; omega
  · obtain ⟨v, p, all⟩ := G.after d q
    refine ⟨v, p, fun j hj => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := all j hj
    refine ⟨a1, a2, by rw [field (·.points) rfl j]; exact a3, a4, fun i' hi => ?_, (if_congr (same j) rfl rfl).mpr a6⟩
    have := a5 i' hi
    have e1 := congrArg (·.1) names; have e3 := congrArg (·.2.2) names
    dsimp only [linked] at e1 e3
    unfold Keyed Vault.cell at *
    rw [field (·.hist) rfl j]
    dsimp only
    rwa [e1, e3]
end Graupel.Adaptive.Keygen.Wire.Hide
