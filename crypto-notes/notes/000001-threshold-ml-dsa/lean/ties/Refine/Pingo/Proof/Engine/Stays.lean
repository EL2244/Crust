import Refine.Pingo.Proof.Engine.Defs
/-! # The steps read draws in their ranges alone -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Engine (entry)
open Engine.Setting (send toward message keep last count batch)
namespace St
theorem triple_ext' {F : Type} {a b : Triple F} (x : a.X = b.X) (y : a.Y = b.Y) (z : a.Z = b.Z) : a = b := by cases a; cases b; simp_all
structure Agree {G : Engine.Setting} (L : G.Lay) (I J : G.Inputs) : Prop where
  x : ∀ a ∈ L.atts, I.x a = J.x a
  μ : ∀ a ∈ L.atts, G.circ.mask (I.μ a) = G.circ.mask (J.μ a)
  level : ∀ i m, i < Engine.levels (count L) → 1 ≤ m → m ≤ 2 * Engine.blocks (count L) (i + 1) - 2 → I.level (i + 1) m = J.level (i + 1) m
  last : I.last = J.last
theorem wire_eq {T' : ℕ} (C : Engine.Circuit T') {F : Type} [CommRing F] [CharP F 2] (x) (μ μ' : C.P → F) (e) (h : C.mask μ = C.mask μ') :
    C.wire x μ e = C.wire x μ' e := by
  funext w
  have : C.src x μ e = C.src x μ' e := funext fun s => by cases s <;> simp only [Engine.Circuit.src, h]
  simp only [Engine.Circuit.wire, this]
open Engine.Setting in
theorem batch_eq {G : Engine.Setting} {L : G.Lay} {I J} (h : Agree L I J) (s) : batch L s I = batch L s J := by
  have m (i : ℕ) (y : _ × G.Att) (e : (Engine.Setting.pairs L)[i]? = some y) : y.2 ∈ L.atts := by
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact ha
  refine triple_ext' ?_ ?_ ?_ <;> simp only [batch]
  · funext i
    rcases e : (Engine.Setting.pairs L)[i]? with _ | ⟨q, a⟩
    · simp only [h.last]
    · simp only [h.x a (m i _ e), wire_eq _ _ _ _ _ (h.μ a (m i _ e))]
  · funext i
    rcases e : (Engine.Setting.pairs L)[i]? with _ | ⟨q, a⟩
    · rfl
    · simp only [h.x a (m i _ e), wire_eq _ _ _ _ _ (h.μ a (m i _ e))]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a ha => ?_
    have q := List.mem_toFinset.1 ha
    simp only [Engine.Circuit.linear, h.x a q, wire_eq _ _ _ _ _ (h.μ a q), h.μ a q]
open Engine.Setting in
theorem claim_eq {G : Engine.Setting} {L : G.Lay} {I J} (h : Agree L I J) (s) (i) (hi : i ≤ Engine.levels (count L)) : Engine.Setting.claim L s I i = Engine.Setting.claim L s J i := by
  induction i with
  | zero => exact batch_eq h s
  | succ i ih =>
    simp only [Engine.Setting.claim, ih (by omega), Engine.Triple.next]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    congr 1
    unfold Engine.Triple.told
    split_ifs with z
    · congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact congrArg _ (h.level i k hi hk.1 (by omega))
    · exact congrArg _ (h.level i m hi (by omega) (by omega))
open Engine.Setting in
theorem stays {G : Engine.Setting} (L : G.Lay) (v : G.View) (t t' : G.Table) (j) (hb : t.bits = t'.bits) (hl : t.blind = t'.blind) (hp : t.pad = t'.pad)
    (hv : t.verdict = t'.verdict)
    (h1 : ∀ A, ∀ a ∈ L.atts, (t.draw v.pid A).fair a = (t'.draw v.pid A).fair a)
    (h2 : ∀ A, ∀ a ∈ L.atts, ∀ p, ¬ G.circ.Open p → (t.draw v.pid A).mask a p = (t'.draw v.pid A).mask a p)
    (h3 : ∀ A i m, i < Engine.levels (count L) → m < 2 * Engine.blocks (count L) (i + 1) - 2 →
      entry (entry (t.draw v.pid A).level i) m = entry (entry (t'.draw v.pid A).level i) m)
    (h4 : ∀ A, (t.draw v.pid A).last = (t'.draw v.pid A).last) :
    send L j v t = send L j v t' ∧ ∀ w, toward L v t w j = toward L v t' w j := by
  have h : Agree L (Engine.Setting.points L j t v.pid) (Engine.Setting.points L j t' v.pid) := by
    refine ⟨fun a ha => funext fun i => ?_, fun a ha => funext fun p => ?_, fun i m hi m1 m2 => ?_, ?_⟩
    · rcases i with i | ⟨s, l⟩ <;> simp only [Engine.Setting.points, Engine.Setting.inputs, h1 _ a ha, hb]
    · unfold Engine.Circuit.mask
      split_ifs with o
      · rfl
      · simp only [Engine.Setting.points, Engine.Setting.inputs, h2 _ a ha p o]
    · simp only [Engine.Setting.points, Engine.Setting.inputs, Nat.add_sub_cancel, h3 _ i (m - 1) hi (by omega)]
    · simp only [Engine.Setting.points, Engine.Setting.inputs, h4]
  have tw (w) : toward L v t w j = toward L v t' w j := by
    simp only [toward, Engine.Setting.blinded, Engine.Setting.delta, claim_eq h _ _ le_rfl, hl, hv]
  refine ⟨?_, tw⟩
  unfold send
  split_ifs with q
  · congr 1
    simp only [message, Engine.Setting.padOf, hp, Engine.Setting.termOf, Engine.Setting.term]
    congr 1
    refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_) <;> simp only [keep] <;> split_ifs with c
    · simp only [Engine.Circuit.opened, Engine.Circuit.form, Engine.Circuit.linear, h.x a c.2, wire_eq _ _ _ _ _ (h.μ a c.2), h.μ a c.2]
    · rfl
    · congr 1
      unfold Engine.Setting.element
      split_ifs with z
      · rw [claim_eq h _ _ le_rfl]
      · have c := c.resolve_right fun y => z y.1
        have c1 := c.1.1; have c2 := c.1.2
        unfold last at c2
        obtain ⟨i, hi⟩ : ∃ i, v.len + 1 - G.circ.depth = i + 1 := ⟨v.len - G.circ.depth, by omega⟩
        have c3 := c.2
        simp only [hi] at c3 ⊢
        rw [claim_eq h _ _ (by omega), h.level i _ (by omega) (by omega) (by omega)]
    · rfl
  · simp only [tw]

end St

end Refine.Pingo.Eng
