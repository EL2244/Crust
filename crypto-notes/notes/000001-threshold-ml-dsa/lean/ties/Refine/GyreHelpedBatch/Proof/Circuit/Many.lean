import Refine.GyreHelpedBatch.Proof.Circuit.Side
import Refine.GyreHelpedBatch.Proof.Circuit.ManyCalls
/-! # Programs side by side -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) {P α : Type} (I : shows.Program P) (Y : P → α → Prop)
/-- Part `b` of `B` finds the masks of each round after those of the parts before it. -/
def Placed (B b : ℕ) (π : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | n :: l, i => (∀ u < n.1, π (i + u) = B * i + b * n.1 + u) ∧ Placed B b π l (i + n.1)
theorem getD_range (τ : ℕ → Fq) {n u : ℕ} (h : u < n) : ((List.range n).map τ).getD u 0 = τ u := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem runs_one {z : Sizes} {τ : ℕ → Fq} (hF : ∀ p, I.fresh p ⦃ n => n.val = z.fresh ⦄) :
    ∀ (c : Circ κ Fq α) (l : List (ℕ × ℕ)) (p : P) (first : Bool) (i j : ℕ) (f : shows.Fresh), Local pub I z.fresh Y τ c l p first i →
      (first = true → Feeds f τ z.fresh) → f.next.val + (if first then z.fresh else 0) ≤ z.fresh →
      i + (l.map (·.1)).sum ≤ z.randoms → j + (l.map (·.2)).sum ≤ z.covers → Runs pub I z Y τ c p f i j
  | .ret a, l, p, first, i, j, f, h, _, hn, _, _ => by
    refine spec_mono (h.2.2 f) ?_
    rintro ⟨v, p', f'⟩ ⟨e1, rfl, e3⟩
    exact ⟨e1, ⟨by omega, hF _⟩, e3⟩
  | .ask x k, [], p, first, i, j, f, h, _, _, _, _ => h.elim
  | .ask x k, n :: l, p, first, i, j, f, h, hf, hn, hi, hj => by
    rw [List.map_cons, List.sum_cons] at hi hj
    refine spec_mono (h.2.2 f hf) ?_
    rintro ⟨v, p', f'⟩ ⟨-, e2, e3, e4, e5⟩
    have e1 := h.1
    have e0 := h.2.1
    refine ⟨fun e => e0 (by rw [← e1, e]; rfl), ⟨by omega, hF _⟩, e4, by omega, by omega, fun o outs ho ha => ?_⟩
    refine spec_mono (e5 o outs ho ha) fun p'' h'' => ?_
    rw [e3]
    exact runs_one hF (k o) l p'' false _ _ f' h'' (by simp) (by simp only [Bool.false_eq_true, if_false]; omega) (by omega) (by omega)
theorem implements_one [Wide] {F K O : ℕ} {l : List (ℕ × ℕ)} {p : P} {c : (ℕ → Fq) → Circ κ Fq α}
    (hF : ∀ p, I.fresh p ⦃ n => n.val = F ⦄) (hs : I.shows p ⦃ a => nats a.val = [K, O] ⦄) (hb : F + K + K + O < 2 ^ 20)
    (hK : (l.map (·.1)).sum = K) (hO : (l.map (·.2)).sum = K + O) (h : ∀ τ, Local pub I F Y τ (c τ) l p true F) :
    Implements pub I ⟨F, K, O⟩ Y p c := by
  refine ⟨hF p, hs, by simp only [Sizes.randoms, Sizes.covers]; omega, fun _ τ f hv hn => ?_⟩
  refine runs_one pub I Y (z := ⟨F, K, O⟩) hF _ l p true _ _ f (h τ) (fun _ => ⟨_, hv, by omega, fun u hu => ?_⟩) (by simp [hn])
    (by simp [Sizes.randoms, hK]) (by simp [Sizes.covers, hO])
  rw [hn, Nat.zero_add, getD_range τ hu]
theorem all_empty {T : Type} {vs : List (List T)} (h : ∀ b < vs.length, vs[b]!.length = 0) : vs.flatten = [] :=
  List.flatten_eq_nil_iff.2 fun v hv => by
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hv
    have := h b hb
    rwa [getElem!_pos vs b hb, List.length_eq_zero_iff] at this
theorem length_flat {T : Type} {m : ℕ} : ∀ {vs : List (List T)}, (∀ b < vs.length, vs[b]!.length = m) → vs.flatten.length = vs.length * m
  | [], _ => by simp
  | v :: vs, h => by
    have := h 0 (by simp)
    rw [List.flatten_cons, List.length_append, length_flat fun b hb => by simpa using h (b + 1) (by simpa using hb),
      List.length_cons, Nat.succ_mul, Nat.add_comm]
    simpa using this
theorem ends_many [Wide] [Inhabited P] {B F : ℕ} {z : Sizes} {τ : ℕ → Fq} (hF : ∀ p, I.fresh p ⦃ n => n.val = F ⦄)
    (hz : z.fresh = B * F) (hB : B < 2 ^ 32) (hc : z.fresh ≤ 2 ^ 24) (a : Fin B → α) (x : shows.Many P) (f : shows.Fresh) {i j : ℕ}
    (hx : x.parts.val.length = B) (hn : f.next.val ≤ z.fresh)
    (h : ∀ b : Fin B, ∀ g, I.ask x.parts.val[b.val]! g ⦃ v p g' => v.val = [] ∧ g' = g ∧ Y p (a b) ⦄) :
    Runs pub (shows.Many.Insts.Gyre_helpedShowsProgram I) z (fun x o => List.Forall₂ Y x.parts.val (ofFn o)) τ (.ret a) x f i j := by
  refine spec_mono (many_ask I (d := 0) (m := 0) x f (fun b _ p => ∀ hb : b < B, Y p (a ⟨b, hb⟩)) hx (by omega) (by simp)
    fun b hb g _ _ => spec_mono (h ⟨b, hb⟩ g) ?_) ?_
  · rintro ⟨v, p, g'⟩ ⟨e1, rfl, e3⟩
    exact ⟨rfl, rfl, by simp [e1], fun _ => e3⟩
  · rintro ⟨v, x', f'⟩ ⟨-, e2, e3, -, -, vs, e4, e5, e6⟩
    refine ⟨e5.trans (all_empty fun b hb => (e6 b (e4 ▸ hb)).1), ⟨by omega, hz ▸ many_fresh I x' e3 hF (by omega)⟩, ?_⟩
    refine List.forall₂_of_length_eq_of_get (by simp [e3]) fun b h1 h2 => ?_
    have := (e6 b (by omega)).2 (by omega)
    rw [getElem!_pos _ b h1] at this
    simpa using this
theorem runs_many [Wide] [Inhabited P] {B F : ℕ} {z : Sizes} {τ : ℕ → Fq} {π : ℕ → ℕ → ℕ} (hF : ∀ p, I.fresh p ⦃ n => n.val = F ⦄)
    (hz : z.fresh = (B + 1) * F) (hB : B + 1 < 2 ^ 32) (hc : z.randoms + z.covers ≤ 2 ^ 24)
    (hπ : ∀ b < B + 1, ∀ u < F, π b u = b * F + u) :
    ∀ (l : List (ℕ × ℕ)) (c : Fin (B + 1) → Circ κ Fq α) (x : shows.Many P) (first : Bool) (i j : ℕ) (f : shows.Fresh),
      x.parts.val.length = B + 1 →
      (∀ b : Fin (B + 1), Local pub I F Y (fun u => τ (π b u)) (c b) l x.parts.val[b.val]! first i ∧ Placed (B + 1) b (π b) l i) →
      (first = true → Holds f.values.val ((List.range z.fresh).map τ) ∧ f.next.val = 0) →
      f.next.val + (B + 1) * (if first then F else 0) ≤ z.fresh →
      (B + 1) * i + (B + 1) * (l.map (·.1)).sum ≤ z.randoms → j + (B + 1) * (l.map (·.2)).sum ≤ z.covers →
      Runs pub (shows.Many.Insts.Gyre_helpedShowsProgram I) z (fun x o => List.Forall₂ Y x.parts.val (ofFn o)) τ
        (Circ.all (B + 1) c) x f ((B + 1) * i) j
  | [], c, x, first, i, j, f, hx, h, _, hn, _, _ => by
    have : ∀ b, ∃ a, c b = .ret a := fun b => by
      have := (h b).1
      cases e : c b with
      | ret a => exact ⟨a, rfl⟩
      | ask _ _ => rw [e] at this; exact this.elim
    choose a ha using this
    obtain rfl : c = fun b => .ret (a b) := funext ha
    rw [all_ret]
    exact ends_many pub I Y hF hz hB (by unfold Sizes.randoms at hc; omega) a x f hx (by omega) fun b => (h b).1.2.2
  | n :: l, c, x, first, i, j, f, hx, h, hf, hn, hi, hj => by
    have : ∀ b, ∃ w k, c b = .ask w k := fun b => by
      have := (h b).1
      cases e : c b with
      | ret a => rw [e] at this; exact absurd this.1 (by simp)
      | ask w k => exact ⟨w, k, rfl⟩
    choose w k ha using this
    obtain rfl : c = fun b => .ask (w b) (k b) := funext ha
    have hw (b) : (w b).length = n.2 := (h b).1.1
    have h0 : n.2 ≠ 0 := (h 0).1.2.1
    obtain ⟨K, e, hK⟩ := all_ask B w k hw
    rw [List.map_cons, List.sum_cons, Nat.mul_add] at hi hj
    have hfr : z.fresh ≤ 2 ^ 24 := by unfold Sizes.randoms at hc; omega
    have lw : (ofFn w).flatten.length = (B + 1) * n.2 := by
      rw [length_flat (m := n.2) fun b hb => by rw [getElem!_pos _ b hb, List.getElem_ofFn]; exact hw _, List.length_ofFn]
    rw [e]
    refine spec_mono (many_ask I (d := if first then F else 0) (m := n.2) x f (fun b v p => ∀ hb : b < B + 1,
      keptIn v = n.1 ∧ Asks (fun u => τ (π b u)) i v (w ⟨b, hb⟩) ∧ ∀ o (outs : Slice shows.Out), o.length = n.2 →
        Answers pub (fun u => τ (π b u)) i v o outs.val →
          I.take p outs ⦃ p'' => Local pub I F Y (fun u => τ (π b u)) (k ⟨b, hb⟩ o) l p'' false (i + n.1) ⦄) hx (by omega) (by omega)
      fun b hb g g1 g2 => spec_mono ((h ⟨b, hb⟩).1.2.2 g fun e => ?_) ?_) ?_
    · obtain ⟨f1, f2⟩ := hf e
      have : (b + 1) * F ≤ (B + 1) * F := Nat.mul_le_mul_right _ hb
      rw [Nat.succ_mul b] at this
      rw [if_pos e, f2, Nat.zero_add] at g2
      refine ⟨_, g1 ▸ f1, by omega, fun u hu => ?_⟩
      rw [g2, getD_range τ (by omega)]
      exact congrArg τ (hπ b hb u hu).symm
    · rintro ⟨v, p, g'⟩ ⟨e1, e2, e3, e4, e5⟩
      have := e4.length_eq
      rw [List.length_zip, masks_length, Nat.min_self, hw] at this
      exact ⟨e1, e2, this, fun _ => ⟨e3, e4, fun o outs ho => e5 o outs (ho.trans (hw _).symm)⟩⟩
    rintro ⟨v, x', f'⟩ ⟨-, e2, e3, e4, e5, vs, e6, e7, e8⟩
    have hm (b) (hb : b < B + 1) : masks τ ((B + 1) * i + b * n.1) vs[b]! = masks (fun u => τ (π b u)) i vs[b]! :=
      masks_congr _ _ _ fun u hu => by
        rw [((e8 b hb).2 hb).1] at hu
        exact congrArg τ ((h ⟨b, hb⟩).2.1 u hu).symm
    obtain ⟨k1, a1⟩ := asks_flat (τ := τ) (n := n.1) vs (ofFn w) ((B + 1) * i) (by simp [e6]) fun b hb => by
      rw [e6] at hb
      refine ⟨((e8 b hb).2 hb).1, ?_⟩
      rw [Asks, hm b hb, getElem!_pos (ofFn w) b (by simpa using hb), List.getElem_ofFn]
      exact ((e8 b hb).2 hb).2.1
    rw [e6, ← e7] at k1
    have lv : v.val.length = (B + 1) * n.2 := by rw [e7, length_flat fun b hb => (e8 b (e6 ▸ hb)).1, e6]
    refine ⟨fun e => ?_, ⟨by omega, hz ▸ many_fresh I x' e3 hF (by omega)⟩, e7 ▸ a1, by omega, by omega, fun o outs ho ha => ?_⟩
    · rw [e] at lw
      exact h0 (by simpa using lw.symm)
    rw [lw] at ho
    have lo : outs.val.length = (B + 1) * n.2 := by
      rw [← ha.length_eq, List.length_zip, List.length_zip, masks_length, lv, ho]; simp
    refine spec_mono (many_take I x' outs (fun b p'' => ∀ hb : b < B + 1, Local pub I F Y (fun u => τ (π b u))
      (k ⟨b, hb⟩ ((o.drop (b * n.2)).take n.2)) l p'' false (i + n.1)) e3 e4 e5 h0 lo fun b hb s hs => ?_) fun x'' ⟨p1, p2⟩ => ?_
    · have := answers_chunk (n := n.1) (m := n.2) vs _ o outs.val (fun b hb => ⟨((e8 b (e6 ▸ hb)).2 (e6 ▸ hb)).1, (e8 b (e6 ▸ hb)).1⟩)
        (e7 ▸ ha) b (e6 ▸ hb)
      rw [Answers, hm b hb, ← hs] at this
      have le : (b + 1) * n.2 ≤ (B + 1) * n.2 := Nat.mul_le_mul_right _ hb
      rw [Nat.succ_mul b] at le
      exact spec_mono (((e8 b hb).2 hb).2.2 _ s (by rw [List.length_take, List.length_drop]; omega) this) fun _ h _ => h
    · rw [hK o ho, k1, ← Nat.mul_add, lw]
      refine runs_many hF hz hB hc hπ l _ x'' false _ _ f' p1 (fun b => ⟨p2 b b.2 b.2, (h b).2.2⟩) (by simp)
        (by simp only [Bool.false_eq_true, if_false, Nat.mul_zero]; omega) (by rw [Nat.mul_add]; omega) (by omega)
theorem implements_many [Wide] {F K O B : ℕ} {l : List (ℕ × ℕ)} {p : P} {c : (ℕ → Fq) → Circ κ Fq α} {π : ℕ → ℕ → ℕ}
    (hF : ∀ p, I.fresh p ⦃ n => n.val = F ⦄) (hs : I.shows p ⦃ a => nats a.val = [K, O] ⦄) (hb : F + K + K + O < 2 ^ 20)
    (hK : (l.map (·.1)).sum = K) (hO : (l.map (·.2)).sum = K + O) (h : ∀ τ, Local pub I F Y τ (c τ) l p true F)
    (hB : B < 2 ^ 32) (hπ : ∀ b < B, (∀ u < F, π b u = b * F + u) ∧ Placed B b (π b) l F)
    (parts : alloc.vec.Vec P) (hp : parts.val = List.replicate B p) :
    shows.Many.of I parts ⦃ x => Implements pub (shows.Many.Insts.Gyre_helpedShowsProgram I) ⟨B * F, B * K, B * O⟩
      (fun x o => List.Forall₂ Y x.parts.val (ofFn o)) x fun τ => Circ.all B fun b => c fun i => τ (π b i) ⦄ := by
  have : Inhabited P := ⟨p⟩
  have hl : parts.val.length = B := by simp [hp]
  have hg (b) (hb : b < B) : parts.val[b]! = p := by rw [hp, getElem!_pos _ b (by simpa using hb), List.getElem_replicate]
  have small (n) (hn : n < 2 ^ 20) : B * n < 2 ^ 52 := by
    calc B * n ≤ B * 2 ^ 20 := Nat.mul_le_mul_left _ hn.le
      _ < 2 ^ 32 * 2 ^ 20 := Nat.mul_lt_mul_of_pos_right hB (by norm_num)
  have b1 := small F (by omega)
  have b2 := small K (by omega)
  have b3 := small O (by omega)
  refine (spec_ok _).2 ⟨many_fresh I _ hl hF (by omega), many_shows I _ hl (fun b hb => (hg b hb).symm ▸ hs) (by omega) (by omega),
    by simp only [Sizes.randoms, Sizes.covers]; omega, fun hc τ f hv hn => ?_⟩
  cases B with
  | zero => exact ends_many pub I Y hF rfl hB (by simp) _ _ f hl (by simp [hn]) fun b => b.elim0
  | succ B =>
    refine runs_many pub I Y hF rfl hB hc (fun b hb => (hπ b hb).1) l _ _ true F 0 f hl
      (fun b => ⟨(hg b b.2).symm ▸ h _, (hπ b b.2).2⟩) (fun _ => ⟨hv, hn⟩) (by simp [hn]) (by simp [Sizes.randoms, hK])
      (by simp [Sizes.covers, hO, Nat.mul_add])
theorem placed_spot (B b : ℕ) : ∀ (l : List (ℕ × ℕ)) (pre : List ℕ),
    Placed B b (spot B b (pre ++ (l.map (·.1)).filter (· ≠ 0))) l pre.sum := by
  have skip : ∀ (pre post : List ℕ) (u : ℕ), spot B b (pre ++ post) (pre.sum + u) = B * pre.sum + spot B b post u := fun pre post u => by
    induction pre with
    | nil => simp
    | cons n pre ih =>
      rw [List.cons_append, spot, List.sum_cons, if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, ih, Nat.mul_add,
        Nat.add_assoc]
  intro l
  induction l with
  | nil => exact fun _ => trivial
  | cons n l ih =>
    intro pre
    by_cases h : n.1 = 0
    · refine ⟨fun u hu => by omega, ?_⟩
      simpa [h] using ih pre
    · rw [List.map_cons, List.filter_cons_of_pos (by simpa using h)]
      refine ⟨fun u hu => by rw [skip, spot, if_pos hu, Nat.add_assoc], ?_⟩
      simpa using ih (pre ++ [n.1])
theorem placed_sched (κ B b : ℕ) (_ : b < B) :
    (∀ u < 98416, place κ B b u = b * 98416 + u) ∧ Placed B b (place κ B b) (sched κ 13 0) 98416 := by
  have e : place κ B b = spot B b ([98416] ++ ((sched κ 13 0).map (·.1)).filter (· ≠ 0)) := by
    funext i
    rw [place, length_freshList, sched_eq, keptRounds]
    split_ifs <;> simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map, List.length_nil,
      length_tritList, length_testList, length_pairs, List.length_finRange] <;> rfl
  rw [e]
  generalize sched κ 13 0 = l
  have := placed_spot B b l [98416]
  rw [List.sum_singleton] at this
  exact ⟨fun u hu => by rw [List.singleton_append, spot, if_pos hu], this⟩
end Refine.GyreHelpedBatch.Attempt
