import Moulin.Proof.Majority.Roster.LoneChainBox
import MoulinUnaided.Proof.Shared.RareLive
import MoulinUnaided.Proof.Whole.Crs.ChainKeep
import MoulinUnaided.Proof.Whole.Crs.Key
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Close
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono avg_map avg_bind' val_ret val_pure val_draw val_bind val_bind' val_map val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Reply piece)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (place Taking)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf seen_some head_seen)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} {D : Finset (Fin 256)}

def shown (u : Book G (Slot G)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (y : Moulin.Engine.Piece × Bits) (m : List ℕ) : Book G (Slot G) :=
  { u with
    notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), opening y) :: u.notes.sent }
    moments := m }
def tail (u : Book G (Slot G)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) (m : List ℕ) (y : Moulin.Engine.Piece × Bits) :
    Asking F D (List ℕ × Book G (Slot G)) :=
  (fun _ => (opening y, shown u c j e d y m)) <$>
    if e = .four ∧ ∀ i ∈ d.1.new \ G.C, ((shown u c j e d y m).notes.opened.lookup (i, e, d)).isSome then
      tell (Tell.last d (shown u c j e d y m).notes.opened) else pure ()
def giving (u : Book G (Slot G)) (L : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G)
    (y : Moulin.Engine.Piece × Bits) : Asking F D (Moulin.Engine.Piece × Bits) :=
  match u.rings.lookup c, u.drawn.lookup c with
  | some r, some x =>
    if e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j then
      tell (Tell.lead ⟨u.moments.length, e, d, u.rest L e d j, r.source, r.two j, (x (number e)).2, y⟩)
    else if e = .four then call (R := Call.Reply) (Sum.inr ⟨j, d, r.four j, (x 3).2, y, u.notes.opened⟩) else pure y
  | _, _ => pure y
def next (u : Book G (Slot G)) (c : ℕ) (j : Moulin.Engine.Party G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) : List ℕ :=
  if (e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j) ∧ e = .two ∧ d.1.to.isSome then u.moments ++ [c] else u.moments
section
variable {σ : Type} {g : (x : Call F D) → σ → PMF (x.Reply × σ)} {s : σ} {L} (hl : ∀ φ, val g φ seen s = φ L s)
  (Θ : List ℕ × Book G (Slot G) → σ → ℝ≥0∞) {u : Book G (Slot G)} {c : ℕ}
include hl
theorem opens_none (hs : ∀ j d e, L[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
    (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none) :
    val g Θ (opens c u) s = Θ ([], u) s := by
  rw [opens, val_bind, hl]
  split
  swap
  · exact val_pure ..
  next j d e q =>
  dsimp only
  split
  · exact val_pure ..
  next q' => rw [(hs j d e q).resolve_left q']; exact val_pure ..
theorem opens_some {j d e y} (hs : L[c]? = some (j, d, some e))
    (hj : ¬ (j ∉ e.pieces (d.under e).1 ∨ (u.notes.opened.lookup (j, e, d.under e)).isSome))
    (hy : u.notes.kept.lookup (c, number e) = some y) : val g Θ (opens c u) s =
      val g (fun b s => val g Θ (tail u c j e (d.under e) (next u c j e (d.under e)) b) s) (giving u L c j e (d.under e) y) s := by
  rw [opens, val_bind, hl, ← val_bind]
  simp only [hs, if_neg hj, hy, giving, next]
  rcases u.rings.lookup c with _ | _ <;> rcases u.drawn.lookup c with _ | _
  any_goals rfl
  dsimp only
  split
  · rfl
  · split <;> rfl
end

variable (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (K : Taking F α) (ρ : Moulin.Engine.Rules G) (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N) (x : Fin 256)
  (bad : ℕ → Moulin.Engine.Points G → Set Moulin.Engine.Coin) (δ : ℝ)
abbrev St := Base K × (ℕ × Coins G) × Coins G
abbrev anew := host name K ρ k π (boxer name k x true)
def Well (u : Book G (Slot G)) (z : St K) : Prop := Spared z.1.2.2 ∧ ∃ sets, Live F name ρ k π x bad u z.1.1.1 z.2.1.1 z.2.1.2 sets
def left (G : Moulin.Engine.Setup) (δ : ℝ) (n : ℕ) : ℝ≥0∞ := (G.R - n : ℕ) * (.ofReal δ + G.R / 2 ^ 512)
def worth (u : Book G (Slot G)) (z : St K) : ℝ≥0∞ := if Well name K ρ k π x bad u z then min 1 (left G δ z.2.1.1) else 1
variable {name K ρ k π x bad δ} {u : Book G (Slot G)} {z : St K} {B : ℝ≥0∞}
theorem worth_one : worth name K ρ k π x bad δ u z ≤ 1 := by
  unfold worth
  split_ifs
  exacts [min_le_left _ _, le_rfl]
theorem worth_le (h : Well name K ρ k π x bad u z) : worth name K ρ k π x bad δ u z ≤ left G δ z.2.1.1 :=
  (if_pos h).trans_le (min_le_right _ _)
theorem ask_le {y : Call F D} {g : y.Reply → St K → ℝ≥0∞} (h : ∀ r ∈ (anew name K ρ k π x y z).support, g r.1 r.2 ≤ B) :
    val (anew name K ρ k π x) g (call y) z ≤ B := (val_call ..).trans_le ((avg_le_avg h).trans_eq (avg_const ..))
theorem val_seen (g) : val (anew name K ρ k π x) g seen z = g (seenOf z.1.1.1) z :=
  (val_call (anew name K ρ k π x) (.inl (.move .look)) g z).trans (by rw [anew, host_look]; exact avg_pure ..)
theorem meets (K' : ComKey) (v : Value) (a : Moulin.Engine.Piece) (c : Moulin.Engine.Piece) (l : List (Moulin.Engine.Point G)) :
    avg (Moulin.Engine.Maj.Com.late K' v) (fun y => if (a, Moulin.Engine.Echo.four, y.1 + c) ∈ l then 1 else 0) ≤ l.length / 2 ^ 512 := by
  rw [← avg_map (Moulin.Engine.Maj.Com.late K' v) (·.1) fun y => if (a, Moulin.Engine.Echo.four, y + c) ∈ l then 1 else 0, KeyStore.Chain.late_fst]
  unfold avg
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Moulin.Engine.card_piece, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine mul_le_mul' (Nat.cast_le.2 ((card_le_card_of_injOn (fun y => (a, Moulin.Engine.Echo.four, y + c)) (t := l.toFinset) (fun y hy => ?_)
    fun y _ y' _ e => ?_).trans (List.toFinset_card_le _))) le_rfl
  exacts [mem_coe.2 (List.mem_toFinset.2 (mem_filter.1 (mem_coe.1 hy)).2), add_right_cancel (Prod.mk.inj (Prod.mk.inj e).2).2]
theorem avg_set (s : Set Moulin.Engine.Coin) : avg (unif (Moulin.Engine.Val G)) (fun v => if v.2 ∈ s then 1 else 0) = (unif Moulin.Engine.Coin).toOuterMeasure s := by
  refine (avg_pair (β := Moulin.Engine.Coins G) (γ := Moulin.Engine.Coin) (y := inferInstance) (z := inferInstance) _).trans ?_
  refine (avg_const _ (avg (unif Moulin.Engine.Coin) fun g => if g ∈ s then 1 else 0)).trans ?_
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun g => ?_
  by_cases h : g ∈ s
  · simp only [if_pos h, mul_one, Set.indicator_of_mem h]
  · simp only [if_neg h, mul_zero, Set.indicator_of_notMem h]
attribute [local irreducible] worth left
theorem tail_eq (c j e d m y) (z : St K) : val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) (tail u c j e d m y) z =
    worth name K ρ k π x bad δ (shown u c j e d y m) z := by
  rw [tail, val_map]
  split
  · exact (val_call (anew name K ρ k π x) (.inl (.last ..)) _ z).trans (avg_pure ..)
  · exact val_pure ..
variable (hG : G.Ok) (hb : ∀ r y, (unif Moulin.Engine.Coin).toOuterMeasure (bad r y) ≤ .ofReal δ)
include hG hb
theorem opening_le {sets c j d y s K'} (sp : Spared z.1.2.2) (l : Live F name ρ k π x bad u z.1.1.1 z.2.1.1 z.2.1.2 sets)
    (hs : (seenOf z.1.1.1)[c]? = some (j, d, some .four)) (hj : j ∈ d.near.1.new) (hu : u.notes.opened.lookup (j, .four, d.near) = none)
    (e4 : K' = keyAt k (place (half d.1) j)) :
    avg ((boxer name k x true).opening ⟨j, d.near, K', s, y, u.notes.opened⟩ z.2)
      (fun r => worth name K ρ k π x bad δ (shown u c j .four d.near r.1 u.moments) (z.1, r.2)) ≤ left G δ z.2.1.1 := by
  obtain ⟨w1, w2, w3, w4, r, hr, hn⟩ := waits_four hG l.reach.tame hs
  have hj' : j ∈ d.near.1.new \ G.C := mem_sdiff.2 ⟨hj, w4⟩
  have tag := w3 (d.near_fst ▸ hj)
  let o : Opening G := ⟨j, d.near, K', s, y, u.notes.opened⟩
  simp only [boxer, if_true]
  have full (b m) : Full (shown u c j .four d.near b m).notes.opened d.near ↔
      ∀ i ∈ (d.near.1.new \ G.C).erase j, (u.notes.opened.lookup (i, .four, d.near)).isSome := by
    rw [opened_cons (u := u) (u' := shown u c j .four d.near b m) rfl]
    refine ⟨fun a i hi => ?_, fun a i hi => ?_⟩
    · have := a i (mem_erase.1 hi).2
      rwa [look_cons, if_neg fun e => (mem_erase.1 hi).1 (Prod.mk.inj e).1] at this
    · rw [look_cons]
      split_ifs with e
      exacts [rfl, a i (mem_erase.2 ⟨fun e' => e (by rw [e']), hi⟩)]
  by_cases hc : o.Closes x
  swap
  · have ok (b m) : worth name K ρ k π x bad δ (shown u c j .four d.near b m) z ≤ left G δ z.2.1.1 :=
      worth_le ⟨sp, sets, l.opened (u' := shown u c j .four d.near b m) hu rfl rfl rfl (fun _ => tag) fun _ a e => hc ⟨e, (full b m).1 a⟩⟩
    split
    · rw [avg_bind']
      refine (avg_mono _ fun b => ?_).trans_eq (avg_const ..)
      rw [if_neg fun e => hc e.1, avg_pure]
      exact ok ..
    · rw [avg_pure]; exact ok ..
  have ripe : z.1.1.1.Ripe d.near := ⟨⟨j, hj'⟩, fun i hi => by
    by_cases e : i = j
    exacts [e ▸ tag, l.sent i _ (hc.2 i (mem_erase.2 ⟨e, hi⟩))], w2⟩
  have room := (l.room hG hj' hu ripe d.near_near).2.2
  have key : K' = keyAt k x := by rw [e4, ← hc.1, Moulin.Engine.Digest.near_fst]
  rw [if_pos key, avg_bind']
  obtain ⟨t, ht⟩ : ∃ t, ∀ b, o.spot name k b = (name d.near, .four, b + t) := by
    refine ⟨∑ i ∈ d.near.1.new.erase j, if i ∈ G.C then Moulin.Engine.pledged (reader name (k.1.ring (.inl (half d.near.1))).2) .four d.near i
      else (u.notes.opened.lookup (i, .four, d.near)).getD 0, fun b => ?_⟩
    simp only [Opening.spot, spotOf, Moulin.Engine.spot, Moulin.Engine.point, o, reader, Moulin.Engine.Digest.near_near, Moulin.Engine.Echo.pieces]
    rw [← add_sum_erase _ _ (mem_sdiff.1 hj').1, if_neg w4, List.lookup_cons_self]
    refine congrArg (fun s => (_, _, _ + s)) (sum_congr rfl fun i hi => ?_)
    rw [look_cons, if_neg fun e => (mem_erase.1 hi).1 (Prod.mk.inj e).1]
  have each (b : Moulin.Engine.Piece × Bits) : avg (if o.Closes x ∧ z.2.1.1 < G.R then (unif (Moulin.Engine.Val G)).map fun g =>
        (b, (z.2.1.1 + 1, Function.update z.2.1.2 (o.spot name k b.1) (some g)), z.2.2) else .pure (b, z.2))
      (fun r => worth name K ρ k π x bad δ (shown u c j .four d.near r.1 u.moments) (z.1, r.2)) ≤
      (if (name d.near, Moulin.Engine.Echo.four, b.1 + t) ∈ sets.map (·.2.1) then 1 else 0) + (.ofReal δ + left G δ (z.2.1.1 + 1)) := by
    rw [if_pos ⟨hc, room⟩, avg_map]
    split_ifs with m
    · exact (Shared.Gauss.Tool.Hyb.avg_le_one _ fun _ => worth_one).trans le_self_add
    refine le_trans (avg_mono _ (ψ := fun g : Moulin.Engine.Val G => (if g.2 ∈ bad r (z.1.1.1.points ρ (strs k d.near.1) d.near) then 1 else 0) +
      left G δ (z.2.1.1 + 1)) fun g => ?_) ?_
    · split_ifs with hit
      · exact worth_one.trans le_self_add
      refine (worth_le (z := (z.1, (z.2.1.1 + 1, Function.update z.2.1.2 (o.spot name k b.1) (some g)), z.2.2)) ⟨sp, _, l.fresh (u' := shown u c j .four d.near b u.moments) hG hj' hu rfl rfl rfl ripe d.near_near
        ((full ..).2 hc.2) hc.1 (p := o.spot name k b.1) ?_ ?_ fun r' hr' => ?_⟩).trans (zero_add _).ge
      · rw [opened_cons (u := u) (u' := shown u c j .four d.near b u.moments) rfl, Chain.piece_opening]; rfl
      · exact Option.eq_none_iff_forall_ne_some.2 fun g' e => m (ht b.1 ▸ l.only _ g' e)
      · rw [Moulin.Engine.Digest.near_fst, hr] at hr'
        cases hr'; exact hit
    · rw [avg_add, avg_const, avg_set, zero_add]
      exact add_le_add (hb _ _) le_rfl
  refine (avg_mono _ each).trans ?_
  rw [avg_add, avg_const]
  refine (add_le_add ((meets ..).trans (ENNReal.div_le_div_right (Nat.cast_le.2 (show _ ≤ G.R by
    rw [List.length_map, ← l.count.1]; exact room.le)) _)) le_rfl).trans_eq ?_
  rw [left, left, show G.R - z.2.1.1 = G.R - (z.2.1.1 + 1) + 1 by omega, Nat.cast_succ]
  ring
theorem opens_le (h : Well name K ρ k π x bad u z) (c : ℕ) (φ : List ℕ → β) :
    val (anew name K ρ k π x) (fun r => worth name K ρ k π x bad δ r.2) ((fun r => (φ r.1, r.2)) <$> opens c u) z ≤ left G δ z.2.1.1 := by
  rw [val_map]
  by_cases hs : ∀ j d e, (seenOf z.1.1.1)[c]? = some (j, d, some e) → (j ∉ e.pieces (d.under e).1 ∨
      (u.notes.opened.lookup (j, e, d.under e)).isSome) ∨ u.notes.kept.lookup (c, number e) = none
  · exact (opens_none val_seen _ hs).trans_le (worth_le h)
  simp only [not_forall] at hs
  obtain ⟨j, d, e, hs, hj⟩ := hs
  obtain ⟨hj, hy⟩ := not_or.1 hj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
  rw [opens_some val_seen _ hs hj hy]
  simp only [tail_eq]
  obtain ⟨hj, hu⟩ := not_or.1 hj
  rw [not_not] at hj
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hu
  obtain ⟨sp, sets, l⟩ := h
  by_cases h4 : e = .four
  swap
  · have ok (b m) : Live F name ρ k π x bad (shown u c j e (d.under e) b m) z.1.1.1 z.2.1.1 z.2.1.2 sets :=
      l.opened (u' := shown u c j e (d.under e) b m) hu rfl rfl rfl (fun q => absurd q h4) fun q => absurd q h4
    unfold giving
    split
    · split
      · refine ask_le (y := .inl (.lead _)) fun r hr => ?_
        have sp' := host_spared hr sp
        obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain ⟨W, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact worth_le ⟨sp', sets, ok ..⟩
      · exact (val_pure ..).trans_le (worth_le ⟨sp, sets, ok ..⟩)
    · exact (val_pure ..).trans_le (worth_le ⟨sp, sets, ok ..⟩)
  subst h4
  obtain ⟨-, -, -, -, r, hr, hn⟩ := waits_four hG l.reach.tame hs
  obtain ⟨cov, ⟨q, hq, e4⟩, h2⟩ := l.rings c j d.1 (head_seen hs) r hr
  obtain ⟨a, h2⟩ := Option.isSome_iff_exists.1 h2
  rw [under_four] at hj hu ⊢
  have home : G.home j = r := (mem_filter.1 (hn ▸ (d.near_fst ▸ hj : j ∈ d.1.new) : j ∈ G.on r)).2
  simp only [giving, next, hq, h2, ne_eq, not_true_eq_false, false_and, if_false, if_true]
  exact (val_call (anew name K ρ k π x) (.inr ⟨j, d.near, q.four j, (a 3).2, y, u.notes.opened⟩) _ z).trans_le
    ((avg_map ..).trans_le (opening_le hG hb (c := c) sp l hs hj hu (by simp only [e4, keysOf, keyAt, Store.ring, home, if_pos cov])))
end MoulinUnaided.Whole.CrsLayer.Fourth.Close
