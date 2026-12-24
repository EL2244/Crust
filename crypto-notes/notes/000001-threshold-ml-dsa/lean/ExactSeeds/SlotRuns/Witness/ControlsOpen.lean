import ExactSeeds.SlotRuns.Witness.ControlsBase
import ExactSeeds.Shares.Witness.ControlsOpen
/-! # Control: one mask `x₀` for all slots

Open in a slot shows the last entry of `X_s` after the folds. It is a weighted sum of the left factors of the products in this slot plus a
multiple of the mask `x₀`. The rule gives each slot a mask of its own. If all slots read one mask, two openings of one round give a relation
on the left factors with no mask. These factors name the near places of the attempt, which the ideal engine hides. The same relation
shows if panels may send Open, so that one slot opens on two views. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed Nodes Meets fold)
open SeedEngine.Points (Shares)
open SeedEngine.Proof.Check (folds reach folds_zero isUnit_reach)
open Shares.Witness.Open (coins folds_rare)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ}

namespace Open
variable (one : Bool) (c : Rg) (L : G.Lay) (n : G.Sl)
/-- The vector of the slot `n` with the entry `g p` at the position of `p`. -/
def spread (g : Option (Product Γ.σ c) → G.K c) (i : ℕ) : G.K c := ∑ p with L.1.Stands c n p ∧ G.lay one L c n p = i, g p
/-- The weight of a product, or at `none` of `x₀`, in the opened value of the slot under the coins `z` of the levels. -/
def lead (z : ℕ → G.K c) (p : Option (Product Γ.σ c)) : G.K c := reach (G.node c) (G.blocks one c) z (G.lay one L c n p)
/-- The left factor of a product, which reads wires only. -/
def left (s : G.Seen) (w : G.Wires) (p : Product Γ.σ c) : G.K c := (s.factors (fun m => ⟨(w · · m), 0⟩) n c p).1
/-- The weighted sum of the left factors in the slot. -/
def lefts (s : G.Seen) (w : G.Wires) (z : ℕ → G.K c) : G.K c := ∑ p with s.lay.1.Has c p n, lead one c s.lay n z (some p) * left c n s w p

variable {c n}
theorem left_eq (s : G.Seen) (w : G.Wires) (t g o) (p : Product Γ.σ c) : (s.factors (hand w t g o) n c p).1 = left c n s w p := by
  cases c
  · rfl
  · rcases p with p | p <;> rfl
  · exact p.elim
theorem folded_folds (A : Mat) (s : G.Seen) (u : G.Hands) (m : ℕ) (l : m ≤ (G.blocks one c).length) :
    folds (G.node c) ((G.blocks one c).drop m) (fun i => s.z c (m + i)) ((s.folded A u one c m).X n) =
      folds (G.node c) (G.blocks one c) (s.z c) ((s.batch A u one c).X n) := by
  induction m with
  | zero => simp [Seen.folded]
  | succ m ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (i := m) l, folds, ← List.getD_eq_getElem _ 0 l]
    simp only [Nat.add_assoc, Nat.add_comm 1]; rfl
variable (V : G.Valid) (slow : Γ.fast = false) (hc : c ≠ .long)
include V slow hc
theorem folds_spread (b : L.1.Busy Γ.σ c n) (z : ℕ → G.K c) (g) : folds (G.node c) (G.blocks one c) z (spread one c L n g) 0 =
    lead one c L n z none * g none + ∑ p with L.1.Has c p n, lead one c L n z (some p) * g (some p) := by
  have e : ∑ p with L.1.Stands c n p, lead one c L n z p * g p = lead one c L n z none * g none +
      ∑ p with L.1.Has c p n, lead one c L n z (some p) * g (some p) := by
    rw [sum_filter, Fintype.sum_option, if_pos (show L.1.Stands c n none from b), sum_filter]; rfl
  rw [folds_zero, ← e, ← sum_fiberwise_of_maps_to (g := G.lay one L c n) fun p hp =>
    mem_range.2 (((V.folds slow one c hc).2.2.2.2 L n).2 p (mem_filter.1 hp).2)]
  refine sum_congr rfl fun i _ => ?_
  rw [spread, mul_sum, filter_filter]
  exact sum_congr rfl fun p hp => by rw [lead, (mem_filter.1 hp).2.2]
theorem spread_lay (g : Option (Product Γ.σ c) → G.K c) {p} (h : L.1.Stands c n p) : spread one c L n g (G.lay one L c n p) = g p :=
  sum_eq_single_of_mem p (mem_filter.2 ⟨mem_univ _, h, rfl⟩) fun _ k ne =>
    absurd (((V.folds slow one c hc).2.2.2.2 L n).1 (mem_filter.1 k).2.1 h (mem_filter.1 k).2.2) ne
/-- The term of Open is a multiple of the mask plus the weighted left factors. -/
theorem term_eq (A : Mat) (s : G.Seen) (b : s.lay.1.Busy Γ.σ c n) (w t g o) : s.term A (hand w t g o) one (.opened c n) n =
    lead one c s.lay n (s.z c) none * (hand w t g o n).mask (.opened c n) + lefts one c n s w (s.z c) := by
  have e := folded_folds one (c := c) (n := n) A s (hand w t g o) _ le_rfl
  rw [List.drop_length] at e
  refine (if_pos rfl).trans ((congrFun e 0).trans ((folds_spread one s.lay V slow hc b _ _).trans ?_))
  simp only [Option.elim, left_eq, lefts]
/-- No weight is zero if no coin meets a node. -/
theorem lead_ne {z : ℕ → G.K c} (hz : ∀ i < (G.blocks one c).length, ¬ Meets (G.node c) (z i)) {p} (h : L.1.Stands c n p) :
    lead one c L n z p ≠ 0 :=
  (isUnit_reach (V.nodes c) (fun b h => ((V.folds slow one c hc).2.1 b h).2.trans (by norm_num)) hz
    (((V.folds slow one c hc).2.2.2.2 L n).2 p h)).ne_zero
omit V slow hc in
theorem lies_left (d : Dealt G) (s : G.Seen) (p : Product Γ.σ c) : LiesK c n Γ.f fun o => left c n s (d.at o) p := by
  have l := laid d (Classical.arbitrary _) (Classical.arbitrary _) n
  cases c
  · exact (lies_emb (l.markPair s p.1 p.2).1).const_mul _
  · rcases p with ⟨P, i⟩ | ⟨x, h⟩
    · simp only [LiesK, Lies, left, Seen.factors]
      exact Shares.sum _ fun j _ => (lies_emb (l.wire .short (.b (s.owner P) P j.val i))).const_mul _
    · exact (lies_emb (l.wire .short _)).const_mul _
  · exact p.elim
end Open
open Open

section Panels
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight) (P : Finset G.H) (a : Fin G.most) (c : Rg) (n : G.Sl)
/-- The message of Open in the slot `n` from `j` if the panel `P` sends: the weighted term and the signed pads inside the panel. -/
def opensFrom (j : G.H) : G.K c := (G.ptsK c).weight (G.slotK c n) P j * termAt A d t u a (.opened c n) n (some j) +
  ∑ l ∈ P.erase j, signed j l (t.pad (u.round + 1 : ℕ) u.g s(j, l) a (.opened c n))
/-- The sum of the messages of the panel. -/
def opening : G.K c := ∑ j ∈ P, opensFrom A d t u P a c n j
variable {t₀ u a c n}
/-- With the online set as the panel, these are the messages of the parties. -/
theorem opening_online (h : u.Holds t₀ a (.opened c n)) : opening A d t u u.req.O a c n = heard A t₀ d t u a (.opened c n) := by
  have all : u.senders t₀ a (.opened c n) = u.req.O := (if_pos h).trans (if_neg id)
  rw [heard, all]
  refine sum_congr rfl fun j hj => ?_
  simp only [speech, message, weighted, padding, all, inter_univ]
  rw [if_pos ⟨hj, id⟩, sum_eq_single_of_mem n (mem_univ _) fun m _ ne => by rw [Seen.term, if_neg ne, mul_zero]]
  rfl
end Panels

section Pairs
variable (V : G.Valid) (slow : Γ.fast = false) {c : Rg} (hc : c ≠ .long) (A : Mat) {t₀ : Vec 6 Fq} {u u' : G.Sight} {P P' : Finset G.H}
  {a a' : Fin G.most} {n n' : G.Sl}
/-- The weight of `x₀` in the opened value of a slot. It reads the coins of the levels only. -/
def maskWeight (u : G.Sight) (a : ℕ) (c : Rg) (n : G.Sl) : G.K c := lead u.one c (u.seen a).lay n ((u.seen a).z c) none
/-- The weighted sum of the left factors in a slot, on values. It reads no stream. -/
def leftSum (d : Dealt G) (u : G.Sight) (a : ℕ) (c : Rg) (n : G.Sl) : G.K c := lefts u.one c n (u.seen a) (d.at none) ((u.seen a).z c)
/-- A combination of the left factors behind two openings, with weights that read the coins only. -/
def relation (d : Dealt G) (u u' : G.Sight) (a a' : ℕ) (c : Rg) (n n' : G.Sl) : G.K c :=
  maskWeight u' a' c n' * leftSum d u a c n - maskWeight u a c n * leftSum d u' a' c n'
/-- The streams if all slots read the mask `x₀` of the first slot. -/
def oneMask (t : G.Streams) : G.Streams :=
  { t with mask := fun x U => fun | .opened c _ => t.mask x U (.opened c G.base) | y => t.mask x U y }
/-- What the coordinator computes from the sums at Open in two slots of one round. -/
def combined (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight) (a : Fin G.most) (c : Rg) (n n' : G.Sl) : G.K c :=
  maskWeight u a c n' * heard A t₀ d t u a (.opened c n) - maskWeight u a c n * heard A t₀ d t u a (.opened c n')
include V slow hc
/-- More than `f` senders open the value. -/
theorem opening_eq (d : Dealt G) (t : G.Streams) (l : Γ.f < #P) (b : (u.seen a).lay.1.Busy Γ.σ c n) :
    opening A d t u P a c n = maskWeight u a c n * ∑ U, t.mask (u.seen a).tag U (.opened c n) + leftSum d u a c n := by
  have h : LiesK c n Γ.f (termAt A d t u a (.opened c n) n) := by
    simp only [LiesK, Lies, termAt, Dealt.hand, term_eq _ V slow hc A _ b]
    exact (((laid d t _ n).mask (.opened c n)).const_mul _).add (Shares.sum _ fun p _ => (lies_left d _ p).const_mul _)
  simp only [opening, opensFrom, sum_add_distrib]
  rw [SeedEngine.Proof.Pad.sum_signed _ fun p => t.pad _ u.g p a (.opened c n), add_zero, h.interpolate (Set.subset_univ _) l,
    termAt, Dealt.hand, term_eq _ V slow hc A _ b]
  rfl
/-- Two openings under one mask give the relation. -/
theorem open_pair (d : Dealt G) (t : G.Streams) (l : Γ.f < #P) (l' : Γ.f < #P') (b : (u.seen a).lay.1.Busy Γ.σ c n)
    (b' : (u'.seen a').lay.1.Busy Γ.σ c n') (e : ∀ U, t.mask (u.seen a).tag U (.opened c n) = t.mask (u'.seen a').tag U (.opened c n')) :
    maskWeight u' a' c n' * opening A d t u P a c n - maskWeight u a c n * opening A d t u' P' a' c n' = relation d u u' a a' c n n' := by
  rw [relation, opening_eq V slow hc A d t l b, opening_eq V slow hc A d t l' b', sum_congr rfl fun U _ => e U]; ring
/-- **Control: Open from a panel.** Two views of one attempt, each opened in one slot by a panel of more than `f`, give a relation on the
left factors. The right side reads no stream. -/
theorem open_twice (d : Dealt G) (t : G.Streams) (l : Γ.f < #P) (l' : Γ.f < #P') (b : (u.seen a).lay.1.Busy Γ.σ c n)
    (b' : (u'.seen a').lay.1.Busy Γ.σ c n) (e : (u.seen a).tag = (u'.seen a').tag) :
    maskWeight u' a' c n * opening A d t u P a c n - maskWeight u a c n * opening A d t u' P' a' c n = relation d u u' a a' c n n :=
  open_pair V slow hc A d t l l' b b' fun _ => by rw [e]
omit hc
/-- **Control: one mask for all slots.** The sums at Open in two slots of one round give a relation on the left factors, whatever the
streams are. The right side reads no stream. -/
theorem one_mask (d : Dealt G) (t : G.Streams) (l : Γ.f < #u.req.O) (h : u.Holds t₀ a (.opened c n)) (h' : u.Holds t₀ a (.opened c n')) :
    combined A t₀ d (oneMask t) u a c n n' = relation d u u a a c n n' := by
  rw [combined, ← opening_online A d _ h, ← opening_online A d _ h']
  exact open_pair V slow h.1 A d _ l l h.2.2 h'.2.2 fun _ => rfl
/-- **Contrast.** With a mask for each slot, the sums at Open in all slots of the round are uniform and independent over the hidden
streams, whatever the values are, if no coin meets a node. -/
theorem own_masks (d : Dealt G) (C : Finset G.H) (known : G.Streams) (l : Γ.f < #u.req.O)
    (hz : ∀ i < (G.blocks u.one c).length, ¬ Meets (G.node c) ((u.seen a).z c i)) :
    (unif G.Streams).map (fun hid (m : {m // u.Holds t₀ a (.opened c m)}) => heard A t₀ d (hid.mix C known) u a (.opened c m)) =
      unif ({m // u.Holds t₀ a (.opened c m)} → G.K c) := by
  let δ (y : {m // u.Holds t₀ a (.opened c m)} → G.K c) : G.One :=
    ∑ m : {m // u.Holds t₀ a (.opened c m)}, Pi.single (.opened c m.1) ((maskWeight u a c m)⁻¹ * y m)
  refine unif_of_shift _ (fun y => shift ⟨fun _ _ => δ y, 0, 0, 0, 0, 0⟩) fun y hid => funext fun m => ?_
  have w : maskWeight u a c m ≠ 0 := lead_ne _ _ V slow m.2.1 hz m.2.2.2
  have e (x : G.One) : ∑ U, (Streams.mix C (shift ⟨fun _ _ => x, 0, 0, 0, 0, 0⟩ hid) known).mask (u.seen a).tag U =
      ∑ U, (hid.mix C known).mask (u.seen a).tag U + x := by
    rw [← Fintype.sum_ite_eq' G.plus fun _ => x, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    simp only [Streams.mix]; split_ifs
    exacts [by rw [Fintype.sum_ite_eq']; rfl, (add_zero _).symm]
  have z : δ y (.opened c m) = (maskWeight u a c m)⁻¹ * y m := by
    simp only [δ]
    rw [Finset.sum_apply, sum_eq_single_of_mem m (mem_univ _) fun m' _ ne =>
      Pi.single_eq_of_ne' (fun k => ne (Subtype.ext (by injection k))) _, Pi.single_eq_same]
  rw [Pi.add_apply, ← opening_online A d _ m.2, ← opening_online A d _ m.2, opening_eq V slow m.2.1 A d _ l m.2.2.2,
    opening_eq V slow m.2.1 A d _ l m.2.2.2, ← Finset.sum_apply, ← Finset.sum_apply, e, Pi.add_apply, z, mul_add, mul_inv_cancel_left₀ w]
  ring
end Pairs

/-! ## The relation tells values apart -/

/-- The view with the coins `z` at the levels of one attempt and ring. -/
def withCoins (u : G.Sight) (a : ℕ) (c : Rg) (z : ℕ → G.K c) : G.Sight :=
  { u with seen := update u.seen a { u.seen a with z := update (u.seen a).z c z } }
section Apart
variable (V : G.Valid) (slow : Γ.fast = false) {c : Rg} (A : Mat) {t₀ : Vec 6 Fq} {u : G.Sight} {a : Fin G.most} {n n' : G.Sl}
theorem holds_coins (h : u.Holds t₀ a (.opened c n)) (c' : Rg) {z} : (withCoins u a c' z).Holds t₀ a (.opened c n) := by
  have e (b) : ((withCoins u a c' z).seen b).c = (u.seen b).c := by
    by_cases k : b = a
    · simp only [withCoins, k, update_self]
    · simp only [withCoins, update_of_ne k]
  have s : (withCoins u a c' z).step t₀ = u.step t₀ := by simp only [Sight.step, e]; rfl
  refine ⟨h.1, Eq.trans ?_ h.2.1, by simpa only [withCoins, update_self] using h.2.2⟩
  simp only [Sight.clock, s]; rfl
theorem leftSum_coins (d : Dealt G) (z) : leftSum d (withCoins u a c z) a c n =
    ∑ p with (u.seen a).lay.1.Has c p n, lead u.one c (u.seen a).lay n z (some p) * left c n (u.seen a) (d.at none) p := by
  simp only [leftSum, withCoins, update_self]
  refine sum_congr rfl fun p _ => congrArg _ ?_
  cases c
  · rfl
  · rcases p with p | p <;> rfl
  · exact p.elim
include V slow
/-- **One mask shows values.** Let two lists of values have the same left factors in the slot `n`, and differ in one in the slot `n'`. Over
uniform coins at the levels, the chance is at most `7/k` for each level that no coin meets a node and the sums at Open under one mask
give the same combination on both lists, whatever the streams are under each list. -/
theorem one_mask_shows (d d' : Dealt G) (t t' : G.Streams) (l : Γ.f < #u.req.O) (h : u.Holds t₀ a (.opened c n))
    (h' : u.Holds t₀ a (.opened c n'))
    (same : ∀ p, (u.seen a).lay.1.Has c p n → left c n (u.seen a) (d.at none) p = left c n (u.seen a) (d'.at none) p)
    {p : Product Γ.σ c} (hp : (u.seen a).lay.1.Has c p n') (ne : left c n' (u.seen a) (d.at none) p ≠ left c n' (u.seen a) (d'.at none) p) :
    mean (unif (Fin (G.blocks u.one c).length → G.K c)) (fun z => ind ((∀ i, ¬ Meets (G.node c) (z i)) ∧
      combined A t₀ d (oneMask t) (withCoins u a c (coins z)) a c n n' = combined A t₀ d' (oneMask t') (withCoins u a c (coins z)) a c n n')) ≤
      (G.blocks u.one c).length * (7 / Fintype.card (G.K c)) := by
  let g : Option (Product Γ.σ c) → G.K c := fun p => p.elim 0 fun p => left c n' (u.seen a) (d.at none) p - left c n' (u.seen a) (d'.at none) p
  refine le_trans (mean_mono _ fun z _ => ind_mono fun ⟨hz, e⟩ => ?_) (folds_rare (V.nodes c) _
    (fun b k => ((V.folds slow u.one c h.1).2.1 b k).2) (spread u.one c (u.seen a).lay n' g)
    (((V.folds slow u.one c h.1).2.2.2.2 _ n').2 (some p) hp) (by rw [spread_lay _ _ V slow h.1 g (p := some p) hp]; exact sub_ne_zero.2 ne))
  · have one (d : Dealt G) (t) := one_mask V slow A (u := withCoins u a c (coins z)) d t l (holds_coins h c) (holds_coins h' c)
    have w : maskWeight (withCoins u a c (coins z)) a c n ≠ 0 := by
      simp only [maskWeight, withCoins, update_self]
      exact lead_ne u.one _ V slow h.1 (fun i hi => by rw [coins, dif_pos hi]; exact hz _) h.2.2
    rw [one, one, relation, relation, leftSum_coins d, sum_congr rfl fun p k => by rw [same p (mem_filter.1 k).2], ← leftSum_coins d',
      sub_right_inj, mul_right_inj' w, leftSum_coins, leftSum_coins, ← sub_eq_zero, ← sum_sub_distrib] at e
    rw [folds_spread _ _ V slow h.1 h'.2.2, ← e]
    simp only [g, Option.elim, mul_zero, zero_add, mul_sub]
end Apart
/-- The left factor of a product of Shift is an entry of the vector `a`, which names the row of a near place. Two lists of values that differ
in this entry differ in the factor, unless its weight is zero. -/
theorem left_shift_ne (s : G.Seen) {d d' : Dealt G} {x : Seat Γ.σ} {h : Fin x.1.height} (n : G.Sl)
    (w : G.weight .short (s.wt .short) (.shift x) ≠ 0)
    (ne : d.val .short (.a (s.owner x.1) x.1 x.2 h) ≠ d'.val .short (.a (s.owner x.1) x.1 x.2 h)) :
    left .short n s (d.at none) (.inr ⟨x, h⟩) ≠ left .short n s (d'.at none) (.inr ⟨x, h⟩) := fun e =>
  haveI : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
  ne (G.embP.injective (mul_left_cancel₀ w e))
/-- Views at Open exist: a run with folds in which no test slot is marked opens in each slot that has products. -/
theorem open_exists (slow : Γ.fast = false) (t₀ : Vec 6 Fq) (u : G.Sight) (one : u.req.attempts.length = 1) (gate : u.req.gates ≠ []) (w s s')
    {c : Rg} (hc : c ≠ .long) {n : G.Sl} (b : (u.seen 0).lay.1.Busy Γ.σ c n) :
    Sight.Holds t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0], sub := G.levels u.one } 0 (.opened c n) := by
  refine ⟨hc, ?_, b⟩
  have m : unmarked u.req [0, 0] = [0] := by simp [unmarked, one]
  have e : Sight.step t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0], sub := G.levels u.one } = .levels 0 0 := by
    simp only [Sight.step, step, m, Profile.short, slow, Bool.false_and]
    exact (if_neg (by simpa using gate)).trans rfl
  simp only [Sight.clock, e]; rfl
end ExactSeeds.SlotRuns.Witness
