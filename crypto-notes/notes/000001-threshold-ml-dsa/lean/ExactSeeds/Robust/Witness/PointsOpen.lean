import ExactSeeds.Robust.Witness.PointsBase
import ExactSeeds.Robust.Proof.CheckBatch
import ExactSeeds.Shares.Witness.ControlsOpen
/-! # Controls: one audit for an attempt, and masks of its own

Open in a slot shows the last entry of `X_s` after the folds. It is a weighted sum of the left factors of the products in this slot plus a
multiple of the mask `x₀`, which lies under the label of the first attempt of the test. If two tests open under one `x₀`, the two values give
a relation on left factors with no mask. These factors name the near places of an attempt, which the ideal engine hides. Two rules keep
this from happening: an attempt is audited once, and an audit has masks apart from those of check 1. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets Nodes Meets fold)
open SeedEngine.Proof.Check (folds reach folds_zero isUnit_reach)
open Shares (Rg Seat Place Product Wire)
open Shares.Witness.Open (coins folds_rare)
open Proof.Checks (Shaped stands_entry)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ}

/-- Each test of a view covers several attempts only in an audit, and all rows of Fetch on a part or none. -/
theorem shaped_test (u : G.Sight) (k : Check) (a : ℕ) : Shaped (u.test k a) := by
  obtain ⟨⟨r, l⟩ | l, _⟩ := u
  · exact ⟨fun _ _ _ h _ => h.1, fun _ _ _ _ _ _ h => ⟨h.1, by cases k <;> exact h.2⟩⟩
  · refine ⟨fun _ _ _ _ h => (h rfl).elim, fun _ _ _ _ _ _ ⟨y, m, h⟩ => ⟨y, m, ?_⟩⟩
    revert h
    unfold Refusal.Left
    generalize y.view.getLast? = o
    split
    · exact id
    · exact id
    · split_ifs <;> exact id

namespace Open
variable (x : G.Test) (c : Rg) (n : G.Sl)
/-- The position of an entry in the vectors of the slot. -/
def spot (p : Option (Fin 5 × Product Γ.σ c)) : ℕ := G.lay x.T x.mode (fun i => (x.seen i).lay) c n p
/-- The vector of the slot with the entry `g p` at the position of `p`. -/
def spread (g : Option (Fin 5 × Product Γ.σ c) → G.K c) (i : ℕ) : G.K c := ∑ p with x.Stands c n p ∧ spot x c n p = i, g p
/-- The weight of a product, or at `none` of `x₀`, in the opened value under the coins `z` of the levels. -/
def lead (z : ℕ → G.K c) (p : Option (Fin 5 × Product Γ.σ c)) : G.K c := reach (G.node c) (x.blocks c) z (spot x c n p)
/-- The left factor of a product, which reads wires only. -/
def left (w : G.Wires) (p : Fin 5 × Product Γ.σ c) : G.K c := (x.factors ⟨w, 0, 0, 0, 0⟩ n p.1 c p.2).1
/-- The weighted sum of the left factors in the slot. -/
def lefts (w : G.Wires) (z : ℕ → G.K c) : G.K c := ∑ p with x.Has p.1 c p.2 n, lead x c n z (some p) * left x c n w p

variable {c n}
theorem left_eq (h : G.Store) (p : Fin 5 × Product Γ.σ c) : (x.factors h n p.1 c p.2).1 = left x c n h.wire p := by
  obtain ⟨i, p⟩ := p
  cases c
  · rfl
  · rcases p with p | p <;> rfl
  · exact p.elim
theorem folded_folds (A : Mat) (h : G.Store) (m : ℕ) (l : m ≤ (x.blocks c).length) :
    folds (G.node c) ((x.blocks c).drop m) (fun i => (x.seen 0).z c (m + i)) ((x.folded A h c m).X n) =
      folds (G.node c) (x.blocks c) ((x.seen 0).z c) ((x.batch A h c).X n) := by
  induction m with
  | zero => simp [Test.folded]
  | succ m ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (i := m) l, folds, ← List.getD_eq_getElem _ 0 l]
    simp only [Nat.add_assoc, Nat.add_comm 1]; rfl
variable {x} (V : G.Valid) (S : Shaped x) (hc : c ≠ .long)
include V S hc
theorem spot_lt {p} (h : x.Stands c n p) : spot x c n p < (x.blocks c).prod :=
  ((V.folds x.T x.mode c hc).2.2.2.2 _ n).2 p (stands_entry S p h)
theorem folds_spread (b : x.Busy c n) (z : ℕ → G.K c) (g) : folds (G.node c) (x.blocks c) z (spread x c n g) 0 =
    lead x c n z none * g none + ∑ p with x.Has p.1 c p.2 n, lead x c n z (some p) * g (some p) := by
  have e : ∑ p with x.Stands c n p, lead x c n z p * g p = lead x c n z none * g none +
      ∑ p with x.Has p.1 c p.2 n, lead x c n z (some p) * g (some p) := by
    rw [sum_filter, Fintype.sum_option, if_pos (show x.Stands c n none from b), sum_filter]; rfl
  rw [folds_zero, ← e, ← sum_fiberwise_of_maps_to (g := spot x c n) fun p hp => mem_range.2 (spot_lt V S hc (mem_filter.1 hp).2)]
  refine sum_congr rfl fun i _ => ?_
  rw [spread, mul_sum, filter_filter]
  exact sum_congr rfl fun p hp => by rw [lead, (mem_filter.1 hp).2.2]
theorem spread_spot (g : Option (Fin 5 × Product Γ.σ c) → G.K c) {p} (h : x.Stands c n p) : spread x c n g (spot x c n p) = g p :=
  sum_eq_single_of_mem p (mem_filter.2 ⟨mem_univ _, h, rfl⟩) fun p' k ne =>
    absurd (((V.folds x.T x.mode c hc).2.2.2.2 _ n).1 (stands_entry S p' (mem_filter.1 k).2.1) (stands_entry S p h) (mem_filter.1 k).2.2) ne
/-- The opened value is a multiple of the mask plus the weighted left factors. -/
theorem opened_eq (A : Mat) (b : x.Busy c n) (h : G.Store) : (x.folded A h c (x.blocks c).length).X n 0 =
    lead x c n ((x.seen 0).z c) none * h.mask (x.seen 0).tag (.opened x.au c n) n + lefts x c n h.wire ((x.seen 0).z c) := by
  have e := folded_folds x (c := c) (n := n) A h _ le_rfl
  rw [List.drop_length] at e
  refine (congrFun e 0).trans ((folds_spread V S hc b _ _).trans ?_)
  simp only [Option.elim, left_eq, lefts]
/-- No weight is zero if no coin meets a node. -/
theorem lead_ne {z : ℕ → G.K c} (hz : ∀ i < (x.blocks c).length, ¬ Meets (G.node c) (z i)) {p} (h : x.Stands c n p) :
    lead x c n z p ≠ 0 :=
  (isUnit_reach (V.nodes c) (fun b h => ((V.folds x.T x.mode c hc).2.1 b h).2.trans (by norm_num)) hz (spot_lt V S hc h)).ne_zero
end Open
open Open

section Pairs
variable (V : G.Valid) (A : Mat) {t₀ : Vec 6 Fq} {u u' : G.Sight} {c : Rg} {n n' : G.Sl}
/-- The values of all wires, in each slot. -/
def Dealt.values (d : Dealt G) : G.Wires := fun c w _ => G.up c (d.val c w)
variable (t₀) in
/-- The label of the mask `x₀` that the view opens: the first attempt of its test, whether it is an audit, and the slot. -/
def maskLabel (u : G.Sight) (n : G.Sl) : G.Tag × Bool × G.Sl := (((u.folding t₀).seen 0).tag, u.au, n)
variable (t₀) in
/-- The weight of `x₀` in the opened value of a slot. It reads the coins of the levels only. -/
def maskWeight (u : G.Sight) (c : Rg) (n : G.Sl) : G.K c := lead (u.folding t₀) c n (((u.folding t₀).seen 0).z c) none
variable (t₀) in
/-- The weighted sum of the left factors in a slot, on values. It reads no stream. -/
def leftSum (d : Dealt G) (u : G.Sight) (c : Rg) (n : G.Sl) : G.K c := lefts (u.folding t₀) c n d.values (((u.folding t₀).seen 0).z c)
variable (t₀) in
/-- A combination of the left factors behind two openings, with weights that read the coins only. -/
def relation (d : Dealt G) (u u' : G.Sight) (c : Rg) (n : G.Sl) : G.K c :=
  maskWeight t₀ u' c n * leftSum t₀ d u c n - maskWeight t₀ u c n * leftSum t₀ d u' c n
variable (t₀) in
/-- What the coordinator computes from the sums of the messages at Open on two views. -/
def combined (d : Dealt G) (t : G.Streams) (u u' : G.Sight) (c : Rg) (n : G.Sl) : G.K c :=
  maskWeight t₀ u' c n * heard A t₀ d t u (.opened n : G.Elem c) - maskWeight t₀ u c n * heard A t₀ d t u' (.opened n : G.Elem c)
/-- The streams if an audit reads the masks `x₀` of check 1. -/
def checkMasks (t : G.Streams) : G.Streams :=
  { t with mask := fun x U => fun | .opened _ c n => t.mask x U (.opened false c n) | y => t.mask x U y }
variable (t₀) in
/-- No coin of a level meets a node. -/
def Clear (u : G.Sight) (c : Rg) : Prop := ∀ i < ((u.folding t₀).blocks c).length, ¬ Meets (G.node c) (((u.folding t₀).seen 0).z c i)
theorem folding_au (u : G.Sight) : (u.folding t₀).au = u.au := by obtain ⟨_ | _, _⟩ := u <;> rfl
theorem opens (q : u.Sends t₀ (.opened n : G.Elem c)) : c ≠ .long ∧ (u.folding t₀).Busy c n := let ⟨_, h⟩ := q; ⟨h.2.2.1.2.1, h.2.2.2⟩
include V
/-- More than `f` online parties open the value. -/
theorem heard_open (d : Dealt G) (t : G.Streams) (q : u.Sends t₀ (.opened n : G.Elem c)) (l : Γ.f < #u.O) :
    heard A t₀ d t u (.opened n : G.Elem c) =
      maskWeight t₀ u c n * ∑ U, t.mask (maskLabel t₀ u n).1 U (.opened u.au c n) + leftSum t₀ d u c n := by
  rw [heard_opened q l, opened_eq (x := u.folding t₀) V (shaped_test ..) (opens q).1 A (opens q).2, folding_au]
  rfl
theorem maskWeight_ne (q : u.Sends t₀ (.opened n : G.Elem c)) (hz : Clear t₀ u c) : maskWeight t₀ u c n ≠ 0 :=
  lead_ne V (shaped_test ..) (opens q).1 hz (p := none) (opens q).2
variable (d : Dealt G) (t : G.Streams) (q : u.Sends t₀ (.opened n : G.Elem c)) (l : Γ.f < #u.O) (l' : Γ.f < #u'.O)
include q l l'
/-- **Control: two audits with one first attempt.** Let two views open one slot under one label of `x₀`, as two audits do whose lists begin
with one attempt. The sums of the messages then give a relation on the left factors of both tests, whatever the streams are. -/
theorem audited_twice (q' : u'.Sends t₀ (.opened n : G.Elem c)) (e : maskLabel t₀ u n = maskLabel t₀ u' n) :
    combined A t₀ d t u u' c n = relation t₀ d u u' c n := by
  have a : u.au = u'.au := congrArg (·.2.1) e
  rw [combined, relation, heard_open V A d t q l, heard_open V A d t q' l', e, a]; ring
/-- **Control: an audit on the masks of check 1.** Let each place of Open read the mask of check 1. Then two views that open one slot on
tests with one first attempt, such as check 1 on it and an audit, give the same relation, whatever the streams are. -/
theorem audit_on_check_masks (q' : u'.Sends t₀ (.opened n : G.Elem c)) (e : (maskLabel t₀ u n).1 = (maskLabel t₀ u' n).1) :
    combined A t₀ d (checkMasks t) u u' c n = relation t₀ d u u' c n := by
  rw [combined, relation, heard_open V A d _ q l, heard_open V A d _ q' l', e]
  simp only [checkMasks]; ring
/-- **Contrast.** If the two openings lie under two labels of `x₀`, as check 1 and the audit of one attempt do, and no coin meets a node, the two
sums are uniform and independent over the hidden streams, whatever the values and the known streams are. -/
theorem own_masks (q' : u'.Sends t₀ (.opened n' : G.Elem c)) (ne : maskLabel t₀ u n ≠ maskLabel t₀ u' n') (hz : Clear t₀ u c)
    (hz' : Clear t₀ u' c) : (unif G.Streams).map (fun hid => (heard A t₀ d (hid.mix t) u (.opened n : G.Elem c),
      heard A t₀ d (hid.mix t) u' (.opened n' : G.Elem c))) = unif (G.K c × G.K c) := by
  let one (y : G.Tag × Bool × G.Sl) (v : G.K c) : G.Tag → G.One := Pi.single y.1 (Pi.single (.opened y.2.1 c y.2.2) v)
  have at' (y y' v) : one y v y'.1 (.opened y'.2.1 c y'.2.2) = if y = y' then v else 0 := by
    split_ifs with k
    · simp only [one, k, Pi.single_eq_same]
    · by_cases k' : y.1 = y'.1
      · simp only [one, k', Pi.single_eq_same]
        exact Pi.single_eq_of_ne' (fun z => k (Prod.ext k' (by injection z with a _ b; exact Prod.ext a b))) _
      · simp only [one, Pi.single_eq_of_ne' k', Pi.zero_apply]
  let δ (y : G.K c × G.K c) : G.Tag → G.One :=
    one (maskLabel t₀ u n) ((maskWeight t₀ u c n)⁻¹ * y.1) + one (maskLabel t₀ u' n') ((maskWeight t₀ u' c n')⁻¹ * y.2)
  have e (x : G.Tag → G.One) (hid : G.Streams) (g) : ∑ U, (Streams.mix (shift ⟨fun g _ => x g, 0, 0, 0, 0, 0⟩ hid) t).mask g U =
      ∑ U, (hid.mix t).mask g U + x g := by
    rw [← Fintype.sum_ite_eq' G.plus fun _ => x g, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    simp only [Streams.mix]; split_ifs
    exacts [rfl, (add_zero _).symm]
  refine unif_of_shift _ (fun y => shift ⟨fun g _ => δ y g, 0, 0, 0, 0, 0⟩) fun y hid => Prod.ext ?_ ?_
  · have z : δ y (maskLabel t₀ u n).1 (.opened u.au c n) = (maskWeight t₀ u c n)⁻¹ * y.1 :=
      (congrArg₂ (· + ·) (at' _ (maskLabel t₀ u n) _) (at' _ (maskLabel t₀ u n) _)).trans (by rw [if_pos rfl, if_neg ne.symm, add_zero])
    simp only [Prod.fst_add, heard_open V A d _ q l]
    rw [← Finset.sum_apply, ← Finset.sum_apply, e, Pi.add_apply, z, mul_add, mul_inv_cancel_left₀ (maskWeight_ne V q hz)]
    ring
  · have z : δ y (maskLabel t₀ u' n').1 (.opened u'.au c n') = (maskWeight t₀ u' c n')⁻¹ * y.2 :=
      (congrArg₂ (· + ·) (at' _ (maskLabel t₀ u' n') _) (at' _ (maskLabel t₀ u' n') _)).trans (by rw [if_pos rfl, if_neg ne, zero_add])
    simp only [Prod.snd_add, heard_open V A d _ q' l']
    rw [← Finset.sum_apply, ← Finset.sum_apply, e, Pi.add_apply, z, mul_add, mul_inv_cancel_left₀ (maskWeight_ne V q' hz')]
    ring
end Pairs
/-- **Contrast.** A party that has accepted a list for an audit accepts no later list that holds one of its attempts. -/
theorem second_list_refused (p : Local Γ) {l l' : List (Refusal Γ)} (h : l ∈ p.audits) {y y'} (hy : y ∈ l) (hy' : y' ∈ l')
    (e : y'.name = y.name) : ¬ p.MayAudit l' := fun m => (m.2.2.2 y' hy').2.2 l h (e ▸ List.mem_map_of_mem hy)
theorem mem_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b ∈ r, f a = some b
  | [], _, _, _, h => nomatch h
  | x :: l, r, e, a, h => by
    rw [List.mapM_cons] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', hr, e⟩ := Option.bind_eq_some_iff.1 e
    obtain rfl : b :: r' = r := Option.some.inj e
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self, hb⟩
    · exact let ⟨b', m, k⟩ := mem_of_mapM hr a h; ⟨b', List.mem_cons_of_mem _ m, k⟩
/-- **Contrast.** In the game on points, a party that has audited an attempt refuses each list that names it, sends nothing, and keeps its
memory. -/
theorem second_audit_refused {ρ : Rule} {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle hash cap a s)
    (hid : G.Streams) (m : G.Mem ρ) (x : State Γ (Held ρ) × G.tallies.State) {i : G.H} {l : List Name} {l₀ y}
    (h : l₀ ∈ (x.1.party i).audits) (hy : y ∈ l₀) (hl : y.name ∈ l) :
    front up oracle hash (a, image a.2 s) (parties ρ cap oracle hash a s hid) (.inr (.audit i l)) (m, x) = pure (.refused, m, x) := by
  simp only [front]
  split
  · rename_i z zs e
    obtain ⟨w, hw, k⟩ := mem_of_mapM e _ hl
    have no := second_list_refused (x.1.party i) h hy (List.mem_map_of_mem (f := (·.1)) hw) (by simpa using List.find?_some k)
    simp only [parties, memory, host, if_neg fun q : _ ∧ _ => no q.2]
    rfl
  · rfl
end ExactSeeds.Robust.Witness.Controls
