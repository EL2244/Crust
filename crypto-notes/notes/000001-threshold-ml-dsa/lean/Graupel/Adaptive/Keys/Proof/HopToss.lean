import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.BoxToss
import Graupel.Adaptive.Whole.Proof.HopToss
/-! # After influenced keys: codes read through a route, and coins that are due are fresh -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide
open Graupel.Proof.Up (beside)
open Graupel.Proof.Whole (sided)
variable {Q Q' Q₂ Q₂' Z Z' σ σ' τ τ' α β : Type} {R : Q → Type} {R' : Q' → Type} {R₂ : Q₂ → Type} {R₂' : Q₂' → Type} {V : Z → Type}
  {V' : Z' → Type} {E : Evaluator}

/-! ## Routes -/
/-- Two codes that follow each other do so through two routes, if the judgement passes through the routes. -/
theorem follows_via {j : Judge R R'} {j' : Judge R₂ R₂'} {r : (x : Q) → Prog Q₂ R₂ (R x)} {r' : (x : Q') → Prog Q₂' R₂' (R' x)} (e : j'.W → j.W)
    (t : ∀ {α β : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {post}, j.J (e w) p p' post →
      j'.J w (p.via r) (p'.via r') fun a b w => post a b (e w))
    {c : Wide.Code R E σ} {c' : Wide.Code R' E σ'} {Rel ρ} (h : Follows j c c' Rel ρ) :
    Follows j' (c.via r) (c'.via r') (fun k v s s' w => Rel k v s s' (e w)) ρ where
  less _ _ _ _ _ _ := h.less _ _ _ _ _ _
  low := h.low
  low' := h.low'
  up v s s' z k _ u := t (h.up v s s' z k _ u)
  commit v s s' st o k _ u := t (h.commit v s s' st o k _ u)
  coin m tid L p k s s' _ u := t (h.coin m tid L p k s s' _ u)
  gate v s s' d i κ a k _ u := t (h.gate v s s' d i κ a k _ u)
  other v s s' y x n k _ u := t (h.other v s s' y x n k _ u)
  edge v y x i i' k s s' _ u := t (h.edge v y x i i' k s s' _ u)
  value v y k s s' _ u := t (h.value v y k s s' _ u)
  look v s s' z k _ u := t (h.look v s s' z k _ u)
  lot v g i y tid k s s' _ u := t (h.lot v g i y tid k s s' _ u)
  fix v g y k s s' _ u := t (h.fix v g y k s s' _ u)
  bare v g i y tid k s s' _ u := t (h.bare v g i y tid k s s' _ u)
  «unseal» v g y k s s' _ u := t (h.unseal v g y k s s' _ u)
  test v st d o k s s' _ u := t (h.test v st d o k s s' _ u)
  settle m W a k s s' _ u := t (h.settle m W a k s s' _ u)
  free v d i a o k s s' _ u := t (h.free v d i a o k s s' _ u)
  emit v i y W k s s' _ u := t (h.emit v i y W k s s' _ u)
  tell m y k s s' _ u := t (h.tell m y k s s' _ u)
  close m y v' l' k s s' _ u := t (h.close m y v' l' k s s' _ u)
  mark v i k s s' _ u := t (h.mark v i k s s' _ u)
  sync m x i k s s' _ u := t (h.sync m x i k s s' _ u)
  finish v i k s s' _ u := by
    have := t (h.finish v i k s s' _ u)
    simp only [via_each, via_elim, Common.via_pure] at this
    exact this
  grow _ _ _ _ _ _ := h.grow _ _ _ _ _ _
  frees := h.frees
theorem via_call (c : Wide.Code R E σ) : c.via call = c := by cases c; simp only [Wide.Code.via, via_self]
/-- Reading a table first changes no count. -/
theorem spent_ahead {w : Q → ℕ} (T : Tab V) {p : Prog (Q ⊕ Z) (Two R V) α} {n P} (h : Spent (sided w 0) p n P) :
    Spent (sided w 0) (p.via (ahead T)) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw d f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih =>
    rcases y with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · show Spent _ (ahead T (.inr z) >>= _) n P
      simp only [ahead]
      cases T z
      exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ih _ (h.2 _)]
theorem counts_ahead {w : Q → ℕ} (T : Tab V) {c : Wide.Code (Two R V) E σ} {Rel ρ} (h : Follows (countJudge (sided w 0)) c c Rel ρ) :
    Follows (countJudge (sided w 0)) (c.via (ahead T)) (c.via (ahead T)) Rel ρ :=
  follows_via (j := countJudge (sided w 0)) (j' := countJudge (sided w 0)) id (fun u => spent_ahead T u) h
/-- A code that reads a table first runs on the covered table. -/
theorem sims_ahead {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
    (T : Tab V) (T' : Tab V') {c : Wide.Code (Two R V) E σ} {c' : Wide.Code (Two R' V') E σ'} {Rel ρ}
    (h : Follows (simJudge (beside (cover T g) H) (beside (cover T' g') H')) c c' Rel ρ) :
    Follows (simJudge (beside g H) (beside g' H')) (c.via (ahead T)) (c'.via (ahead T')) Rel ρ :=
  follows_via (j := simJudge (beside (cover T g) H) (beside (cover T' g') H')) (j' := simJudge (beside g H) (beside g' H')) id
    (fun u F F' l => by rw [lawWith_ahead, lawWith_ahead]; exact u F F' l) h

/-! ## The load -/
section
variable (K : Picked) (enter : Gate.Values → Prog (Q ⊕ Table') (Two R Table'.Ans) σ)
/-- The reads of the load cost nothing. -/
theorem spent_load {w : Q → ℕ} {m : ℕ} {P : (Edge → Option Pads) × σ → ℕ → Prop}
    (h : ∀ W v m', m ≤ m' → Spent (sided w 0) (enter v) m' fun a k => P (W, a) k) :
    Spent (sided w 0) (padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·) <$> enter v) m P := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have a : (countJudge (sided w 0)).Still (· ≤ ·) 0 (padsAt (R := R) K) (padsAt K) :=
    still_everywhere le fun _ => .elim (.pure le _) fun _ => (side_free w _).map _
  have b : (countJudge (sided w 0)).Still (· ≤ ·) 0 (valuesAt (R := R) K) (valuesAt K) :=
    still_everywhere le fun _ => .elim (.pure le _) fun _ => (side_free w _).map _
  exact Spent.bind (a m m le_rfl) fun W m' ⟨_, u⟩ => Spent.bind (b m m' u.2) fun v m'' ⟨_, u⟩ => spent_map (h W v m'' u.2) fun _ _ u => u
/-- At a fixed table the load gives the pads and values of this table. -/
theorem law_load (g) (H : (x : Q) → τ → PMF (R x × τ)) (t) :
    lawWith (beside g H) (padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·) <$> enter v) t =
      (lawWith (beside g H) (enter (valuesOf g K)) t).map fun r => ((padsOf g K, r.1), r.2) := by
  rw [lawWith_seq, law_padsAt, PMF.pure_bind, lawWith_seq, law_valuesAt, PMF.pure_bind, lawWith_map]
end
/-- The weight of a caller in three stages, from its two counts. -/
theorem priced_le {S : Source} {B : Asker S E} {q m a b : ℕ} {ρ : Rates} (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m)
    (o : ρ.o ≤ a) (l : 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g ≤ b) (i) : Whole.Costs (priced S ρ 0) (B i) (a * q + b * m) :=
  (costs_of_two (h i) (h' i)).weaken (by
    rintro ((x | _) | _)
    · show ρ.of x ≤ if x.isOra then a else b
      unfold Rates.of; split_ifs; exacts [o, l]
    all_goals exact Nat.zero_le _) le_rfl

/-! ## The hop -/
variable (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Asker S E) (n1 : 1 ≤ n)
include n1
theorem toss_asks {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (B i) k) : Law.Calls Toss.Call.isAsk ((tossing S F n N rel).run B ()) k := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Toss.Call Wide.coins) : ℕ := x.isAsk.toNat
  have follows (P : Setting E) (κ : Dealt) := waiting_follows κ (j := countJudge (sided w 0)) (Low := fun k a a' n => k ≤ n)
    (fun _ _ _ _ _ => le_trans) (fun _ _ z _ => side_free _ z)
    (pad := Pad.realHost (pads P) fun z => table (.pad z)) (pad' := Pad.realHost (pads P) fun z => table (.pad z))
    (fun x k p _ _ _ w r => Judge.mono (countJudge _) (Still.padReal le (fun z => side_free _ (Table'.pad z)) x p k w r)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩)
    (toss := fun x (_ : Unit) => (·, ()) <$> call (Sum.inl x)) (toss' := fun x (_ : Unit) => (·, ()) <$> call (Sum.inl x)) (o := 1)
    fun x k _ _ _ _ (w : ℕ) r => have r : k + x.isAsk.toNat ≤ w := by cases e : x.isAsk <;> simpa [e] using r
      ⟨(Nat.le_add_left ..).trans r, fun v => ⟨(v, ()), rfl, Nat.le_sub_of_add_le r⟩⟩
  have top (s s' : Waiting (Book (Wide.Input E)) Unit) (z) : (countJudge (sided w 0)).Still (fun k n => s.Same s' ∧ k ≤ n) 0
      (table (R := fun _ : Toss.Call Wide.coins => Digest) (.top z)) (table (.top z)) :=
    fun k n r => Judge.mono _ (side_free _ (Table'.top z) k n r.2) fun _ _ _ e => ⟨e.1, r.1, e.2⟩
  refine Law.calls_mono (Whole.Costs.calls (w := w) (n := 11 * 0 + 1 * k) (vault_costs S F n N rel (ν := Table'.law)
    (s₀ := Waiting.start (.start : Book (Wide.Input E)) ()) (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) ⟨0, 1, 1, 0, 0, 0, 0⟩ 0 n1
    (fun k _ s s' n => s.Same s' ∧ k ≤ n) (fun _ k _ s s' n => s.Same s' ∧ k ≤ n) (top _ _) (fun _ _ => top) (fun P κ => .of (follows P κ))
    (fun W P κ => counts_ahead (written W) (follows P κ)) (fun k => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩) (fun C d k s s' m r => ?_)
    fun i => Whole.costs_of_calls (h i) ?_) fun _ => le_rfl) (by simp)
  · refine spent_load (picked d C) _ fun W v m' l => ?_
    exact ⟨{ s with gate := { s.gate with value := v } }, ⟨rfl, rfl, rfl, rfl, rfl⟩, r.2.trans l⟩
  · rintro ((x | _) | _)
    · show Rates.of _ x ≤ _
      unfold Rates.of; split_ifs <;> simp
    all_goals exact Nat.zero_le _
omit n1 in
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def tossPart : Up.Part (realPads S F n N rel) ((tossing S F n N rel).comp (Toss.ideal Wide.coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
omit n1 in
/-- The code over the box follows the code with the routine of the box, at tables that agree. -/
theorem toss_follows (g₀ : Wide.coins.X ⊕ Wide.coins.K × Digest → Digest) {gL gR : (z : Table') → z.Ans} (same : ∀ z : Table', z.shared → gL z = gR z)
    (pad : ∀ z, gL (.pad z) = gR (.pad z)) (coin : ∀ z, gR (.coin z) = g₀ (.inl z)) (new : ∀ z, gR (.fresh z) = g₀ (.inr z))
    (P : Setting E) (κ : Dealt) : Follows
      (simJudge (beside gL fun x t => fixed g₀ (Toss.host Wide.coins (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u))) x t))
        (beside gR bottom.host))
      (Wide.waiting (π := Book (Wide.Input E)) P κ (Pad.realHost (pads P) fun z => table (.pad z)) fun x _ => (·, ()) <$> call (Sum.inl x))
      (Wide.waiting P κ (Pad.realHost (pads P) fun z => table (.pad z))
        (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
      (fun _ _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins) .zero := by
  refine waiting_follows κ (j := simJudge _ _) (Low := fun _ a a' (w : _ × _) => a.1 = a'.1 ∧ w.1 = a'.2) (o := 0)
    (fun _ _ _ _ _ _ r => r) (fun _ _ z h => side_same z (same z h)) ?_ ?_
  · rintro x k p c _ c' w ⟨rfl, r⟩
    exact Judge.mono _ (Still.padReal (j := simJudge _ _) (T := fun _ (w : _ × _) => w.1 = c') (fun _ _ _ _ r => r)
      (fun z => side_same (Table'.pad z) (pad z)) x p k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  · rintro x k p c _ c' ⟨t, u⟩ ⟨rfl, rfl⟩
    refine Judge.mapL _ (sim_left (post := fun a b w => a = b.1 ∧ w.1 = b.2) (Judge.mono _
      (Still.toss (T := fun _ _ => True) (fun _ _ _ _ r => r) (fun z => ?_) (fun κ u => ?_) x t k _ trivial)
      fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩)) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · exact still_pure (g₀ (.inl z)) (fun _ => lawWith_call ..) fun t => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (coin z))
    · exact still_pure (g₀ (.inr (κ, u))) (fun _ => lawWith_call ..) fun t =>
        (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) (new (κ, u)))
theorem toss_entry : (Toss.ideal Wide.coins).chance ((tossing S F n N rel).run B) ≤ (realPads S F n N rel).chance B := by
  have : ∀ z, Countable (((tossing S F n N rel).comp (Toss.ideal Wide.coins)).V z) := fun
    | .inl z => table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (tossPart S F n N rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table') : z.Ans := g (.inl z); let gR : (z : Table') → z.Ans := (tossPart S F n N rel).pull g
  have same (z : Table') (h : z.shared) : gL z = gR z := by cases z <;> first | rfl | cases h
  refine vault_le S F n N rel _ bottom gL gR rfl rfl n1 (fun _ => rfl) (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins)
    (fun z => side_same (Table'.top z) rfl)
    (fun P κ => .of (toss_follows (fun z => g (.inr z)) same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) P κ))
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ (fun C d s s' w _ r G G' l => ?_) B
  refine (congrArg (avg · G) (law_load ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G') (law_load ..)).symm)
  rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
  let W := written (padsOf gL (picked d C))
  refine l _ _ fun h κ p => vault_val _ n N rel _ bottom gL gR (fun _ s s' w => s.Same s' ∧ s.pads = s'.pads ∧ w.1 = s'.coins)
    (fun _ _ _ z => side_same (Table'.top z) rfl) (fun _ s s' t _ b p r => indB_le ?_) κ
    (sims_ahead W W (toss_follows (fun z => g (.inr z)) (fun z h => congrArg _ (same z h)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ κ))
    p _ _ _ _ _ ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.1.1, ← r.2.1, ← show t = _ from r.2.2]; tauto
  · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := r
    exact ⟨⟨a1, a2, a3, congrArg (fun (s : Falls.Gate.State) => { s with value := valuesOf gL (picked d C) }) a4, a5⟩, a6⟩
omit n1 in
theorem tosses_le : Tosses := fun S _ F n N rel B n1 _ _ k h =>
  (Toss.bound Wide.coins _ k (toss_asks S F n N rel B n1 h)).trans (add_le_add (toss_entry S F n N rel B n1) (le_of_eq (by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 71 * 2 ^ 441 from pow_add 2 71 441]; generalize (2 : ℝ) ^ 441 = x; push_cast; ring)))
end Graupel.Adaptive.After
