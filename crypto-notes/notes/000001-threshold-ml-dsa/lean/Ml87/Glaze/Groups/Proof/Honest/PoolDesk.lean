import Ml87.Glaze.Groups.Proof.Honest.PoolSteps
import Ml87.Glaze.Groups.Proof.Relation.Roots
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.PoolDesk` for keys on small groups.
/-! # The honest run over session and board: the blocks -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α σ : Type}

section Spread
variable {Q X Z ι : Type} {R : Q → Type} [DecidableEq ι]
/-- A host on the part of party `i` and the shared part. -/
def spread (A : (y : Q) → X × Z → PMF (R y × X × Z)) (i : ι) (y : Q) (w : (ι → X) × Z) : PMF (R y × (ι → X) × Z) :=
  (A y (w.1 i, w.2)).map fun r => (r.1, update w.1 i r.2.1, r.2.2)
variable {A : (y : Q) → X × Z → PMF (R y × X × Z)} {i : ι} {w : (ι → X) × Z}
theorem lawWith_spread (p : Prog Q R α) : lawWith (spread A i) p w = (lawWith A p (w.1 i, w.2)).map fun r => (r.1, update w.1 i r.2.1, r.2.2) := by
  induction p generalizing w with
  | ret a => simp only [lawWith, PMF.pure_map, update_eq_self]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, spread, PMF.map_bind, PMF.bind_map, Function.comp_def, ih, update_self, update_idem]
theorem spread_pure {y a z} (h : A y (w.1 i, w.2) = .pure (a, w.1 i, z)) : spread A i y w = .pure (a, w.1, z) := by
  rw [spread, h, PMF.pure_map, update_eq_self]
end Spread
theorem step_spread {X Z : Type} {A : Host Γ (X × Z)} {i} {w : (Party Γ.ρ → X) × Z} (x s) :
    step (spread A i) i x s w = (step A i x s (w.1 i, w.2)).map fun r => (r.1, r.2.1, update w.1 i r.2.2.1, r.2.2.2) := by
  rw [← step_eq, ← step_eq, lawWith_spread, PMF.map_comp, PMF.map_comp]; rfl
/-- The states over the check, and the pools of all parties with the shared part. -/
def parted {Z : Type} (W : (Party Γ.ρ → State₂ Γ) × Z) : Both Γ ((Party Γ.ρ → Rounds Γ) × Z) := (fun i => (W.1 i).1, fun i => (W.1 i).2, W.2)
/-- A round of steps over the check. -/
theorem round_spread {Z : Type} {L : Party Γ.ρ → Low Γ Z} {S : Finset (Party Γ.ρ)} {x x'} {W : (Party Γ.ρ → State₂ Γ) × Z} {pair : Party Γ.ρ → Party Γ.ρ → B32} {marked}
    {F : Said Γ × State₂ Γ → Said₂ Γ} (e : ∀ i s, step₂ false i 0 x s = (fun r => (F r, r.2)) <$> inner false i 0 marked x' s) (hF : ∀ r, (F r).plain = r.1)
    (hp : ∀ i ∈ S, (W.1 i).1.2.2.pair = pair i) :
    Cpl (fun r r' => (fun i => (r.1 i).map (·.plain)) = r'.1 ∧ r'.2 = parted r.2) (each _ (stepBy (move L x) S) W)
      (sweep (fun i => spread (mid (L i) i (pair i) marked) i) S x' (parted W)) := by
  refine (cpl_each₃ _ _ (fun k u w => w = parted u ∧ ∀ j : Party Γ.ρ, k ≤ j → u.1 j = W.1 j) (fun i y y' => y.map (·.plain) = y') ?_
    ⟨rfl, fun _ _ => rfl⟩).imp fun r r' e => ⟨funext e.1, e.2.1⟩
  rintro i u _ ⟨rfl, old⟩
  unfold stepBy stepAt
  split_ifs with hi
  · rw [move_inner (e i _), step_spread, old i le_rfl, hp i hi, PMF.map_comp, PMF.map_comp]
    simp only [parted, old i le_rfl]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro r _ rfl
    refine ⟨congrArg some (hF _), Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl), fun j hj => ?_⟩
    · exact (apply_update (fun _ (s : State₂ Γ) => s.1) u.1 i (r.2.1, r.2.2.1) j).symm
    · exact (apply_update (fun _ (s : State₂ Γ) => s.2) u.1 i (r.2.1, r.2.2.1) j).symm
    · exact (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))
  · exact Coupled.pure ⟨rfl, rfl, fun j hj => old j (by omega)⟩
theorem step_early {x : In Γ} (hx : Early x) : ∃ F : Said Γ × State₂ Γ → Said₂ Γ, (∀ r, (F r).plain = r.1) ∧
    ∀ i s, step₂ false i 0 (.inr x.outer) s = (fun r => (F r, r.2)) <$> inner false i 0 (fun _ => true) (.inr x) s := by
  cases x <;> try exact hx.elim
  iterate 3 exact ⟨fun r => .inner r.1, fun _ => rfl, fun _ _ => by simp only [step₂, outer, In.outer, via_map, via_call]⟩
  refine ⟨_, ?_, fun _ _ => by simp only [step₂, outer, In.outer, via_map, via_call]; rfl⟩
  rintro ⟨y, _⟩
  cases y <;> rfl
/-- On the sheet of an honest party, the relation of the board is the relation of the check. -/
theorem sheet_proves {y : Sheet} {e : Entry} {u : Quartet} {s : FullClaim Γ} {r} (hat : y.hat = hat e.κ) (short : Short e.κ) (leaf : y.leaf s.n = some ⟨e, u.1, u.2⟩)
    (link : s.link = linkOf s.lam u.1 u.2) (tie : s.t = y.ν + s.Υ *ᵥ y.hat) (x) :
    y.Proves x s r ↔ x = ⟨e, u.1, u.2⟩ ∧ e.Proves (Γ.line s.row) s.w s.pick.2 r (s.o - u.1 (Fin.ofNat _ s.n)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain rfl := Option.some.inj (h.1.symm.trans leaf)
    exact ⟨rfl, h.2.2.2.2 _ short hat.symm⟩
  · rintro ⟨rfl, h⟩
    refine ⟨leaf, h.1.2.2.1.2.trans_eq (mul_pow ..).symm, link, tie, fun κ hκ e => ?_⟩
    rw [Relation.hat_injective hκ short (e.trans hat)]
    exact h

variable {g : Table₂ Γ} {τ : Testing} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {trust : Bool} {step : Stepping Γ} {J : Job Γ}
/-- The board runs the test for honest parties alone. -/
def tests (τ : Testing) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) : Testing := if bad i then untested else τ
theorem low_prove {i r y s radius x₀} {ok : Prop} {z : Ideal (early Γ)} (bound : z.2.bound r = some (some (some i, y))) (h : ∀ x, y.Proves x s radius ↔ x = x₀ ∧ ok) :
    low g τ bad δ trust i (.inr (.inr (.prove r s radius none))) z = if ok then (tests τ bad i x₀.entry.a).map fun t =>
      (t, z.1, if t = none then z.2 else { z.2 with proved := update z.2.proved (r, s.shown) (some radius) }) else .pure (none, z) := by
  have e (x) : (∃ y', z.2.bound r = some (some (some i, y')) ∧ (if ∃ j ∈ some i, ¬ bad j then (none : Option Quartet).elim y' y'.holding else y').Proves x s radius) ↔ x = x₀ ∧ ok := by
    simp [bound, h]
  simp only [low, ideal₂, board]
  by_cases o : ok
  · rw [dif_pos ⟨x₀, (e _).2 ⟨rfl, o⟩⟩, if_pos o]
    generalize_proofs c
    rw [((e _).1 c.choose_spec).1, PMF.map_comp, tests]
    by_cases b : bad i
    · rw [if_pos b, if_neg (by simpa using b)]; rfl
    · rw [if_neg b, if_pos (by simpa using b)]; rfl
  · rw [dif_neg fun c => o ((e _).1 c.choose_spec).2, if_neg o, if_neg (by simp)]
    exact PMF.pure_map ..
variable (g τ bad J) (P : Plan Γ) (p : Party Γ.ρ → Round Γ)
/-- The pools of the members after the final check agree with the plan and with each other. -/
structure Ready (i : Party Γ.ρ) : Prop where
  order : (p i).order = J.B
  early : (p i).late = false
  spin : ∀ b < J.B.blocks, P.ω b i = (g.G (.turn (p i).seed i b), padWith 0 fun k : Fin J.B.K => g.G (.shifts (p i).seed i (J.B.number b k)))
  share : ∀ n < J.B.size, P.u n i = ((p i).coins (n / 4)).1 (Fin.ofNat _ n)
  link : ∀ q, P.ℓ q i = (p i).link q
  links : ∀ q < J.B.quartets, (p i).links[q]? = some (∑ j ∈ J.S, (p j).link q)
  same : ∀ j ∈ J.S, (p i).seed = (p j).seed ∧ (p i).lam = (p j).lam ∧ (p i).lines = (p j).lines ∧ (p i).ties = (p j).ties
  tie : (p i).ties i = (p i).ν + (g.G (.tie (p i).seed i) : Tie) *ᵥ hat (p i).κ
  short : Short (p i).κ
  entry : ∀ n < J.B.size, (P.e i n).1.κ = (p i).κ
/-- The nodes of member `i` bind its entries and shares. -/
def Binds (i : Party Γ.ρ) (q : Round Γ) (nodes : List Seed) (z : Board Γ) : Prop := ∃ y : Sheet, (∀ b < J.B.blocks, z.bound (J.id, i, b, nodes.getD b 0) = some (some (some i, y))) ∧
  y.hat = hat q.κ ∧ y.ν = q.ν ∧ ∀ n < J.B.size, y.leaf n = some ⟨(P.e i n).1, (q.coins (n / 4)).1, (q.coins (n / 4)).2⟩
/-- A host for the acts of blocks, from a host for the acts over the board. -/
def overBoard (H : (x : Act (stepped τ step)) → σ → PMF (x.Ans × σ)) (x : Act (scheme Γ)) (s : σ) : PMF (x.Ans × σ) := lawWith H (boarded x) s
variable {g τ bad J P p}
theorem overBoard_round (H : (x : Act (stepped τ step)) → σ → PMF (x.Ans × σ)) (x s) : overBoard τ H (.round (.inr x)) s =
    (H (.round (.inr x.outer)) s).map fun r => (fun i => (r.1 i).map (·.plain), r.2) := by
  simp only [overBoard, boarded, lawWith_map, lawWith_call]; rfl
/-- The members and the board, as a host for the acts of blocks. -/
def onBoard (ok : ∀ i ∈ J.S, Ready g J P p i) (test : ∀ i n, P.test i n = (tests τ bad i (P.e i n).1.a).map (·.isSome)) (checked : P.checked) :
    Bench (lower g) J P (overBoard τ (direct g bad (adds τ δ trust step) J.S)) ((Party Γ.ρ → Rounds Γ) × Ideal (early Γ)) where
  A i := spread (mid (low g τ bad δ trust i) i (fun l => P.K (min i l) (max i l)) fun _ => true) i
  I w := ∀ i ∈ J.S, (∃ t, w.1 i J.id = some { p i with trial := t }) ∧ Binds J P i (p i) ((p i).lines i).nodes w.2.2
  Proved w x := w.2.2.proved ((p x.who).node J.id x.who x.n, (claimOf g (p x.who) x).shown) ≠ none
  View s w := w = parted s
  serves i hi w hw := by
    obtain ⟨⟨t, held⟩, -⟩ := hw i hi
    have ok := ok i hi
    refine ⟨fun y => spread_pure (mid_hash _ y), fun b hb => ⟨_, spread_pure (mid_spin held b), ?_⟩, fun n hn => ok.share n hn ▸ spread_pure (mid_share held n),
      fun n hn => ⟨(_, fun _ => (p i).link (n / 4)), spread_pure ((mid_link held _).trans (by rw [ok.links _ (quartet_lt hn)]; rfl)), (ok.link _).symm⟩⟩
    rw [ok.spin b hb, ← ok.order]
  prove i hi w hw b hb _ n ct x o r _ := by
    intro m y
    obtain ⟨⟨t, held⟩, sheet, bound, hat, ν, leaf⟩ := hw i hi
    have ok := ok i hi
    have lt : m < J.B.size := number_lt hb n
    have w' : (claimOf g (p i) y).w = (P.ω b i).at n := by
      simp only [claimOf, y, m, ok.spin b hb, Spin.at, padWith_coe]
      rw [ok.order, number_div]
    have := low_prove (g := g) (τ := τ) (bad := bad) (δ := δ) (trust := trust) (r := (p i).node J.id i m) (by simpa only [Round.node, m, ok.order, number_div] using bound b hb)
      (sheet_proves (s := claimOf g (p i) y) (r := r) (hat.trans (by rw [ok.entry m lt])) (ok.entry m lt ▸ ok.short) (leaf m lt) (ok.link _) (by rw [hat, ν]; exact ok.tie))
    rw [w', show (claimOf g (p i) y).row = J.B.row from congrArg Order.row ok.order, show (claimOf g (p i) y).o - _ = o - P.u m i by rw [ok.share m lt]; rfl] at this
    rw [spread, mid_prove held ok.early, test]
    erw [this]
    have keep (t') (z : Board Γ) (e : z.bound = w.2.2.bound) (j) (hj : j ∈ J.S) : (∃ t, update w.1 i (update (w.1 i) J.id (some { p i with trial := t' })) j J.id = some { p j with trial := t }) ∧
        Binds J P j (p j) ((p j).lines j).nodes z := by
      refine ⟨?_, by simpa only [Binds, e] using (hw j hj).2⟩
      by_cases c : j = i
      · subst c; exact ⟨t', by simp⟩
      · rw [update_of_ne c]; exact (hw j hj).1
    split_ifs with pass
    · rw [PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((Cpl.self _).imp ?_)
      rintro (_ | t) _ ⟨rfl, -⟩
      · exact ⟨by simp, keep _ _ rfl, nofun, trivial, fun _ _ => id, fun _ _ _ => id⟩
      · refine ⟨⟨fun _ => ⟨pass, rfl⟩, fun _ => rfl⟩, keep _ _ rfl, fun _ => by simp [y], trivial, fun x _ h => ?_, fun _ _ _ => id⟩
        simp only [Function.comp, reduceCtorEq, if_false, update_apply]
        split_ifs; exacts [nofun, h]
    · rw [PMF.pure_map, PMF.pure_map]
      refine Cpl.of_left fun _ m _ => ?_
      cases (PMF.mem_support_pure_iff ..).1 m
      exact ⟨⟨nofun, fun c => (pass c.1).elim⟩, keep _ _ rfl, nofun, trivial, fun _ _ => id, fun _ _ _ => id⟩
  oracle y s _ _ := by rcases y with y | y <;> exact lawWith_call ..
  round x hx := by
    rintro W _ rfl hw held
    obtain ⟨F, hF, e⟩ := step_early hx
    rw [overBoard_round, direct_round]
    exact Cpl.map_left ((round_spread e hF fun i hi => (held ⟨i, hi⟩).pair).imp fun r r' e => .inr ⟨e.1, e.2, trivial⟩)
  answer b hb n ct x os ls _ _ _ y := by
    rintro W _ rfl hw - m all
    refine .inr ⟨fun i => spread (mid (low g τ bad δ trust i) i (fun l => P.K (min i l) (max i l)) fun _ => false) i, fun _ _ => true, fun i hi => ?_, by simp [checked], ?_⟩
    · obtain ⟨⟨t, held⟩, -⟩ := hw i hi
      refine ⟨fun y => spread_pure (mid_hash _ y), ⟨fun _ => (p i).link (m / 4), spread_pure ((mid_link held _).trans ?_)⟩, fun j hj => spread_pure ?_⟩
      · rw [(ok i hi).links _ (quartet_lt (number_lt hb n)), sum_congr rfl fun j hj => ((all j hj).2.1.trans ((ok j hj).link _)).symm]; rfl
      have hj := (mem_filter.1 hj).1
      obtain ⟨seed, lam, lines, ties⟩ := (ok i hi).same j hj
      have pr := (all j hj).2.2.2
      have order := (ok i hi).order.trans (ok j hj).order.symm
      rw [Round.node, claimOf, ← order, ← seed, ← lam, ← lines, ← ties] at pr
      rw [mid_check held _ rfl]
      exact (congrArg _ (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (decide_eq_true pr)))
    · rw [overBoard_round, direct_round]
      exact Cpl.map_left (round_spread (F := fun r => .inner r.1) (fun i s => by simp only [step₂, outer, In.outer, via_map, via_call]) (fun _ => rfl)
        fun i hi => (all i hi).2.2.1.1.pair)

end Glaze.Game.Joined.Run
