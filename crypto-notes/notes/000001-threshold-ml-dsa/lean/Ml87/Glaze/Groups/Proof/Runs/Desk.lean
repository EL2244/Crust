import Ml87.Glaze.Groups.Proof.Runs.Hosts
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Desk` for keys on small groups.
/-! # The honest run over the argument: the blocks -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X V α : Type} {bad : Teller Γ V} {g : Table₂ Γ} {R : Rig Γ X} {τ : Testing} {J : Job Γ} (D : Rigged J τ R)

/-- A bad state of the host stays bad. -/
theorem upper_stays (S x) (s : Stand Γ V X) (h : D.Bad s.2.2.2) : ∀ r ∈ (upper bad S g R x s).support, D.Bad r.2.2.2.2 := fun r hr => by
  have := law_upper bad S g R (call x) (s.1, s.2.1, s.2.2.1) s.2.2.2
  rw [lawWith_call] at this
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 (this ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  refine congrArg Prod.snd e ▸ lawWith_inv (Inv := D.Bad) ?_ _ h a ha
  rintro (y | u) x h r hr
  exacts [(PMF.mem_support_pure_iff ..).1 hr ▸ h, D.stays u x h r hr]
/-- Member `i` committed to `k` and to the leaves `e`, and listed `own`. -/
def Holding (i : Party Γ.ρ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf) (own : Listed) (kp : Kept) (x : X) : Prop :=
  kp.1 J.id = J.B.K ∧ ∃ m, kp.2 J.id = some m ∧ D.On i k e m x ∧ m.listed = (own.nodes, own.key)
theorem Holding.keep {i k e own kp x x' n} (h : Holding D i k e own kp x) (le : D.toMarks.Keeps n x x') : Holding D i k e own kp x' :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, le.1 _ _ _ _ h.2.1, h.2.2⟩⟩
variable {P : Plan Γ} {p : Party Γ.ρ → Round Γ} {e : Party Γ.ρ → ℕ → Option Leaf}
/-- The members and the argument, as a host for the acts of blocks. -/
def onRig (row : Γ.OnLines) (tame : ∀ s i b, Tame (g.G (.turn s i b)).rounded) (ok : ∀ i ∈ J.S, Ready g J P p i)
    (leaf : ∀ i ∈ J.S, ∀ n < J.B.size, (sheetOf ((p i).κ, (p i).ν) (e i)).leaf n = some ⟨(P.e i n).1, ((p i).coins (n / 4)).1, ((p i).coins (n / 4)).2⟩)
    (test : ∀ i n, P.test i n = (τ (P.e i n).1.a).map (·.isSome)) (checked : P.checked) :
    Bench (lower g) J P (overBoard realTest (upper bad J.S g R)) (Deep Γ V X) where
  A i := deep bad g R (fun _ => none) (fun l => P.K (min i l) (max i l)) (fun _ => true) i
  I w := ∀ i ∈ J.S, (∃ t, w.1 i J.id = some { p i with trial := t }) ∧ Holding D i ((p i).κ, (p i).ν) (e i) ((p i).lines i) (w.2.1 i).1 w.2.2.2
  Proved w x := ∃ o, (w.2.1 x.who).2 = some (.inl o) ∧ D.Good (.block o ((p x.who).node J.id x.who x.n) J.B.K (claimOf g (p x.who) x).shown) w.2.2.2
  View s w := ∃ o, w = parted₃ s.2 o ∧ ∀ i, s.1 i = none ∨ s.1 i = o i
  Clear b i w := ∀ b', b ≤ b' → b' < J.B.blocks → D.Free (.block, J.id, i, b') w.2.2.2
  Heard s x y := ∀ id b k sum path seeds os, x = .prove id b k sum path seeds os → ∀ i ℓ, y i = some (.proved ℓ) → s.1 i ≠ none
  Bad s := D.Bad s.2.2.2
  stays x s h := lawWith_inv (Inv := fun s : Stand Γ V X => D.Bad s.2.2.2) (upper_stays D J.S) _ h
  later b i w h b' le := h b' (by omega)
  serves i hi w hw := by
    obtain ⟨⟨t, held⟩, -⟩ := hw i hi
    have ok := ok i hi
    refine ⟨fun y => spread_pure (mid_hash _ y), fun b hb => ⟨_, spread_pure (mid_spin held b), ?_⟩, fun n hn => ok.share n hn ▸ spread_pure (mid_share held n),
      fun n hn => ⟨(_, fun _ => (p i).link (n / 4)), spread_pure ((mid_link held _).trans (by rw [ok.links _ (quartet_lt hn)]; rfl)), (ok.link _).symm⟩⟩
    rw [ok.spin b hb, ← ok.order]
  prove i hi w hw b hb clear n ct x o r fit := by
    intro m y
    obtain ⟨⟨t, held⟩, size, made, hm, onn, listed⟩ := hw i hi
    have ok := ok i hi
    have lt : m < J.B.size := number_lt hb n
    have div : m / J.B.K = b := number_div ..
    have w' : (claimOf g (p i) y).w = (P.ω b i).at n := by
      simp only [claimOf, y, m, ok.spin b hb, Spin.at, padWith_coe]
      rw [ok.order, number_div]
    have node : (p i).node J.id i m = (J.id, i, m / J.B.K, made.listed.1.getD (m / J.B.K) 0) := by rw [Round.node, ok.order, listed]
    have := D.prove i _ _ made _ (claimOf g (p i) y) r _ _ onn (div ▸ clear b le_rfl hb) (row.2 _) (tame _ _ _) fit.2.2 lt ok.short
      (sheet_proves (congrArg hat (ok.entry m lt).symm) (ok.entry m lt ▸ ok.short) (leaf i hi m lt) (ok.link _) ok.tie)
    rw [w', show (claimOf g (p i) y).row = J.B.row from congrArg (·.row) ok.order, show (claimOf g (p i) y).o - _ = o - P.u m i by rw [ok.share m lt]; rfl] at this
    rw [deep, spread, mid_prove held ok.early, spread, low₃_prove, test, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    erw [node, hm, size]
    refine Cpl.map_left (this.imp fun a t ⟨iff, good, keeps⟩ => ⟨(congrArg (· = true) (Option.isSome_map ..)).to_iff.trans iff, fun j hj => ?_, fun h => ?_, fun b' le lt' => keeps.2.2 _ ?_ (clear b' (by omega) lt'),
      fun x ne ⟨o, e, h⟩ => ⟨o, (congrArg Prod.snd (update_of_ne ne ..)).trans e, keeps.2.1 _ h⟩, fun b j ne h b' le lt' => keeps.2.2 _ ?_ (h b' le lt')⟩)
    · by_cases c : j = i
      · subst c; exact ⟨⟨_, by simp; rfl⟩, by simpa using (hw j hj).2.keep D keeps⟩
      · simpa [c] using And.intro (hw j hj).1 ((hw j hj).2.keep D keeps)
    · obtain ⟨_ | a, _⟩ := a
      · cases h
      exact ⟨a.2, by simp [y], node ▸ good a rfl⟩
    · exact fun e => by have : b' = m / J.B.K := congrArg (·.2.2.2) (Option.some.inj e); omega
    · exact fun e => ne (congrArg (·.2.2.1) (Option.some.inj e))
  oracle y s _ _ := by rcases y with y | y <;> exact lawWith_call ..
  round x hx := by
    rintro W _ ⟨o, rfl, -⟩ hw held
    obtain ⟨F, hF, e⟩ := step_early hx
    rw [overBoard_round, upper, PMF.map_comp]
    refine Cpl.map_left ((round_deep e hF (fun i hi => (held ⟨i, hi⟩).pair) (.inr rfl)).imp fun r r' ⟨o', e, h⟩ => ?_)
    have plain (i) : ((r.1 i).map (·.1)).map (·.plain) = r'.1 i := (Option.map_map ..).trans (h i).1
    exact .inr ⟨funext plain, ⟨o', e, fun i => (h i).2.1⟩, fun _ _ _ _ _ _ _ e i ℓ said => (h i).2.2 _ _ _ _ _ _ _ _ (congrArg _ e) ((plain i).symm.trans said)⟩
  answer b hb n ct x os ls _ _ _ y := by
    rintro W _ ⟨o, rfl, old⟩ hw heard m all
    refine (Classical.em _).imp_right fun calm => ⟨fun i => deep bad g R W.1 (fun l => P.K (min i l) (max i l)) (fun _ => false) i, fun _ _ => true,
      fun i hi => ?_, by simp [checked], ?_⟩
    · obtain ⟨⟨t, held⟩, size, -⟩ := hw i hi
      refine ⟨fun y => spread_pure (mid_hash _ y), ⟨fun _ => (p i).link (m / 4), spread_pure ((mid_link held _).trans ?_)⟩, fun j hj => spread_pure ?_⟩
      · rw [(ok i hi).links _ (quartet_lt (number_lt hb n)), sum_congr rfl fun j hj => ((all j hj).2.1.trans ((ok j hj).link _)).symm]; rfl
      have hj := (mem_filter.1 hj).1
      obtain ⟨seed, lam, lines, ties⟩ := (ok i hi).same j hj
      obtain ⟨said, -, -, a, ha, good⟩ := all j hj
      have ha : W.1 j = some (.inl a) := ((old j).resolve_left (heard _ _ _ _ _ _ _ rfl j _ said)).trans ha
      rw [mid_check held _ rfl, spread_pure (a := true) (z := W.2.2) ?_, PMF.pure_map]
      · rfl
      rw [low₃_verify]
      erw [ha, size]
      replace good : D.Good (.block a ((p i).node J.id j m) J.B.K (claimOf g (p i) ⟨m, j, ct, x, os j, ls j⟩).shown) W.2.2.2 := by
        rw [Round.node, claimOf, seed, lam, lines, ties, (ok i hi).order.trans (ok j hj).order.symm]
        exact good
      erw [Option.bind_some, Sum.getLeft?_inl, Option.elim_some, (D.check _ _ good).resolve_left calm, PMF.pure_map, decide_true]
      rfl
    · rw [overBoard_round, upper, PMF.map_comp]
      exact Cpl.map_left ((round_deep (F := fun r => .inner r.1) (fun i s => by simp only [step₂, outer, In.outer, via_map, via_call]) (fun _ => rfl)
        (fun i hi => (all i hi).2.2.1.1.pair) (.inl rfl)).imp fun r r' ⟨o', e, h⟩ => ⟨funext fun i => (Option.map_map ..).trans (h i).1, o', e, fun i => (h i).2.1⟩)

end Glaze.Game.Joined.Run
