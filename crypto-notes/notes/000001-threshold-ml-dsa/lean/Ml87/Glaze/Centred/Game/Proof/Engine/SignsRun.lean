import Ml87.Glaze.Centred.Game.Proof.Engine.SignsLined
import Ml87.Glaze.Centred.Game.Proof.Honest.WholeSigns
-- A copy of `Glaze.Centred.Game.Proof.Engine.SignsRun` at the constants of ML-DSA-87.
/-! # The honest run on stored coins, where the network's calls of the ideal coins are refused -/
noncomputable section
namespace Glaze.Game.OnEngine.Stored
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Game.Run
open Finset hiding image pi
variable {Γ : Setting} {α : Type}

section Relay
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (g : (x : O) → RO x) (bad : Party Γ.ρ → Prop) (code : Codes 𝒮)
  (S : Finset (Party Γ.ρ))
/-- The direct run, where a call of the resource by the network does nothing. -/
def hushed : (x : Act 𝒮) → Run.Whole 𝒮 → PMF (x.Ans × Run.Whole 𝒮)
  | .net _, w => .pure ((), w)
  | x, w => direct g bad code S x w
/-- The host answers steps and oracles as the game does, and refuses the network's calls of the resource. -/
structure Refuses (M : Model 𝒮) (h : (x : Move 𝒮) → Config 𝒮 → PMF (x.Reply × Config 𝒮)) : Prop where
  step : ∀ i r x c, h (.step i r x) c = game g M (.step i r x) c
  oracle : ∀ y c, h (.oracle y) c = .pure (g y, c)
  ideal : ∀ y c, h (.ideal none y) c = .pure (none, c)
variable {g bad code S} {M : Model 𝒮} {h} (H : Refuses g M h) {pub : Public × Pair} {code' : Codes 𝒮}
include H
theorem round_eq (x) {u : Captured 𝒮 × Config 𝒮} (hu : ∀ i ∈ S, u.1 i = none) :
    under h (carry code S) (.round x) u = under (game g M) (carry code S) (.round x) u := by
  have e (h : (x : Move 𝒮) → Config 𝒮 → PMF (x.Reply × Config 𝒮)) :=
    lawWith_each_state h (fun l => if l ∈ S then deliver code x l else pure none) u.1 u.2
  refine (e h).trans (Eq.trans ?_ (e _).symm)
  refine Cpl.eq ((cpl_each₂ _ _ (fun _ a b => a = b ∧ ∀ i ∈ S, a.1 i = none) ?_ ⟨rfl, hu⟩).imp fun _ _ e => Prod.ext e.1 e.2.1)
  rintro i ⟨st, c⟩ _ ⟨rfl, hs⟩
  by_cases hi : i ∈ S
  · simp only [if_pos hi, deliver, show st i = none from hs i hi, Option.elim_none, lawWith_map, lawWith_call, PMF.map_comp, H.step]
    exact Cpl.same _ fun _ => ⟨rfl, rfl, hs⟩
  · simp only [if_neg hi]
    exact Coupled.map (Coupled.pure ⟨rfl, rfl, hs⟩)
theorem fine_hushed (same : ∀ i, code' i = if bad i then code i else 𝒮.step i 0) (good : ∀ i ∈ S, ¬ bad i) (p : Prog (Act 𝒮) Act.Ans α)
    {I} (hp : Fine M S p I) {u w} (t : Tied bad pub u w) (hI : I u.2.log) : Cpl (fun r r' => r.1 = r'.1 ∧ r.2.2.log.pub = pub)
      (lawWith (under h (carry code S)) p u) (lawWith (hushed g bad code' S) p w) := by
  induction p generalizing I u w with
  | ret a => exact Coupled.pure ⟨rfl, t.pub⟩
  | draw l k ih => exact Cpl.draw l fun b hb => ih b (hp b hb) t hI
  | ask x k ih =>
    cases x with
    | oracle y =>
      simp only [lawWith, under, carry, lawWith_map, lawWith_call, H.oracle, PMF.pure_map, PMF.pure_bind, hushed, direct]
      exact ih _ (hp _) t hI
    | net y =>
      simp only [lawWith, under, carry, lawWith_map, lawWith_call, H.ideal, PMF.pure_map, PMF.pure_bind, hushed]
      exact ih _ (hp _) t hI
    | round x =>
      obtain ⟨I', hx, hp⟩ := hp
      refine (round_eq H x (fun i hi => (t.kept i).2 (good i hi)) ▸ opens_cpl g same hx t hI :).bind fun r r' e => ?_
      have := ih r.1 (hp r.1) e.2.1 e.2.2
      rwa [e.1] at this ⊢
end Relay

variable (G : Table₄ Γ) (bad : Party Γ.ρ → Prop) (J : Job Γ)
/-- The host of the coordinator over the board. -/
abbrev calm := under (hushed G bad ((scheme₃ Γ).step · 0) J.S) marked
theorem calm_round (x s) : calm G bad J (.round x) s = upper G bad J.S (.round x) s := rfl
theorem calm_boarded : under (calm G bad J) (boarded (step := step₂)) = under (upper G bad J.S) boarded := by
  funext x s
  rcases x with (_ | _) | _ | _ <;> rfl
variable {G bad}
def hall (kept : Party Γ.ρ → Kept) (z : Ideal Γ) : Hall (step := step₂) G.two J (calm G bad J) (Own × Ideal Γ) :=
  let D := hall₃ (G := G) (bad := bad) J kept z; ⟨D.st, D.I, D.L, D.z, D.tabled, D.still⟩
variable {J} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {z : Ideal Γ} {i₀ : Party Γ.ρ} {u : ℕ → Party Γ.ρ → Coin}
variable (G J K u) in
/-- The coins of member `i`, from the stored shares and the pads. -/
def padded (i : Party Γ.ρ) : ℕ → Coin := coinOf G.two 0 J.id J.S J.B.size (pairOf K i) i u
/-- The first round: each member takes its shares, draws and commits. -/
theorem round_stored (full : J.B.blocks ≠ 0) (ls : Γ.Δ.listed J.S J.B.row) {m} {st : Party Γ.ρ → State₂ Γ × Kept}
    (hW : ∀ i ∈ J.S, Run.Start J k d K i (st i).1 ∧ (st i).1.1.2.1.pools J.id = none) (hc : z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) :
    Cpl (fun r a => (∀ i, ∀ o ∈ r.2.1.1 i, Bare o → r.2.1.2) ∧ ∀ i : J.S, ∃ y, r.1 i = some y ∧
        Entered G.two J k d K (padded G J K u i) i (rooted (a i)) y (r.2.2.1 i).1 ((r.2.2.1 i).2.1 J.id = J.B.shape ∧
          (r.2.2.1 i).2.2 J.id = some (a i).2.1 ∧ a i ∈ (draws₃ G J d (padded G J K u i) i).support))
      (calm G bad J (.round (.inr (.pool1 J.id J.S J.B))) (m, st, z)) (pi fun i : J.S => draws₃ G J d (padded G J K u i) i) := by
  rw [calm_round, upper_round, direct_round₃ _ _ _ _ _ _ fun _ _ _ e => by cases e; exact full]
  refine Cpl.map_left (Cpl.imp (stepBy_cpl (S := J.S) (Z := Ideal Γ) _
    (fun i s z => Run.Start J k d K i s.1 ∧ s.1.1.2.1.pools J.id = none ∧ ∃ tk, z.coins J.id = some ⟨J.S, J.B, i₀, 0, tk, some u⟩ ∧ i.1 ∉ tk)
    (fun i a y s _ => Entered G.two J k d K (padded G J K u i) i (rooted a) y.1 s.1
      (s.2.1 J.id = J.B.shape ∧ s.2.2 J.id = some a.2.1 ∧ a ∈ (draws₃ G J d (padded G J K u i) i).support)) (fun _ => True)
    (fun i z z' => ∀ tk u, z.coins J.id = some ⟨J.S, J.B, i₀, 0, tk, u⟩ → z'.coins J.id = some ⟨J.S, J.B, i₀, 0, insert i.1 tk, u⟩)
    ?_ ?_ trivial fun i => ⟨(hW i i.2).1, (hW i i.2).2, ∅, hc, notMem_empty _⟩) fun r a e =>
      ⟨fun i o m b => .inr ⟨i, o, m, b⟩, fun i => let ⟨y, e, h⟩ := e.1 i; ⟨y.1, congrArg (Option.map (·.1)) e, h⟩⟩)
  · rintro i s z - ⟨h, new, tk, hc, hi⟩
    rw [move_one₃ hc i.2 ls hi new h.key, h.pair]
    refine (PMF.pure_bind ..).symm ▸ Cpl.graph _ _ fun a ha => ⟨h.entered _ _ fun fits => ⟨update_self .., ?_, ha⟩, trivial, fun _ _ e => ?_⟩
    · exact (congrFun (if_pos fits) _).trans (update_self ..)
    · cases hc.symm.trans e; exact update_self ..
  · rintro i j s z z' ne coins
    exact ⟨fun ⟨h, new, tk, hc, hi⟩ => ⟨h, new, _, coins _ _ hc, by simp [hi, show j.1 ≠ i.1 from fun e => ne (Subtype.ext e.symm)]⟩,
      fun _ _ => id⟩
/-- **The run at a table**, from coins that are stored with shares of the values `x`. -/
theorem lead_stored (complete : Complete) (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (tame : Γ.R.Tame) (sup : ∀ y, G y ∈ (laws₃ y).support)
    (size : #J.S = (Γ.row J.B.row).T') (full : J.B.blocks ≠ 0) (ls : Γ.Δ.listed J.S J.B.row) {x} (hx : x ∈ (each J.B.size fun _ => (Γ.row J.B.row).values).support) (sum : ∀ n, ∑ i ∈ J.S, u n.val i = x n)
    (hc : z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) (last) :
    Cpl (fun r o => (r.2.1.2 ∧ ¬ Works G.three) ∨ r.1 = o) (lawWith (calm G bad J) (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run
      ((fun _ => none, False), fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), z))
      ((pi fun i : J.S => draws₃ G J d (padded G J K u i) i).bind fun a => afterDraws J k d G.two 0 x fun i => rooted (a i)) := by
  have hs : Trusts (Γ := Γ) step₂ (∑ i ∈ J.S, (0 : Party Γ.ρ → Score) i = 0) := .inl ⟨rfl, sum_const_zero⟩
  rw [lead₂_eq]
  refine lead_sign (d := d) (K := K) (hall J (fun _ => (0, fun _ => none)) z) hs ⟨rfl, fun _ _ => rfl, nofun⟩ (fun _ => by rfl) ?_
  rintro _ ⟨m, st, z'⟩ ⟨e, -⟩ hst
  obtain rfl : z = z' := e.symm
  have make : ∃ m', lawWith (calm G bad J) (act (𝒮 := pooled step₂) (.net (.make J.id J.S J.B last 0))).run (m, st, z) =
      .pure (some (), m', st, z) := by
    refine ⟨(m.1, m.2 ∨ ∃ i, ∃ o ∈ m.1 i, Bare o), ?_⟩
    change PMF.bind (PMF.map _ (PMF.bind (PMF.pure _) _)) _ = _
    erw [PMF.pure_bind, PMF.pure_map, PMF.pure_bind]; rfl
  obtain ⟨m, make⟩ := make
  rw [run_bind, lawWith_seq, make, PMF.pure_bind, Option.elim_some]
  refine round_cpl (round_stored full ls hst hc) ?_ ?_
  · rintro r s a i ⟨-, h⟩ no
    obtain ⟨y, e, h⟩ := h i
    rw [afterDraws_refused (a := fun i => rooted (a i)) h (e ▸ no)]
    exact Coupled.pure (.inr rfl)
  rintro r ⟨m, st, z⟩ a lines ⟨flag, h⟩ said
  refine lead_summed (hall J (fun i => (st i).2) z) hs (E := 0) (by simp) (coins := padded G J K u)
    (fun n => (sum_coinOf n.2).trans (by rw [sum])) ⟨rfl, fun _ _ => rfl, flag⟩ (sound_values hx) h said (fun _ _ _ _ _ => PMF.pure_map ..) ?_
  rintro bound ⟨⟨os, f⟩, st', _⟩ p P ⟨rfl, kept, flag⟩ ok has
  rw [Job.blocks₂, lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range', calm_boarded]
  refine Cpl.map_left ((bench complete sized tame sup ok).blocks row (sized _) size J.B.blocks (by omega)
    ⟨_, ⟨os, rfl, fun i => ⟨.inr rfl, flag i⟩⟩, fun i hi => ?_, fun i hi => (has ⟨i, hi⟩).1⟩)
  obtain ⟨-, held, own, coin⟩ := has ⟨i, hi⟩
  obtain ⟨s, m, ha⟩ := bound ⟨i, hi⟩
  rw [own, coin]
  exact ⟨held, keeps_of (i := ⟨i, hi⟩) ((congrArg (·.1 J.id) (kept i hi)).trans s) ((congrArg (·.2 J.id) (kept i hi)).trans m) ha⟩

end Glaze.Game.OnEngine.Stored
