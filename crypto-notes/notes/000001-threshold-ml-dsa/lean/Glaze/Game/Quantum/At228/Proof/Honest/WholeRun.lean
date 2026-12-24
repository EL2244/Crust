import Glaze.Game.Quantum.At228.Proof.Honest.WholeDesk
import Glaze.Game.Proof.Honest.WholeRun
/-! # The honest run over the argument: the distribution at a table -/
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Cpl Draw Entered Listed Sound Start Trusts afterDraws afterDraws_refused coinOf cpl_each₃ each_early ideal_take lawWith_serve' lead_lined lead_sign lead₂_eq leafAt leaves lineOf move_join numbered pairOf planAt planAt_entry round_cpl round_skip run_bind seated sharesOf sound_values step stepBy stepBy_cpl tail turnAt)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (draw graph imp map_left map_right of_left)
end Glaze.Game.At228.Run.Cpl
namespace Glaze.Game.At228.Run.Job
export Glaze.Game.Run.Job (blocks₂)
end Glaze.Game.At228.Run.Job
noncomputable section
namespace Glaze.Game.At228.Run
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {G : Table₄ Γ} {bad : Party Γ.ρ → Prop} (J : Job Γ) {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32}
  {last : Party Γ.ρ} {z : Ideal Γ} {os : Openings Γ}

/-- What a member draws in the first step of a pool: entries, commitment, secret and check secret. -/
abbrev Draw₃ := (Fin (J.B * Γ.ρ.K) → Listed) × Made × B32 × B32
instance : Nonempty (Draw₃ J) := ⟨fun _ => (⟨0, 0, 0, 0⟩, 0), ⟨0, fun _ => (⟨0, 0, 0, 0⟩, 0), fun _ => none, 0, .leaf 0⟩, 0, 0⟩
variable {J}
def rooted (a : Draw₃ J) : Draw J := (a.1, a.2.1.tree.top, a.2.2)
variable (G J k d K last)
def draws₃ (coins : ℕ → Coin) (i : Party Γ.ρ) : PMF (Draw₃ J) := (each _ fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d J.S i))).bind fun e =>
  (fixed G.three (commitPool J.id i J.B (leafAt coins e))).bind fun m => (Common.unif B32).bind fun s =>
    (Common.unif B32).map fun s' => (e, m, s, s')
def coinsAt (x : Fin (J.B * Γ.ρ.K) → Coin) (i : Party Γ.ρ) : ℕ → Coin :=
  coinOf G.two 0 J.id J.S (J.B * Γ.ρ.K) (pairOf K i) i (sharesOf J last x)
/-- The result of a pool with no parties, where each root is the top of a commitment. -/
def poolAt₃ : PMF (Option Sig) := (each _ fun _ => Γ.ρ.values).bind fun x =>
  (pi fun i : J.S => draws₃ G J d (coinsAt G J K last x i) i).bind fun a => afterDraws J k d G.two 0 x fun i => rooted (a i)
variable {G J k d K last}
theorem move_one₃ {i s tk sh} (hc : z.coins J.id = some ⟨J.S, J.B, last, 0, tk, sh⟩) (hi : i ∈ J.S) (ls : Γ.Δ.listed J.S) (new : i ∉ tk)
    (fresh : s.1.1.2.1.pools J.id = none) (key : s.1.1.2.2.key = d.heldBy i) : move₃ G bad os (.inr (.pool1 J.id J.S J.B)) i s z =
    (sh.elim (Coins.deal ⟨J.S, J.B, last, 0, tk, sh⟩) pure).bind fun u =>
      let coins := coinOf G.two 0 J.id J.S (J.B * Γ.ρ.K) s.1.1.2.2.pair i u
      (draws₃ G J d coins i).map fun a => ((((seated G.two J coins i s.1 (rooted a)).1, none), (seated G.two J coins i s.1 (rooted a)).2,
        update s.2.1 J.id J.B, if ∀ n, (a.1 n).1.Fits then update s.2.2 J.id (some a.2.1) else s.2.2),
        { z with coins := update z.coins J.id (some ⟨J.S, J.B, last, 0, insert i tk, some u⟩) }) := by
  rw [move₃, move_join (.inl ⟨rfl, trivial⟩) (L := low₃ G bad os)
    ((low₃_take ..).trans ((congrArg _ (ideal_take hc hi new)).trans (PMF.map_comp ..))) hi ls fresh key, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [draws₃, PMF.map_bind, coinOf, Pi.zero_apply, ← Prod.zero_eq_mk, add_zero, reduceCtorEq, if_false]
  refine congrArg _ (funext fun e => ?_)
  split_ifs with fits
  · simp only [low₃_commit, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, if_pos fits, update_self]
    rfl
  · simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, seated, rooted, if_neg fits]
    simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
/-- The first round: the coins are dealt, and then each member draws and commits. -/
theorem round_one₃ (full : J.B ≠ 0) (hl : last ∈ J.S) (ls : Γ.Δ.listed J.S) {m} {st : Party Γ.ρ → State₂ Γ × Kept}
    (hW : ∀ i ∈ J.S, Start J k d K i (st i).1 ∧ (st i).1.1.2.1.pools J.id = none) (hc : z.coins J.id = some ⟨J.S, J.B, last, 0, ∅, none⟩) :
    Cpl (fun r a => (∀ i, ∀ o ∈ r.2.1.1 i, Bare o → r.2.1.2) ∧ (∀ n, Sound (a.1 n)) ∧ ∀ i : J.S, ∃ y, r.1 i = some y ∧
        Entered G.two J k d K (coinsAt G J K last a.1 i) i (rooted (a.2 i)) y (r.2.2.1 i).1 ((r.2.2.1 i).2.1 J.id = J.B ∧
          (r.2.2.1 i).2.2 J.id = some (a.2 i).2.1 ∧ a.2 i ∈ (draws₃ G J d (coinsAt G J K last a.1 i) i).support))
      (upper G bad J.S (.round (.inr (.pool1 J.id J.S J.B))) (m, st, z))
      ((each _ fun _ => Γ.ρ.values).bind fun x => (pi fun i : J.S => draws₃ G J d (coinsAt G J K last x i) i).map (x, ·)) := by
  rw [upper_round, direct_round₃ _ _ _ _ _ _ fun _ _ e => full (by injection e with e; injection e)]
  refine Cpl.map_left ?_
  rw [each_early (stepBy _ J.S) (each _ fun _ => Γ.ρ.values)
    (fun x => (st, { z with coins := update z.coins J.id (some ⟨J.S, J.B, last, 0, ∅, some (sharesOf J last x)⟩) })) _ none (· ∈ J.S) ⟨last, hl⟩
    (fun i hi => ?_) fun i hi _ => if_neg hi]
  · refine Cpl.draw _ fun x hx => Cpl.map_right (Cpl.imp (stepBy_cpl (S := J.S) (Z := Ideal Γ) _
      (fun i s z => Start J k d K i s.1 ∧ s.1.1.2.1.pools J.id = none ∧
        ∃ tk, z.coins J.id = some ⟨J.S, J.B, last, 0, tk, some (sharesOf J last x)⟩ ∧ i.1 ∉ tk)
      (fun i a y s _ => Entered G.two J k d K (coinsAt G J K last x i) i (rooted a) y.1 s.1
        (s.2.1 J.id = J.B ∧ s.2.2 J.id = some a.2.1 ∧ a ∈ (draws₃ G J d (coinsAt G J K last x i) i).support)) (fun _ => True)
      (fun i z z' => ∀ tk u, z.coins J.id = some ⟨J.S, J.B, last, 0, tk, u⟩ → z'.coins J.id = some ⟨J.S, J.B, last, 0, insert i.1 tk, u⟩)
      ?_ ?_ trivial fun i => ⟨(hW i i.2).1, (hW i i.2).2, ∅, by simp, notMem_empty _⟩) fun r a e =>
        ⟨fun i o m b => .inr ⟨i, o, m, b⟩, sound_values hx, fun i => let ⟨y, e, h⟩ := e.1 i; ⟨y.1, congrArg (Option.map (·.1)) e, h⟩⟩)
    · rintro i s z - ⟨h, new, tk, hc, hi⟩
      rw [move_one₃ hc i.2 ls hi new h.key, h.pair]
      refine (PMF.pure_bind ..).symm ▸ Cpl.graph _ _ fun a ha => ⟨h.entered _ _ fun fits => ⟨update_self .., ?_, ha⟩, trivial, fun _ _ e => ?_⟩
      · exact (congrFun (if_pos fits) _).trans (update_self ..)
      · cases hc.symm.trans e; exact update_self ..
    · rintro i j s z z' ne coins
      exact ⟨fun ⟨h, new, tk, hc, hi⟩ => ⟨h, new, _, coins _ _ hc, by simp [hi, show j.1 ≠ i.1 from fun e => ne (Subtype.ext e.symm)]⟩,
        fun _ _ => id⟩
  · simp only [stepBy, if_pos hi]
    rw [move_one₃ hc hi ls (notMem_empty _) (hW i hi).2 (hW i hi).1.key, ← PMF.map_bind]
    refine congrArg _ ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => ?_)))
    rw [move_one₃ (update_self ..) hi ls (notMem_empty _) (hW i hi).2 (hW i hi).1.key]
    simp only [update_idem]
    rfl
theorem keeps_of {i : J.S} {coins : Party Γ.ρ → ℕ → Coin} {a : J.S → Draw₃ J} {kp : Kept} (size : kp.1 J.id = J.B) (made : kp.2 J.id = some (a i).2.1)
    (ha : a i ∈ (draws₃ G J d (coins i) i).support) :
    Keeps G J (planAt G.two J k d K coins fun i => rooted (a i)) i (a i).2.1.tree.top (coins i) kp := by
  obtain ⟨e, he, h⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨m, hm, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain rfl : e = (a i).1 := congrArg (·.1) h
  obtain rfl : m = (a i).2.1 := congrArg (·.2.1) h
  have shape (n) (hn : n < J.B * Γ.ρ.K) : (leafAt (coins i) (a i).1 n).1.κ = Γ.Δ.shape (Γ.Δ.rest d J.S i) := by
    rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at he
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 (he ⟨n, hn⟩ (mem_univ _)))
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    simp only [leafAt, leaves, numbered, dif_pos hn, (PMF.mem_support_pure_iff ..).1 he, Option.map_some, Option.getD_some]
  refine ⟨size, _, _, made, hm, rfl, fun n hn => ⟨?_, (shape n hn).trans (shape 0 (by omega)).symm⟩⟩
  rw [leafAt, leaves]
  erw [planAt_entry (a := fun i => rooted (a i)) i hn]
  rfl
/-- A pool with no block is refused. -/
theorem round_empty {S id m W} : ∀ r ∈ (upper G bad J.S (.round (.inr (.pool1 id S 0))) (m, W)).support, ∀ i, (r.1 i).bind lineOf = none := by
  rw [upper_round]
  intro r hr i
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ((cpl_each₃ _ (fun _ (_ : Unit) => PMF.pure ((), ())) (fun _ _ _ => True)
    (fun _ (y : Option (Said₂ Γ × Option Opening)) _ => (y.map (·.1)).bind lineOf = none) (fun i w _ _ => ?_) (t := ()) trivial).support m).elim
    fun _ h => h.1 i
  unfold turnAt
  split_ifs
  · refine Cpl.map_left (Cpl.of_left fun a ha _ => ⟨?_, trivial⟩)
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    change a ∈ (lawWith _ (ite ..) _).support at ha
    rw [if_pos (by rfl)] at ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]
    rfl
  · exact Coupled.pure ⟨rfl, trivial⟩
/-- **The run at a table.** -/
theorem lead₃_cpl (complete : Complete) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (sup : ∀ y, G y ∈ (laws₃ y).support) (size : #J.S = Γ.ρ.T)
    (few : J.B * Γ.ρ.K < 2 ^ 16) (ls : Γ.Δ.listed J.S) (hl : last ∈ J.S) (good : ¬ bad last) :
    Cpl (fun r o => (r.2.1.2 ∧ ¬ Works G.three) ∨ r.1 = o) (lawWith (upper G bad J.S) (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run
      ((fun _ => none, False), fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {})) (poolAt₃ G J k d K last) := by
  have hs : Trusts (Γ := Γ) step₂ (∑ i ∈ J.S, (0 : Party Γ.ρ → Score) i = 0) := .inl ⟨rfl, sum_const_zero⟩
  rw [lead₂_eq]
  refine lead_sign (d := d) (K := K) (hall₃ J (fun _ => (0, fun _ => none)) {}) hs ⟨rfl, fun _ _ => rfl, nofun⟩ (fun _ => by rfl) ?_
  rintro _ ⟨m, st, _⟩ ⟨rfl, -⟩ hst
  have make : ∃ m', lawWith (upper G bad J.S) (act (𝒮 := pooled step₂) (.net (.make J.id J.S J.B last 0))).run (m, st, {}) =
      .pure (some (), m', st, { coins := update (fun _ => none) J.id (some ⟨J.S, J.B, last, 0, ∅, none⟩) }) := by
    refine ⟨(m.1, m.2 ∨ ∃ i, ∃ o ∈ m.1 i, Bare o), ?_⟩
    change PMF.bind (PMF.map _ (PMF.bind (PMF.map _ (PMF.bind (ideal₂ ..) PMF.pure)) _)) _ = _
    simp only [ideal₂, size, few, hl, good, not_false_eq_true, and_self, if_true, PMF.bind_pure]
    erw [PMF.pure_map, PMF.pure_bind, PMF.pure_map, PMF.pure_bind]; rfl
  obtain ⟨m, make⟩ := make
  rw [run_bind, lawWith_seq, make, PMF.pure_bind, Option.elim_some]
  by_cases empty : J.B = 0
  · have nil (t : Fin J.B → Block Γ (Option (Option Sig))) : List.ofFn t = [] := List.ofFn_eq_nil_iff.2 empty
    simp only [poolAt₃, afterDraws, tail, nil, List.findSome?_nil, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const, ite_self]
    exact round_skip (Cpl.of_left (Rel := fun r _ => ∀ i, (r.1 i).bind lineOf = none) fun r hr _ => round_empty r (empty ▸ hr))
      (fun _ _ _ _ _ => Coupled.pure (.inr rfl)) fun r _ _ h yes => nomatch (h last).symm.trans (yes ⟨last, hl⟩)
  have law : poolAt₃ G J k d K last = ((each _ fun _ => Γ.ρ.values).bind fun x =>
      (pi fun i : J.S => draws₃ G J d (coinsAt G J K last x i) i).map (x, ·)).bind
      fun a => afterDraws J k d G.two 0 a.1 fun i => rooted (a.2 i) := by simp only [poolAt₃, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [law]
  refine round_cpl (round_one₃ empty hl ls hst (by simp)) ?_ ?_
  · rintro r s ⟨x, a⟩ i ⟨-, -, h⟩ no
    obtain ⟨y, e, h⟩ := h i
    rw [afterDraws_refused (a := fun i => rooted (a i)) h (e ▸ no)]
    exact Coupled.pure (.inr rfl)
  rintro r ⟨m, st, z⟩ ⟨x, a⟩ lines ⟨flag, sound, h⟩ said
  refine lead_lined (hall₃ J (fun i => (st i).2) z) hs (E := 0) (by simp) rfl hl ⟨rfl, fun _ _ => rfl, flag⟩ sound h said
    (fun _ _ _ _ _ => PMF.pure_map ..) ?_
  rintro bound ⟨⟨os, f⟩, st', _⟩ p P ⟨rfl, kept, flag⟩ ok has
  rw [Job.blocks₂, lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range']
  refine Cpl.map_left ((bench complete row tame sup ok).blocks row size J.B (by omega)
    ⟨_, ⟨os, rfl, fun i => ⟨.inr rfl, flag i⟩⟩, fun i hi => ?_, fun i hi => (has ⟨i, hi⟩).1⟩)
  obtain ⟨-, held, own, coin⟩ := has ⟨i, hi⟩
  obtain ⟨s, m, ha⟩ := bound ⟨i, hi⟩
  rw [own, coin]
  exact ⟨held, keeps_of (i := ⟨i, hi⟩) ((congrArg (·.1 J.id) (kept i hi)).trans s) ((congrArg (·.2 J.id) (kept i hi)).trans m) ha⟩

end Glaze.Game.At228.Run
