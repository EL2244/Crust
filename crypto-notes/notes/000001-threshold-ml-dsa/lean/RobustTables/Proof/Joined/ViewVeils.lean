import RobustTables.Proof.Joined.ViewMasks
import RobustTables.Proof.Joined.ViewTrue
import RobustTools.Proof.AccountsHopVeils
/-! From true answers to simulated ones: the caller, the honest provers and the host of the hash run as one caller of the game on veils. -/
noncomputable section
namespace RobustTables.Groups
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Accounting (masked drawn)
open RobustTools.Proof.Account (truly veils_ok masked_corrupt masked_fit)
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Account
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q σ τ α : Type} {R : Q → Type}
  (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (g : (x : Q) → σ → PMF (R x × σ)) (w : G.Masks)

/-- All steps but the answers, which are calls of the game on veils. -/
def joined : (x : Q ⊕ Act G) → Log G × σ → Prog G.veils.Call (fun _ => G.veils.Vals) (Two R Act.Ans x × Log G × σ)
  | .inl z, u => (fun r => (r.1, u.1, r.2)) <$> sample (g z u.2)
  | .inr (.prove j st S h), u => (fun r => (r.1, proved u.1 j st S h r.1, r.2)) <$>
      sample (lawWith g (prove S hash (masked w j st (spread S) j (h j)) st) u.2)
  | .inr (.answer j sm l y), u => (fun m => (m, answered u.1 j sm l y m, u.2)) <$> call ⟨j, sm, l, y w⟩

variable (v : (x : G.veils.Call) → τ → PMF (G.veils.Vals × τ)) (φ : α × (Log G × σ) × τ → ℝ≥0∞)
/-- The mean of a test over a run under a host `v` of the answers. -/
def runs (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L : Log G) (s : σ) (V : τ) : ℝ≥0∞ :=
  mean (lawWith (under v (joined hash g w)) A ((L, s), V)) φ
theorem runs_ret (a : α) (L s V) : runs hash g w v φ (.ret a) L s V = φ (a, (L, s), V) := mean_pure _ _
theorem runs_draw {β : Type} (p : PMF β) (k : β → Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L s V) :
    runs hash g w v φ (.draw p k) L s V = mean p fun b => runs hash g w v φ (k b) L s V := mean_bind _ _ _
theorem runs_ask (x) (k : Two R Act.Ans x → Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L s V) : runs hash g w v φ (.ask x k) L s V =
    mean (lawWith v (joined hash g w x (L, s)) V) fun r => runs hash g w v φ (k r.1.1) r.1.2.1 r.1.2.2 r.2 :=
  (mean_bind _ _ _).trans (mean_map _ _ _)
theorem runs_up (z : Q) (k : R z → Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L s V) : runs hash g w v φ (.ask (.inl z) k) L s V =
    mean (g z s) fun r => runs hash g w v φ (k r.1) L r.2 V := by
  rw [runs_ask, joined, mean_lawWith_map, mean_lawWith_sample]
theorem runs_prove (j st S h) (k : Option G.Talk → Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L s V) :
    runs hash g w v φ (.ask (.inr (.prove j st S h)) k) L s V =
      mean (lawWith g (prove S hash (masked w j st (spread S) j (h j)) st) s) fun r =>
        runs hash g w v φ (k r.1) (proved L j st S h r.1) r.2 V := by
  rw [runs_ask, joined, mean_lawWith_map, mean_lawWith_sample]
theorem runs_answer (j sm l y) (k : G.veils.Vals → Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L s V) :
    runs hash g w v φ (.ask (.inr (.answer j sm l y)) k) L s V =
      mean (v ⟨j, sm, l, y w⟩ V) fun r => runs hash g w v φ (k r.1) (answered L j sm l y r.1) s r.2 := by
  rw [runs_ask, joined, mean_lawWith_map, lawWith_call]

/-- With true answers this run is the run of the honest steps. -/
theorem runs_real (ω : G.veils.Table) (F : α → ℝ≥0∞) (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L : Log G) (s : σ) :
    runs hash g w (truly ω) (fun r => F r.1) A L s () =
      mean (lawWith g (A.via (real hash w ω)) s) fun r => F r.1 := by
  induction A generalizing L s with
  | ret a => exact (runs_ret ..).trans (mean_pure (a, s) fun r => F r.1).symm
  | draw p k ih => exact (runs_draw ..).trans ((mean_congr _ fun b _ => ih b L s).trans (mean_bind _ _ _).symm)
  | ask x k ih =>
    rw [Prog.via, ← Prog.bind_eq, mean_lawWith_seq]
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [runs_up, real, lawWith_call]; exact mean_congr _ fun r _ => ih ..
    · rw [runs_prove, real]; exact mean_congr _ fun r _ => ih ..
    · rw [runs_answer, real, mean_lawWith_pure]; exact (mean_pure _ _).trans (ih ..)

/-- Each message in the log is on a statement of degree two, with hands that fit, and has `Δ(j) = 0`. -/
def Good (L : Log G) : Prop := ∀ j st S h t, L.proved j st = some (S, h, some t) → Straight (spread S) ∧
  ∀ c, Fit (G.pts c) (G.forms c) Set.univ f (h · c) ∧ delta S t c (masked w j st (spread S) j (h j) c) = 0
/-- The log of the game on veils follows the log of the accounts. -/
structure Tied (L : Log G) (V : G.veils.Log) : Prop where
  said : V.said = L.said
  first : ∀ j sm, V.first j sm = (L.first j sm).map (· w)
  fair : ¬ V.foul
  good : Good w L

variable {w}
theorem Good.proved (hT : JoinedTrue) (ok : G.Fine) {L : Log G} (k : Good w L) {j st S h} (fair : ¬ L.Fouls (.prove j st S h)) {s : σ}
    {r : Option G.Talk × σ} (hr : r ∈ (lawWith g (prove S hash (masked w j st (spread S) j (h j)) st) s).support) :
    Good w (proved L j st S h r.1) := fun j' st' S' h' t e => by
  simp only [Log.Fouls, not_or, not_not] at fair
  by_cases a : j' = j
  · subst a
    by_cases b : st' = st
    · subst b
      simp only [Account.proved, update_self, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      obtain ⟨l, p, z⟩ := prove_honest hr e
      exact ⟨fair.2.2.2.1, fun c => ⟨(fair.2.2.2.2.2.2 c).2.1, hT _ S t _ ok.1 fair.2.2.1 l p z c⟩⟩
    · exact k _ _ _ _ _ (by simpa [Account.proved, b] using e)
  · exact k _ _ _ _ _ (by simpa [Account.proved, a] using e)

/-- An answer that keeps the promises on accounts keeps those on veils, and its values on `C` read no hidden mask. -/
theorem Tied.keeps (hA : DeltaAffine) (hL : AffineLies) (ok : G.Fine) {L : Log G} {V : G.veils.Log} (k : Tied w L V) {j sm l y}
    (fair : ¬ L.Fouls (.answer j sm l y)) : ¬ V.Fouls ⟨j, sm, l, y w⟩ ∧ ∀ l' ∈ G.corrupt, y w l' = y 0 l' := by
  simp only [Log.Fouls, not_or] at fair
  obtain ⟨hl, one, fair⟩ := fair
  have first : ¬ ∃ y', V.first j sm = some y' ∧ y' ≠ y w := by
    rintro ⟨y', e, ne⟩
    rw [k.first] at e
    obtain ⟨y₀, e₀, rfl⟩ := Option.map_eq_some_iff.1 e
    exact one ⟨y₀, e₀, fun c => ne (c ▸ rfl)⟩
  split_ifs at fair with c
  · simp only [not_exists, not_or, not_not, not_and] at fair
    exact ⟨not_or.2 ⟨hl, not_or.2 ⟨first, not_or.2 ⟨fun ⟨c', n⟩ => n ((fair w).1 c'), fun n => n.1 c⟩⟩⟩, (fair w).2⟩
  · obtain ⟨st, S, h, t, e, z, hz, hy⟩ := not_not.1 fair
    obtain ⟨straight, good⟩ := k.good _ _ _ _ _ e
    refine ⟨not_or.2 ⟨hl, not_or.2 ⟨first, not_or.2 ⟨fun ⟨c', n⟩ => n ?_, fun n => n.2 (funext fun c' => ?_)⟩⟩⟩, fun l' hl' => funext fun c' => ?_⟩
    · simp only [hy]
      exact (hL _ _ _ _ _ _ _ _ _ _ (hA _ S t c' ok.1 straight) (masked_fit ok w j st (spread S) (good c').1)).add (.of_shares (hz c'))
    · obtain ⟨p, -, h2, h3⟩ := hz c'
      show y w j c' = 0
      rw [hy, (good c').2, zero_add]
      exact (h3 j trivial).symm.trans h2
    · rw [hy, hy, masked_corrupt ok w j st (spread S) hl', masked_corrupt ok 0 j st (spread S) hl']

theorem veils_run (hA : DeltaAffine) (hL : AffineLies) (hT : JoinedTrue) (ok : G.Fine) {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1)
    (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α) {L : Log G} {V : G.veils.Log} (k : Tied w L V) (s : σ) :
    runs hash g w Veiling.ideal (fun r => if r.2.2.foul then 1 else F r.1) A L s V ≤ val g F (mid hash w) A L s := by
  have le (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α) (L : Log G) (s : σ) (V : G.veils.Log) :
      runs hash g w Veiling.ideal (fun r => if r.2.2.foul then 1 else F r.1) A L s V ≤ 1 :=
    mean_le_one _ fun r => by split_ifs; exacts [le_rfl, hF _]
  induction A generalizing L V s with
  | ret a =>
    rw [runs_ret, val_ret, if_neg k.fair, score]
    split_ifs; exacts [hF _, le_rfl]
  | draw p A ih => rw [runs_draw, val_draw]; exact mean_mono _ fun b _ => ih b k s
  | ask x A ih =>
    rcases x with z | ⟨j, st, S, h⟩ | ⟨j, sm, l, y⟩
    · rw [runs_up, val_mid_up]; exact mean_mono _ fun r _ => ih _ k _
    · rw [runs_prove, val_mid_prove]
      refine mean_mono _ fun r hr => ?_
      by_cases bad : L.Fouls (.prove j st S h)
      · exact (le ..).trans (val_mid_foul hash g w _ (proved_foul.2 (.inr bad)) _).ge
      · exact ih _ (L := proved L j st S h r.1) ⟨k.said, k.first, k.fair, k.good.proved hash g hT ok bad hr⟩ _
    · rw [runs_answer, val_mid_answer, Veiling.ideal, mean_map]
      refine mean_mono _ fun u _ => ?_
      by_cases bad : L.Fouls (.answer j sm l y)
      · exact (le ..).trans (val_mid_foul hash g w _ (answered_foul.2 (.inr bad)) _).ge
      · obtain ⟨fair, same⟩ := k.keeps hA hL ok bad
        have e : (fun l' : G.veils.corrupt => y w l') = fun l' : G.veils.corrupt => y 0 l' := funext fun l' => same l' l'.2
        dsimp only
        rw [k.said, e]
        refine ih _ (L := answered L j sm l y _) ⟨rfl, fun j' sm' => ?_, not_or.2 ⟨k.fair, fair⟩, k.good⟩ _
        by_cases a : j' = j
        · subst a
          by_cases b : sm' = sm
          · subst b; simp [answered]
          · simp [answered, b, k.first]
        · simp [answered, a, k.first]
end Account
open Account

theorem hopVeils_of (hV : Veils) (hA : DeltaAffine) (hL : AffineLies) (hT : JoinedTrue) : HopVeils := by
  intro H _ f G ok Q R E hash α A w F hF
  rw [law_val]
  simp only [Env.mean_law]
  rw [mean_comm]
  refine mean_mono _ fun s _ => ?_
  have := hV H f G.veils (veils_ok ok) _ (A.serve (joined hash E.answer w) (.start, s)) (fun r => F r.1) fun r => hF _
  rw [add_zero, mean_bind, mean_lawWith_serve] at this
  have first : Tied w (Log.start (G := G)) ⟨fun _ _ _ => none, fun _ _ => none, False⟩ :=
    ⟨rfl, fun _ _ => rfl, id, fun _ _ _ _ _ e => nomatch e⟩
  refine le_trans (le_of_eq (mean_congr _ fun ω _ => ?_)) (this.trans (veils_run hash E.answer hA hL hT ok hF A first s))
  rw [fixed_eq_lawWith, mean_map]
  exact (runs_real hash E.answer w ω F A .start s).symm.trans
    (mean_lawWith_serve (truly ω) (joined hash E.answer w) A (.start, s) () fun r => F r.1.1).symm
end RobustTables.Groups
