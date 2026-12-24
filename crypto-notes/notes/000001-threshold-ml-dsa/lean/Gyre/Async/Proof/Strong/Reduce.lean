import Gyre.Async.Proof.Keys.Reduce
import Gyre.Async.Proof.Strong.Log
import Gyre.Async.Proof.Strong.PadGameA
open Gyre.Async.Game Gyre.Async.Strong Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Strong (noted mark marker marked Forged ending)
open Common (mean ind mean_congr mean_const mean_unif_prod mean_comm ind_le_one)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (H : Bytes → Common.Out) (E : Env L) (𝒜 : Adv L)

def markFor (a : Foe L) (z : (Place (V L) → V L) × (Place (V L) → V L) × (MulCall (V L) → V L) ×
    (SaltName (V L) → Fin (2 ^ 256)) × (PadName L → V L)) : Game.Sim Forgery :=
  (fun r => mark E.p E.u H r.1.2 r.2 r.1.1) <$>
    (a.serve (E.p.answer E.u H z.1 z.2.1 z.2.2.1 (fun x => (z.2.2.2.1 x).val) z.2.2.2.2) rec0).serve noted []
theorem marker_eq (p : Game.Setup L) (u : Public) (hD : p.Dims) (S : Game.Inputs L) : marker p H S 𝒜 u =
    Coin.unif _ >>= fun x => Coin.unif _ >>= fun y => Coin.unif _ >>= fun v => Coin.unif _ >>= fun r => Coin.unif _ >>= fun w =>
      markFor H ⟨p, u, hD⟩ (𝒜 u) (inField sidOf (table S.1.1 x), inField sidOf (table S.1.1 y),
        inField (·.s) (table S.1.2.1 v), table S.1.2.2 r, table S.2 w) := rfl
theorem allowed_marked : Allowed marked := .inr ⟨fun g => decide (g.ct ≠ []), rfl⟩

theorem serve_noted {α σ : Type} (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) (q : Game.Sim α) : ∀ l s,
    (q.serve noted l).serve h s = q.serve (fun x (z : Sent × σ) => h x z.2 >>= fun r => pure (r.1, add x z.1, r.2)) (l, s) >>=
      fun r => pure ((r.1, r.2.1), r.2.2) := by
  induction q with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun l s => congrArg (Prog.coin n) (funext fun i => ih i l s)
  | ask x k ih =>
    intro l s
    show (noted x l >>= fun r => (k r.1).serve noted r.2).serve h s =
      ((h x s >>= fun r => pure (r.1, add x l, r.2)) >>= fun r => (k r.1).serve _ r.2) >>= _
    rw [noted_eq, bind_assoc, bind_assoc]
    show (h x s >>= fun r => ((k r.1).serve noted (add x l)).serve h r.2) = _
    refine congrArg _ (funext fun r => ?_)
    rw [ih, pure_bind]

def markPay {I : Idx L} (ω : Ω I) (f : Forgery) (z : Rec L × Sent × ISt) : ℝ≥0∞ :=
  ind ((mark E.p E.u ω.H z.1 z.2.1 f).ct ≠ [])
theorem pay_eq (g : Forgery) : ((pure (decide (g.ct ≠ [])) : Coin.P Bool) = pure true) = (g.ct ≠ []) :=
  propext ⟨fun h => of_decide_eq_true (Coin.Prog.ret.inj h), fun h => congrArg Coin.Prog.ret (decide_eq_true h)⟩
theorem prob_mark : ∃ (T₀ : Finset (ℕ × ℕ)) (K₀ C₀ : Finset ℕ), ∀ I : Idx L,
    I.H = H → T₀ ⊆ I.T → K₀ ⊆ I.K → C₀ ⊆ I.C →
    prob (worldRest E.u (marker E.p H I.inputs 𝒜 E.u) marked) (fun x => some (H x)) =
      mean (Common.unif (Ω I)) fun ω => worth (simL E ω) (markPay E ω) (𝒜 E.u) (rec0, [], ist0) := by
  obtain ⟨T₀, K₀, C₀, h⟩ := eager E.u H (markFor H E (𝒜 E.u)) allowed_marked fun {σ} h s => by
    refine ((sim_range₃ (H := H) E.p E.u (𝒜 E.u) rec0
      (fun x (z : Sent × σ) => h x z.2 >>= fun r => pure (r.1, add x z.1, r.2)) ([], s)).image fun q =>
        (q >>= fun r => (pure ((r.1, r.2.1), r.2.2) : Coin.P (((Forgery × Rec L) × Sent) × σ))) >>= fun r =>
          (pure (mark E.p E.u H r.1.1.2 r.1.2 r.1.1.1, r.2) : Coin.P (Forgery × σ))).subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    beta_reduce
    rw [← serve_noted]
    exact (serve_bind h _ (fun r : (Forgery × Rec L) × Sent => pure (mark E.p E.u H r.1.2 r.2 r.1.1)) s).symm
  refine ⟨T₀, K₀, C₀, fun I hH hT hK hC => ?_⟩
  subst hH
  rw [mean_omega, marker_eq (hD := E.dims)]
  simp only [worldRest_unif]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => mean_congr _ fun v _ => mean_congr _ fun r _ =>
    mean_congr _ fun w _ => (h I.T I.K I.C hT hK hC _).trans ((mean_const _ _).symm.trans (mean_congr _ fun z _ => ?_))
  unfold Eager.avg
  refine mean_congr _ fun t _ => mean_congr _ fun b _ => mean_congr _ fun o _ => ?_
  refine (worth_noted _ _ _ _ _ _).trans ((worth_served _ _ _
    (fun x m => plain_answer₃ E.p E.u _ _ _ _ _ m x) Fallback.blankOf _ _ _).trans ?_)
  unfold simL markPay
  simp only [marked, pay_eq]
  rw [plain_eq]
  rfl

def RealEnd {I : Idx L} (a : Foe L) (n : ℕ) (ω : Ω I) : Prop :=
  ∃ f, (realAt E ω a n).prog = .ret f ∧ Forged E.p E.u ω.H (E.c ω) (realAt E ω a n).st f
def SimMark {I : Idx L} (a : Foe L) (n : ℕ) (ω : Ω I) : Prop := ∃ f, (simLAt E ω a n).prog = .ret f ∧
  (mark E.p E.u ω.H (simLAt E ω a n).st.1 (simLAt E ω a n).st.2.1 f).ct ≠ []

theorem rest_le {q b : ℕ} (h𝒜 : Bounded 𝒜 q b) (c : ℝ≥0∞)
    (h : ∀ (I : Idx L) (a : Foe L), Base.Plain a → a.Calls (fun x => !(x matches .old (.act _))) q →
      a.Calls (· matches .old (.act _)) b → Enough E I a → Covers E I a →
        mass I (RealEnd E a (q + b)) ≤ mass I (SimMark E a (q + b)) + c) :
    ∀ᶠ S in Filter.atTop, prob (runRest H E (𝒜 E.u) S fun u c σ f => ending E.p u H c σ f) (fun _ => none) ≤
      prob (worldRest E.u (marker E.p H S 𝒜 E.u) marked) (fun x => some (H x)) + c := by
  obtain ⟨I₀, hI⟩ := long_real₃ E H (𝒜 E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := prob_mark H E 𝒜
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (fun u c σ f => ending E.p u H c σ f)
    (fun ω f σ => Forged E.p E.u ω.H (E.c ω) σ f) fun ω f σ T => prob_decide _ T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
  refine e1.trans_le (le_of_le_of_eq ?_ (congrArg (· + c) e2.symm))
  refine worth_le_of_pure _ _ _ _ _ (fun _ _ _ => ind_le_one _) (fun _ _ _ => ind_le_one _) _ _ _ c fun a' ha' => ?_
  obtain ⟨h1, h2⟩ := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left
    Finset.subset_union_left Finset.subset_union_left a' ha'
  have hq := ha'.calls (h𝒜 E.u).1
  have hb := ha'.calls (h𝒜 E.u).2
  refine (worth_real E ha'.plain hq hb _).trans_le ((h I a' ha'.plain hq hb h1 h2).trans_eq
    (congrArg (· + c) (mean_congr _ fun ω _ => ?_)))
  obtain ⟨out, e3, e4⟩ := worth_stage (simL E ω) (markPay E ω) (fun _ => rfl) a' (rec0, [], ist0) q b _ ha'.plain hq hb le_rfl
  refine (congrArg ind (propext ⟨fun ⟨out', e5, h⟩ => ?_, fun h => ⟨out, e3, h⟩⟩)).trans e4.symm
  obtain rfl : out = out' := Coin.Prog.ret.inj (e3.symm.trans e5)
  exact h

theorem reduce (p : Game.Setup L) (Ex : Game.Rho → Arith.Mat) {q b : ℕ} (hp : p.Ok) (h𝒜 : Bounded 𝒜 q b)
    (c : ENNReal) (hc : c ≠ ⊤)
    (h : ∀ (E : Env L) (I : Idx L) (a : Foe L), E.p = p → E.Fit → Base.Plain a → a.Calls (fun x => !(x matches .old (.act _))) q →
      a.Calls (· matches .old (.act _)) b → Enough E I a → Covers E I a →
        mass I (RealEnd E a (q + b)) ≤ mass I (SimMark E a (q + b)) + c) :
    ∀ᶠ S in Filter.atTop, Coin.Pr (undigested p H Ex 𝒜 S) ≤ Circuit.PrH H (do
      let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (marker p H S 𝒜) marked B) + c.toReal + unbound := by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Clash u.1 →
      prob (runRest H ⟨p, (u.1, u.2, Ex), hp.dims⟩ (𝒜 (u.1, u.2, Ex)) S fun u c σ f => ending p u H c σ f) (fun _ => none) ≤
        prob (worldRest (u.1, u.2, Ex) (marker p H S 𝒜 (u.1, u.2, Ex)) marked) (fun x => some (H x)) + c := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    exact (rest_le H ⟨p, (u.1, u.2, Ex), hp.dims⟩ 𝒜 h𝒜 c fun I a => h _ I a rfl ⟨hp, binds_of hB⟩).mono fun _ h _ => h
  refine all.mono fun S hS => ?_
  have e : prob (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (marker p H S 𝒜) marked B) (fun x => some (H x)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u =>
        prob (worldRest (u.1, u.2, Ex) (marker p H S 𝒜 (u.1, u.2, Ex)) marked) (fun x => some (H x)) := by
    rw [prob_unif, mean_unif_prod (α := Com)]
    exact mean_congr _ fun B _ => by rw [world_eq, prob_unif]
  have := over_public _ _ (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) c hc hS
  rw [← e, mean_unif_prod (α := Com)] at this
  rw [Pr_eq, undigested, run_eq (hD := hp.dims)]
  simp only [prob_unif]
  exact this
end Gyre.Async.Coupling.Strong
