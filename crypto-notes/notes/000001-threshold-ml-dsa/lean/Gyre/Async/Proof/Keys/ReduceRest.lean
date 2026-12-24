import Gyre.Async.Proof.Keys.Cover
import Gyre.Async.Proof.Keys.Eager
import Gyre.Async.Proof.Keys.Stage
import Gyre.Async.Proof.Signing.Reduce
import Gyre.Async.Proof.Signing.ReducePure
open Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
open Common (mean ind mean_congr mean_const mean_unif_prod mean_comm ind_le_one)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]
variable {H : Bytes → Common.Out}

theorem plain_steps₃ (κ i : ℕ) : ∀ n, Base.Plain (steps κ i n)
  | 0 => trivial
  | n + 1 => (plain_call _).bind fun _ => (plain_steps₃ κ i n).map _
variable (p : Game.Setup L) (u : Public) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
  (π : PadName L → V L) (m : Rec L)
attribute [local irreducible] Base.Plain steps Setup.own Setup.circuit Setup.kept mine in
theorem plain_before (x s pub st) : Base.Plain (p.before u H τ τ' υ π m x s pub st) := by
  unfold Setup.before
  split
  · dsimp only
    split
    · exact (plain_call _).bind fun _ => (plain_steps₃ ..).bind fun _ => plain_pure _
    · exact plain_pure _
  · refine plain_foldlM (fun m ⟨j, k⟩ => ?_) _ _
    dsimp only
    split
    · exact (plain_call _).bind fun _ => plain_pure _
    · exact plain_pure _
  · split
    · exact (plain_call _).bind fun _ => (plain_call _).bind fun _ => plain_pure _
    · exact plain_pure _
  · exact plain_pure _
attribute [local irreducible] Base.Plain steps Setup.move Setup.play Setup.before Setup.own in
theorem plain_ahead₃ (a : Act ℕ (V L)) : Base.Plain (p.ahead u H τ τ' υ ς π m a) := by
  have opt (o : Option (Game.Sim (Rec L))) (h : ∀ z ∈ o, Base.Plain z) : Base.Plain (o.getD (pure m)) := by
    cases o
    · exact plain_pure _
    · exact h _ rfl
  unfold Setup.ahead
  split
  · exact plain_pure _
  split
  · refine plain_foldlM (fun m r => ?_) _ _
    split
    · exact (plain_steps₃ ..).bind fun _ => plain_pure _
    · exact plain_pure _
  all_goals first
    | refine opt _ fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact plain_before ..
    | exact plain_pure _
theorem plain_answer₃ (x : Call₂ (V L)) : Base.Plain (p.answer u H τ τ' υ ς π x m) := by
  rcases x with (x | _ | x | a) | _ | _
  · exact plain_pure _
  · exact plain_pure _
  · exact (plain_call _).map _
  · exact (plain_ahead₃ ..).bind fun _ => plain_pure _
  · exact plain_pure _
  · exact plain_pure _

variable [Fintype L] (E : Env L) (a : Foe L)
variable (H)
abbrev Last (L : Type) [Field L] [Algebra Fq L] :=
  Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Forgery → Coin.P Bool
def runRest (S : Game.Inputs L) (last : Last L) : Coin.P Bool := do
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := E.p.game E.u H τ υ π
  let (f, σ) ← a.serve (fun x σ => pure (E.p.reply H τ υ ς (c.step .none) x σ)) .init
  last E.u c σ f
theorem run_eq (hD : p.Dims) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L) (last : Last L) :
    p.run H Ex S 𝒜 last = Coin.unif Com >>= fun B => Coin.unif (Omega → Game.Rho) >>= fun h =>
      runRest H ⟨p, (B, h, Ex), hD⟩ (𝒜 (B, h, Ex)) S last := rfl
abbrev rec0 : Rec L := ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
def simFor (z : (Place (V L) → V L) × (Place (V L) → V L) × (MulCall (V L) → V L) × (SaltName (V L) → Fin (2 ^ 256)) ×
    (PadName L → V L)) : Game.Sim Forgery :=
  Prod.fst <$> a.serve (E.p.answer E.u H z.1 z.2.1 z.2.2.1 (fun x => (z.2.2.2.1 x).val) z.2.2.2.2) rec0
theorem sim_eq (hD : p.Dims) (S : Game.Inputs L) (𝒜 : Adv L) : p.sim H S 𝒜 u = Coin.unif _ >>= fun x => Coin.unif _ >>= fun y => Coin.unif _ >>= fun v =>
    Coin.unif _ >>= fun r => Coin.unif _ >>= fun w =>
      simFor H ⟨p, u, hD⟩ (𝒜 u) (inField sidOf (table S.1.1 x), inField sidOf (table S.1.1 y), inField (·.s) (table S.1.2.1 v), table S.1.2.2 r, table S.2 w) := rfl
abbrev Idx.inputs (I : Idx L) : Game.Inputs L := ((I.S, I.M, I.R), I.P)

omit [Algebra Fq L] in
theorem mean_omega (I : Idx L) (f : Ω I → ℝ≥0∞) : mean (Common.unif (Ω I)) f =
    mean (Common.unif (I.S → V L)) fun x => mean (Common.unif (I.S → V L)) fun y => mean (Common.unif (I.M → V L)) fun v =>
      mean (Common.unif (I.R → Fin (2 ^ 256))) fun r => mean (Common.unif (I.P → V L)) fun w =>
        mean (Common.unif (I.F → Common.Out)) fun z => mean (Common.unif (I.T → Fin 137077 → Fq)) fun t =>
          mean (Common.unif (I.K → Raw)) fun b => mean (Common.unif (I.C → Vec 14 Bool)) fun o =>
            f ((x, y, z, v, r, w), t, b, o) := by
  have : Nonempty (Tabs I) := ⟨(0, 0, 0, 0, 0, 0)⟩
  have : Nonempty (Tapes I) := ⟨(0, fun _ => (0, 0, 0), fun _ _ => false)⟩
  simp only [mean_unif_prod]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => (mean_comm _ _ _).trans (mean_congr _ fun v _ => ?_)
  exact (mean_comm _ _ _).trans (mean_congr _ fun r _ => mean_comm _ _ _)

variable {E a H}
theorem prob_runRest (I : Idx L) (last : Last L) (X : Ω I → Forgery → State ℕ (V L) → Prop)
    (hX : ∀ ω f σ T, prob (last E.u (E.c ω) σ f) T = ind (X ω f σ)) : prob (runRest I.H E a I.inputs last) (fun _ => none) =
    mean (Common.unif (Ω I)) fun ω => worth (realH E ω) (fun f σ => ind (X ω f σ)) a .init := by
  rw [mean_omega, runRest]
  simp only [prob_unif]
  refine mean_congr _ fun x _ => ?_
  rw [← mean_const (Common.unif (I.S → V L)) (mean _ _)]
  refine mean_congr _ fun y _ => mean_congr _ fun v _ => mean_congr _ fun r _ => mean_congr _ fun w _ =>
    (prob_serve _ _ _ _ _).trans ((mean_const _ _).symm.trans (mean_congr _ fun z _ => ?_))
  refine (mean_const _ _).symm.trans (mean_congr _ fun t _ => (mean_const _ _).symm.trans
    (mean_congr _ fun b _ => (mean_const _ _).symm.trans (mean_congr _ fun o _ => ?_)))
  exact congrArg (fun g => worth _ g a .init) (funext₂ fun f σ => hX ((x, y, z, v, r, w), t, b, o) f σ _)

theorem worldRest_unif {β : Type} [Fintype β] [Nonempty β] (f : β → Game.Sim Forgery) (test : Test) (T : Table) :
    prob (worldRest u (Coin.unif β >>= f) test) T = mean (Common.unif β) fun b => prob (worldRest u (f b) test) T :=
  prob_unif (fun b => worldRest u (f b) test) T

variable (E H) (𝒜 : Adv L) {test : Test}
def simPay (test : Test) {I : Idx L} (ω : Ω I) (f : Forgery) (g : Rec L × ISt) : ℝ≥0∞ :=
  ind (Passes ω test f (g.2.order.map fun κ => (keyOf E ω κ, g.2.msgs κ)))
theorem prob_sim (ht : Allowed test) : ∃ (T₀ : Finset (ℕ × ℕ)) (K₀ C₀ : Finset ℕ), ∀ I : Idx L,
    I.H = H → T₀ ⊆ I.T → K₀ ⊆ I.K → C₀ ⊆ I.C → prob (worldRest E.u (E.p.sim H I.inputs 𝒜 E.u) test) (fun x => some (H x)) =
      mean (Common.unif (Ω I)) fun ω => worth (simH E ω) (simPay E test ω) (𝒜 E.u) (rec0, ist0) := by
  obtain ⟨T₀, K₀, C₀, h⟩ := eager E.u H (simFor H E (𝒜 E.u)) ht fun {σ} h s => by
    refine ((sim_range₃ (H := H) E.p E.u (𝒜 E.u) rec0 h s).image
      fun q => q >>= fun r => (pure (r.1.1, r.2) : Coin.P (Forgery × σ))).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, (serve_bind h _ (fun r : Forgery × Rec L => pure r.1) s).symm⟩
  refine ⟨T₀, K₀, C₀, fun I hH hT hK hC => ?_⟩
  subst hH
  rw [mean_omega, sim_eq (hD := E.dims)]
  simp only [worldRest_unif]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => mean_congr _ fun v _ => mean_congr _ fun r _ =>
    mean_congr _ fun w _ => (h I.T I.K I.C hT hK hC _).trans ((mean_const _ _).symm.trans (mean_congr _ fun z _ => ?_))
  unfold Eager.avg
  refine mean_congr _ fun t _ => mean_congr _ fun b _ => mean_congr _ fun o _ => ?_
  refine (worth_serve _ _ _ (fun x m => plain_answer₃ E.p E.u _ _ _ _ _ m x) Fallback.blankOf _ _ _).trans ?_
  unfold simH
  rw [plain_eq]
  rfl

theorem worth_real {I : Idx L} {a : Foe L} {q b : ℕ} (hp : Base.Plain a) (hq : a.Calls (fun x => !(x matches .old (.act _))) q)
    (hb : a.Calls (· matches .old (.act _)) b) (X : Ω I → Forgery → State ℕ (V L) → Prop) :
    (mean (Common.unif (Ω I)) fun ω => worth (realH E ω) (fun f σ => ind (X ω f σ)) a .init) =
      mass I fun ω => ∃ f, (realAt E ω a (q + b)).prog = .ret f ∧ X ω f (realAt E ω a (q + b)).st := by
  refine mean_congr _ fun ω _ => ?_
  obtain ⟨out, e3, e4⟩ := worth_stage (realH E ω) (fun f σ => ind (X ω f σ)) (fun _ => rfl) a .init q b _ hp hq hb le_rfl
  refine e4.trans (congrArg ind (propext ⟨fun h => ⟨out, e3, h⟩, fun ⟨out', e5, h⟩ => ?_⟩))
  obtain rfl : out = out' := Coin.Prog.ret.inj (e3.symm.trans e5)
  exact h

theorem rest_le {q b : ℕ} (ht : Allowed test) (h𝒜 : Bounded 𝒜 q b) (c : ℝ≥0∞)
    (h : ∀ (I : Idx L) (a : Foe L), Base.Plain a → a.Calls (fun x => !(x matches .old (.act _))) q →
      a.Calls (· matches .old (.act _)) b → Enough E I a → Covers E I a →
        mass I (fun ω => ∃ f, (realAt E ω a (q + b)).prog = .ret f ∧
          Passes ω test f (E.p.keysIn E.u (E.c ω) (realAt E ω a (q + b)).st)) ≤ mass I (fun ω => SimWin E ω a test (q + b)) + c) :
    ∀ᶠ S in Filter.atTop, prob (runRest H E (𝒜 E.u) S fun u c σ f => test (fun x => pure (H x)) (E.p.keysIn u c σ) f) (fun _ => none) ≤
      prob (worldRest E.u (E.p.sim H S 𝒜 E.u) test) (fun x => some (H x)) + c := by
  obtain ⟨I₀, hI⟩ := long_real₃ E H (𝒜 E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := prob_sim H E 𝒜 ht
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (fun u c σ f => test (fun x => pure (H x)) (E.p.keysIn u c σ) f)
    (fun ω f σ => Passes ω test f (E.p.keysIn E.u (E.c ω) σ)) fun ω f σ T => by
      obtain ⟨v, hv⟩ := (Eager.valOn_test (H := ω.H) ht f (E.p.keysIn E.u (E.c ω) σ)).1
      rw [Passes, hv, show test (fun x => pure (H x)) _ f = _ from hv]
      exact prob_pure v T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right
    Finset.subset_union_right
  refine e1.trans_le (le_of_le_of_eq ?_ (congrArg (· + c) e2.symm))
  refine worth_le_of_pure _ _ _ _ _ (fun _ _ _ => ind_le_one _) (fun _ _ _ => ind_le_one _) _ _ _ c fun a' ha' => ?_
  obtain ⟨h1, h2⟩ := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left
    Finset.subset_union_left Finset.subset_union_left a' ha'
  have hq := ha'.calls (h𝒜 E.u).1
  have hb := ha'.calls (h𝒜 E.u).2
  refine (worth_real E ha'.plain hq hb _).trans_le ((h I a' ha'.plain hq hb h1 h2).trans_eq
    (congrArg (· + c) (mean_congr _ fun ω _ => ?_)))
  obtain ⟨out, e3, e4⟩ := worth_stage (simH E ω) (simPay E test ω) (fun _ => rfl) a' (rec0, ist0) q b _ ha'.plain hq hb le_rfl
  refine (congrArg ind (propext ⟨fun ⟨out', e5, h⟩ => ?_, fun h => ⟨out, e3, h⟩⟩)).trans e4.symm
  obtain rfl : out = out' := Coin.Prog.ret.inj (e3.symm.trans e5)
  exact h

theorem sound_le {q b : ℕ} (hE : E.Fit) (h𝒜 : Bounded 𝒜 q b) (c : ℝ≥0∞)
    (h : ∀ (I : Idx L) (a : Foe L), Base.Plain a → a.Calls (fun x => !(x matches .old (.act _))) q →
      a.Calls (· matches .old (.act _)) b → Covers E I a → mass I (fun ω => ¬ (E.c ω).NoLuck (realAt E ω a (q + b)).st) ≤ c) :
    ∀ᶠ S in Filter.atTop, prob (runRest H E (𝒜 E.u) S fun _ c σ _ =>
      pure (decide ¬ (c.Good ∧ c.BitsOk ∧ c.Reachable .none σ ∧ c.NoLuck σ))) (fun _ => none) ≤ c := by
  obtain ⟨I₀, hI⟩ := long_real₃ E H (𝒜 E.u)
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T, I₀.K, I₀.C, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I
    (fun _ c σ _ => pure (decide ¬ (c.Good ∧ c.BitsOk ∧ c.Reachable .none σ ∧ c.NoLuck σ)))
    (fun ω _ σ => ¬ ((E.c ω).Good ∧ (E.c ω).BitsOk ∧ (E.c ω).Reachable .none σ ∧ (E.c ω).NoLuck σ))
    fun ω f σ T => prob_decide _ T
  have zero (ω : Ω I) (p : Foe L) : ∀ s, worth (realH E ω) (fun _ _ => 0) p s = 0 := by
    induction p with
    | ret => exact fun _ => rfl
    | coin n k ih => exact fun s => (mean_congr _ fun i _ => ih i s).trans (mean_const _ _)
    | ask x k ih => exact fun s => ih _ _
  refine e1.trans_le ((worth_le_of_pure _ _ _ (realH E) (fun _ _ _ => 0) (fun _ _ _ => ind_le_one _)
    (fun _ _ _ => zero_le_one) _ .init _ c fun a' ha' => ?_).trans_eq (by simp only [zero, mean_const, zero_add]))
  have hq := ha'.calls (h𝒜 E.u).1
  have hb := ha'.calls (h𝒜 E.u).2
  refine (worth_real E ha'.plain hq hb _).trans_le (le_add_left (le_trans (mean_mono _ fun ω _ => ?_) (h I a' ha'.plain hq hb
    (hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 subset_rfl subset_rfl subset_rfl a' ha').2)))
  unfold ind
  split
  · rename_i h1
    obtain ⟨_, -, h1⟩ := h1
    rw [if_pos fun hn => h1 ⟨(Env.good hE).1, (Env.good hE).2, (inside hE _).reach, hn⟩]
  · exact zero_le
end Gyre.Async.Coupling
