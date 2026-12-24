import Graupel.Proof.SignTopCount
import Graupel.Turns.Whole.Proof.TokenFlag
/-! # Graupel with tokens: the flag in the game on fresh blocks with the ideal lock -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open Graupel.Reductions (toCore toInner)
open Graupel.Proof.Two.Sign (holders)
open scoped ENNReal
variable (C : Caps) (E : Two.Sign.Engine)

abbrev Base₀ := Holder × Tries E.Block × Cover
abbrev Points := Fixed ⊕ Label ⊕ Inner
abbrev Points.Ans : Points → Type := Two (Fixed.Ans E) (Two Label.Ans Inner.Ans)
/-- The signer with the ideal lock, under the layer toInner, and under toCore too. -/
def host₀ : (x : Sign.Call Inner (Fin 8)) → Base₀ E → Prog Inner Inner.Ans (InReply x × Base₀ E) :=
  hosting C (code C E .ideal) (·.pk)
def host₁ : (x : Sign.Call Mid Batch) → Marks × Base₀ E → Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) (MidReply x × Marks × Base₀ E) :=
  Law.nest toInner.host (Hop.under Label.Ans (host₀ C E))
def host₂ : (x : Sign.Call Top Batch) → Plant E × Marks × Base₀ E → Prog Points (Points.Ans E) (Reply E x × Plant E × Marks × Base₀ E) :=
  Law.nest (toCore E).host (Hop.under (Fixed.Ans E) (host₁ C E))
def first₂ : Prog Points (Points.Ans E) (Public E × Plant E × Marks × Base₀ E) :=
  .draw (holders E) fun k => .draw (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) fun x =>
    .ret (⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩, ⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, fun _ => none, k, .start, fun _ => none)
theorem chance_fresh (l : Output → Base₀ E → Prog Inner Inner.Ans Bool) (r B) :
    (Game.on Inner.dist ((fun k => (k.given, k, Tries.start, fun _ => none)) <$> sample (holders E)) (host₀ C E) l).chance (fresh E r B) =
      (lazy (laws (Fixed.dist E) (laws Label.dist Inner.dist))
        (layered (first₂ E) (host₂ C E) (fun o s => second (second (l o s.2.2))) r B) (fun _ => none) true).toReal :=
  (comp_on toInner ..).trans ((comp_on (toCore E) ..).trans (chance_layered ..))
variable {C E} (G : (z : Points) → z.Ans E)
def view₀ (s : Base₀ E) : Stages × ℕ := (s.2.1.stage, s.2.1.used.length)
/-- Marks the calls of an attempt. -/
def isUse {Z γ : Type} : Sign.Call Z γ → Bool | .use _ => true | _ => false
theorem keeps₀ (g x s) (no : ¬ isUse x) : ∀ r ∈ (fixed g (host₀ C E x s)).support, view₀ r.2 = view₀ s := by
  refine Tool.leaves_fixed ?_
  rcases x with z | x | u
  · exact leaves_bind (leaves_map (P := fun r => r.2 = s.2) _ fun _ => rfl) fun r e => congrArg (fun u => view₀ (s.1, u)) e
  · exact leaves_bind (more_keeps _ C _ s.2.1 s.2.2 x) fun r e => Prod.ext e.1 (congrArg List.length e.2)
  · exact (no rfl).elim
theorem keeps₁ (g x s) (no : ¬ isUse x) : ∀ r ∈ (fixed g (host₁ C E x s)).support, view₀ r.2.2 = view₀ s.2 := by
  intro r hr
  obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map g _ _ ▸ hr :)
  refine Tool.under_keeps g view₀ (keeps₀ _) ?_ _ r hr'
  rcases x with (z | z) | x | u
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Law.calls_map.2 ?_
    unfold Marks.read
    cases s.1 z; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · refine ⟨le_rfl, fun | none => trivial | some _ => Law.calls_map.2 ?_⟩
    simpa using calls_rewrite (d := 0) (Law.calls_map.2 (calls_sample _)) x s.1
  · exact (no rfl).elim
theorem keeps₂ (x s) (no : ¬ isUse x) : ∀ r ∈ (fixed G (host₂ C E x s)).support, view₀ r.2.2.2 = view₀ s.2.2 := by
  intro r hr
  obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map G _ _ ▸ hr :)
  refine Tool.under_keeps G (fun s => view₀ s.2) (keeps₁ _) ?_ _ r hr'
  rcases x with (z | z) | x | u
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Law.calls_map.2 ?_
    cases z <;> exact calls_ite trivial ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact (no rfl).elim
theorem use₂ (u P T k s) : fixed G (host₂ C E (.use u) (P, T, k, s)) =
    (fixed (fun z => G (.inr (.inr z))) ((code C E .ideal k).serve C k.pk (.use u) s)).map fun r => (r.1, P, T, k, r.2) := by
  refine (Tool.fixed_forward G (Sign.Call.use u) _ (fun v => (v, P)) _).trans ?_
  refine (congrArg _ (Tool.fixed_forward _ (Sign.Call.use u) _ (fun v => (v, T)) _)).trans ?_
  rw [host₀, hosting, fixed_map, PMF.map_comp, PMF.map_comp]; rfl
theorem below : Below C (fun x s => fixed G (host₂ C E x s)) (fun s => view₀ s.2.2)
    (fun τ j sd => G (.inr (.inr (.inl (.hide τ j sd)))))
    fun s τ => (s.1, s.2.1, s.2.2.1, { s.2.2.2.1 with stage := update s.2.2.2.1.stage τ .over }, s.2.2.2.2) where
  hide _ _ _ _ := rfl
  ora z t := keeps₂ G _ t nofun
  more x t := keeps₂ G _ t nofun
  moment x := by
    rintro ⟨P, T, k, t, s⟩ r hr
    obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 (use₂ G _ P T k _ ▸ hr :)
    exact (Tool.leaves_fixed (moment_keeps _ C _ t s x) r hr').imp_left fun e => ⟨e.1, by rw [e.2]⟩
  idle x := by
    rintro ⟨P, T, k, t, s⟩ h
    rw [use₂, serve_locked _ _ _ _ h]; exact PMF.pure_map ..
  lock x := by
    rintro ⟨P, T, k, t, s⟩ n a z F h
    rw [use₂, serve_lock _ _ _ _ h, fixed_map, mean_map, mean_map]
    refine (mean_bind ..).trans (congrArg _ (funext fun sd => (mean_bind ..).trans (congrArg _ (funext fun y => ?_))))
    simp only [Bool.false_eq_true, false_and, if_false]
    exact mean_pure ..
  closed _ _ := rfl
variable {l l' : Output → Base₀ E → Prog Inner Inner.Ans Bool} (same : ∀ o s, o ≠ flag → l o s = l' o s) (B : Caller E)
include same
theorem run_le : fixed G (layered (first₂ E) (host₂ C E) (fun o s => second (second (l o s.2.2))) flag B) true ≤
    fixed G (layered (first₂ E) (host₂ C E) (fun o s => second (second (l' o s.2.2))) none B) true + C.tries * price := by
  rw [fixed_layered, fixed_layered, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  have start : view₀ y.2.2.2 = (fun _ => .new, 0) :=
    Tool.leaves_fixed (P := fun y : _ × _ × _ × Base₀ E => view₀ y.2.2.2 = (fun _ => .new, 0)) (p := first₂ E) (fun _ _ => rfl) y hy
  refine le_trans ?_ (add_le_add le_rfl (flag_rare (below G) (B y.1) start))
  refine (mean_mono _ fun r _ => ?_).trans (mean_add ..).le
  obtain ⟨o, ⟨e, _ | _⟩, s⟩ := r
  swap; · exact le_add_left (PMF.coe_le_one ..)
  have : out flag o false ≠ flag := by
    by_cases c : o = flag
    · rw [c, out, if_neg nofun, if_pos rfl]; nofun
    · rwa [out, if_neg nofun, if_neg c]
  refine le_add_right (le_of_eq ?_)
  dsimp only
  rw [same _ _ this]; rfl
theorem chance_le : (Game.on Inner.dist ((fun k => (k.given, k, Tries.start, fun _ => none)) <$> sample (holders E)) (host₀ C E) l).chance
    (fresh E flag B) ≤ (Game.on Inner.dist ((fun k => (k.given, k, Tries.start, fun _ => none)) <$> sample (holders E))
      (host₀ C E) l').chance (fresh E none B) + C.tries * eToken := by
  have : ∀ z : Points, Countable (z.Ans E) := by rintro ((_ | _ | _) | (_ | _ | _) | z) <;> infer_instance
  have cost : C.tries * price = .ofReal (C.tries * eToken) := by
    rw [price, eToken, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [chance_fresh, chance_fresh]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold eToken; positivity) ?_
  refine (lazy_le _ _ _ (pure false) 1 _ fun G => (run_le G same B).trans
    (add_le_add (le_add_right (one_mul _).ge) le_rfl)).trans_eq ?_
  rw [cost, one_mul, lazy_pure, PMF.pure_apply_of_ne false true nofun, add_zero]
omit same
theorem flagged : Raised := fun C E B _ => chance_le (fun o s h => by rw [wins, if_neg h]) B
end Graupel.Proof.Sign.Tokens
