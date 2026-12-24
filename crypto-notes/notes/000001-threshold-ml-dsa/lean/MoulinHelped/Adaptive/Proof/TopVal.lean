import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Simulation.Roll
/-! # Sums of values, and the list of falls under both hosts -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q α σ τ ι : Type} {R : Q → Type}

theorem mean_sum {β : Type} (p : PMF β) (s : Finset ι) (F : ι → β → ℝ≥0∞) : avg p (fun b => ∑ i ∈ s, F i b) = ∑ i ∈ s, avg p (F i) := by
  unfold avg
  simp only [mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem val_sum (h : (x : Q) → σ → PMF (R x × σ)) (s : Finset ι) (f : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (z : σ) :
    val h (fun a z => ∑ i ∈ s, f i a z) p z = ∑ i ∈ s, val h (f i) p z := by
  induction p generalizing z with
  | ret a => simp only [val_ret]
  | draw q k ih => simp only [val_draw, ih]; exact mean_sum ..
  | ask x k ih => simp only [val_ask, ih]; exact mean_sum ..
theorem val_add (h : (x : Q) → σ → PMF (R x × σ)) (f f' : α → σ → ℝ≥0∞) (p : Prog Q R α) (z : σ) :
    val h (fun a z => f a z + f' a z) p z = val h f p z + val h f' p z := by
  simpa only [Fintype.sum_bool, cond_true, cond_false] using val_sum h univ (fun b : Bool => cond b f f') p z
theorem val_le_on {h : (x : Q) → σ → PMF (R x × σ)} {f f' : α → σ → ℝ≥0∞} (I : σ → Prop) (keep : ∀ x z, I z → ∀ r ∈ (h x z).support, I r.2)
    (le : ∀ a z, I z → f a z ≤ f' a z) (p : Prog Q R α) (z : σ) (hz : I z) : val h f p z ≤ val h f' p z :=
  val_le_rel (fun s t => s = t ∧ I s) (fun a s _ e => e.1 ▸ le a s e.2)
    (fun x s _ _ _ e hF => e.1 ▸ avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, keep x s e.2 r hr⟩) p z z ⟨rfl, hz⟩
/-- The flag changes no value that does not read it. -/
theorem val_flagged (h : Falling G (Stand G × τ)) (f : α → Stand G × τ → ℝ≥0∞) (p : Prog (Act G) Act.Reply α) (z b) :
    val h f p z = val (flagged h) (fun a z => f a z.1) p (z, b) := by
  let _ : Bad := ⟨fun _ => False⟩
  refine (val_embed (flagged h) h _ _ Prod.fst (fun x z => ?_) (fun _ _ => rfl) p (z, b))
  simp only [flagged, PMF.map_comp]
  exact (PMF.map_id _).symm

/-- A move keeps the list of falls. -/
theorem move_falls {m : Type → Type 1} [Monad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) (ρ : Rounds G m) (x : Move G) (z : Stand G) :
    ∃ (β : Type) (p : m β) (f : β → x.Reply × Stand G), z.move η μ ρ x = f <$> p ∧ ∀ b, (f b).2.falls = z.falls := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> exact ⟨_, _, _, rfl, fun _ => rfl⟩
/-- No party falls twice, and each committee bears its falls. -/
def Stand.Orderly (z : Stand G) : Prop := z.falls.Nodup ∧ G.Bears z.fallen
theorem orderly_init : (Stand.init : Stand G).Orderly := ⟨List.nodup_nil, fun ρ => by simp [Stand.fallen, Stand.init]⟩
theorem orderly_same {z z' : Stand G} (h : z.Orderly) (e : z'.falls = z.falls) : z'.Orderly := by
  unfold Stand.Orderly Stand.fallen at *; rwa [e]
theorem orderly_without {z z' : Stand G} {j} (h : z.Orderly) (may : z.May j) (e : z'.falls = z.falls) : (z'.without j).Orderly := by
  have e' : (z'.without j).falls = z.falls ++ [j] := congrArg (· ++ [j]) e
  have f : (z'.without j).fallen = insert j z.fallen := by
    unfold Stand.fallen; rw [e']; ext i; simp
  refine ⟨?_, f ▸ may.2⟩
  rw [e']
  exact List.nodup_append.2 ⟨h.1, List.nodup_singleton _, fun a ha b hb ab => may.1 (by
    rw [← List.mem_singleton.1 hb, ← ab]; exact List.mem_toFinset.2 ha)⟩
theorem patchAt_falls (D : Finset (Party G)) (j) (z : Stand G × Notes G) (no : ℕ) : (Stand.patchAt D j z no).1.falls = z.1.falls := by
  unfold Stand.patchAt
  have e (o : Option (Stand G × Notes G)) (h : ∀ y, o = some y → y.1.falls = z.1.falls) : (o.getD z).1.falls = z.1.falls := by
    cases o; exacts [rfl, h _ rfl]
  refine e _ fun y hy => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hy
  rfl
theorem patches_falls (D : Finset (Party G)) (j) (l : List ℕ) (z : Stand G × Notes G) : (l.foldl (Stand.patchAt D j) z).1.falls = z.1.falls := by
  induction l generalizing z with
  | nil => rfl
  | cons n l ih => exact (ih _).trans (patchAt_falls ..)
theorem onBox_leaves [Bad] (g : Oracles) {P : α → Prop} {p : OverIdeal α} (h : Leaves P p) (l) : ∀ r ∈ (onBox G g p l).support, P r.1 := by
  induction p generalizing l with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw q k ih =>
    intro r hr
    rw [show Prog.draw q k = sample q >>= k from rfl, onBox_bind] at hr
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (h _) _ r hy
  | ask x k ih =>
    intro r hr
    rw [show Prog.ask x k = call x >>= k from rfl, onBox_bind] at hr
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (h _) _ r hy
theorem patchRound_falls (D : Finset (Party G)) (j) (z : Stand G) (k : ℕ) (n : Notes G) :
    Leaves (fun r => r.1.falls = z.falls) ((Stand.patchRound D j z k).run n) := by
  have go {β : Type} (p : Sims G β) (f : β → Sims G (Stand G)) (h : ∀ b n, Leaves (fun r => r.1.falls = z.falls) ((f b).run n)) (n) :
      Leaves (fun r => r.1.falls = z.falls) ((p >>= f).run n) := leaves_bind (leaves_true (p.run n)) fun r _ => h r.1 r.2
  have pick (o : Option (Party G)) (f : Party G → Sims G (Stand G)) (h : ∀ b, Leaves (fun r => r.1.falls = z.falls) ((f b).run n)) :
      Leaves (fun r => r.1.falls = z.falls) ((o.elim (pure z) f).run n) := by cases o; exacts [rfl, h _]
  unfold Stand.patchRound
  cases z.links[k]? with
  | none => exact rfl
  | some y =>
    obtain ⟨d, π⟩ := y
    rw [Option.elim_some]
    dsimp only
    refine pick _ _ fun h => ?_
    repeat' split
    all_goals
      refine go _ _ (fun _ n => ?_) n
      refine go _ _ (fun _ n => ?_) n
      exact (rfl : z.falls = z.falls)
theorem rounds_falls (D : Finset (Party G)) (j) (l : List ℕ) (z : Stand G) (n : Notes G) :
    Leaves (fun r => r.1.falls = z.falls) ((l.foldlM (Stand.patchRound D j) z).run n) := by
  induction l generalizing z n with
  | nil => exact rfl
  | cons k l ih =>
    rw [List.foldlM_cons, StateT.run_bind]
    exact leaves_bind (patchRound_falls D j z k n) fun r e => e ▸ ih r.1 r.2
theorem real_orderly (g : Oracles) (x : Act G) (z : Stand G × Unit) (h : z.1.Orderly) : ∀ r ∈ (realHost g x z).support, r.2.1.Orderly := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases x with
  | move x =>
    obtain ⟨β, p, f, e, same⟩ := move_falls (G := G) (@realHooks (Bad.of z.1.fallen) G) _ _ x z.1
    rw [show Stand.answer (.move x) z.1 = _ from e, Up.fixed_map] at hy
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact orderly_same h (same b)
  | fall j =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    split_ifs with may
    exacts [orderly_without h may rfl, h]
theorem sim_orderly (g : Oracles) (P) (x : Act G) (z : SimStand G) (h : z.1.Orderly) : ∀ r ∈ (simHost g P x z).support, r.2.1.Orderly := by
  let _ : Bad := ⟨fun _ => False⟩
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases x with
  | move x =>
    obtain ⟨β, p, f, e, same⟩ := move_falls (Sim.hooksAt (z.1.fallen ∪ P)) (Sim.modeAt z.1.fallen (z.1.fallen ∪ P))
      (Sim.roundsAt z.1.fallen (z.1.fallen ∪ P)) x z.1
    simp only [Sim.answer, e, StateT.run_map, onBox_map] at hy
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact orderly_same h (same _)
  | fall j =>
    refine onBox_leaves (P := fun y : Option (Shown G) × Stand G × Notes G => y.2.1.Orderly) g ?_ _ y hy
    simp only [Sim.answer]
    split_ifs with may told
    · exact orderly_without h may rfl
    · rw [map_eq_pure_bind]
      exact leaves_bind (rounds_falls ..) fun r e => orderly_without h may (e.trans (patches_falls ..))
    · exact h
theorem flagged_keeps {h : Falling G (Stand G × τ)} (keep : ∀ x z, z.1.Orderly → ∀ r ∈ (h x z).support, r.2.1.Orderly) (x z)
    (hz : z.1.1.Orderly) : ∀ r ∈ (flagged h x z).support, r.2.1.1.Orderly := fun _ hr =>
  let ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; e ▸ keep x z.1 hz y hy
end MoulinHelped.Adaptive
