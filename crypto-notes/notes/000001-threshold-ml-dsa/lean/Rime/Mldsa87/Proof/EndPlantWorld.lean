import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.EndPlantCells
import Rime.Mldsa87.Proof.EndPlantRoute
import Rime.Mldsa87.Proof.EndPlantVal
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem toB64_inj {y y' : Bytes} (h : y.length = 64) (h' : y'.length = 64) (e : toB64 y = toB64 y') : y = y' := by
  refine List.ext_getElem (h.trans h'.symm) fun i hi hi' => ?_
  have := congrFun e ⟨i, h ▸ hi⟩
  simpa [toB64, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this
theorem lazy_call_fresh {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) :
    lazy ν (call z : Prog Z V (V z)) (fun _ => none) = ν z := by
  rw [call, lazy_ask_none _ rfl]; exact PMF.bind_pure _
def split : (z : Cell ρ T) → Prog ((Cell ρ T ⊕ B 64) ⊕ B 55) (Two (Two (Cell.Ans Cn) fun _ => Out) fun _ => B 9) (z.Ans Cn)
  | .gm h => call (Sum.inr h : (Cell ρ T ⊕ B 64) ⊕ B 55)
  | .f y => if y.length = 64 then call (Sum.inl (Sum.inr (toB64 y)) : (Cell ρ T ⊕ B 64) ⊕ B 55)
      else call (Sum.inl (Sum.inl (.f y)) : (Cell ρ T ⊕ B 64) ⊕ B 55)
  | z => call (Sum.inl (Sum.inl z) : (Cell ρ T ⊕ B 64) ⊕ B 55)
def splitHome : (Cell ρ T ⊕ B 64) ⊕ B 55 → Cell ρ T → Prop
  | .inl (.inl z'), z => z = z' | .inr h, z => z = .gm h | .inl (.inr b), z => ∃ y, z = .f y ∧ y.length = 64 ∧ toB64 y = b
theorem lazy_split (p : X ρ T Cn α) : lazy (laws (laws Cell.law fun _ => unif Out) fun _ => unif (B 9)) (p.via split)
    (fun _ => none) = lazy Cell.law p (fun _ => none) := by
  refine lazy_route split splitHome (fun z => ?_) (fun z => ?_) (fun y z z' h h' => ?_) (fun z => ?_) p
  · rcases z with y | h | _ | _ | _ | _
    · simp only [split]; split_ifs <;> exact fun _ => trivial
    all_goals exact fun _ => trivial
  · rcases z with y | h | _ | _ | _ | _
    · simp only [split]; split_ifs with e
      exacts [within_call ⟨y, rfl, e, rfl⟩, within_call rfl]
    all_goals exact within_call rfl
  · rcases y with (z₀ | b) | h₀
    · exact h.trans h'.symm
    · obtain ⟨y, rfl, l, e⟩ := h; obtain ⟨y', rfl, l', e'⟩ := h'
      rw [toB64_inj l l' (e.trans e'.symm)]
    · exact h.trans h'.symm
  · rcases z with y | h | _ | _ | _ | _
    · simp only [split]; split_ifs
      · exact (lazy_call_fresh _ _).trans rfl
      · exact lazy_call_fresh _ _
    all_goals exact lazy_call_fresh _ _
theorem unif_inst {A : Type} (I I' : Fintype A) (N N' : Nonempty A) : @unif A I N = @unif A I' N' := by
  congr 1 <;> exact Subsingleton.elim _ _
theorem unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a h => by
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun b => by rw [if_neg fun e => h (by rw [e])], mul_zero]]
  rw [PMF.map_apply, tsum_eq_single x.2 fun b h => by rw [if_neg fun e => h (by rw [e])]]
  simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv, if_pos (Prod.mk.eta).symm]
theorem lazy_whole (wholes : Wholes) (p : X ρ T Cn α) :
    lazy Cell.law p (fun _ => none) = (unif Whole).bind fun ω => lazy Cell.law (p.via (put ω)) fun _ => none := by
  rw [← lazy_split]
  refine (@wholes (Cell ρ T ⊕ B 64) (B 55) α _ (laws Cell.law fun _ => unif Out) (fun _ => B 9) _ _ _ (p.via split)).trans ?_
  rw [unif_prod, PMF.bind_bind]
  refine Eq.trans (congrArg (fun μ => PMF.bind μ _) (unif_inst _ _ _ _)) (congrArg (PMF.bind (unif _)) (funext fun γ => ?_))
  refine (@wholes (Cell ρ T) (B 64) α _ Cell.law (fun _ => Out) _ _ _ _).trans ?_
  rw [PMF.bind_map]
  refine Eq.trans (congrArg (fun μ => PMF.bind μ _) (unif_inst _ _ _ _)) (congrArg (PMF.bind (unif _)) (funext fun b => ?_))
  simp only [comp_apply, via_via]
  refine congrArg (lazy _ · _) (congrArg (p.via ·) (funext fun z => ?_))
  rcases z with y | h | _ | _ | _ | _
  · simp only [split, put]; split_ifs <;> rfl
  all_goals rfl

variable (T) in
def worldFirst (real guard : Bool) : X ρ T Cn ((Key × Mat) × State ρ T) := do
  let i ← sample (unif (Key × Mat)); let t ← sample (if real then ρ.dist.exact.map (image i.2) else unif _)
  pure (i, blank i.1 i.2 (fun _ => t) (guard && decide (¬ Lat.Good ρ.V i.2)))
def startLaw (real guard : Bool) : PMF ((Key × Mat) × State ρ T) := (unif (Key × Mat)).bind fun i =>
  (if real then ρ.dist.exact.map (image i.2) else unif _).map fun t =>
    (i, blank i.1 i.2 (fun _ => t) (guard && decide (¬ Lat.Good ρ.V i.2)))
theorem fixed_worldFirst (g : (z : Cell ρ T) → z.Ans Cn) (real guard : Bool) :
    fixed g (worldFirst (Cn := Cn) T real guard) = startLaw real guard := by
  simp only [worldFirst, startLaw, fixed_bind, fixed_sample, fixed_pure]
  exact congrArg _ (funext fun i => (PMF.bind_pure_comp _ _))
theorem win_pure (F : Tabs ρ T) (w o) (s : State ρ T) : (PMF.pure (verdict F w o s)) true = win F w o s := by
  unfold win; cases verdict F w o s <;> simp
def deepWorld (real guard : Bool) (m : Mode) (w : Win) (B : Caller ρ T) : Y ρ T Cn Bool :=
  sample (unif Whole) >>= fun ω => ((play (worldFirst T real guard) (answer O m) (ending O m w) B).via (put ω)).via (toDeep ω)
def deepHome (ω : Whole) : Deep ρ T → Cell ρ T → Prop
  | .old z', z => z = z'
  | .seed (ω', d, tk, mu), z => ω' = ω ∧ z = .seed (some d, tk, mu)
  | .coins (ω', d, tk, mu), z => ω' = ω ∧ z = .coins (some d, tk, mu)
  | .own (ω', d, tk, mu) _, z => ω' = ω ∧ z = .own (some d, tk, mu)
  | .dice (ω', d, tk, mu), z => ω' = ω ∧ z = .dice (some d, tk, mu)
  | _, _ => False
theorem lazy_own (a : Place ρ T) : ∀ (n : ℕ) (e : Fin n → Fin ρ.K), Injective e → ∀ T' : Tab (Deep.Ans (ρ := ρ) (T := T) Cn),
    (∀ i, T' (.own a (e i)) = none) → lazy (Deep.law O) (each n fun i => deep (.own a (e i))) T' = each n fun _ => unif Out
  | 0, _, _, _, _ => rfl
  | n + 1, e, he, T', hT => by
    show lazy (Deep.law O) (.ask (Deep.own a (e 0)) fun x => (each n fun i => deep (.own a (e i.succ))) >>= fun v =>
      pure (Fin.cons (α := fun _ => Out) x v)) T' =
      (unif Out).bind fun x => (each n fun _ => unif Out).bind fun v => pure (Fin.cons (α := fun _ => Out) x v)
    rw [lazy_ask_none _ (hT 0)]
    refine congrArg _ (funext fun x => ?_)
    rw [← map_eq_bind, lazy_map]
    have := lazy_own a n (e ∘ Fin.succ) (he.comp (Fin.succ_injective _)) (update T' (.own a (e 0)) (some x)) fun i => by
      show update T' (.own a (e 0)) (some x) (.own a (e i.succ)) = none
      rw [update_of_ne fun k => Fin.succ_ne_zero i (he (Deep.own.inj k).2)]; exact hT i.succ
    exact (congrArg (PMF.map _) this).trans rfl
theorem unif_each' (n : ℕ) : unif (Fin n → Out) = each n fun _ => unif Out := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem lazy_toDeep (ω : Whole) (p : X ρ T Cn α) :
    lazy (Deep.law O) (p.via (toDeep ω)) (fun _ => none) = lazy Cell.law p (fun _ => none) := by
  refine lazy_route (toDeep ω) (deepHome ω) (fun z => ?_) (fun z => ?_) (fun y z z' h h' => ?_) (fun z => ?_) p
  · rcases z with y | h | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩
    all_goals try exact fun _ => trivial
    exact nodraw_each fun _ => fun _ => trivial
  · rcases z with y | h | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩
    all_goals try exact within_call rfl
    all_goals try exact within_call ⟨rfl, rfl⟩
    exact within_each fun _ => within_call ⟨rfl, rfl⟩
  · rcases y with z₀ | ⟨ω', d, tk, mu⟩ | ⟨ω', d, tk, mu⟩ | ⟨⟨ω', d, tk, mu⟩, k⟩ | ⟨ω', d, tk, mu⟩ | _ | _
    · exact h.trans h'.symm
    all_goals try exact h.2.trans h'.2.symm
    all_goals exact h.elim
  · rcases z with y | h | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩ | ⟨_ | d, tk, mu⟩
    all_goals try exact lazy_call_fresh _ _
    exact (lazy_own O _ ρ.K id injective_id _ fun _ => rfl).trans (unif_each' ρ.K).symm
theorem chance_world (wholes : Wholes) (real guard m w) (B : Caller ρ T) : (world T O real guard m w).chance B =
    (lazy (Deep.law O) (deepWorld O real guard m w B) (fun _ => none) true).toReal := by
  unfold world; rw [chance_on, lazy_whole wholes]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  show _ = lazy (Deep.law O) (.draw (unif Whole) fun ω => _) _
  rw [lazy_draw]
  exact congrArg _ (funext fun ω => (lazy_toDeep O ω _).symm)
theorem fixed_deepWorld (real guard m w) (B : Caller ρ T) (g : (z : Deep ρ T) → z.Ans Cn) :
    fixed g (deepWorld O real guard m w B) true = avg (unif Whole) fun ω => avg (startLaw real guard) fun y =>
      Hop.val (step O (tabsOf O m (pull ω g))) (win (tabsOf O m (pull ω g)) w) (B y.1) y.2 := by
  rw [deepWorld, fixed_bind, fixed_sample, bind_true]
  refine congrArg _ (funext fun ω => ?_)
  rw [via_via, fixed_via _ (fixed_put_deep ω g), play, fixed_bind, fixed_worldFirst, bind_true]
  refine congrArg _ (funext fun y => ?_)
  rw [fixed_run]
  congr 1
  · exact funext fun x => funext fun s => fixed_answer O m _ x s
  · exact funext fun a => funext fun s => by rw [fixed_ending]; exact win_pure _ _ _ _
end Rime.Mldsa87.Ideal
