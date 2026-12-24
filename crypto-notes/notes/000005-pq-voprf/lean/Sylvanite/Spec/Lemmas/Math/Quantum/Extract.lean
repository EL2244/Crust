import Sylvanite.Spec.Lemmas.Math.Quantum.Comm
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Comm
/-!
Online extraction: measuring `Insens` functions of the view at marks moves amplitudes by a bounded amount; `online`
bounds the game by its guarded version plus error terms.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Function Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β E : Type}

/-- In every view, an entry at an input in `rl` changes `g` with probability at most `e`, and
other entries do not change it. -/
structure Insens (rl : Q → Prop) (e : ℝ≥0∞) (g : Part R → β) : Prop where
  rel : ∀ p c, rl c → Pr (unif R c) (fun u => g (update p c (some u)) ≠ g (update p c none)) ≤ e
  off : ∀ p c u, ¬ rl c → g (update p c (some u)) = g (update p c none)

/-- The calls of a `GameX`, and their answers. -/
abbrev CX (R : Q → Type) (M : Reg Q) (β : Type) := (Op R M ⊕ AP R) ⊕ (Part R → β)
abbrev CR : CX R M β → Type := SumR (SumR OpR APR) fun _ => β

/-- A game with marked points `E` at which a measurement may be inserted. -/
abbrev GameE (R : Q → Type) (M : Reg Q) (β E : Type) :=
  Comp (CX R M β ⊕ E) (SumR CR fun _ => Unit)

/-- No measurement at the marks. -/
def skip (c : GameE R M β E α) : GameX R M β α :=
  c.subst fun | .inl x => Comp.ask x | .inr _ => pure ()

/-- Measures `g e` at mark `e` and drops the outcome. -/
def drop (g : E → Part R → β) (c : GameE R M β E α) : GameX R M β α :=
  c.subst fun
    | .inl x => Comp.ask x
    | .inr e => (fun _ => ()) <$> Comp.ask (Q := CX R M β) (R := CR) (.inr (g e))

open Classical in
/-- Measures `g e` at mark `e` and stops unless the outcome is `ok`. -/
noncomputable def guard (g : E → Part R → β) (ok : E → β → Prop) :
    GameE R M β E α → GameX R M β (Option α)
  | .pure a => .pure (some a)
  | .query (.inl x) k => .query x fun r => guard g ok (k r)
  | .query (.inr e) k => .query (.inr (g e)) fun b => if ok e b then guard g ok (k ()) else .pure none
  | .sample p k => .sample p fun b => guard g ok (k b)

open Classical in
/-- Counts the queries that can touch `rel` and the reads in `rel`. -/
noncomputable def wx (rel : Q → Prop) : CX R M β ⊕ E → ℕ
  | .inl (.inl (.inl (.query q))) => if ∃ w c, q.at' w = some c ∧ rel c then 1 else 0
  | .inl (.inl (.inr (.ask q))) => if rel q then 1 else 0
  | _ => 0

/-- Counts the marks. -/
def wm : CX R M β ⊕ E → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- `f` does not see signs of the database. -/
def Blind (f : Vec (Bas R M) → ℝ≥0∞) : Prop := ∀ s ψ, f (sign s ψ) = f ψ

theorem Blind.out (g : α → ℝ≥0∞) (a) : Blind (R := R) (M := M) (out g a) := fun s ψ => by
  simp [Quantum.out, nsq_sign]

/-- Two amplitudes differ by at most `d`. -/
def Amp (d a b : ℝ≥0∞) : Prop := rt a ≤ rt b + d ∧ rt b ≤ rt a + d

open Classical in
/-- The outcome in basis state `b`, as an index of `cmeas`. -/
noncomputable def outcome (g : Part R → β) (L : Log Q R) (b : Bas R M) :
    (Finset.univ.image fun db : Db R M => g (view L db)) :=
  ⟨g (view L b.2), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

open Classical in
theorem wp_cmeas_sum (g : Part R → β) (L) (f : β → Vec (Bas R M) → ℝ≥0∞) (ψ) :
    wp (cmeas g L) f ψ = ∑ i, f i.1 (proj (fun b => outcome g L b = i) ψ) := by
  simp only [cmeas, wp_map, wp_measure, outcome, Subtype.ext_iff]

theorem wp_coX_meas (g : Part R → β) (L) (f) (ψ : Vec (Bas R M)) :
    wp (coX (.inr g) L) f ψ = wp (cmeas g L) (fun b => f (b, L)) ψ := wp_map ..

theorem sub_coX (x : CX R M β) (L : Log Q R) : Sub (coX x L) := by
  classical
  rcases x with ((I | q) | (q | ⟨q, r⟩)) | g
  · refine .query _ _ (fun ψ => ?_) fun _ => .pure _
    simp only [← wsq_one]; exact (wsq_onW (m := fun _ => 1) I ψ).le
  · exact (Sub.apply fun ψ => (nsq_cquery ψ).le).map _
  · show Sub (cread q L)
    unfold cread
    split
    · exact .pure _
    · refine Sub.map ?_ _
      split_ifs with h
      · exact Sub.measure fun ψ => (sum_nsq_take ⟨q, h⟩ _).trans_eq (nsq_swap ⟨q, h⟩ ψ)
      · exact Sub.coin _
  · exact .pure _
  · refine Sub.map (Sub.map (Sub.measure fun ψ => ?_) _) _
    simpa only [outcome, Subtype.ext_iff] using (sum_nsq_proj (outcome g L) ψ).le

theorem wp_cmeas_signs (g : Part R → β) (L) {f : Vec (Bas R M) → ℝ≥0∞} (hf : Eff f) (ψ) :
    ∃ (ι : Type) (p : PMF ι) (θ : ι → β → Bool), wp (cmeas g L) (fun _ => f) ψ =
      Ex p fun i => f (sign (fun db => θ i (g (view L db))) ψ) := by
  classical
  refine ⟨(Finset.univ.image fun db : Db R M => g (view L db)) → Bool, PMF.uniformOfFintype _,
    fun θ b => if h : b ∈ _ then θ ⟨b, h⟩ else false,
    (wp_cmeas_sum ..).trans ((dephase (outcome g L) hf ψ).trans ?_)⟩
  congr 1; funext θ; congr 3; funext b
  exact (dif_pos (outcome g L b).2 (t := fun h => θ ⟨_, h⟩)).symm

theorem Amp.refl (d a : ℝ≥0∞) : Amp d a a := ⟨le_self_add, le_self_add⟩

theorem Amp.mono {d d' a b : ℝ≥0∞} (h : Amp d a b) (hd : d ≤ d') : Amp d' a b :=
  ⟨h.1.trans (add_le_add le_rfl hd), h.2.trans (add_le_add le_rfl hd)⟩

theorem Amp.trans {d d' a b c : ℝ≥0∞} (h : Amp d a b) (h' : Amp d' b c) : Amp (d + d') a c :=
  ⟨h.1.trans (by rw [add_comm d, ← add_assoc]; exact add_le_add h'.1 le_rfl),
    h'.2.trans (by rw [← add_assoc]; exact add_le_add h.2 le_rfl)⟩

theorem Amp.sum {B ι : Type} [Fintype B] [Fintype ι] {G : ι → Vec B → ℝ≥0∞} (h : ∀ i, Eff (G i))
    (a b : ι → Vec B) :
    Amp (rt (∑ i, nsq (a i - b i))) (∑ i, G i (a i)) (∑ i, G i (b i)) :=
  ⟨rt_sum_le _ fun i _ => (h i).lip_sub _ _, rt_sum_le _ fun i _ => by
    rw [← neg_sub, Eff.nsq.neg]; exact (h i).lip_sub _ _⟩

theorem Amp.ex {d : ℝ≥0∞} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, Amp d (f a) (g a)) :
    Amp d (Ex p f) (Ex p g) := ⟨rt_Ex_le_add p fun a _ => (h a).1, rt_Ex_le_add p fun a _ => (h a).2⟩

theorem Amp.wp {B : Type} [Fintype B] {m : KProg B α} (hm : Sub m) {f g : α → Vec B → ℝ≥0∞} {d}
    (h : ∀ a φ, Amp (d * rt (nsq φ)) (f a φ) (g a φ)) (ψ) :
    Amp (d * rt (nsq ψ)) (wp m f ψ) (wp m g ψ) :=
  ⟨rt_wp_le_mul hm (Always.of_forall _ (fun a φ => (h a φ).1) ψ),
    rt_wp_le_mul hm (Always.of_forall _ (fun a φ => (h a φ).2) ψ)⟩

/-- The signs are calm in `rel` and do not depend on the other registers. -/
def Frame (rel : Q → Prop) (e : ℝ≥0∞) (s : Db R M → Bool) : Prop :=
  ∀ x : M.D, Calm s x (open Classical in if rel x then e else 0)

theorem step_near (rel : Q → Prop) {e} {s : Db R M → Bool} (hs : Frame rel e s) (x : CX R M β) (L) :
    ∃ s' : CR x × Log Q R → Db R M → Bool, (∀ o, Frame rel e (s' o)) ∧
      ∀ G : CR x × Log Q R → Vec (Bas R M) → ℝ≥0∞, (∀ o, Eff (G o)) → ∀ ψ,
        Amp (wx (E := Unit) rel (.inl x) * (8 * rt (2 * e)) * rt (nsq ψ))
          (wp (coX x L) (fun o φ => G o (sign (s' o) φ)) ψ) (wp (coX x L) G (sign s ψ)) := by
  classical
  have zero : ∀ y : M.D, ¬ rel y → Calm s y 0 := fun y hy => by simpa [hy] using hs y
  have pos : ∀ y : M.D, Calm s y e := fun y db => (hs y db).trans (by split_ifs <;> simp)
  rcases x with ((I | q) | (q | ⟨q, r⟩)) | g
  · refine ⟨fun _ => s, fun _ => hs, fun G _ ψ => ?_⟩
    simp only [coX, co, wp_query, wp_pure, sign_onW]; exact Amp.refl _ _
  · refine ⟨fun _ => s, fun _ => hs, fun G hG ψ => ?_⟩
    simp only [coX, co, wp_map, wp_apply]
    have := Amp.sum (ι := Unit) (fun _ => hG ((), L)) (fun _ => sign s (cquery L q ψ))
      fun _ => cquery L q (sign s ψ)
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    refine this.mono ?_
    by_cases h : ∃ w c, q.at' w = some c ∧ rel c
    · simpa [wx, h] using comm_cquery (fun _ y _ => pos y) ψ
    · refine (comm_cquery (e := 0) (fun w y hy => zero y fun hr =>
        h ⟨w, _, (target_eq_some.1 hy).1, hr⟩) ψ).trans (by simp)
  · cases hL : L.get q with
    | some r =>
      refine ⟨fun _ => s, fun _ => hs, fun G _ ψ => ?_⟩
      simp only [coX, co, cread, hL, wp_pure]; exact Amp.refl _ _
    | none =>
      by_cases h : q ∈ M.D
      · refine ⟨fun o db => s (update db ⟨q, h⟩ (some o.1)), fun o y db => ?_, fun G hG ψ => ?_⟩
        · by_cases hy : y = ⟨q, h⟩
          · subst hy; simp [Pr]
          · simp only [update_comm hy]; exact hs y _
        · simp only [coX, co, cread, hL, h, dif_pos, wp_map, wp_measure, LinearMap.comp_apply]
          refine (Amp.sum (fun r => hG (r, ⟨q, r⟩ :: L)) _ _).mono ?_
          by_cases hr : rel q
          · refine (comm_read (pos ⟨q, h⟩) ψ).trans ?_
            simp only [wx, hr, if_true, Nat.cast_one, one_mul]; gcongr; norm_num
          · exact (comm_read (zero ⟨q, h⟩ hr) ψ).trans (by simp)
      · refine ⟨fun _ => s, fun _ => hs, fun G _ ψ => ?_⟩
        simp only [coX, co, cread, hL, h, dif_neg, not_false_eq_true, wp_map, wp_coin]
        exact Amp.refl _ _
  · exact ⟨fun _ => s, fun _ => hs, fun G _ ψ => Amp.refl _ _⟩
  · refine ⟨fun _ => s, fun _ => hs, fun G _ ψ => ?_⟩
    rw [wp_coX_meas, wp_coX_meas, wp_cmeas_sum, wp_cmeas_sum]
    simp only [sign_proj]; exact Amp.refl _ _

theorem Frame.xor {rel : Q → Prop} {e e'} {s : Db R M → Bool} (h : Frame rel e s)
    {g : Part R → β} (hg : Insens rel e' g) (θ : β → Bool) (L) :
    Frame rel (e + e') fun db => xor (s db) (θ (g (view L db))) := fun x db => by
  have h₂ : Pr (unif R x.1) (fun u => g (view L (update db x (some u))) ≠ g (view L (update db x none)))
      ≤ open Classical in if rel x then e' else 0 := by
    by_cases hL : L.get x.1 = none
    · simp only [view_update x hL]
      split_ifs with hr
      · exact hg.rel _ _ hr
      · simp [hg.off _ _ _ hr, Pr]
    · simp [view_update_shadow hL, Pr]
  refine le_trans (Pr_mono _ fun u _ hu => ?_) ((Pr_or _ _ _).trans
    ((add_le_add (h x db) h₂).trans (by split_ifs <;> simp)))
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hu (by simp only [hc.1, hc.2])

theorem skip_near_aux {rel : Q → Prop} {e E₀ : ℝ≥0∞} {g : E → Part R → β}
    (hg : ∀ a, Insens rel e (g a)) {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a))
    (hb : ∀ a, Blind (f a)) (c : GameE R M β E α) {T n : ℕ} (hT : c.Cost (wx rel) T)
    (hn : c.Cost wm n) {e₀ s} (hs : Frame rel e₀ s) (he : e₀ + n * e ≤ E₀) (L ψ) :
    Amp (T * (8 * rt (2 * E₀)) * rt (nsq ψ))
      (wp ((skip c).sim coX L) f ψ) (wp ((drop g c).sim coX L) f (sign s ψ)) := by
  induction c generalizing T n e₀ s L ψ with
  | pure a => show Amp _ (f (a, L) ψ) (f (a, L) (sign s ψ)); rw [hb]; exact Amp.refl _ _
  | sample p k ih => exact Amp.ex p fun b => ih b (hT.of_sample b) (hn.of_sample b) hs he L ψ
  | query x k ih =>
    obtain ⟨h₁, hT⟩ := hT.of_query
    obtain ⟨h₂, hn⟩ := hn.of_query
    rcases x with x | a
    · obtain ⟨s', hs', h⟩ := step_near rel hs x L
      show Amp _ (wp ((Comp.query x fun r => skip (k r)).sim coX L) f ψ)
        (wp ((Comp.query x fun r => drop g (k r)).sim coX L) f (sign s ψ))
      rw [wp_sim_query, wp_sim_query]
      refine ((Amp.wp (sub_coX x L) (fun o φ => ih o.1 (hT o.1) (hn o.1) (hs' o) he o.2 φ) ψ).trans
        (h _ (fun o => Eff.wp (Sub.sim sub_coX (drop g (k o.1)) o.2) hf) ψ)).mono ?_
      have hw : wx (E := Unit) rel (.inl x) = wx (E := E) rel (.inl x) := by
        rcases x with ((I | q) | (q | ⟨q, r⟩)) | g <;> rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₁
      rw [hw, Nat.cast_add, add_mul, add_mul, add_comm]
      have : rt (2 * e₀) ≤ rt (2 * E₀) := rt_mono (by gcongr; exact le_self_add.trans he)
      rw [Nat.add_sub_cancel_left]
      gcongr
    · show Amp _ (wp ((skip (k ())).sim coX L) f ψ)
        (wp ((Comp.query (.inr (g a)) fun _ => drop g (k ())).sim coX L) f (sign s ψ))
      rw [wp_sim_query, wp_coX_meas]
      obtain ⟨ι, p, θ, e⟩ := wp_cmeas_signs (g a) L (Eff.wp (Sub.sim sub_coX (drop g (k ())) L) hf) (sign s ψ)
      rw [e, ← ex_const p (wp ((skip (k ())).sim coX L) f ψ)]
      refine Amp.ex p fun i => ?_
      rw [sign_sign]
      refine ih () (hT ()) (hn ()) (hs.xor (hg a) (θ i) L) (le_trans (le_of_eq ?_) he) L ψ
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₂
      simp [wm, add_mul, add_assoc]

/-- `n` measurements whose outcomes are dropped, among `T` queries. -/
theorem skip_near_drop {rel : Q → Prop} {e : ℝ≥0∞} {g : E → Part R → β}
    (hg : ∀ a, Insens rel e (g a)) {c : GameE R M β E α} {T n : ℕ} (hT : c.Cost (wx rel) T)
    (hn : c.Cost wm n) {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a))
    (hb : ∀ a, Blind (f a)) (L ψ) :
    Amp (T * (8 * rt (2 * n * e)) * rt (nsq ψ))
      (wp ((skip c).sim coX L) f ψ) (wp ((drop g c).sim coX L) f ψ) := by
  have := skip_near_aux hg hf hb c hT hn (e₀ := 0) (s := fun _ => false)
    (fun x db => by simp [Pr]) (zero_add _).le L ψ
  rwa [sign_false, ← mul_assoc 2] at this

/-- The games agree until an outcome is not `ok`. -/
theorem drop_le_guard (g : E → Part R → β) (ok : E → β → Prop) (c : GameE R M β E α)
    {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) (L ψ) :
    wp ((drop g c).sim coX L) (out fun o => v o.1) ψ ≤
      wp ((guard g ok c).sim coX L) (out fun o => o.1.elim 0 v) ψ +
      wp ((guard g ok c).sim coX L) (out fun o => o.1.elim 1 fun _ => 0) ψ := by
  rw [← wp_add]
  induction c generalizing L ψ with
  | pure a => exact le_self_add
  | sample p k ih => exact ex_mono _ fun b _ => ih b L ψ
  | query x k ih =>
    rcases x with x | a
    · show wp ((Comp.query x fun r => drop g (k r)).sim coX L) _ ψ ≤ _
      simp only [guard, wp_sim_query]
      exact wp_mono (coX x L) (fun o φ => ih o.1 o.2 φ) ψ
    · show wp ((Comp.query (.inr (g a)) fun _ => drop g (k ())).sim coX L) _ ψ ≤ _
      simp only [guard, wp_sim_query]
      refine wp_mono _ (fun o φ => ?_) ψ
      split_ifs
      · exact ih () o.2 φ
      · simpa [out] using (Eff.wp (Sub.sim sub_coX (drop g (k ())) o.2)
          (Eff.out fun o : α × Log Q R => hv o.1)).le φ

/-- On every path from table `L`, `pre` holds of the table at each mark and `post` at the end. -/
def Tri (pre : E → Log Q R → Prop) :
    GameE R M β E α → Log Q R → (α → Log Q R → Prop) → Prop
  | .pure a, L, post => post a L
  | .query (.inl (.inl (.inr (.ask q)))) k, L, post =>
    ∀ r, (L.get q = some r → Tri pre (k r) L post) ∧
      (L.get q = none → Tri pre (k r) (⟨q, r⟩ :: L) post)
  | .query (.inl (.inl (.inr (.prog q r)))) k, L, post => Tri pre (k ()) (⟨q, r⟩ :: L) post
  | .query (.inl (.inl (.inl _))) k, L, post => ∀ r, Tri pre (k r) L post
  | .query (.inl (.inr _)) k, L, post => ∀ r, Tri pre (k r) L post
  | .query (.inr e) k, L, post => pre e L ∧ Tri pre (k ()) L post
  | .sample p k, L, post => ∀ b ∈ p.support, Tri pre (k b) L post

/-- A run that stops ends in views that are not `Good`. -/
theorem guard_stop {g : E → Part R → β} {ok : E → β → Prop} {pre : E → Log Q R → Prop}
    {Good : Part R → Prop} (h : ∀ a L (db : Db R M), pre a L → Good (view L db) → ok a (g a (view L db)))
    {c : GameE R M β E α} {L post} (hc : Tri pre c L post) (ψ) :
    wp ((guard g ok c).sim coX L) (out fun o => o.1.elim 1 fun _ => 0) ψ ≤
      wp ((guard g ok c).sim coX L)
        (fun o φ => nsq (proj (fun b => ¬ Good (view o.2 b.2)) φ)) ψ := by
  classical
  induction c generalizing L ψ with
  | pure a => simp [guard, out]
  | sample p k ih => exact ex_mono _ fun b hb => ih b (hc b hb) ψ
  | query x k ih =>
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | g') | a <;> simp only [guard, wp_sim_query]
    · exact Finset.sum_le_sum fun j _ => ih j (hc j) _
    · simp only [coX, co, wp_map, wp_apply]; exact ih () (hc ()) _
    · cases hL : L.get q with
      | some r => simp only [coX, co, cread, hL, wp_pure]; exact ih r ((hc r).1 hL) _
      | none =>
        simp only [coX, co, cread, hL, wp_map]
        exact wp_mono _ (fun r φ => ih r ((hc r).2 hL) φ) ψ
    · exact ih () hc _
    · rw [wp_coX_meas, wp_coX_meas]; exact wp_mono _ (fun r φ => ih r (hc r) φ) ψ
    · rw [wp_coX_meas, wp_coX_meas, wp_cmeas_sum, wp_cmeas_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · exact ih () hc.2 _
      · simp only [Comp.sim_pure, wp_pure, out, Option.elim, one_mul]
        refine le_of_eq (congrArg nsq (funext fun b => ?_))
        by_cases hb : outcome (g a) L b = i
        · have : ¬ Good (view L b.2) := fun hg => hi (hb ▸ h a L b.2 hc.1 hg)
          simp [proj_apply, this]
        · simp [proj_apply, hb]

/-- Online extraction. `δ` bounds the weight of the views that are not `Good` at the end of the game
with extraction; the search theorem supplies it. -/
theorem online {rel : Q → Prop} {e δ : ℝ≥0∞} {g : E → Part R → β} {ok : E → β → Prop}
    {pre : E → Log Q R → Prop} {Good : Part R → Prop} (hg : ∀ a, Insens rel e (g a))
    (h : ∀ a L (db : Db R M), pre a L → Good (view L db) → ok a (g a (view L db)))
    {c : GameE R M β E α} {T n : ℕ} (hT : c.Cost (wx rel) T) (hn : c.Cost wm n) {L post}
    (hc : Tri pre c L post) {ψ} (hδ : wp ((guard g ok c).sim coX L)
      (fun o φ => nsq (proj (fun b => ¬ Good (view o.2 b.2)) φ)) ψ ≤ δ)
    {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (wp ((skip c).sim coX L) (out fun o => v o.1) ψ) ≤
      rt (wp ((guard g ok c).sim coX L) (out fun o => o.1.elim 0 v) ψ + δ) +
        T * (8 * rt (2 * n * e)) * rt (nsq ψ) :=
  (skip_near_drop hg hT hn (fun a => Eff.out (fun o => hv o.1) a) (Blind.out _) L ψ).1.trans <| by
    gcongr
    exact rt_mono ((drop_le_guard g ok c hv L ψ).trans
      (add_le_add le_rfl ((guard_stop h hc ψ).trans hδ)))

end Sylvanite.Quantum
