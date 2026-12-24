import Graupel.Keygen.Whole.Statement.Stored
import Graupel.Keygen.Whole.Proof.Facts
import Graupel.Keygen.Whole.Proof.Trials
import Graupel.Keygen.Whole.Proof.Join
import Graupel.Keygen.Whole.Proof.Orders
import Graupel.Keygen.Whole.Proof.Mirrors.Points
/-! # Key generation: what the parties store is true -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold Common.Hop Early _root_.Graupel.Keygen.Whole.Order
open Checks (P' OnPoly primeQ)
open Graupel.Proof.Text (leaves_then leaves_via)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group
namespace Storing
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-! ## The run up to the adversary's output -/
section
variable (A : Adversary T N C loads F)
def stages (w : Held) (s : Run) : PMF ((Forgery types × Stage T N F) × Answers) :=
  lawWith (ro dist) ((A ()).serve (fixed T N C loads F w 0) (none, s, firstConfig T N C F, [])) fun _ => none
/-- The mean of φ over all draws. -/
def draws (φ : Made → Draw → (Fin 4 → Coin) → Others → ℝ≥0∞) : ℝ≥0∞ :=
  mean Made.law fun κ => mean Draw.law fun f => mean (unif (Fin 4 → Coin)) fun ω => mean Others.law fun R => φ κ f ω R
theorem draws_eq (ψ : Made → Held → Run → ℝ≥0∞) :
    (mean Drawn.law fun d => mean (indep fun _ => Draw.law) fun f => mean (unif _) fun x => mean (unif _) fun K =>
      ψ d.made d.whole (Early.opening f x K)) = draws fun κ f ω R => ψ κ ((real κ f).whole ω R) ((real κ f).start N C R) := by
  simp only [mean_comm Drawn.law]
  rw [draws, mean_indep_update _ (lead N C)]
  simp only [whole_eq, start_eq, Drawn.law, Others.law, mean_bind', mean_pure']
  refine Eq.trans (congrArg _ (funext fun f => congrArg _ (funext fun _ => ?_))) (reorder ..)
  refine (mean_unif_add (Pi.single (lead N C) fun j => Tamper.away C j • f.dealt) _).trans ?_
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_unif_add ..)))
theorem trial_eq (test : Made → (host T N C loads F).S → Prop) : .ofReal ((host T N C loads F).trial N C A test) =
    draws fun κ f ω R => mean (stages A ((real κ f).whole ω R) ((real κ f).start N C R))
      fun r => ind (test κ (shown T N C loads F ((real κ f).whole ω R) r.1.2).2) := by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  rw [Host.trial, Env.ofReal_pr, Env.law_true, same,
    ← draws_eq fun κ w s => mean (stages A w s) fun r => ind (test κ (shown T N C loads F w r.1.2).2)]
  refine (mean_pure ..).trans ?_
  iterate 4 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i d f x K
  have := serve_abs_on (shown T N C loads F d.whole) (fixed_shown T N C loads F d.whole) (fixed_waits T N C loads F d.whole 0) (A ())
    (none, Early.opening f x K, firstConfig T N C F, []) fun _ _ => rfl
  refine (mean_lawWith_map _ _ _ ((A ()).serve (known N C (host T N C loads F) d.whole) _) _).trans ?_
  exact (congrArg (fun p => mean (lawWith _ p _) _) this.symm).trans (mean_lawWith_map ..)
theorem overall_eq (φ : Made → Draw → (Fin 4 → Coin) → Others → Run → ℝ≥0∞) :
    overall T N C loads F A (fun κ f ω R r => φ κ f ω R r.2) = draws fun κ f ω R =>
      mean (stages A ((real κ f).whole ω R) ((real κ f).start N C R))
        fun r => φ κ f ω R (r.1.2.2.1.holding N C r.1.2.1 ((real κ f).whole ω R)) := by
  unfold overall draws
  iterate 4 refine congrArg _ (funext fun _ => ?_)
  refine (mean_map ..).trans ((mean_lawWith_seq ..).trans (congrArg _ (funext fun r => ?_)))
  refine (mean_lawWith_seq ..).trans ((congrArg _ (funext fun _ => mean_pure ..)).trans ?_)
  dsimp only; exact mean_const ..
end

/-! ## The state of signing holds what was stored -/
theorem move_keeps (x : Move (scheme F T N)) (g : Config (scheme F T N)) :
    Leaves (fun r => r.2.log.pub = g.log.pub ∧ ∀ j, State.secrets (r.2.state j) = State.secrets (g.state j))
      ((model F T N).answer x g) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact fun _ => ⟨rfl, fun _ => rfl⟩
  · rw [IdealKeygen.Seeding.step_form]
    split_ifs
    swap; · exact ⟨rfl, fun _ => rfl⟩
    have own : Leaves (·.2.secrets = State.secrets (g.state i)) (Out.moved (g.state i) n x) := by
      rw [show Out.moved (g.state i) n x = Out.seat (State.secrets (g.state i)) <$> Out.moved (g.state i) n x from Out.moved_keys ..]
      exact leaves_map _ fun _ => rfl
    refine fun _ => leaves_then (leaves_via own _) fun y e => ⟨rfl, fun j => ?_⟩
    by_cases h : j = i
    · subst h; exact (congrArg State.secrets (update_self j y.2 g.state)).trans e
    · exact congrArg State.secrets (update_of_ne h ..)
  · rw [Model.answer, if_neg fun c => c.1]; exact ⟨rfl, fun _ => rfl⟩
  · exact x.elim
variable (C) in
/-- Each party that has stored holds its secrets on the view of round 31, and the log holds the table of this view. -/
def Holds (s : Run) (g : Config (scheme F T N)) : Prop := ∀ j ∈ honest N C, s.round j = 32 →
  State.secrets (g.state j) = s.secrets T N C j (s.at N C 31) ∧ g.log.pub = (s.at N C 31).table
theorem holds_step {s : Run} {i x t y} {g : Config (scheme F T N)} (e : Stepped T N C loads s i x t y) (hi : i ∈ honest N C)
    (o : Orderly T N C loads s t) (h : Holds C s g) :
    Holds C y.2 ((y.1.bind Sum.getRight?).elim g fun p => ⟨{ g.log with pub := p.table },
      update g.state i ⟨{ p with share := p.share + (0 : Party → RQ) i }, fun _ => .idle, fun _ => none⟩, ()⟩) := by
  intro j hj r
  cases e with
  | ignored => exact h j hj r
  | failed =>
    have n : j ≠ i := fun c => by subst c; simp at r
    exact h j hj ((update_of_ne n ..).symm.trans r)
  | stored handle keys hx hι hp =>
    subst hx
    have v : s.view i = s.at N C 31 := (at_eq hi hp.1).symm
    refine ⟨?_, congrArg View.table v⟩
    by_cases c : j = i
    · subst c
      refine (congrArg State.secrets (update_self j _ g.state)).trans ?_
      rw [v, Pi.zero_apply, add_zero]; rfl
    · have r : s.round j = 32 := (update_of_ne c ..).symm.trans r
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (o.stored j hj r).1
      refine ((congrArg State.secrets (update_of_ne c ..)).trans (h j hj r).1).trans ?_
      unfold Run.secrets
      rw [hz]; rfl
  | sent v' u ht hι =>
    have := ht.range
    rw [send_round, note_round] at r
    by_cases c : j = i
    · subst c; rw [update_self] at r; omega
    · rw [update_of_ne c] at r
      obtain ⟨-, v, -, echo, -⟩ := o.stored j hj r
      have := o.range i 31 v (echo i hi); omega
theorem holds_answer {w x} {u : Stage T N F} {t r} (hr : r ∈ (lawWith (ro dist) (fixed T N C loads F w 0 x u) t).support)
    (o : Orderly T N C loads (u.2.1.holding N C u.1 w) r.2) (h : Holds C u.2.1 u.2.2.1) : Holds C r.1.2.2.1 r.1.2.2.2.1 := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_move m n _ ▸ hr)
    simp only [host] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      obtain ⟨a, b⟩ := lawWith_leaves (leaves_via (move_keeps m g) _) _ z hz
      exact fun j hj e => ⟨(b j).trans (h j hj e).1, a.trans (h j hj e).2⟩
    · rw [mem_lawWith_pure.1 hy]; exact h
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_stream z n _ ▸ hr)
    dsimp only; rw [(answer_stream hy).1]; exact h
  · rw [fixed_step] at hr
    split_ifs at hr with hi
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact holds_step (stepped hy).1 hi o h
    · rw [mem_lawWith_pure.1 hr]; exact h
  · rw [fixed_name] at hr
    rw [mem_lawWith_pure.1 hr]
    cases n with
    | none => exact fun _ _ => nofun
    | some _ => exact h
theorem reached (orders : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) (L : Lead) (R w) :
    ∀ r ∈ (stages A w (L.start N C R)).support,
      Orderly T N C loads (r.1.2.2.1.holding N C r.1.2.1 w) r.2 ∧ Holds C r.1.2.2.1 r.1.2.2.2.1 := fun r hr => by
  obtain ⟨start, step, -⟩ := orders T N C loads E F fit
  have := lawWith_serve_inv (Inv := fun (u : Stage T N F) t => Orderly T N C loads (u.2.1.holding N C u.1 w) t ∧
      (u.1 = none → ∀ j, u.2.1.round j = 21) ∧ Holds C u.2.1 u.2.2.1) (fun x u t h r hr => by
    obtain ⟨a, b, c⟩ := step w 0 x (u, t) h.1 h.2.1 _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
    exact ⟨a, b, holds_answer hr (orderly_mono c h.1) h.2.2⟩)
    _ ⟨start L R w _, fun _ _ => rfl, fun _ _ e => absurd (show 21 = 32 from e) (by decide)⟩ r hr
  exact ⟨this.1, this.2.2⟩

/-! ## A true upload gives a true store -/
variable {κ : Made} {f : Draw} {ω : Fin 4 → Coin} {R : Others} {s : Run} {t : Answers}
theorem true_table (chains : Chains) (fit : Fit T N C) (hf : f ∈ Draw.law.support) {v : View}
    (set : Settled T N C s t v) (coin : v.coin = ω) (item : ¬ (uploaded T N C (real κ f) ω R s v).False T) (good : Join.Good κ) :
    TrueTable T κ v.table := by
  obtain ⟨e1, e2⟩ := set.seeds
  rw [coin] at e1 e2
  obtain ⟨⟨a, b, c⟩, d, e⟩ := TrueUpload.both (P := ⟨ω, v.table.A, (v.table.halvesSk, v.table.halvesOk), v.bits, v.weights, v.factors⟩)
    fit good.2.1 (chains.2 _ _ f hf) (by unfold Public.table; dsimp only; rw [← e1, ← e2]) item
  exact ⟨good.2.2, congrArg (·.t) a, _, _, d, e, c, b⟩
theorem true_shares (pos : 0 < T) {v : View} (item : ¬ (uploaded T N C (real κ f) ω R s v).False T) {S : Finset Party}
    (hS : S ⊆ honest N C) {x : Party → RQ} (hx : ∀ j ∈ S, x j = (s.secrets T N C j v).share) : TrueShares T κ S x := fun l k => by
  simp only [Checks.Upload.False, not_or, not_exists, not_not] at item
  obtain ⟨p, p1, p2, p3⟩ := item.2.2.2.2 l k
  refine ⟨p + .C (v.opened (.ok k) : ZMod (primeQ l)), (Polynomial.degree_add_le ..).trans_lt
    (max_lt p1 (Polynomial.degree_C_le.trans_lt (Nat.cast_pos.2 pos))), ?_, fun i hi => ?_⟩
  · rw [Polynomial.eval_add, Polynomial.eval_C, p2, Int.cast_sub]
    exact (sub_add_cancel ..).trans (congrArg (fun y => (κ.value y : ZMod (primeQ l))) (places.symm_apply_apply (.ok k)))
  · have e (z : ZQ) : (z.val : ZMod (primeQ l)) = ZMod.castHom (Mirror.primeQ_dvd l) (ZMod (primeQ l)) z := by
      rw [ZMod.castHom_apply, ZMod.natCast_val]
    rw [Polynomial.eval_add, Polynomial.eval_C, p3 i (image_subset_image hS hi)]
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have back (c) : coefficients (coefficientElement c) = c := by
      rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    have n : Fin.ofNat 128 (j.val + 1 - 1) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    simp only [uploaded, n, hx j hj, Run.secrets, back, e, map_add, map_intCast, add_comm]
theorem true_store (chains : Chains) (fit : Fit T N C) (hf : f ∈ Draw.law.support) (o : Orderly T N C loads s t)
    (set : Settled T N C s t (s.at N C 31)) (right : Right T N C (real κ f) ω R s) (good : Join.Good κ) {g : Config (scheme F T N)}
    (h : Holds C s g) : TrueStore T N C F κ s g := by
  obtain ⟨i, hi, e⟩ := o.someone right.1.1
  refine ⟨(h i hi e).2 ▸ true_table chains fit hf set right.1.2.1 right.2 good,
    true_shares (Nat.zero_lt_of_lt fit.2.2) right.2 (filter_subset ..) fun j hj => ?_, (s.stored.getD 0).1, fun j hj => ?_⟩ <;>
    obtain ⟨a, b⟩ := h j (mem_filter.1 hj).1 (mem_filter.1 hj).2
  · exact congrArg Secrets.share a
  · exact ⟨(congrArg Secrets.table a).trans b.symm, congrArg Secrets.handle a⟩
/-- A store is right on good secrets, or one of four events has come. -/
theorem cases_of (tested : Tested) (fit : Fit T N C) (set : Settled T N C s t (s.at N C 31)) (st : s.stored.isSome)
    (no : ¬ (Right T N C (real κ f) ω R s ∧ Join.Good κ)) :
    ((FalseRow N C (real κ f) ω R s ∨ FalseForm N C (real κ f) ω R s) ∨ FalseItem T N C (real κ f) ω R s) ∨
      κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s) := by
  by_contra all
  simp only [not_or, FalseRow, FalseForm, st, true_and, ne_eq, not_not] at all
  obtain ⟨⟨⟨⟨row, coin⟩, form⟩, item⟩, tail⟩ := all
  have form (x) : gap (real κ f) ω R (s.at N C 31) x = 0 := not_not.1 fun n => form ⟨coin, row, x, n⟩
  obtain ⟨bit, -, sized⟩ := tested.2 T N C _ ω R _ _ _ fit set form
  have good := not_not.1 fun n => tail ⟨bit, n⟩
  exact no ⟨⟨⟨st, coin, form⟩, fun n => item ⟨⟨st, coin, form⟩, sized good.1, n⟩⟩, bit, good⟩
end Storing
open Storing

theorem stores_of (orders : Orders) (mac : MacCheck) (forms : FormCheck) (tested : Tested) (items : ItemCheck)
    (chains : Chains) (tails : Tails) : Stores := fun T N C loads E F A qH M h1 h2 h3 counted => by
  have fit : Fit T N C := ⟨h1, h2, h3⟩
  have within : Within T N C loads F A (qH + M) := Join.both counted.1 counted.2
  have all := add_le_add (add_le_add (add_le_add (mac T N C loads E F A fit) (forms T N C loads E F A _ fit within))
    (items T N C loads E F A _ fit within)) tails
  have e : (mean Made.law fun κ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s))) =
      overall T N C loads F A fun κ _ _ _ _ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s)) := by
    simp only [overall, mean_const]
  rw [e, ← Join.overall_add, ← Join.overall_add, ← Join.overall_add, overall_eq A fun κ f ω R s =>
    ind (FalseRow N C (real κ f) ω R s) + ind (FalseForm N C (real κ f) ω R s) + ind (FalseItem T N C (real κ f) ω R s) +
      ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s))] at all
  have all := ((trial_eq A fun κ s => s.1.stored.isSome ∧ ¬ TrueStore T N C F κ s.1 s.2.1).trans_le
    (mean_mono _ fun κ _ => mean_mono _ fun f hf => mean_mono _ fun ω _ => mean_mono _ fun R _ => mean_mono _ fun r hr => by
      obtain ⟨o, h⟩ := reached orders fit A _ R _ r hr
      refine (ind_mono fun ⟨st, no⟩ => ?_).trans ((ind_or_le _ _).trans (add_le_add_left
        ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _)) _))
      have set := (orders T N C loads E F fit).2.2.2 _ _ o st
      exact cases_of tested fit set st fun c => no (true_store chains fit hf o set c.1 c.2 h))).trans all
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine all.trans ?_
  have small : (2 : ℝ) ^ (-139.9 : ℝ) ≤ 2 ^ (-138.9 : ℝ) := by gcongr <;> norm_num
  unfold checks
  push_cast
  have split (n : ℝ) : 3 * n / (P' : ℝ) ^ 12 = n / P' ^ 12 + 2 * n / P' ^ 12 := by ring
  have two : 2 / (P' : ℝ) ^ 3 = 1 / P' ^ 3 + 1 / P' ^ 3 := by ring
  rw [split, two]; linarith
theorem storesSome_of (stores : Stores) : StoresSome := fun T N C loads E F A qH M h1 h2 h3 counted =>
  (Trials.chance_le (host T N C loads F) N C A fun _ m _ c => ⟨c.1, c.2 _ m⟩).trans (stores T N C loads E F A qH M h1 h2 h3 counted)
end Graupel.Keygen.Whole
