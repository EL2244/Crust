import Common.Hops.Proof.On
import Rime.Proof.OpenSessions.OnceRun
open Common.Hop
noncomputable section
namespace Rime.Sess.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α : Type} (C' : PieceSet (setting ℓ W)) (c : Win)
theorem whole_real : (real (ℓ := ℓ) (W := W)).Whole := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem whole_fresh : (fresh ℓ W).Whole := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem whole_plain : (plain ℓ W).Whole := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem leaves_lift {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Empty Nothing α} (h : Leaves P p) :
    Leaves P (lift p : Prog Q R α) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask e => exact e.elim
theorem answer_grows (x) (s : State ℓ W) : Leaves (fun r => s.kept.log ⊆ r.2.kept.log) (answer real C' x s) := by
  have quiet {x} (hx : calm x) : Leaves (fun r => s.kept.log ⊆ r.2.kept.log) (answer real C' x s) := by
    rw [answer_calm C' whole_real hx]
    exact leaves_lift (leaves_mono (calm_keeps C' hx s) fun _ h => h.2.2.1 ▸ List.Subset.refl _)
  cases x with
  | s x => exact leaves_map _ fun _ => List.Subset.refl _
  | f y => exact leaves_map _ fun _ => List.Subset.refl _
  | request i l free x =>
    simp only [answer]; split
    · exact leaves_fmap (grows_step _ _ _ _ _ _ _)
    · exact List.Subset.refl _
  | _ => exact quiet trivial
def rest {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (p : Prog (Dealt.Call (Sig ℓ W)) (Replies ℓ W) Dealt.Output) (s : State ℓ W) :
    Prog Q R Bool := p.serve (answer m C') s >>= fun r => ending m c clear r.1 r.2
theorem rest_ask {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (x k s) :
    rest C' c m (.ask x k) s = answer m C' x s >>= fun r => rest C' c m (k r.1) r.2 := LawfulMonad.bind_assoc (m := Prog Q R) ..
def won {β : Type} (r : Bool × β) : ℝ≥0∞ := indB r.1
theorem won_le {β : Type} (r : Bool × β) : won r ≤ 1 := by unfold won indB; split <;> simp
theorem rest_zero (p) : ∀ (s : State ℓ W) T, ¬ s.kept.Clear → left (rest C' c real p s) T won = 0 := by
  induction p with
  | ret o =>
    intro s T n
    refine avg_zero _ fun r hr => ?_
    have : Leaves (· = false) (ending real c clear o s) := by
      unfold ending
      cases s.group with
      | none => exact decide_eq_false fun h => n h.2
      | some g =>
        exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (closed_grows.mu _ _ s.kept) fun _ e => decide_eq_false fun h => n (Clear.of h.2 e)
    rw [won, leaves_of_path this r hr]; rfl
  | draw q k ih => exact fun s T n => (avg_then ..).trans (avg_zero _ fun b _ => ih b s T n)
  | ask x k ih =>
    intro s T n
    rw [rest_ask, left, lazyT_bind, avg_then]
    exact avg_zero _ fun r hr => ih _ _ _ fun cl => n (Clear.of cl (leaves_of_path (answer_grows C' x s) r hr))
theorem keep_ending (o) (s : State ℓ W) : Keep (ending real c clear o s) (ending (fresh ℓ W) c clear o s) Eq := by
  unfold ending
  cases s.group with
  | none => exact .pure rfl
  | some g =>
    refine Keep.bind (S := Eq) ?_ fun _ _ e => e ▸ (closed_keep.mu _ _ s.kept).bind fun _ _ e => e ▸ .pure rfl
    rw [verdict_via, verdict_via (fresh ℓ W).f]; exact keep_via _
theorem rest_le (few : ℓ.K + 4 ≤ 160) (p) : ∀ (s : State ℓ W) T T', Agree T T' → Inv s.links (made s.log) s.kept T →
    left (rest C' c real p s) T won ≤ right (rest C' c (fresh ℓ W) p s) T' won + owed W (made s.log) := by
  induction p with
  | ret o => exact fun s T T' ag _ => (keep_ending c o s T T' won won ag fun _ _ _ _ e _ _ => e ▸ le_rfl).trans le_self_add
  | draw q k ih =>
    intro s T T' ag i
    refine (avg_then ..).trans_le ((avg_le_avg fun b _ => ih b s T T' ag i).trans_eq ?_)
    rw [avg_add]; exact congrArg (· + _) (avg_then ..).symm
  | ask x k ih =>
    intro s T T' ag i
    have kept (h : Keep (answer real C' x s) (answer (fresh ℓ W) C' x s) Eq)
        (l : Leaves (fun r => r.2.links = s.links ∧ r.2.log = s.log ∧ r.2.kept.log = s.kept.log) (answer real C' x s)) :
        left (rest C' c real (.ask x k) s) T won ≤ right (rest C' c (fresh ℓ W) (.ask x k) s) T' won + owed W (made s.log) := by
      rw [rest_ask, rest_ask, left, right, lazyT_bind, lazyT_bind, avg_then, avg_then, ← avg_add]
      refine le_trans (avg_le_avg (F' := fun r => if r.1.2.links = s.links ∧ r.1.2.log = s.log ∧ r.1.2.kept.log = s.kept.log
        then left (rest C' c real (k r.1.1) r.1.2) r.2 won else 0) fun r hr => (if_pos (leaves_of_path l r hr)).ge)
        (h T T' _ _ ag fun a b T₁ T₁' e ag z => ?_)
      subst e; dsimp only; split
      · rename_i e
        rw [← e.2.1]
        exact ih a.1 a.2 T₁ T₁' ag (by rw [e.1, e.2.1]; exact i.grow (e.2.2 ▸ List.Subset.refl _) z)
      · exact zero_le
    have quiet (hx : calm x) := kept (by rw [answer_calm C' whole_real hx, answer_calm C' whole_fresh hx]; exact keep_lift _)
      (by rw [answer_calm C' whole_real hx]; exact leaves_lift (leaves_mono (calm_keeps C' hx s) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
    cases x with
    | s x => exact kept ((keep_h x _ _).map _) (leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩)
    | f y => exact kept ((keep_f y).map _) (leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩)
    | request j l free x =>
      rcases hg : s.group with _ | g
      · exact kept (by simp only [answer, hg]; exact .pure rfl) (by simp only [answer, hg]; exact ⟨rfl, rfl, rfl⟩)
      rcases hE : s.shares j with _ | E
      · exact kept (by simp only [answer, hg, hE]; exact .pure rfl) (by simp only [answer, hg, hE]; exact ⟨rfl, rfl, rfl⟩)
      rw [rest_ask, rest_ask]
      simp only [left, right, answer, hg, hE, lazyT_bind, lazyT_map, avg_then, avg_map, comp_def]
      exact step_pot (l := (j, l)) C' g ⟨j, s.ks j, E⟩ few rfl s.log (fun h => made_lt (Bool.and_elim_right h)) x s.kept T T' _ _ i ag
        (fun _ => avg_le_one _ won_le) (fun r n => rest_zero C' c _ _ _ n) fun a K T₁ T₁' ag i => ih _ _ _ _ ag i
    | _ => exact quiet trivial
theorem lazy_won {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (T) : lazy ν p T true = avg (lazyT ν p T) won := by
  rw [lazy_eq_map, ← avg_true, avg_map]; rfl
theorem logged_le (few : ℓ.K + 4 ≤ 160) (B : Player ℓ W) :
    (logged C' c clear).chance B ≤ (low C' (fresh ℓ W) c clear).chance B + W.qOff ^ 2 / 2 ^ 384 := by
  have main : left (play first (answer real C') (ending real c clear) B) (fun _ => none) won ≤
      right (play first (answer (fresh ℓ W) C') (ending (fresh ℓ W) c clear) B) (fun _ => none) won + owed W 0 := by
    simp only [left, right, play, first, starts, lazyT_bind, lazyT_map, avg_then, avg_map, comp_def, sample, lazyT_draw,
      lazyT_ret, avg_pure, ← avg_add]
    refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun ks _ => ?_
    have := rest_le C' c few (B (rho, A, fun i => (W.identity.gen (ks i)).1)) (.start rho A ks fun i => (W.identity.gen (ks i)).1) (fun _ => none)
      (fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩ ⟨[], [], fun _ => 0, ⟨le_rfl, le_rfl, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩,
        fun _ _ h => (h rfl).elim, fun _ _ h => by simp [Read] at h⟩
    simp only [left, right, rest, lazyT_bind, avg_then, ← avg_add] at this
    exact this
  rw [logged, low, gameBy, gameBy, chance_on, chance_on, lazy_won, lazy_won]
  have top : owed W 0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [eps])
  have one := avg_le_one (lazyT (laws fipsLaw Own.law) (play first (answer (fresh ℓ W) C') (ending (fresh ℓ W) c clear) B) fun _ => none) won_le
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top one
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, top⟩) main).trans_eq ?_
  rw [ENNReal.toReal_add fin top]
  simp [owed, eps, div_eq_mul_inv]

def Sub (K K' : Kept ℓ W) : Prop := ∃ l, l ⊆ K.log ∧ K' = { K with log := l }
def Drop (g : (z : Bytes ⊕ Own ℓ W) → Low ℓ W z) {α : Type} (p p' : M ℓ W (Low ℓ W) α) : Prop := ∀ K K' F F', Sub K K' →
  (∀ a K₁ K₁', Sub K₁ K₁' → F (a, K₁) ≤ F' (a, K₁')) → avg (fixed g (p K)) F ≤ avg (fixed g (p' K')) F'
variable (g : (z : Bytes ⊕ Own ℓ W) → Low ℓ W z)
theorem drop_map {β : Type} (p : PR ℓ W β) (f : β → Kept ℓ W → α × Kept ℓ W)
    (h : ∀ b K K', Sub K K' → (f b K).1 = (f b K').1 ∧ Sub (f b K).2 (f b K').2) :
    Drop g (fun K => (f · K) <$> p) fun K => (f · K) <$> p := fun K K' F F' s k => by
  rw [fixed_map, fixed_map, avg_map, avg_map]
  refine avg_le_avg fun b _ => ?_
  have := k (f b K).1 _ _ (h b K K' s).2
  rwa [show ((f b K).1, (f b K').2) = f b K' from Prod.ext (h b K K' s).1 rfl] at this
theorem Sub.note {K K' : Kept ℓ W} (h : Sub K K') (x d) : Sub (K.note x d) (K'.note x d) := by
  obtain ⟨l, e, rfl⟩ := h; exact ⟨(x, d) :: l, List.cons_subset_cons _ e, rfl⟩
theorem drop_up (p : PR ℓ W α) : Drop g (up p) (up p) := drop_map g p (·, ·) fun _ _ _ s => ⟨rfl, s⟩
theorem drop_pure (f : Kept ℓ W → α × Kept ℓ W) (h : ∀ K K', Sub K K' → (f K).1 = (f K').1 ∧ Sub (f K).2 (f K').2) :
    Drop g (fun K => pure (f K)) fun K => pure (f K) := drop_map g (pure ()) (fun _ => f) fun _ => h
theorem closed_drop : Closed (fresh ℓ W) (plain ℓ W) (Drop g) where
  pure a := drop_pure g (a, ·) fun _ _ s => ⟨rfl, s⟩
  bind h h' K K' F F' s k := by
    simp only [run_bind, fixed_bind, avg_then]
    exact h K K' _ _ s fun a K₁ K₁' s₁ => h' a K₁ K₁' F F' s₁ k
  look x := drop_map g (base false x) (fun v K => (v, (mark x v).elim K (K.note (.inl x)))) fun v _ _ s =>
    ⟨rfl, by cases mark x v <;> [exact s; exact s.note ..]⟩
  ask x := drop_up g (base false x)
  mu k msg K K' F F' s h := by
    simp only [run_muOf, fixed_bind, avg_then, fixed_pure, avg_pure]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => h _ _ _ (s.note ..)
  number n := drop_pure g (fun K => (K.next, { K with next := K.next + n })) fun _ _ ⟨l, e, z⟩ => z ▸ ⟨rfl, l, e, rfl⟩
  close st x n := drop_map g (st.read (base false) x)
    (fun v K => (v, { K.note (.inl (st.pt x)) (st.digest v) with made := update K.made n x })) fun _ _ _ ⟨_, e, z⟩ =>
      z ▸ ⟨rfl, _, List.cons_subset_cons _ e, rfl⟩
  «show» _ n _ := drop_pure g (fun K => (K.made n, K)) fun _ _ ⟨l, e, z⟩ => z ▸ ⟨rfl, l, e, rfl⟩
  renew _ _ k _ := drop_pure g (some k, ·) fun _ _ s => ⟨rfl, s⟩
  results _ _ _ _ _ _ := drop_up g _
  eager _ _ _ _ _ _ := drop_up g _
theorem drop_seeds (gid) (i : Parties ℓ) : Drop g ((fresh ℓ W).seeds gid i) ((plain ℓ W).seeds gid i) := fun K K' F F' ⟨l, e, z⟩ k => by
  change avg (fixed g (.draw (unif Seed) _)) F ≤ _
  rw [fixed, avg_then]
  refine (avg_le_avg fun f _ => ?_).trans (avg_const ..).le
  exact drop_up g _ (K.note (.inl (.offer gid i f)) (g (.inr (.h (.offer gid i f))))) K' F F'
    ⟨l, List.Subset.trans e (List.subset_cons_self ..), z⟩ k
theorem drop_step (G a room x s) : Drop g (step (fresh ℓ W) C' G a room x s) (step (plain ℓ W) C' G a room x s) :=
  (closed_drop g).step _ _ _ _ _ _ (drop_seeds g _ _) (fun _ => drop_up g (sample (unif Coins)))
    (fun msg rnd => drop_up g ((plain ℓ W).sign a.i a.ks msg rnd))
    fun y => drop_pure g (fun K => ((), { K with passed := y :: K.passed })) fun _ _ ⟨l, e, z⟩ => z ▸ ⟨rfl, l, e, rfl⟩
theorem fresh_le (B : Player ℓ W) : (low C' (fresh ℓ W) c clear).chance B ≤ (early C' c clear).chance B := by
  have : ∀ z, Countable (Low ℓ W z) := by rintro (_ | x | _) <;> [infer_instance; (cases x <;> infer_instance); infer_instance]
  refine on_le _ (fun _ s t => ∃ l, l ⊆ s.kept.log ∧ t = s.re l s.ks) (fun g F F' h => avg_le_avg fun y _ =>
    h _ _ _ ⟨_, List.Subset.refl _, rfl⟩) (fun g x s t F F' ⟨l, e, z⟩ h => ?_) (fun g o s t ⟨l, e, z⟩ => ?_) B
  · subst z
    have quiet (hx : calm x) : avg (fixed g (answer (fresh ℓ W) C' x s)) F ≤ avg (fixed g (answer (plain ℓ W) C' x (s.re l s.ks))) F' := by
      rw [answer_calm C' whole_fresh hx, answer_calm C' whole_plain hx, fixed_lift, fixed_lift, calm_re C' hx, fixed_map, avg_map]
      refine avg_le_avg fun r hr => ?_
      have k := leaves_fixed (calm_keeps C' hx s) _ r hr
      exact h _ _ _ ⟨l, k.2.2.1 ▸ e, by rw [k.2.2.2.2.1]⟩
    cases x with
    | s x => simp only [answer, fixed_map, avg_map]; exact avg_le_avg fun _ _ => h _ _ _ ⟨l, e, rfl⟩
    | f y => simp only [answer, fixed_map, avg_map]; exact avg_le_avg fun _ _ => h _ _ _ ⟨l, e, rfl⟩
    | request j n free x =>
      simp only [answer, State.re]; split
      · simp only [fixed_map, avg_map]
        exact drop_step C' g _ _ _ _ _ _ _ _ _ ⟨l, e, rfl⟩ fun a K₁ _ ⟨l₁, e₁, z⟩ => z ▸ h _ _ _ ⟨l₁, e₁, rfl⟩
      · simp only [fixed_pure, avg_pure]; exact h _ _ _ ⟨l, e, rfl⟩
    | _ => exact quiet trivial
  · subst z
    rw [← avg_true, ← avg_true]
    have le {b : Bool} {u v : State ℓ W} (e : v.kept.log ⊆ u.kept.log) : indB (decide (clear b u)) ≤ indB (decide (clear b v)) := by
      unfold indB; split
      · rename_i k; rw [if_pos (decide_eq_true ⟨(of_decide_eq_true k).1, Clear.of (of_decide_eq_true k).2 e⟩)]
      · exact zero_le
    simp only [ending, State.re]
    cases s.group with
    | none => simp only [Option.elim, fixed_pure, avg_pure]; exact le e
    | some G =>
      simp only [Option.elim, fixed_bind, avg_then, fixed_pure, avg_pure]
      exact avg_le_avg fun ok _ => (closed_drop g).mu _ _ _ _ _ _ ⟨l, e, rfl⟩ fun _ _ _ ⟨l₁, e₁, z⟩ => le (z ▸ e₁)
end Rime.Sess.Once
namespace Rime.Sess
theorem onces : Onces := fun _ _ C' c B fit _ =>
  (Once.logged_le C' c fit.few B).trans (add_le_add (Once.fresh_le C' c B) le_rfl)
end Rime.Sess
