import Pingo.Powers.Proof.Defer
import Pingo.Powers.Proof.Laws
/-! The middle game of proofs/pingo-helpers-ahead.md and the simulator's rules both make the lazy draws (Lemma H6 (b) and (c), as the run goes). -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (mean_on_split on_congr unif_add')
variable {G : Setting} {P : G.Label → G.Group → Prop} {σ : G.Secrets}
variable {s : Mid G} {i : G.Party} {ν : G.Nonce} {h : Entry G} {L : G.Lay} {v : G.View} {τ : G.Msg} {j : Fin G.T}

/-- The round after the view is complete with the sum `τ`. -/
def Done (s : Mid G) (L : G.Lay) (v : G.View) (τ : G.Msg) : Prop :=
  (∃ x, Chain s.tab x L v) ∧ v.len < 31 ∧ s.log.drawn (v.len + 1) v.now = some τ

theorem Done.entry (hs : Inv s) (d : Done s L v τ) : ∃ i ν h, s.hist i ν = some h ∧ v.len ≤ h.v.len ∧ h.L = L ∧
    cut h.v v.len = v ∧ h.v.digest v.len = v.now := by
  obtain ⟨⟨x, c⟩, -, e⟩ := d
  obtain ⟨i, ν, h, a, b, -⟩ := (hs.sums _ _).1 (show (s.log.drawn (v.len + 1) v.now).isSome by simp [e])
  obtain ⟨-, d, f⟩ := hs.same_label a c b.label.1 b.label.2
  exact ⟨i, ν, h, a, b.label.1, d, f, b.label.2⟩

theorem truths_iff (hs : Inv s) (hid : G.Table) : Truths s hid ↔
    (∀ L v τ, Done s L v τ → τ = truth L (v.len + 1) v.seen (values L (mix hid s.table) v.pid)) ∧
      Shows s fun L v => truePts L v (mix hid s.table) := by
  refine and_congr_left' ⟨fun k L v τ d => ?_, fun k i ν h a r le lt τ e => ?_⟩
  · obtain ⟨i, ν, h, a, b, rfl, c, e⟩ := d.entry hs
    have := k i ν h a _ b d.2.1 τ (e ▸ d.2.2)
    rwa [c, show h.v.pid = v.pid from (congrArg View.pid c :)] at this
  · have := k h.L (cut h.v r) τ ⟨⟨_, (hs.entry _ _ _ a).2.2.2.1.cut r⟩, by rwa [cut_len le], by rwa [cut_len le, cut_now le]⟩
    rwa [cut_len le] at this

theorem done_fix (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < 31) (m τ₀ : G.Msg) :
    Done (s.after i ν h ((s.log.note h.v h.j m).fix h.v τ₀)) L v τ ↔ Done s L v τ ∨ (L = h.L ∧ v = h.v ∧ τ = τ₀) := by
  have fr := (hr.fresh hs).2.2
  simp only [Done, Mid.after, Log.fix, Log.note]
  constructor
  · rintro ⟨⟨x, c⟩, a, e⟩
    split_ifs at e with k
    · obtain ⟨-, b, d⟩ := c.unique hs.clean hr.chain k.2
      exact .inr ⟨b, d, (Option.some.inj e).symm⟩
    · exact .inl ⟨⟨x, c⟩, a, e⟩
  · rintro (⟨c, a, e⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨c, a, (if_neg ?_).trans e⟩
      rintro ⟨k1, k2⟩
      rw [k1, k2, fr] at e; cases e
    · exact ⟨⟨_, hr.chain⟩, lt, if_pos ⟨rfl, rfl⟩⟩

theorem Ready.only_done (hs : Inv s) (hr : Ready s i ν h) (d : Done s L v τ) (e : v.pid = h.v.pid) :
    L = h.L ∧ v.len < h.v.len := by
  obtain ⟨i', ν', h', a, b, rfl, c, f⟩ := d.entry hs
  obtain ⟨k1, k2, -⟩ := hr.only hs a ((congrArg View.pid c :).trans e) b d.2.1 (by simp [f, d.2.2])
  exact ⟨k2, k1⟩

theorem inv_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < 31)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ : G.Msg) :
    Inv (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2) :=
  hs.after hr (ρ := ⟨fun _ _ _ _ => .pure τ, fun _ _ _ => 0, 0⟩) (by
    rw [Rules.send, if_pos lt, if_pos ho]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨τ, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩)

theorem done_round (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < 31)
    (ho : Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now)) (τ₀ : G.Msg) :
    Done (s.after i ν h (s.log.round s.table h.L h.j h.v τ₀ 0).2) L v τ ↔ Done s L v τ ∨ (L = h.L ∧ v = h.v ∧ τ = τ₀) := by
  rw [Log.round, if_pos ho]; exact done_fix hs hr lt _ _

theorem send_defer {Ω : Type} [Fintype Ω] [Nonempty Ω] {ρ : Ω → Rules G} {K : Mid G → Ω → Prop} (hs : Inv s)
    (hr : Ready s i ν h) (b : Fin G.T → G.Output)
    (plain : ∀ l : G.Log, l.drawn = s.log.drawn → Inv (s.after i ν h l) → ∀ ω, K (s.after i ν h l) ω ↔ K s ω)
    (done : h.v.len < 31 → Others h.L h.j (s.log.sent (h.v.len + 1) h.v.now) → ∀ F : G.Msg → Ω → ℝ≥0∞,
      mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).sum s.table s.log h.L h.v) (F · ω)) =
        mean ((unif G.Msg).map (keep h.L (h.v.len + 1))) fun τ =>
          mean (given (unif Ω) (K (s.after i ν h (s.log.round s.table h.L h.j h.v τ 0).2))) (F τ))
    (F : G.Out × G.Log → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).send s.table s.log h.L h.j h.v) (F · ω)) =
      mean ((lazyRules σ b).send s.table s.log h.L h.j h.v) fun o => mean (given (unif Ω) (K (s.after i ν h o.2))) (F o) := by
  have inv := fun o => hs.after hr (ρ := lazyRules σ b) (o := o)
  unfold Rules.send at inv ⊢
  split_ifs at inv ⊢ with lt ho
  · simp only [mean_map (lazyRules σ b |>.sum ..), mean_map ((ρ _).sum ..)]
    exact done lt ho fun τ ω => F (s.log.round s.table h.L h.j h.v τ 0) ω
  · rw [mean_comm]
    refine mean_congr _ fun o k => ?_
    have i1 := inv o k
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k
    rw [on_congr (plain _ (by rw [Log.round, if_neg ho]; rfl) i1)]
  · rw [mean_comm]
    refine mean_congr _ fun o k => ?_
    have i1 := inv o k
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k
    rw [on_congr (plain _ (by rfl) i1)]

/-- The step at a pass, from the law of the points. -/
theorem pass_defer {Ω : Type} [Fintype Ω] [Nonempty Ω] {K : Mid G → Ω → Prop} {C : Ω → Prop}
    {f : Ω → G.Lay → G.View → Fin G.T → G.Output}
    (hK : ∀ y ω, K (s.pass i ν L j v y) ω ↔ C ω ∧ Shows (s.pass i ν L j v y) (f ω))
    (hK' : ∀ ω, K s ω ↔ C ω ∧ Shows s (f ω)) (ne : ∃ ω, K s ω) (μ : PMF (Fin G.T → G.Output))
    (law : s.shown v.pid = none → (given (unif Ω) (K s)).map (f · L v) = μ) (F : Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => F (s.pass i ν L j v (f ω L v)) ω) =
      mean μ fun y => mean (given (unif Ω) (K (s.pass i ν L j v y))) (F (s.pass i ν L j v y)) := by
  cases e : s.shown v.pid with
  | none =>
    rw [mean_on_split ne (f · L v) fun y ω => F (s.pass i ν L j v y) ω, law e]
    refine mean_congr _ fun y _ => by
      rw [on_congr fun ω => (hK y ω).trans ?_]
      rw [hK', and_assoc]
      refine and_congr_right fun _ => ⟨fun k => ⟨fun pid z a => k pid z ?_, (k v.pid ⟨L, v, y⟩ ?_).symm⟩, fun k pid z a => ?_⟩
      · simp only [Mid.pass]; rwa [update_of_ne fun p => by rw [p, e] at a; cases a]
      · simp [Mid.pass, e]
      · by_cases p : pid = v.pid
        · subst p
          simp only [Mid.pass, update_self, e, Option.getD_none, Option.some.injEq] at a
          subst a
          exact k.2.symm
        · exact k.1 pid z (by simpa only [Mid.pass, update_of_ne p] using a)
  | some y₀ =>
    have same : ∀ y, s.pass i ν L j v y = s.pass i ν L j v 0 := fun y => by simp only [Mid.pass, e, Option.getD_some]
    simp only [same, mean_const]
    rw [on_congr fun ω => (hK 0 ω).trans ?_]
    rw [hK']
    have : (s.pass i ν L j v 0).shown = s.shown := by simp only [Mid.pass, e, Option.getD_some]; rw [← e, update_eq_self]
    simp only [Shows, this]

/-! ## Shifts of hidden masks under one name -/

/-- The offsets are zero outside the hidden masks in `P` under the name. -/
def Under (P : G.Label → G.Group → Prop) (pid : G.Dg) (d : G.Table) : Prop :=
  ∀ ℓ A, d ℓ A ≠ 0 → (∃ r p, ℓ = .mask pid r p) ∧ P ℓ A ∧ G.Secret A

variable {pid : G.Dg} {d hid : G.Table}

theorem Under.zero (hd : Under P pid d) {ℓ : G.Label} {A : G.Group} (h : ¬ ((∃ r p, ℓ = .mask pid r p) ∧ P ℓ A ∧ G.Secret A)) :
    d ℓ A = 0 := by_contra fun n => h (hd ℓ A n)

theorem masks_plus (hd : Under P pid d) (hid u k : G.Table) : mix (masks P hid (u + d)) k = mix (masks P hid u) k + d := by
  funext ℓ A
  simp only [mix, masks, redraw, Pi.add_apply]
  split_ifs with h h'
  · rfl
  · rw [hd.zero fun a => h' ⟨by obtain ⟨r, p, rfl⟩ := a.1; trivial, a.2.1⟩, add_zero]
  · rw [hd.zero fun a => h a.2.2, add_zero]

theorem inputs_under (hd : Under P pid d) (how) (L : G.Lay) (t : G.Table) {pid' : G.Dg} (ne : pid' ≠ pid) :
    inputs how L (t + d) pid' = inputs how L t pid' :=
  inputs_congr _ (fun _ => funext fun _ => add_eq_left.2 (hd.zero fun a => by obtain ⟨_, _, e⟩ := a.1; cases e))
    fun _ _ => funext fun _ => add_eq_left.2 (hd.zero fun a => by obtain ⟨_, _, e⟩ := a.1; cases e; exact ne rfl)

theorem secrets_under (hd : Under P pid d) (t : G.Table) : Table.secrets (t + d) = t.secrets :=
  funext fun _ => funext fun _ => add_eq_left.2 (hd.zero fun a => by obtain ⟨_, _, e⟩ := a.1; cases e)

theorem secret_under (hd : Under P pid d) (L : G.Lay) (t : G.Table) (pid' : G.Dg) :
    (values L (t + d) pid').secret = (values L t pid').secret :=
  funext fun p => congrArg value (funext fun U => congrFun (congrFun (secrets_under hd t) (pid', p)) (group L U))

theorem mask_plus (L : G.Lay) (t d : G.Table) (r : ℕ) (p : G.Place) : (values L (t + d) pid).mask r p =
    (values L t pid).mask r p + ∑ U : Sets G.T G.f, d (.mask pid (round r) p) (group L U) := by
  simp only [values, inputs, value, Pi.add_apply, sum_add_distrib]

theorem secrets_masks (hid u : G.Table) : Table.secrets (masks P hid u) = hid.secrets :=
  funext fun _ => funext fun _ => if_neg fun k => k.1

theorem shown_pid (hs : Inv s) {z} (e : s.shown pid = some z) : z.v.pid = pid ∧ s.runs.Passed pid := by
  have p := (hs.shown pid).1 (by simp [e])
  obtain ⟨i, ν, o, k⟩ := id p
  obtain ⟨h, -, a, -, -, -, b, c, -⟩ := hs.passed _ _ _ _ k
  obtain rfl := Option.some.inj (e.symm.trans c)
  exact ⟨a.symm, p⟩

theorem shows_under (hs : Inv s) (hd : Under P pid d) (n : ¬ s.runs.Passed pid) (t : G.Table) :
    (Shows s (fun L v => truePts L v t) → Shows s fun L v => truePts L v (t + d)) ∧
    (Shows s (fun L v => namedPts L v t) → Shows s fun L v => namedPts L v (t + d)) := by
  have ne : ∀ p z, s.shown p = some z → z.v.pid ≠ pid := fun p z e k => n (k ▸ (shown_pid hs e).1 ▸ (shown_pid hs e).2)
  refine ⟨fun k p z e => (k p z e).trans ?_, fun k p z e => (k p z e).trans ?_⟩
  · funext j; simp only [truePts, points, inputs_under hd _ _ _ (ne p z e)]
  · simp only [namedPts, secrets_under hd]
    congr 1; funext l; simp only [named, points, inputs_under hd _ _ _ (ne p z e)]

/-- The piece for `U*` of the masks of one round. -/
def oneMask (L : G.Lay) (pid : G.Dg) (r : ℕ) (δ : G.Msg) : G.Table
  | .mask pid' r' p, A => if pid' = pid ∧ r' = round r ∧ A = starGroup L then -keep L r δ p else 0
  | _, _ => 0

theorem sum_oneMask (ok : G.Ok) (L : G.Lay) (r r' : ℕ) (δ : G.Msg) (p : G.Place) :
    ∑ U : Sets G.T G.f, oneMask L pid r δ (.mask pid (round r') p) (group L U) = if round r' = round r then -keep L r δ p else 0 := by
  simp only [oneMask, true_and, ← group_ustar ok, (group_injective L).eq_iff]
  split_ifs with e <;> simp [e]

/-- The true reply of a round that completes is uniform given the past. -/
theorem truth_law (ok : G.Ok) (hs : Inv s) (hr : Ready s i ν h) (lt : h.v.len < 31) (nf : ¬ Flawed P h.L h.j h.v)
    (ne : ∃ u, Truths s (masks P hid u)) :
    (given (unif G.Table) fun u => Truths s (masks P hid u)).map
      (fun u => truth h.L (h.v.len + 1) h.v.seen (values h.L (mix (masks P hid u) s.table) h.v.pid)) =
      (unif G.Msg).map (keep h.L (h.v.len + 1)) := by
  have hd : ∀ δ, Under P h.v.pid (oneMask h.L h.v.pid (h.v.len + 1) δ) := fun δ ℓ A k => by
    cases ℓ <;> simp only [oneMask, ne_eq, not_true] at k
    split_ifs at k with e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨⟨_, _, rfl⟩, fine_mask nf lt (by_contra fun n => k (by rw [keep, if_neg n, neg_zero])), secret_star _⟩
    · exact absurd rfl k
  have low : ∀ δ t u p, u ≤ h.v.len → (values h.L (t + oneMask h.L h.v.pid (h.v.len + 1) δ) h.v.pid).mask u p =
      (values h.L t h.v.pid).mask u p := fun δ t u p le => by
    rw [mask_plus, sum_oneMask ok, if_neg fun e => by have := round_inj (by omega) (by omega) e; omega, add_zero]
  refine on_shift ne _ (oneMask h.L h.v.pid (h.v.len + 1)) (fun δ u k => ?_) _ fun u _ => ?_
  · rw [truths_iff hs] at k ⊢
    rw [masks_plus (hd δ)]
    refine ⟨fun L v τ d => (k.1 L v τ d).trans ?_, (shows_under hs (hd δ) (hr.not_passed hs) _).1 k.2⟩
    by_cases e : v.pid = h.v.pid
    · obtain ⟨rfl, a⟩ := hr.only_done hs d e
      rw [e]
      exact term_congr _ _ (secret_under (hd δ) ..).symm fun u p le _ => (low δ _ u p (by omega)).symm
    · rw [values, values, inputs_under (hd δ) _ _ _ e]
  · rw [← unif_add' (truth h.L (h.v.len + 1) h.v.seen (values h.L (mix (masks P hid u) s.table) h.v.pid)) (keep h.L (h.v.len + 1))]
    congr 1; funext δ
    rw [masks_plus (hd δ), keep_add, truth, truth, keep_term, term, term, ← keep_add]
    refine keep_congr fun p hp => ?_
    rw [form_congr _ (secret_under (hd δ) ..) (fun u q a _ => low δ _ u q (by omega)) hp, mask_plus, sum_oneMask ok, if_pos rfl,
      keep, if_pos hp, Pi.add_apply]
    ring

/-- A shift of all hidden masks under a name, with the pieces for `U*` that keep the values of the masks. -/
def allMasks (P : G.Label → G.Group → Prop) (L : G.Lay) (pid : G.Dg) (δ : G.Table) : G.Table
  | .mask pid' r p, A =>
    let e : G.Group → G.F := fun A => if G.Secret A ∧ P (.mask pid r p) A then δ (.mask pid r p) A else 0
    if pid' = pid then
      if A = starGroup L then (if Uses L r p then -∑ U : Sets G.T G.f with group L U ≠ starGroup L, e (group L U) else 0) else e A
    else 0
  | _, _ => 0

theorem under_all (fine : ∀ r p, Uses L r p → P (.mask pid (round r) p) (starGroup L)) (δ : G.Table) :
    Under P pid (allMasks P L pid δ) := fun ℓ A k => by
  cases ℓ <;> simp only [allMasks, ne_eq, not_true] at k
  next pid' r p =>
  split_ifs at k with a b c e
  · subst a b
    have := fine _ _ c
    rw [show round r.val = r from Fin.ext (Nat.mod_eq_of_lt r.2)] at this
    exact ⟨⟨_, _, rfl⟩, this, secret_star _⟩
  · exact absurd rfl k
  · subst a; exact ⟨⟨_, _, rfl⟩, e.2, e.1⟩
  · exact absurd rfl k
  · exact absurd rfl k

theorem mask_all (ok : G.Ok) (t δ : G.Table) {r : ℕ} {p : G.Place} (hp : Uses L r p) :
    (values L (t + allMasks P L pid δ) pid).mask r p = (values L t pid).mask r p := by
  have e : (round r).val = r := Nat.mod_eq_of_lt (by have := Uses.le hp; omega)
  rw [mask_plus, add_eq_left, ← sum_filter_add_sum_filter_not univ fun U => group L U = starGroup L,
    sum_eq_single (ustar ok L) (fun U hU ne => absurd (group_injective L ((mem_filter.1 hU).2.trans (group_ustar ok L).symm)) ne)
      fun n => (n (mem_filter.2 ⟨mem_univ _, group_ustar ok L⟩)).elim, group_ustar]
  simp only [allMasks, if_true, e, if_pos hp]
  rw [neg_add_eq_zero]
  exact sum_congr rfl fun U hU => (if_neg (mem_filter.1 hU).2).symm

theorem named_all (ok : G.Ok) (u k δ : G.Table) :
    namedPts L v (mix (masks P hid (u + allMasks P L v.pid δ)) k) = namedPts L v (mix (masks P hid (u + δ)) k) := by
  simp only [namedPts, mix_secrets, secrets_masks]
  congr 1; funext l
  simp only [named]
  split_ifs with hl
  · refine congrArg _ (points_congr fun U hU => ⟨fun p => ?_, fun r p => ?_⟩)
    · simp [mix, masks, redraw, IsMask]
    · have : group L U ≠ starGroup L := fun e => hU (group_injective L (e.trans (group_ustar ok L).symm) ▸ hl)
      simp only [mix, masks, redraw, IsMask, true_and, Pi.add_apply, allMasks, if_true, if_neg this]
      split_ifs <;> simp_all
  · rfl

/-- The law of the points at a first pass. -/
def ptsLaw (P : G.Label → G.Group → Prop) (hid : G.Table) : PtsLaw G :=
  fun k L v => (unif G.Table).map fun u => namedPts L v (mix (masks P hid u) k)

theorem fine_all (so : Sound P σ s) (hh : s.hist i ν = some h) (e : h.v.len = 31) (r p) (hp : Uses h.L r p) :
    P (.mask h.v.pid (round r) p) (starGroup h.L) := by
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := Uses.le hp; omega⟩
  have le : r ≤ h.v.len := by have := Uses.le hp; omega
  have := fine_mask ((so _ _ _ hh).1 r le) (by rw [cut_len le]; have := Uses.le hp; omega) (p := p) (by rwa [cut_len le])
  rwa [cut_len le] at this

theorem defers_truths (ok : G.Ok) (hid : G.Table) : Defers P hid.secrets (ptsLaw P hid) (fun u => midRules (masks P hid u))
    fun s u => Truths s (masks P hid u) where
  secrets u := secrets_masks hid u
  static s s' a b c d := by unfold Truths Shows Mid.table; rw [a, b, c, d]
  empty s a b ω := ⟨fun _ _ _ k => absurd k (a _ _ _), fun _ _ k => absurd k (b _ _)⟩
  step s ω c o a b d e := b.step a d e
  send s i ν h b hs hr nf ne := send_defer (K := fun s u => Truths s (masks P hid u)) hs hr b
    (fun l e i1 ω => by
      rw [truths_iff i1, truths_iff hs]
      simp only [Done, Mid.after, e]; rfl)
    fun lt ho F => by
      simp only [midRules, mean_pure]
      rw [mean_on_split ne _ F, truth_law ok hs hr lt nf ne]
      refine mean_congr _ fun τ _ => by
        rw [on_congr fun ω => (truths_iff (inv_round hs hr lt ho τ) (masks P hid ω)).trans ?_]
        rw [truths_iff hs, and_right_comm]
        simp only [done_round hs hr lt ho]
        refine and_congr_left' ⟨fun k => ⟨fun _ _ _ d => k _ _ _ (.inl d), (k _ _ _ (.inr ⟨rfl, rfl, rfl⟩)).symm⟩, ?_⟩
        rintro ⟨k, k'⟩ L v τ' (d | ⟨rfl, rfl, rfl⟩)
        · exact k _ _ _ d
        · exact k'.symm
  pass s i ν L j v y hs so hl lt hp ne F := by
    refine pass_defer (K := fun s u => Truths s (masks P hid u)) (f := fun u L v => truePts L v (mix (masks P hid u) s.table))
      (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) ne _ (fun n => ?_) F
    obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
    have c := (hs.entry _ _ _ hx).2.2.2.1
    have e : v.len = 31 := le_antisymm c.len_le (not_lt.1 lt)
    have hd := under_all (fine_all so hx e)
    have np : ¬ s.runs.Passed v.pid := fun p => by have := (hs.shown _).2 p; simp [n] at this
    have keeps : ∀ δ u, Truths s (masks P hid u) → Truths s (masks P hid (u + allMasks P L v.pid δ)) := fun δ u k => by
      rw [truths_iff hs] at k ⊢
      rw [masks_plus (hd δ)]
      refine ⟨fun L' v' τ d => (k.1 L' v' τ d).trans ?_, (shows_under hs (hd δ) np _).1 k.2⟩
      by_cases a : v'.pid = v.pid
      · obtain ⟨x', c'⟩ := d.1
        obtain rfl := (c'.same_pid hs.clean c a).2
        rw [a]
        exact term_congr _ _ (secret_under (hd δ) ..).symm fun u p _ hp => (mask_all ok _ δ hp).symm
      · rw [values, values, inputs_under (hd δ) _ _ _ a]
    refine on_shift ne _ (allMasks P L v.pid) keeps _ fun u k => ?_
    refine Eq.trans ?_ (unif_add' u fun u => namedPts L v (mix (masks P hid u) s.table))
    congr 1; funext δ
    exact (pts_eq ok e (((keeps δ u k).agrees hs c (hs.complete hx e hp.1).2.2.1).1 hp.2.1)).trans (named_all ok ..)

theorem defers_named (ok : G.Ok) (hid : G.Table) : Defers P hid.secrets (ptsLaw P hid) (fun u => simRules (masks P hid u))
    fun s u => Shows s fun L v => namedPts L v (mix (masks P hid u) s.table) where
  secrets u := secrets_masks hid u
  static s s' a b c d := by unfold Shows Mid.table; rw [c, d]
  empty s a b ω := fun _ _ k => absurd k (b _ _)
  step s ω c o a b d _ := b.step a d
  send s i ν h b hs hr nf ne := send_defer (K := fun s u => Shows s fun L v => namedPts L v (mix (masks P hid u) s.table))
    hs hr b (fun _ _ _ _ => Iff.rfl) fun lt ho F => mean_comm ..
  pass s i ν L j v y hs so hl lt hp ne F := by
    refine pass_defer (K := fun s u => Shows s fun L v => namedPts L v (mix (masks P hid u) s.table)) (C := fun _ => True)
      (f := fun u L v => namedPts L v (mix (masks P hid u) s.table))
      (fun _ _ => (and_iff_right trivial).symm) (fun _ => (and_iff_right trivial).symm) ne _ (fun n => ?_) F
    obtain ⟨x, hx⟩ := hs.live _ _ _ _ _ hl
    have e : v.len = 31 := le_antisymm (hs.entry _ _ _ hx).2.2.2.1.len_le (not_lt.1 lt)
    have hd := under_all (fine_all so hx e)
    have np : ¬ s.runs.Passed v.pid := fun p => by have := (hs.shown _).2 p; simp [n] at this
    refine on_shift ne _ (allMasks P L v.pid) (fun δ u k => ?_) _ fun u k => ?_
    · rw [masks_plus (hd δ)]; exact (shows_under hs (hd δ) np _).2 k
    · refine Eq.trans ?_ (unif_add' u fun u => namedPts L v (mix (masks P hid u) s.table))
      exact congrArg (fun f => PMF.map f (unif G.Table)) (funext fun δ => named_all ok u s.table δ)

end Pingo.Powers.Proof
