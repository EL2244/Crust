import RimeCapped.Levers.Proof.End.After
import RimeCapped.Levers.Proof.End.Mix
/-! # The flip of one attempt

Wins at an input that the attempt j wrote and never flagged are bounded by wins at inputs of its candidates that it did not write. -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {a : Rho × Mat} {img : Vec 6 Fq → Vec 6 Fq} {j : ℕ}

/-- The law ν arms with a fit value at the mass π and not at the mass π', and these masses meet the ratio l. -/
def Mixed (ρ : Row) (ch : Out → Challenge) (ν : PMF (Option (Out × Challenge))) (l : ℝ≥0∞) : Prop := ∃ π π' : ℝ≥0∞, (π ≠ 0 → ∃ o, ρ.Fits (ch o)) ∧
  (∀ φ, mean ν φ = π * mean (fitLaw ρ ch) (fun o => φ (some (o, ch o))) + π' * φ none) ∧
  (∀ N : ℕ, N + ρ.k = ρ.g → π / (ρ.g : ℕ) * (ρ.k : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)) ∧
  ∀ N : ℕ, N + 1 + ρ.k = ρ.g → π / (ρ.g : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)
/-- The stage for the rank n and the coin b. -/
def staged (x : Core.Aim ρ) (I : ρ.Places) (p : Vec 6 ℤ) (cs : Fin ρ.G → Challenge) (n : Fin ρ.k) (b : Bool) : Sim.Stage ρ :=
  (picked x.rate x.mu I p cs n).elim .done fun w => .aimed I w.1 w.2 b
section Sow
variable {x : Core.Aim ρ} {I : ρ.Places} {p : Vec 6 ℤ} {cs : Fin ρ.G → Challenge} {i : Fin ρ.g} {n : Fin ρ.k} {b : Bool}
theorem sow_none {arm} (h : arm = none ∨ among cs (earlier cs) i = none) : sow arm x I p cs i n = (n, staged x I p cs n false, none) := by
  have : Sim.plant arm cs i = none := by obtain h | h := h <;> simp [Sim.plant, h]
  simp only [sow, this]; rfl
theorem sow_some {o c m} (h : among cs (earlier cs) i = some m) : sow (some (o, c)) x I p cs i n =
    ((Sim.ranked (update cs m c) (x.rate I p (update cs m c)) m).getD n, staged x I p (update cs m c)
      ((Sim.ranked (update cs m c) (x.rate I p (update cs m c)) m).getD n) (Sim.ranked (update cs m c) (x.rate I p (update cs m c)) m).isSome,
      some (x.mu ++ w1Encode (candidate I p m), o)) := by
  have : Sim.plant (some (o, c)) cs i = some (m, o, c) := by simp [Sim.plant, h]
  simp only [sow, this]; rfl
theorem hush_staged : hush j j (staged x I p cs n b) = staged x I p cs n false := by
  unfold staged; cases picked .. <;> simp [hush]
theorem staged_late : ¬ Fresh (staged x I p cs n b) ∧ staged x I p cs n b ≠ .flagged := by
  unfold staged; cases picked .. <;> exact ⟨id, nofun⟩
theorem staged_coin {m I' y c} (h : staged x I p cs ((Sim.ranked cs (x.rate I p cs) m).getD n) (Sim.ranked cs (x.rate I p cs) m).isSome = .aimed I' y c true) :
    y = x.mu ++ w1Encode (candidate I p m) ∧ (Sim.ranked cs (x.rate I p cs) m).isSome := by
  rcases e : Sim.ranked cs (x.rate I p cs) m with _ | u <;> rw [e] at h
  · unfold staged at h; revert h; cases picked .. <;> nofun
  · simp only [staged, picked, Option.getD_some, ranked_some e, Option.map_some, Option.elim_some] at h
    cases h; exact ⟨rfl, rfl⟩
end Sow

variable (hp : Tidy ρ) (hk : ρ.k ≤ ρ.g)
include hp hk
/-- The step that aims the attempt j. -/
theorem aim_flip {ν l} {arm : Option (Out × Challenge) → Option (Challenge × Vec 6 Fq)} (h0 : arm none = none) {u : Joint S} {T : Table}
    (hν : Mixed ρ (ball T) ν l) (hs : Sound (u, T)) (h : Before True j u) {aim v o I r x} (A : Aims u.s j aim v o I r x)
    (k : (Core.Call.reveal j aim).Reply → Core.Player ρ) :
    (mean ν fun z => val a img (Heads j) (.ask (.reveal j aim) k) (arms j z (arm z) u, T)) ≤
      l * mean ν fun z => val a img (Tails j) (.ask (.reveal j aim) k) (arms j z (arm z) u, T) := by
  obtain ⟨π, π', hf, hν, h1, h2⟩ := hν
  set p := position o I (v.k + x.up) (steps I r + x.fine) with hp'
  set y := inputs o I v.k r x with hy
  have inj : Injective y := fun _ _ e => hp.inj I p (w1Encode_injective (List.append_cancel_left e))
  have len (m) : (y m).length ≠ 48 := len_input A.len _
  have unw (m) : u.s.written (y m) = none := Option.not_isSome_iff_eq_none.1 fun c => A.new m (hs.written _ c).1
  let W (z : Option (Out × Challenge)) (g : Sim.Stage ρ) (q : Option (Bytes × Out)) := (arms j z (arm z) u).aimed j (recoin j z j v) g q x.mu y
  let V (os : Fin ρ.G → Out) (n : Fin ρ.k) (m : Fin ρ.G) :=
    val a img (At (y m)) (k (some (v.k, some (steps I r), n))) (W none (staged x I p (ball T ∘ os) n false) none, fill T y os)
  have e (E : Joint S → Bytes → Bytes → Prop) (z) : val a img E (.ask (.reveal j aim) k) (arms j z (arm z) u, T) = avg fun n os i =>
      let w := sow z x I p (ball T ∘ os) i n; val a img E (k (some (v.k, some (steps I r), w.1))) (W z w.2.1 w.2.2, fill T y os) := by
    rw [val_ask, step_aim a img hp (hs.arms j z _) (A.arms j z _)]
    simp only [mean_bind, mean_map, aimOut, avg, show (recoin j z j v).arm = z from if_pos rfl]; rfl
  have sound (z n os i) : Sound (W z (sow z x I p (ball T ∘ os) i n).2.1 (sow z x I p (ball T ∘ os) i n).2.2, fill T y os) :=
    (hs.arms j z (arm z)).move (c := .reveal j aim) (.aim j _ aim _ _ _ _ os rfl (A.arms j z _).found ((A.arms j z (arm z)).kept ▸ trivial) A.len
      (fun m => ⟨_, rfl⟩) A.new (A.arms j z (arm z)).at sow_facts.1 fun q hq => ⟨by simpa [recoin] using (sow_facts.2 q hq).1, (sow_facts.2 q hq).2⟩)
  have late {z g q} (hg : ¬ Fresh g) : ∀ v' ∈ (W z g q).s.attempts j, v'.arm = none ∨ ¬ Fresh v'.stage := fun v' hv => by
    cases (update_self ..).symm.trans hv; exact .inr hg
  have mine {z g q w} (c : (W z g q).owner w = some j) : ∃ m, y m = w := by_contra fun n => h.owner w ((if_neg n : claim u.owner y j w = u.owner w).symm.trans c)
  have void (z n os) (i : Fin ρ.g) (c : z = none ∨ nth (ball T) os i = none) : val a img (Heads j) (k (some (v.k, some (steps I r), (sow z x I p (ball T ∘ os) i n).1)))
      (W z (sow z x I p (ball T ∘ os) i n).2.1 (sow z x I p (ball T ∘ os) i n).2.2, fill T y os) = 0 := by
    refine val_void hp _ (sound ..) ?_
    rw [sow_none c]
    refine .inr ⟨h.drawn, late staged_late.1, fun w hw e => ?_⟩
    obtain ⟨m, rfl⟩ := mine hw
    exact nomatch (unw m ▸ e : (none : Option Out).isSome = true)
  have canon (z os m o' n b) : unwrite (y m) o' (arms j none none (W z (staged x I p (ball T ∘ update os m o') n b) (some (y m, o'))), fill T y os) =
      (W none (staged x I p (ball T ∘ update os m o') n false) none, fill T y (update os m o')) := by
    simp only [unwrite, W, arms_aimed, arms_arms, hush_staged, fill_update inj, h0]
    simp only [blank, Joint.aimed, Option.elim_some, Option.elim_none, update_idem, Sim.State.stage, recoin, if_true]
    rw [show update (arms j none none u).s.written (y m) none = (arms j none none u).s.written from update_eq_self_iff.2 (unw m).symm]
  have planted {o' n os m} {i : Fin ρ.g} (_ : nth (ball T) os i = some m) := sound (some (o', ball T o')) n os i
  have past {o' n os m} : let cs := ball T ∘ update os m o'; let hit := Sim.ranked cs (x.rate I p cs) m
      After hit.isSome j (y m) o' (W (some (o', ball T o')) (staged x I p cs (hit.getD n) hit.isSome) (some (y m, o'))) :=
    ⟨h.drawn, update_self .., fun v' hv => by
      cases (update_self ..).symm.trans hv; exact ⟨staged_late.1, staged_late.2, fun _ _ _ e => staged_coin e⟩⟩
  have ym (m) : x.mu ++ w1Encode (candidate I p m) = y m := rfl
  have other {z g m m' o'} (ne : y m' ≠ y m) : (W z g (some (y m, o'))).s.written (y m') = none := by
    exact (written_aimed (y := fun _ => y m) (u := arms j z (arm z) u) (v := { v with arm := some default }) (i := j) (g := g) (mu := x.mu)
      (fun q hq => ⟨rfl, m, by cases hq; rfl⟩) fun _ => ne.symm).trans (unw m')
  rw [hν, hν]
  simp only [e]
  refine le_trans (add_le_add (mul_le_mul_right (mean_mono _ fun o' _ => avg_mono fun n os i => ?_) _) (le_of_eq ?_))
    ((add_zero _).le.trans ((mix (ball T) (x.rate I p) V hk hf h1 h2).trans (mul_le_mul_right (add_le_add
      (mul_le_mul_right (mean_mono _ fun o' _ => avg_mono fun n os i => ?_) _) (mul_le_mul_right (avg_mono fun n os i => ?_) _)) _)))
  · rcases c : nth (ball T) os i with _ | m
    · exact (void _ n os i (.inr c)).le
    have s := planted (o' := o') (n := n) c
    simp only [sow_some c, ← comp_update, ym] at s ⊢
    refine (heads_le hp _ s (.inr ⟨h.drawn, late staged_late.1, fun w hw e => ?_⟩)).trans (((after hp (len m) _ _ _ s past).1).trans_eq ?_)
    · obtain ⟨m', rfl⟩ := mine hw
      by_contra ne
      rw [other ne] at e; cases e
    · rw [canon]; rfl
  · simp only [void none _ _ _ (.inl rfl), avg, mean_const, mul_zero]
  · rcases c : nth (ball T) os i with _ | m
    · exact zero_le
    have s := planted (o' := o') (n := n) c
    have t := past (o' := o') (n := n) (os := os) (m := m)
    simp only [sow_some c, ← comp_update, Option.elim_some, tails, ym] at s t ⊢
    split_ifs with d
    swap; · exact zero_le
    simp only [d, Option.getD_none, Option.isSome_none] at s t ⊢
    refine le_trans (sum_le_sum fun m' _ => ?_) (le_tails hp inj _ _ s ?_)
    · exact (canon .. ▸ (after hp (len m) _ _ _ s t).2 nofun (y m') :)
    · rintro _ ⟨m', hm, rfl⟩
      exact ⟨owner_on m', other (inj.ne (ne_of_mem_erase hm)), met_on m'⟩
  · have s := sound none n os i
    simp only [sow_none (.inl rfl)] at s ⊢
    refine le_tails hp inj _ _ s ?_
    rintro _ ⟨m', -, rfl⟩
    exact ⟨owner_on m', unw m', met_on m'⟩

theorem before {ch ν l} {arm : Option (Out × Challenge) → Option (Challenge × Vec 6 Fq)} (h0 : arm none = none) (hν : Mixed ρ ch ν l) (p : Core.Player ρ) :
    ∀ (u : Joint S) T, Sound (u, T) → ball T = ch → Before True j u → (mean ν fun z => val a img (Heads j) p (arms j z (arm z) u, T)) ≤
      l * mean ν fun z => val a img (Tails j) p (arms j z (arm z) u, T) := by
  induction p with
  | ret f =>
    intro u T _ _ h
    exact mean_le _ fun o _ => (val_none (fun _ _ y e => h.owner y e.2.2) f).trans_le bot_le
  | draw q k ih =>
    intro u T hs hT h
    simp only [val_draw]; rw [mean_comm, mean_comm ν, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs hT h
  | ask c k ih =>
    intro u T hs hT h
    by_cases hc : ∀ aim, c = .reveal j aim → aimedAt j aim u.s = none
    · have b : Blind j c u := ⟨h.drawn, hc, fun _ v ev I y c' es => (show Fresh (.aimed I y c' true) from es ▸ (h.stage v ev).2 trivial).elim,
        fun _ v ev es => (show Fresh (.flagged : Sim.Stage ρ) from es ▸ (h.stage v ev).2 trivial).elim⟩
      simp only [val_ask, step_arms _ _ a img hp hs b, mean_map]
      rw [mean_comm, mean_comm ν, ← mean_mul]
      refine mean_mono _ fun r hr => ?_
      have m := move_of_mem hp hs hr
      obtain h' | h' := h.move m hc
      · exact ih r.1 r.2.1 r.2.2 (hs.step hp hr) ((ball_move m).trans hT) h'
      · exact mean_le _ fun o _ => (val_void hp _ ((hs.step hp hr).arms ..) (h'.void ..)).trans_le bot_le
    · simp only [not_forall] at hc
      obtain ⟨aim, rfl, e⟩ := hc
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨v, o, I, r, x, A, -⟩ := aims_of e
      exact aim_flip hp hk h0 (hT ▸ hν) hs h A k

theorem undrawn {l} (hν : ∀ base T, Mixed ρ (ball T) (toss ρ base T) l) (p : Core.Player ρ) : ∀ (u : Joint S) T, Sound (u, T) → Undrawn j u →
    val a img (Heads j) p (u, T) ≤ l * val a img (Tails j) p (u, T) := by
  induction p with
  | ret f => intro u T _ h; exact (val_none (fun _ _ y e => h.owner y e.2.2) f).trans_le bot_le
  | draw q k ih => intro u T hs h; rw [val_draw, val_draw, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs h
  | ask c k ih =>
    intro u T hs h
    rw [val_ask, val_ask]
    by_cases hc : ∀ ℓ base, c = .draw ℓ base → u.b.books.att ≠ j
    · rw [← mean_mul]
      exact mean_mono _ fun r hr => ih r.1 r.2.1 r.2.2 (hs.step hp hr) (h.move (move_of_mem hp hs hr) hc)
    simp only [not_forall, not_not] at hc
    obtain ⟨ℓ, base, rfl, rfl⟩ := hc
    rw [step_draw a img u T hp hs.loaded]
    rcases u.s.key with _ | key <;> simp only [Option.elim_none, Option.elim_some]
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    split_ifs
    swap
    · rw [mean_pure, mean_pure]; exact ih _ u T hs h
    simp only [mean_bind, mean_map]
    rw [← mean_mul]
    refine mean_mono _ fun keys _ => ?_
    rw [mean_comm, mean_comm (toss ρ base T), ← mean_mul]
    refine mean_mono _ fun k' _ => ?_
    have := before (a := a) (img := img) (j := u.b.books.att) hp hk (arm := armOf ρ key.1) rfl (hν base T) (k (some (Row.low k', keys))) _ T
      (hs.move (.draw ℓ base keys k' none none rfl)) rfl
      ⟨Nat.lt_succ_self _, fun v hv => by cases (update_self _ _ _).symm.trans hv; exact Iff.rfl, h.owner⟩
    simpa only [arms_drawn_self] using this
end RimeCapped.Levers.End
