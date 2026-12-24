import RimeCapped.Levers.Proof.Any.Early.Fine
import RimeCapped.Levers.Proof.Any.Early.Fill
/-! # One step of the middle box against one step of the late box -/
noncomputable section
namespace RimeCapped.Levers.Any
/-- The centres of a slot that exists do not move. -/
def Source.Stable {G : Sharing} (S : Source G) : Prop := ∀ s ℓ j c ℓ', (ℓ' ≠ ℓ → S.centre (S.opened ℓ' s) ℓ j c = S.centre s ℓ j c) ∧
  (∀ h I c' shift z, S.centre (S.answered ℓ' h I c' shift z s) ℓ j c = S.centre s ℓ j c) ∧ S.centre (S.closed ℓ' s) ℓ j c = S.centre s ℓ j c
namespace Early
open Classical Finset Function Common Levers.Row Any.Box
open RimeCapped.Early (pmf_map pmf_pure Beneath after updated after_pure beneath_shown eq_of_mul_mean mul_mean_after mul_mean_given')
open scoped ENNReal
variable {G : Sharing} (S : Source G) (A : Mat) (e : ℝ) (k : ℝ≥0∞)

/-- The factor and the error that are left, for the draws in the first set and the refinements in the second. -/
def factor (i : Finset (Name G) × Finset (Name G)) : ℝ≥0∞ := .ofReal e ^ #i.1 * k ^ #i.2
def error (i : Finset (Name G) × Finset (Name G)) : ℝ≥0∞ := #i.1 * .ofReal (1 / 2 ^ 300)
abbrev seen (x : Call G) (u : Box.State S × (Spot G → PMF (Hid G))) := RimeCapped.Early.joint (touch S) (obs S A) x u
/-- The observations at x are near, within the budget, and the next state is fine. -/
def Step (x : Call G) (u : Box.State S × (Spot G → PMF (Hid G))) (i : Finset (Name G) × Finset (Name G)) : Prop :=
  ∃ c ε i', c * factor e k i' ≤ factor e k i ∧ ε + error i' ≤ error i ∧ Beneath c ε ((seen S A x u).map Prod.fst) (late S A x u.1) ∧
    ∀ a ∈ ((seen S A x u).map Prod.fst).support, Fine A k i'.1 i'.2 (fin S x u.1 a).2 (update u.2 (touch S x u.1) (after (seen S A x u) a))
variable {S A e k} {U U' : Finset (Name G)} {s : Box.State S} {P : Spot G → PMF (Hid G)}

theorem step_pure {x : Call G} (a : Seen x) (ho : ∀ b, obs S A x s b = pure (a, b)) (hl : late S A x s = pure a)
    (hf : Fine A k U U' (fin S x s a).2 P) : Step S A e k x (s, P) (U, U') := by
  have j : seen S A x (s, P) = (P (touch S x s)).bind fun b => pure (a, b) := congrArg _ (funext ho)
  have l : (seen S A x (s, P)).map Prod.fst = pure a := by simp [j, PMF.map_bind, pmf_pure, PMF.pure_map]
  refine ⟨1, 0, (U, U'), (one_mul _).le, (zero_add _).le, .of_eq (l.trans hl.symm), fun b hb => ?_⟩
  obtain rfl : b = a := by simpa [l, pmf_pure] using hb
  simpa only [j, after_pure, update_eq_self] using hf

theorem after_kept {κ γ : Type} (d : PMF (Option Pair)) (idx : Pair → κ) (n : ℕ) {j : κ} (h : some j ∈
    (((fun r => (r.1.join, r.2, (none : Option γ))) <$> RimeCapped.Early.shown d idx n 0).map Prod.fst).support) :
    after ((fun r => (r.1.join, r.2, (none : Option γ))) <$> RimeCapped.Early.shown d idx n 0) (some j) = (given (sure d) (idx · = j)).map (·, none) :=
  eq_of_mul_mean (c' := (1 - d none ^ n) * (sure d).map idx j) h (PMF.apply_ne_top _ _) fun φ => by
    rw [mul_mean_after, mul_assoc, mean_map, mul_mean_given', mean_map', RimeCapped.Early.shown, mean_map', mean_tries]
    simp
theorem step_draw (he : 1 ≤ e) (r : Reads S.e S.N A G e k) (h : Fine A k U U' s P) (i : Party G) (ℓ : ℕ) (arm : Option (Arm G)) :
    Step S A e k (.draw i ℓ arm) (s, P) (U, U') := by
  by_cases c : May s i ℓ arm
  swap
  · exact step_pure none (fun _ => if_neg c) (if_neg c) (by simpa only [fin, if_neg c] using h)
  have hU := (h.draws (i, (s.books i).att) (h.slots i ℓ c.1.2).1 le_rfl c.1.1).1
  have l : late S A (.draw i ℓ arm) s = some <$> unif G.ρ.Index := if_pos c
  refine ⟨.ofReal e, .ofReal (1 / 2 ^ 300), (U.erase (i, (s.books i).att), U'), ?_, ?_, ?_⟩
  · simp only [factor]; rw [← card_erase_add_one hU, pow_succ', mul_assoc]
  · simp only [error]; rw [← card_erase_add_one hU, Nat.cast_succ, add_mul, one_mul, add_comm]
  simp only [fin, if_pos c]
  rcases arm with _ | x
  · have j : seen S A (.draw i ℓ none) (s, P) = (fun k => (some k, 0, none)) <$> unif G.ρ.Index :=
      (congrArg _ (funext fun _ => if_pos c)).trans (PMF.bind_const _ _)
    refine ⟨(Beneath.of_eq ?_).mono (ENNReal.one_le_ofReal.2 he) zero_le, fun a _ => h.draw c a _ fun _ _ e => nomatch e⟩
    rw [j, l, pmf_map, PMF.map_comp]; rfl
  · have j : seen S A (.draw i ℓ (some x)) (s, P) = (fun r => (r.1.join, r.2, none)) <$> RimeCapped.Early.shown
        (first S.e S.N A x.h (x.t + ∑ l, point (s.index (x.mates l))) (s.centre (i, (s.books i).att) ℓ x) G)
        (fun z => index (Common.image A z - (x.t + ∑ l, point (s.index (x.mates l))))) 4096 0 :=
      (congrArg _ (funext fun _ => (if_pos c).trans (elim_some ..))).trans (PMF.bind_const _ _)
    have hx := (c.2 x rfl).2.2.1
    refine ⟨?_, fun a ha => h.draw c a _ fun y j' e e' => ?_⟩
    · have := (beneath_shown _ _ _ 0 (r.coarse _ hx (x.t + ∑ l, point (s.index (x.mates l))) (s.centre (i, (s.books i).att) ℓ x))
        (r.stop _ hx _ _)).map Option.join
      rw [j, l]
      simpa only [pmf_map, PMF.map_comp, comp_def, Option.join_some] using this
    · obtain rfl := Option.some.inj e
      subst e'
      rw [j] at ha ⊢
      exact after_kept _ _ _ ha

theorem step_refine (one : 1 ≤ k) (r : Reads S.e S.N A G e k) (h : Fine A k U U' s P) (n : Name G) (I : G.ρ.Places) :
    Step S A e k (.refine n I) (s, P) (U, U') := by
  rcases hu : unrefined s n with _ | u
  · exact step_pure none (fun _ => by simp only [obs, hu, elim_none]) (by simp only [late, hu, elim_none]) (by simpa only [fin, hu, elim_none] using h)
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hu
  have hs : status s n = none := by simpa [status, h1] using h2
  have hU := h.left n (by simp [has, h1]) hs
  have ht : touch S (.refine n I) s = u.lead.bind cell := by rw [touch, h1]; rfl
  have j : seen S A (.refine n I) (s, P) = (P (u.lead.bind cell)).bind fun b => (planned S s u I b).bind fun b => (·, b) <$> outcome S s n u I b := by
    simp only [seen, RimeCapped.Early.joint, ht]
    exact congrArg _ (funext fun b => by simp only [obs, hu, elim_some])
  refine ⟨k, 0, (U, U'.erase n), ?_, (zero_add _).le, ?_⟩
  · simp only [factor]; rw [← card_erase_add_one hU, pow_succ', mul_left_comm]
  simp only [late, fin, hu, elim_some, ht]
  rcases hl : u.lead.bind s.armed with _ | x
  · have j' : seen S A (.refine n I) (s, P) = (P (u.lead.bind cell)).bind fun b => (·, b) <$> idealFiner u.k I := by
      have : leader s u = none := by
        rcases hm : u.lead with _ | m
        · simp [leader, hm]
        · simp [leader, hm, show s.armed m = none by simpa [hm] using hl]
      simp only [j, planned, outcome, this, hl, Option.filter_none, elim_none, Option.bind_none, pmf_pure, PMF.pure_bind]
    refine ⟨(Beneath.of_eq (j' ▸ ext_mean fun φ => by simp)).mono one le_rfl, fun a _ => h.refine h1 I a _ fun m x l e1 e2 _ => ?_⟩
    simp [armOf, show s.armed m = none by simpa [e1] using hl] at e2
  obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.1 hl
  have ha : armOf s m = some x.arm := by simp [armOf, hx]
  obtain ⟨-, a2, a3, a4, a5⟩ := h.arms m x.arm ha
  obtain ⟨l, rfl⟩ := (h.lead n m (by simp [leadOf, h1, hm])).2 _ ha
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (has_of_lead (a4 0))
  replace hv : s.entries m = some v := hv
  have hk : s.index (x.arm.members m l) = u.k := by simp [State.index, h1]
  have j' : seen S A (.refine (x.arm.members m l) I) (s, P) =
      reading S.e m x.arm (s.centre m (slotOf s m) x.arm) (fun l => s.index (x.arm.members m l)) l I (P (cell m)) := by
    have : leader s u = some (m, x, v) := by simp [leader, hm, hx, hv]
    rw [j, hm, Option.bind_some, reading]
    refine congrArg _ (funext fun b => ?_)
    simp only [planned, outcome, this, hl, Option.bind_some, hk, slotOf, hv, Option.map_some, Option.getD_some]
    by_cases c : b.2 = none <;> simp only [c, Option.filter_some, decide_true, decide_false, if_true, if_false, elim_some, elim_none, reduceCtorEq]
  obtain ⟨b1, b2⟩ := a5.refine r one a2 a3 hs I
  rw [j', ← hk]
  refine ⟨b1, fun a ha' => h.refine h1 I a _ fun m' x' l' e1 e2 e3 => ?_⟩
  obtain rfl := Option.some.inj (hm.symm.trans e1)
  obtain rfl := Option.some.inj (ha.symm.trans e2)
  obtain rfl := a3 e3
  exact b2 a ha'

theorem Fine.respond (st : S.Stable) (h : Fine A k U U' s P) {n : Name G} {u : Entry G} (hu : s.entries n = some u) (c : Challenge)
    (I : G.ρ.Places) (z : Option Pair) (p : PMF (Hid G)) (hp : p = P (cell n) ∨ ∀ x, armOf s n = some x → ∀ l, status s (x.members n l) ≠ none) :
    Fine A k U U' (afterRespond s n c u I ((s.armed n).bind fun x => z.map (x, ·))) (update P (cell n) p) := by
  have up {β : Type} (g : Option (Entry G) → β) (hg : g (some { u with responded := true }) = g (some u)) (m) :
      g (update s.entries n (some { u with responded := true }) m) = g (s.entries m) := update_same g (hu ▸ hg) m
  have own : spoke (afterRespond s n c u I ((s.armed n).bind fun x => z.map (x, ·))) n := by simp [spoke, afterRespond]
  have nx (i) : (update s.books n.1 ((s.books n.1).answered u.slot I c) i).next = (s.books i).next :=
    update_same Books.next (f := s.books) (a := (s.books n.1).answered u.slot I c) rfl i
  refine h.quiet (update_same Books.att (f := s.books) rfl) (fun i => (nx i).ge) (fun i ℓ hℓ => ?_)
    (funext (up (·.isSome = true) rfl)) (funext (up (·.bind (·.refined)) rfl)) (funext (up (fun o => (o.map Entry.slot).getD 0) rfl))
    (funext (up (·.bind (·.lead)) rfl)) (funext fun m => ?_) (funext (up (fun o => (o.map Entry.k).getD 0) rfl)) (fun m a => ?_) (fun i ℓ _ j c' => ?_)
    fun m x hx => ?_
  · refine (h.slots i ℓ ?_).imp_right (·.trans_eq (nx i).symm)
    by_cases e : i = n.1
    · subst e; exact mem_of_mem_erase (by simpa [afterRespond, Books.answered] using hℓ)
    · simpa [afterRespond, e] using hℓ
  · rcases hx : s.armed n with _ | x
    · rfl
    rcases z with _ | z
    · rfl
    exact update_same (Option.map Armed.arm) (f := s.armed) (by simp [hx]) m
  · by_cases e : m = n
    · exact e ▸ own
    · simpa [spoke, afterRespond, e] using a
  · rcases (s.armed n).bind fun x => z.map (x, ·) with _ | y
    exacts [(st _ _ _ _ _).2.2, (st _ _ _ _ _).2.1 ..]
  · by_cases e : m = n
    · subst e
      exact hp.imp (fun e => (update_self ..).trans e) fun e => ⟨e x hx, own⟩
    · exact .inl (update_of_ne (cell_ne (h.arms m x hx).1 (Ne.symm e)).symm _ _)
theorem step_respond (st : S.Stable) (h : Fine A k U U' s P) (n : Name G) (c : Challenge) : Step S A e k (.respond n c) (s, P) (U, U') := by
  rcases ha : asked s n c with _ | ⟨u, I⟩
  · exact step_pure none (fun _ => by simp [obs, ha]) (by simp only [late, ha, elim_none]) (by simpa only [fin, ha, elim_none] using h)
  obtain ⟨hu, hn⟩ : s.entries n = some u ∧ ¬ u.responded := by
    obtain ⟨u', h1, h2⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨v, -, h3⟩ := Option.map_eq_some_iff.1 h2
    obtain rfl := (Prod.mk.inj h3).1
    exact ⟨(Option.filter_eq_some_iff.1 h1).1, (of_decide_eq_true (Option.filter_eq_some_iff.1 h1).2).1⟩
  rcases hr : ready s n c I with _ | ⟨x, r⟩
  · refine step_pure none (fun _ => by simp [obs, ha, hr]) (by simp only [late, ha, hr, elim_none, elim_some]) ?_
    simpa only [fin, ha, elim_some, update_eq_self] using h.respond st hu c I none _ (.inl rfl)
  obtain ⟨hx, hk⟩ : s.armed n = some x ∧ s.kept n x.arm I = some r := armed_of_ready s hr
  have hx' : armOf s n = some x.arm := by simp [armOf, hx]
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
  have all (l) : status s (x.arm.members n l) = some (some (I, w l)) := by
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 (congrFun (every_eq_some.1 hw) l)
    obtain ⟨u', h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    split_ifs at h2 with d
    rw [status, h3, Option.bind_some, Option.join_eq_some_iff.1 h4, ← d, ← Option.some.inj h2]
  have l : (seen S A (.respond n c) (s, P)).map Prod.fst = ((P (cell n)).map fun b => (b.1.1, b.1.2 + ∑ l, w l)).map some := by
    simp only [seen, RimeCapped.Early.joint, obs, ha, hr, touch, PMF.map_bind, pmf_pure, PMF.pure_map, PMF.map_comp, Option.bind_some,
      Option.map_some]; rfl
  refine ⟨1, 0, (U, U'), (one_mul _).le, (zero_add _).le, .of_eq ?_, fun b _ => ?_⟩
  · rw [l, (h.arms n _ hx').2.2.2.2.respond (by simpa [spoke, hu] using hn) all]
    simp only [late, ha, hr, elim_some, pmf_map, slotOf, hu, Option.map_some, Option.getD_some]
  · simp only [fin, ha, elim_some, touch]
    refine h.respond st hu c I b _ (.inr fun y hy l => ?_)
    obtain rfl := Option.some.inj (hx'.symm.trans hy)
    simp [all]

theorem step (he : 1 ≤ e) (one : 1 ≤ k) (st : S.Stable) (r : Reads S.e S.N A G e k) (h : Fine A k U U' s P) (x : Call G) :
    Step S A e k x (s, P) (U, U') := by
  cases x with
  | books => exact step_pure () (fun _ => rfl) rfl h
  | slot i =>
    refine step_pure () (fun _ => rfl) rfl ?_
    simp only [fin]
    split_ifs with c
    swap; · exact h
    refine h.quiet (update_same Books.att (f := s.books) rfl) (fun j => ?_) (fun j ℓ m => ?_) rfl rfl rfl rfl rfl rfl (fun _ => id)
      (fun j ℓ hℓ _ _ => (st _ _ _ _ _).1 ?_) fun _ _ _ => .inl rfl
    · by_cases e : j = i
      · subst e; simp [Books.opened]
      · simp [e]
    · by_cases e : j = i
      · subst e
        simp only [update_self, Books.opened, mem_union, mem_Ico] at m ⊢
        exact ⟨c.1, m.elim (fun m => (h.slots j ℓ m).2.trans (Nat.lt_succ_self _)) (·.2)⟩
      · simp only [update_of_ne e] at m ⊢; exact h.slots j ℓ m
    · rintro ⟨⟩; exact hℓ.false
  | close i ℓ =>
    refine step_pure () (fun _ => rfl) rfl ?_
    simp only [fin]
    split_ifs with c
    swap; · exact h
    refine h.quiet (update_same Books.att (f := s.books) rfl) (fun j => (update_same Books.next (f := s.books) (a := (s.books i).closed {ℓ}) rfl j).ge)
      (fun j ℓ m => ?_) rfl rfl rfl rfl rfl rfl (fun _ => id) (fun j ℓ hℓ _ _ => (st _ _ _ _ _).2.2) fun _ _ _ => .inl rfl
    by_cases e : j = i
    · subst e
      simp only [update_self, Books.closed, mem_sdiff] at m ⊢
      exact h.slots j ℓ m.1
    · simp only [update_of_ne e] at m ⊢; exact h.slots j ℓ m
  | draw i ℓ arm => exact step_draw he r h i ℓ arm
  | refine n I => exact step_refine one r h n I
  | respond n c => exact step_respond st h n c
end Early
end RimeCapped.Levers.Any
