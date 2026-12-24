import Resets.Proof.Prehash
import Resets.Proof.Keyed
import Resets.Proof.Padded
/-! # The bound for the forms with digests -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Prehash
open scoped ENNReal
attribute [local instance 2000] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {τ : Types} {O Z N D σ α β : Type} {RO : O → Type} {W : Z → Type} [Fintype D] [Nonempty D]
  {S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))}

theorem long_corrupt {w : Log (digested D S)} {i} : (long w).Corrupt i ↔ w.Corrupt i :=
  ⟨fun a => by obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 a <;> cases a2; exact a1, fun a => List.mem_map.2 ⟨_, a, rfl⟩⟩
theorem long_step {w : Log (digested D S)} {i r x a n} : .step i r x a n ∈ (long w).events ↔ .step i r x a n ∈ w.events :=
  ⟨fun a => by obtain ⟨_ | _, a1, a2⟩ := List.mem_map.1 a <;> cases a2; exact a1, fun a => List.mem_map.2 ⟨_, a, rfl⟩⟩
theorem long_match (w : Log (digested D S)) : Match w (long w) where
  card _ := rfl
  given _ x := x
  echo := rfl
  corrupt _ := long_corrupt
  started i r t := fun ⟨_, _, a⟩ => ⟨r, _, _, long_step.1 a⟩
  both i t y := by simp only [Log.Started, Log.Noted, long_step]
  noted i y := by simp only [Log.Noted, long_step]

def lift : (y : O ⊕ Z × N) → Prog (X O Z N D) (RX RO W N D) (Two RO (At W N) y)
  | .inl o => call (R := RX RO W N D) (.inl o)
  | .inr p => call (R := RX RO W N D) (.inr (.inl p))
def back (g : Config (digested D S)) : Config S := ⟨long g.log, g.state, g.shared⟩
variable (f : Committee τ → ℕ)
/-- The game with transcripts, for an adversary that calls the oracles at digests. -/
def server : (x : Move (digested D S)) → Config S → Prog (X O Z N D) (RX RO W N D) (x.Reply × Config S)
  | .oracle (.inl o), g => (·, g) <$> call (R := RX RO W N D) (.inl o)
  | .oracle (.inr y), g => (·, g) <$> call (R := RX RO W N D) (.inr (.inr y))
  | .step i run x, g => ((Model.static f : Model S).answer (.step i run x) g).via lift
  | .corrupt i, g => ((Model.static f : Model S).answer (.corrupt i) g).via lift
  | .ideal c x, g => ((Model.static f : Model S).answer (.ideal c x) g).via lift
theorem lift_real (p : Prog (O ⊕ Z × N) (Two RO (At W N)) α) : (p.via lift).via real = p.via (shorten D) := by
  rw [via_via]; congr 1; funext y
  rcases y with o | p <;> exact via_call ..
theorem link_short (bad i run x c s) (z : S.Shared) :
    ((digested D S).step i run x c s).serve ((digested D S).link bad i) z =
      ((S.step i run x c s).serve (S.link bad i) z).via (shorten D) := by
  refine (serve_via ..).trans (Eq.trans ?_ (via_serve ..).symm); congr 1; funext y z
  rcases y with y | a
  · exact (serve_onOracles (S := digested D S) ..).trans (by simp only [Scheme.link, via_map, via_call]; rfl)
  · exact serve_call ..
theorem server_real (x : Move (digested D S)) (g : Config (digested D S)) :
    (fun r => (r.1, back r.2)) <$> (Model.static f : Model (digested D S)).answer x g = (server f x (back g)).via real := by
  have e : (back g).log.Corrupt = g.log.Corrupt := funext fun _ => propext long_corrupt
  rcases x with (o | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · rfl
  · rw [server, lift_real]
    by_cases d : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    · rw [answer_step f d, answer_step (S := S) f (by simpa only [long_corrupt, back, Log.Started, long_step] using d), e]
      refine congrArg (Prog.draw _) (funext fun c => ?_)
      refine (congrArg (fun p => (Prog.bind p _).bind _) (link_short ..)).trans ?_
      refine (Prog.bind_assoc ..).trans (Eq.trans ?_ (via_bind ..).symm); rfl
    · rw [answer_refused f d, answer_refused (S := S) f (by simpa only [long_corrupt, back, Log.Started, long_step] using d)]; rfl
  · simp [server, Model.answer, Model.static]
  · rw [server, lift_real]
    simp only [Model.answer, e]
    split_ifs
    · simp only [via_map, Functor.map_map]; rfl
    · rfl

variable (h : (x : O) → σ → PMF (RO x × σ)) (μ : (z : Z) → PMF (W z))
theorem lift_late (p : Prog (O ⊕ Z × N) (Two RO (At W N)) α) (u : St W N D σ) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.shown = u.shown ∧ r.2.drawn = u.drawn ∧ r.2.table = u.table ∧ r.2.far = r'.2.1 ∧
      r.2.base = r'.2.2) 1 0 (lawWith (mix h μ false) (p.via lift) u)
      (lawWith (under h (keeps fun p : Z × N => μ p.1)) p (u.far, u.base)) := by
  rw [lawWith_via]
  refine Coupled.exact (Inv := fun (a : St W N D σ) (b : Tab (At W N) × σ) => a.shown = u.shown ∧ a.drawn = u.drawn ∧
    a.table = u.table ∧ a.far = b.1 ∧ a.base = b.2) ?_ p ⟨rfl, rfl, rfl, rfl, rfl⟩
  rintro (o | ⟨z, n⟩) a ⟨_, _⟩ ⟨y1, y2, y3, rfl, rfl⟩ <;>
    simp only [lift, lawWith_call, mix, keeps_inl, keeps_inr, cond_false, PMF.pure_bind] <;>
    exact coupled_maps _ _ _ fun _ _ => ⟨rfl, y1, y2, y3, rfl, rfl⟩
def Twin (v : Config S × St W N D σ) (v' : Names W N D × Config S × Tab (At W N) × σ) : Prop :=
  v.1 = v'.2.1 ∧ v.2.shown = v'.1.shown ∧ v.2.drawn = v'.1.shown ∧ v.2.table = v'.1.table ∧ v.2.far = v'.2.2.1 ∧
  v.2.base = v'.2.2.2
theorem late_namer (x : Move (digested D S)) (v) (v') (y : Twin v v') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Twin r.2 r'.2) 1 0 (under (mix h μ false) (server f) x v)
      (under (under (under h (keeps fun p : Z × N => μ p.1)) (Model.static f : Model S).answer) (namer μ) x v') := by
  obtain ⟨g, a, t, _, L, u, s⟩ := v
  obtain ⟨⟨_, _⟩, _, _, _⟩ := v'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := y
  have move : ∀ y : Move S, Coupled (fun r r' => r.1.1 = r'.1 ∧ Twin (r.1.2, r.2) (⟨a, t⟩, r'.2)) 1 0
      (lawWith (mix h μ false) (((Model.static f : Model S).answer y g).via lift) ⟨a, t, a, L, u, s⟩)
      (under (under h (keeps fun p : Z × N => μ p.1)) (Model.static f : Model S).answer y (g, u, s)) := fun y =>
    coupled_right ((lift_late h μ _ _).mono (fun r r' y => ⟨by rw [y.1], by rw [y.1], y.2⟩) le_rfl le_rfl)
  have k1 := keeps_inl h fun p : Z × N => μ p.1
  have k2 := keeps_inr h fun p : Z × N => μ p.1
  generalize under h (keeps fun p : Z × N => μ p.1) = H at k1 k2 move ⊢
  rcases x with (o | ⟨z, d⟩ | n) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [under, server, namer, Model.answer, lawWith_map, lawWith_call, mix, k1, PMF.map_comp]
    exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [under, server, namer, lawWith_map, lawWith_call, mix, direct, PMF.map_comp]
    split_ifs with e
    · simp only [Model.answer, lawWith_map, lawWith_call, under, k2, PMF.map_comp]
      exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [lawWith_map, law_fetch, PMF.map_comp]
      exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [under, server, namer, lawWith_map, lawWith_call, law_fetch, mix, PMF.map_comp]
    rcases c : a n with _ | d
    · simp only [ro_none _ c, PMF.map_comp]
      exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [ro_some _ c, PMF.pure_map]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals rw [under, under, namer, lawWith_map, lawWith_call, PMF.map_comp]
  exacts [Coupled.map (move (.step i run x)), Coupled.map (move (.corrupt i)), Coupled.map (move (.ideal c x))]

/-! ## The count of digests -/
def away (A : Finset N) : O ⊕ Z × N → Bool | .inr (_, n) => n ∉ A | _ => false
theorem lift_still {A : Finset N} {p : Prog (O ⊕ Z × N) (Two RO (At W N)) α} (hp : p.Calls (away A) 0) (u : St W N D σ) :
    ∀ r ∈ (lawWith (mix h μ false) (p.via lift) u).support,
      r.2.shown = u.shown ∧ r.2.drawn = u.drawn ∧ r.2.table = u.table ∧ r.2.met ⊆ u.met ∪ A := by
  rw [lawWith_via]
  intro r hr
  refine (lawWith_inv_calls (o := away A) (Inv := fun m (a : St W N D σ) => m = 0 ∧ a.shown = u.shown ∧ a.drawn = u.drawn ∧
    a.table = u.table ∧ a.met ⊆ u.met ∪ A) ?_ hp.law ⟨rfl, rfl, rfl, rfl, subset_union_left⟩ r hr).elim fun _ y => y.2
  rintro (o | ⟨z, n⟩) a _ l ⟨rfl, y⟩ r hr <;>
    simp only [lift, lawWith_call, mix, cond_false, PMF.pure_bind, PMF.mem_support_map_iff] at hr <;> obtain ⟨_, -, rfl⟩ := hr
  · exact ⟨rfl, y⟩
  · exact ⟨Nat.zero_sub _, y.1, y.2.1, y.2.2.1, insert_subset (mem_union_right _ (by simpa [away] using l)) y.2.2.2⟩
/-- Each step names one transcript at most, and the ideal resources name none. -/
structure Once (S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))) : Prop where
  setup : ∃ p, S.setup = onOracles p
  step : ∀ i run x g, ∃ A : Finset N, #A ≤ 1 ∧ ((Model.static f : Model S).answer (.step i run x) g).Calls (away A) 0
  ideal : ∀ c x g, ((Model.static f : Model S).answer (.ideal c x) g).Calls (away ∅) 0
def counted : Move (digested D S) → Bool | .oracle (.inr _) => true | .step .. => true | _ => false
theorem risk_le (one : Once f S) {p : Prog (Move (digested D S)) Move.Reply α} {k : ℕ} (hp : p.Calls counted k) (g s) :
    mean (lawWith (under (mix h μ false) (server f)) p
      (g, ⟨fun _ => none, fun _ => none, fun _ => none, ∅, fun _ => none, s⟩)) (fun r => risk r.2.2) ≤
      k * (k * (Fintype.card D : ℝ≥0∞)⁻¹) := by
  let Inv (n : ℕ) (v : Config S × St W N D σ) : Prop :=
    v.2.drawn = v.2.shown ∧ Tab.size v.2.drawn + Tab.size v.2.table + (#v.2.met + n : ℕ) ≤ k
  let Ψ (v : Config S × St W N D σ) : ℝ≥0∞ := ind (Bad v.2.drawn v.2.table) + #v.2.met * (k * (Fintype.card D : ℝ≥0∞)⁻¹)
  -- the moves that the game answers
  have game : ∀ (y : Move S) (A : Finset N) (v : Config S × St W N D σ), ((Model.static f : Model S).answer y v.1).Calls (away A) 0 →
      ∀ r ∈ (lawWith (mix h μ false) (((Model.static f : Model S).answer y v.1).via lift) v.2).support,
      r.2.shown = v.2.shown ∧ r.2.drawn = v.2.drawn ∧ r.2.table = v.2.table ∧ #r.2.met ≤ #v.2.met + #A := fun y A v c r hr =>
    let ⟨a1, a2, a3, a4⟩ := lift_still h μ c v.2 r hr; ⟨a1, a2, a3, (card_le_card a4).trans (card_union_le ..)⟩
  have quiet : ∀ (x : Move (digested D S)) v, x.isOracle = false → ∀ r ∈ (under (mix h μ false) (server f) x v).support,
      r.2.2.shown = v.2.shown ∧ r.2.2.drawn = v.2.drawn ∧ r.2.2.table = v.2.table ∧
        #r.2.2.met ≤ #v.2.met + (counted x).toNat := by
    rintro (_ | ⟨i, run, x⟩ | i | ⟨c, x⟩) v e _ h₀ <;> obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₀
    · cases e
    · obtain ⟨A, a1, a2⟩ := one.step i run x v.1
      exact (game _ A v a2 r hr).imp_right (·.imp_right (·.imp_right (·.trans (Nat.add_le_add_left a1 _))))
    · exact game (.corrupt i) ∅ v trivial r hr
    · exact game _ ∅ v (one.ideal c x v.1) r hr
  have keep : ∀ x v n, (counted x).toNat ≤ n → Inv n v → ∀ r ∈ (under (mix h μ false) (server f) x v).support,
      Inv (n - (counted x).toNat) r.2 := by
    intro x v n l ⟨i1, i2⟩ r hr
    rcases e : x.isOracle
    · obtain ⟨a1, a2, a3, a4⟩ := quiet x v e r hr
      refine ⟨a2.trans (i1.trans a1.symm), le_trans ?_ i2⟩
      rw [a2, a3]
      exact add_le_add le_rfl (Nat.cast_le.2 ((Nat.add_le_add_right a4 _).trans (by rw [Nat.add_assoc, Nat.add_sub_cancel' l])))
    have less : ∀ {a b : ℕ∞}, 1 ≤ n → a + b ≤ Tab.size v.2.drawn + Tab.size v.2.table + 1 → a + b + (#v.2.met + (n - 1) : ℕ) ≤ k :=
      fun l y => le_trans (by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
        refine (add_le_add y le_rfl).trans (le_of_eq ?_)
        simp only [Nat.add_sub_cancel]; push_cast; ring) i2
    rcases x with (o | ⟨z, d⟩ | m) | _ | _ | _ <;> cases e <;>
      simp only [under, server, lawWith_map, lawWith_call, mix, direct, PMF.map_comp] at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨i1, i2⟩
    · split_ifs at hr <;> rw [PMF.map_comp] at hr <;> obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      · exact ⟨i1, less l le_self_add⟩
      · exact ⟨i1, less l ((add_le_add le_rfl (ro_size _ a)).trans (add_assoc ..).ge)⟩
    · split at hr
      · rw [PMF.pure_map] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨i1, less l le_self_add⟩
      · rw [PMF.map_comp] at hr
        obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact ⟨((mem_ro _ a).1).trans (by rw [i1]; rfl),
          less l ((add_le_add (ro_size _ a) le_rfl).trans (add_right_comm ..).le)⟩
  have start : Inv k (g, ⟨fun _ => none, fun _ => none, fun _ => none, ∅, fun _ => none, s⟩) :=
    ⟨rfl, by simp [Tab.size, Tab.dom]⟩
  refine (mean_mono _ fun r hr => ?_).trans ((mean_lawWith_le_calls (Ψ := Ψ) (δ := k * (Fintype.card D : ℝ≥0∞)⁻¹) keep
    (fun x v n l ⟨i1, i2⟩ => ?_) hp.law hp.law start).trans (by simp [Ψ, Bad]))
  · obtain ⟨n, -, y⟩ := lawWith_inv_calls keep hp.law start r hr
    have := fill_le r.2.2.met.toList (γ := r.2.2.drawn) (t := r.2.2.table) (k := k)
      (le_trans (add_le_add le_rfl (Nat.cast_le.2 ((length_toList _).le.trans (Nat.le_add_right ..)))) y)
    rwa [length_toList] at this
  rcases e : x.isOracle
  · refine mean_le _ fun r hr => ?_
    obtain ⟨-, a2, a3, a4⟩ := quiet x v e r hr
    simp only [Ψ, a2, a3]
    rw [add_assoc, ← add_mul]; gcongr; exact_mod_cast a4
  rcases x with (o | ⟨z, d⟩ | m) | _ | _ | _ <;> cases e <;>
    simp only [under, server, lawWith_map, lawWith_call, mix, direct, PMF.map_comp]
  · exact mean_le _ fun r hr => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact le_self_add
  · refine mean_le _ fun r hr => le_trans ?_ le_self_add
    split_ifs at hr with c <;> rw [PMF.map_comp] at hr <;> obtain ⟨_, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact le_rfl
    · refine add_le_add (ind_mono fun b => b.imp_right fun ⟨n, d', z', b1, b2⟩ => ⟨n, d', z', b1, fun y => b2 ?_⟩) le_rfl
      refine (congrFun (mem_ro _ a).1 _).trans ((update_of_ne ?_ ..).trans y)
      rintro ⟨⟩; exact c ⟨n, i1 ▸ b1⟩
  · split
    · rw [PMF.pure_map, mean_pure]; exact le_self_add
    · simp only [PMF.map_comp, mean_map, comp, Ψ, mean_add_const, counted, Bool.toNat_true, Nat.cast_one, one_mul]
      rw [add_right_comm]
      exact add_le_add (draw_le m (le_self_add.trans i2)) le_rfl

theorem shorten_onOracles (p : Prog O RO α) :
    (onOracles (Ask := Z × N) (Ans := At W N) p).via (shorten D) = onOracles p := by
  rw [onOracles, via_via]; rfl
theorem digested_le (one : Once f S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary (digested D S) α) {q s : ℕ}
    (hA : Capped A q s) (V : α → τ.Pub → Prog O RO Prop) (Φ : α → Config S → Prop) {win' win}
    (Φ' : α → Config (digested D S) → Prop) (hΦ : ∀ a g, Φ' a g → Φ a (back g))
    (hw' : ∀ a g, win' a g = (· ∧ Φ' a g) <$> onOracles (V a g.log.pub))
    (hw : ∀ a g, win a g = (· ∧ Φ a g) <$> onOracles (V a g.log.pub)) :
    shortAdv μ (.static f) E C win' A ≤
      E.Pr (aside (fun p : Z × N => μ p.1) ((Model.static f).game C win (lengthen μ A))) + (q + s) ^ 2 / Fintype.card D := by
  have hD : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  obtain ⟨p, hp⟩ := one.setup
  unfold shortAdv
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  simp only [aside, mean_lawWith_map, mean_lawWith_serve, Model.game, Model.play, bind_assoc, hp, shorten_onOracles]
  rw [mean_lawWith_seq, mean_lawWith_seq, keeps_law, keeps_law, mean_map, mean_map, ← mean_add_const]
  refine mean_mono _ fun ⟨⟨pub, st, z⟩, s₀⟩ _ => ?_
  let ψ (r : α × Config S) (s : E.σ) : ℝ≥0∞ := mean (lawWith E.answer (V r.1 r.2.log.pub) s) fun y => ind (y.1 ∧ Φ r.1 r.2)
  have count : (A (pub, fun i => if i ∈ C then some (st i) else none)).Calls counted (q + s) :=
    ((hA _).1.or (hA _).2).of_le fun x => by rcases x with (_ | _) | _ | _ | _ <;> simp [counted, isStep]
  calc _ ≤ mean (lawWith (under E.answer (keeps (short μ))) (((A (pub, fun i => if i ∈ C then some (st i) else none)).serve
          (server f) ⟨⟨pub, C.toList.map .corrupt⟩, st, z⟩).via real) (fun _ => none, s₀)) fun r => ψ r.1 r.2.2 := by
        have e : (⟨⟨pub, C.toList.map .corrupt⟩, st, z⟩ : Config S) = back (D := D) ⟨⟨pub, C.toList.map .corrupt⟩, st, z⟩ := by
          simp [back, long, List.map_map, comp_def]
        rw [via_serve, e, ← serve_abs back (server_real f), mean_lawWith_map, mean_lawWith_seq]
        refine mean_mono _ fun ⟨⟨a, g⟩, t, s⟩ _ => ?_
        simp only [hw', mean_lawWith_map, keeps_law, mean_map]
        exact mean_mono _ fun _ _ => ind_mono fun y => ⟨y.1, hΦ _ _ y.2⟩
    _ ≤ _ := Prehash.real_le _ μ ψ (fun _ _ => mean_le_one _ fun _ => ind_le_one _) _ s₀
    _ ≤ _ := by
        rw [Prehash.val, mean_lawWith_serve, mean_add]
        refine add_le_add ?_ ((risk_le f _ μ one count _ s₀).trans (le_of_eq ?_))
        · simp only [lengthen, serve_map, bind_map_left, mean_lawWith_seq, mean_lawWith_serve]
          refine (Coupled.exact (Inv := Twin) (late_namer f _ μ) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ _ _
            (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
          rintro ⟨a, g, u⟩ ⟨_, b, _, t, _⟩ ⟨⟨⟩, ⟨⟩, -, -, -, -, ⟨⟩⟩
          simp only [hw, mean_lawWith_map, keeps_law, mean_map, le_refl]
        · rw [ENNReal.ofReal_div_of_pos hD, ← Nat.cast_add, ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            div_eq_mul_inv, Nat.cast_pow, sq, mul_assoc]

theorem lengthen_calls (A : Adversary (digested D S) α) (o' : Move (digested D S) → Bool) (o : Move S → Bool)
    (h1 : ∀ x, o (.oracle (.inl x)) → o' (.oracle (.inl x))) (h2 : ∀ z n d, o (.oracle (.inr (z, n))) → o' (.oracle (.inr (.inl (z, d)))))
    (h3 : ∀ i r x, o (.step i r x) → o' (.step i r x)) (h4 : ∀ i, o (.corrupt i) = false) (h5 : ∀ c x, o (.ideal c x) = false)
    {n} (hA : ∀ x, (A x).Calls o' n) (x) : (lengthen μ A x).Calls o n := by
  have le : ∀ {a b : Bool}, (a = true → b = true) → a.toNat ≤ 1 * b.toNat := fun {a b} h => by cases a <;> cases b <;> simp_all
  have ft : ∀ {Y : Type} {V : Y → Type} (ν : (y : Y) → PMF (V y)) y t m, (fetch (R := Move.Reply) ν y t).Calls o m := fun ν y t m => by
    unfold fetch; split
    exacts [trivial, fun _ => trivial]
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y b => ?_) (hA x) _).mono (by simp))
  rcases y with (x | ⟨z, d⟩ | m) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨le (h1 x), fun _ => trivial⟩
  · simp only [namer]; split
    exacts [⟨le (h2 _ _ _), fun _ => trivial⟩, (ft ..).map]
  · exact (ft ..).map
  · exact ⟨le (h3 _ _ _), fun _ => trivial⟩
  · exact ⟨by rw [h4]; exact Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨by rw [h5]; exact Nat.zero_le _, fun _ => trivial⟩
theorem lengthen_cheap (A : Adversary (digested D S) α) : Cheap A (lengthen μ A) := fun _ =>
  ⟨lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ y => y) (fun _ => rfl) fun _ _ => rfl,
    lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ y => y) (fun _ => rfl) fun _ _ => rfl⟩
theorem Cheap.trans {O' O'' : Type} {RO' : O' → Type} {RO'' : O'' → Type} {S₁ : Scheme τ O RO} {S₂ : Scheme τ O' RO'}
    {S₃ : Scheme τ O'' RO''} {A : Adversary S₁ α} {B : Adversary S₂ α} {B' : Adversary S₃ α} (a : Cheap A B) (b : Cheap B B') :
    Cheap A B' := fun n => ⟨fun y => (b n).1 ((a n).1 y), fun y => (b n).2 ((a n).2 y)⟩

variable {P : Sessions τ O RO} {U : Headers τ}
theorem forged_le (one : Once f S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary (digested D S) (Forgery τ)) {q s : ℕ}
    (hA : Capped A q s) (hv : ∀ p k m s, S.verify p k m s = onOracles (P.verify p k m s)) (read : Log S → Log (P.guarded U))
    (l : Fin 5) (V' : Log (digested D S) → Forgery τ → Prop) (V : Log S → Forgery τ → Prop)
    (hV : ∀ w w' a, Match w w' → V' w a → V w' a) :
    shortAdv μ (.static f) E C (withinDigests read ((Model.static f).forged l V')) A ≤
      E.Pr (aside (fun p : Z × N => μ p.1) ((Model.static f).game C (fun a g => do
        pure ((← (Model.static f).forged l V a g) ∧ Budget (read g.log))) (lengthen μ A))) + (q + s) ^ 2 / Fintype.card D :=
  digested_le f μ one E C A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
    (fun a g => (Model.static f).Protects g.log (strictAt l) a.origin ∧ V g.log a ∧ Budget (read g.log))
    (fun a g => (Model.static f).Protects g.log (strictAt l) a.origin ∧ V' g.log a ∧ Budget (read (long g.log)))
    (fun _ g y => ⟨(long_match g.log).protects f y.1, hV _ _ _ (long_match g.log) y.2.1, y.2.2⟩)
    (fun a g => by simp only [withinDigests, Model.forged, Model.valid, hv, shorten_onOracles, bind_assoc, pure_bind,
      map_eq_pure_bind, and_assoc])
    fun a g => by simp only [Model.forged, Model.valid, hv, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc]
theorem recovered_le (one : Once f S) (E : Env O RO) (C : Finset τ.Id) (A : Adversary (digested D S) (Holding τ × β)) {q s : ℕ}
    (hA : Capped A q s) (read : Log S → Log (P.guarded U)) (secret : (τ.Id → S.State) → Holding τ → β → Prop) :
    shortAdv μ (.static f) E C (withinDigests read ((Model.static f).recovered fun g => secret g.state)) A ≤
      E.Pr (aside (fun p : Z × N => μ p.1) ((Model.static f).game C (fun a g => do
        pure ((← (Model.static f).recovered (fun g => secret g.state) a g) ∧ Budget (read g.log))) (lengthen μ A))) +
        (q + s) ^ 2 / Fintype.card D :=
  digested_le f μ one E C A hA (fun _ _ => pure True)
    (fun a g => ((Model.static f).Protects g.log false a.1 ∧ secret g.state a.1 a.2) ∧ Budget (read g.log))
    (fun a g => ((Model.static f).Protects g.log false a.1 ∧ secret g.state a.1 a.2) ∧ Budget (read (long g.log)))
    (fun _ g y => ⟨⟨(long_match g.log).protects f y.1.1, y.1.2⟩, y.2⟩)
    (fun _ _ => congrArg Prog.ret (true_and _).symm) fun _ _ => congrArg Prog.ret (true_and _).symm

/-! ## The two forms -/
theorem via_zero {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, o x = false → (g x).Calls o' 0) {p : Prog Q R α} (hp : p.Calls o 0) : (p.via g).Calls o' 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    refine Prog.Calls.bind (a := 0) (b := 0) (hg x ?_) fun r => ih r ((hp.2 r).mono (Nat.sub_le ..))
    have := hp.1; cases c : o x <;> simp_all
theorem lifted_zero {Y : Type} {V : Y → Type} {o : O ⊕ Y → Bool} (e : ∀ x, o (.inl x) = false) (p : Prog O RO α) :
    (onOracles (Ans := V) p).Calls o 0 :=
  via_zero (o := fun _ => false) (fun x _ => Prog.Calls.call_zero (e x) 0) (Prog.Calls.none _ 0)
theorem lifted_of_zero {Y : Type} {V : Y → Type} {p : Prog (O ⊕ Y) (Two RO V) α} (hp : p.Calls Sum.isRight 0) :
    ∃ p₀, p = onOracles p₀ := by
  induction p with
  | ret a => exact ⟨.ret a, rfl⟩
  | draw l k ih => choose k₀ e using fun b => ih b (hp b); exact ⟨.draw l k₀, congrArg _ (funext e)⟩
  | ask x k ih =>
    rcases x with o | y
    · choose k₀ e using fun b => ih b (hp.2 b); exact ⟨.ask o k₀, congrArg _ (funext e)⟩
    · cases hp.1
theorem step_once {i run x} {g : Config S} {A : Finset N} {γ : Type} {k}
    {p : S.Coins → Prog (O ⊕ Z × N) (Two RO (At W N)) γ} (e : ∀ c, S.step i run x c (g.state i) = onOracles (k <$> p c))
    (hp : ∀ c, (p c).Calls (away A) 0) : ((Model.static f : Model S).answer (.step i run x) g).Calls (away A) 0 := by
  by_cases d : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
  · rw [answer_step f d]
    intro c
    simp only [e, serve_onOracles]
    exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (hp c).map fun _ => trivial) fun _ => trivial
  · rw [answer_refused f d]; trivial
variable {K T : Type}
def Sessions.Use.node : P.Use U T → P.Node U | .coins n => n | .give _ n => n | .test _ n _ => n
theorem keyed_once [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] : Once f (P.keyed U K T) where
  setup := lifted_of_zero (Prog.Calls.bind (a := 0) (b := 0) (lifted_zero (fun _ => rfl) _) fun _ _ => trivial)
  ideal _ x := x.elim
  step i run x g := by
    have : ∃ A : Finset (P.Node U), #A ≤ 1 ∧ ((g.state i).1.act i run x).Calls
        (fun | .inr y => y.node ∉ A | _ => false) 0 := by
      rcases x with t | o | ⟨j, n, _ | a⟩ <;> simp only [Sessions.Core.act]
      · exact ⟨∅, by simp, trivial⟩
      · split
        iterate 4 exact ⟨∅, by simp, trivial⟩
        rename_i H past X _
        refine ⟨{(H, X :: past)}, by simp, ?_⟩
        split
        exacts [⟨by simp [Sessions.Use.node], fun _ => (Prog.Calls.bind (lifted_zero (by exact fun _ => rfl) _)
          fun _ => Prog.Calls.pure _ 0).mono (Nat.zero_le _)⟩, trivial]
      · refine ⟨{n}, by simp, ?_⟩
        split
        exacts [⟨by simp [Sessions.Use.node], fun _ => trivial⟩, trivial]
      · exact ⟨{n}, by simp, by simp [Sessions.Use.node], fun _ => by dsimp only [Prog.bind]; split <;> trivial⟩
    obtain ⟨A, h1, h2⟩ := this
    refine ⟨A, h1, step_once f (fun _ => rfl) fun _ => via_zero (fun y e => ?_) h2⟩
    rcases y with o | n | ⟨j, n⟩ | ⟨j, n, a⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩
def Sessions.Need.node : P.Need U → P.Node U | .coins n => n | .give _ n => n | .pad n => n
theorem padded_once [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
    (lead tell) : Once f (P.padded U K T lead tell) where
  setup := lifted_of_zero (Prog.Calls.bind (a := 0) (b := 0) (lifted_zero (fun _ => rfl) _) fun _ _ => trivial)
  ideal _ x := x.elim
  step i run x g := by
    have : ∃ A : Finset (P.Node U), #A ≤ 1 ∧ ((g.state i).1.act (T := T) lead tell i run x).Calls
        (fun | .inr y => y.node ∉ A | _ => false) 0 := by
      rcases x with t | o | ⟨j, n⟩ <;> simp only [Sessions.Padder.act]
      · exact ⟨∅, by simp, trivial⟩
      · split
        iterate 4 exact ⟨∅, by simp, trivial⟩
        rename_i H past X _
        refine ⟨{(H, X :: past)}, by simp, by simp [Sessions.Need.node], fun _ => Prog.Calls.mono (a := 0 + 0)
          (Prog.Calls.bind (p := onOracles _) (lifted_zero (fun _ => rfl) _) fun _ => ?_) (Nat.zero_le _)⟩
        split
        exacts [trivial, ⟨by simp [Sessions.Need.node], fun _ => trivial⟩]
      · refine ⟨{n}, by simp, ?_⟩
        split
        exacts [⟨by simp [Sessions.Need.node], fun _ => trivial⟩, trivial]
    obtain ⟨A, h1, h2⟩ := this
    refine ⟨A, h1, step_once f (fun _ => rfl) fun _ => via_zero (fun y e => ?_) h2⟩
    rcases y with o | n | ⟨j, n⟩ | n
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩
    · exact ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩
    induction others i n with
    | nil => trivial
    | cons j l ih => exact Prog.Calls.bind (a := 0) (b := 0) ⟨(congrArg Bool.toNat e).le, fun _ => trivial⟩ fun _ =>
        Prog.Calls.bind (a := 0) (b := 0) ih fun _ => trivial

theorem keyedDigests_holds : KeyedDigests := by
  intro τ O RO P U K T D _ _ _ _ _ _ _ f E C q s R S G M μ ε
  obtain ⟨g1, g2, g3⟩ := keyed_holds τ O RO P U K T f E C q s R
  have lim : ∀ {α : Type} (A : Adversary S α), Capped A q s → Limited (lengthen μ A) q s := fun A hA x =>
    ⟨lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ y => y) (fun _ => rfl) (fun _ _ => rfl)
      (fun x => (hA x).1) x, lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ y => y) (fun _ _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun x => (hA x).2) x⟩
  have join : ∀ {a b c : ℝ}, a ≤ b + (q + s) ^ 2 / Fintype.card D → b ≤ c + (q / Fintype.card K + s / Fintype.card T) →
    a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (recovered_le f μ (keyed_once f) E C A hA untagged
    fun st => secret fun i => (st i).1.store) (g2 β secret _ (lim A hA)), fun α A => (lengthen_cheap μ A).trans (g3 _ _)⟩
  obtain ⟨h1, h2, h3⟩ := g1 _ l (lim A hA)
  have key := forged_le f μ (keyed_once f) E C A hA (fun _ _ _ _ => rfl) untagged l
  refine ⟨join (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) h1,
    join (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) h2,
    join (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) h3⟩
  exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
    fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
theorem paddedDigests_holds : PaddedDigests := by
  intro τ O RO P U K T D _ _ _ _ _ _ _ _ _ lead tell f ν C q s hq ht S G M μ E ε
  obtain ⟨g1, g2, g3⟩ := padded_holds τ O RO P U K T lead tell f ν C q q hq ht
  have lim : ∀ {α : Type} (A : Adversary S α), Capped A q s → Bounded (lengthen μ A) q q := fun A hA x =>
    ⟨lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ _ => rfl) (fun _ _ _ y => y) (fun _ => rfl) (fun _ _ => rfl)
      (fun x => (hA x).1) x, lengthen_calls μ A _ _ (fun _ y => y) (fun _ _ _ _ => rfl) (fun _ _ _ y => y) (fun _ => rfl)
      (fun _ _ => rfl) (fun x => (hA x).1) x⟩
  have join : ∀ {a b c : ℝ}, a ≤ b + (q + s) ^ 2 / Fintype.card D → b ≤ c + (q / Fintype.card K + q / Fintype.card T) →
    a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (recovered_le f μ (padded_once f lead tell) E C A hA unpadded
    fun st => secret fun i => (st i).1.store) (g2 β secret _ (lim A hA)), fun α A => (lengthen_cheap μ A).trans (g3 _ _)⟩
  obtain ⟨h1, h2⟩ := g1 _ l (lim A hA)
  have key := forged_le f μ (padded_once f lead tell) E C A hA (fun _ _ _ _ => rfl) unpadded l
  refine ⟨join (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) h1, fun hl =>
    ⟨join (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (h2 hl).1,
      join (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (h2 hl).2⟩⟩
  exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
    fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
end Resets
