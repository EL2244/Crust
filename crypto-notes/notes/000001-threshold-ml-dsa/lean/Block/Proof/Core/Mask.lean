import Block.Proof.Core.Tested
/-! # The third online round -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ} {a : Slot} {v : Fp}

/-- A part of a uniform value may be drawn afresh. -/
theorem mean_redraw {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (get : α → β) (set : α → β → α)
    (h1 : ∀ a, set a (get a) = a) (h2 : ∀ a b, get (set a b) = b) (h3 : ∀ a b b', set (set a b) b' = set a b') (g : α → ℝ≥0∞) :
    mean (unif α) g = mean (unif α) fun a => mean (unif β) fun b => g (set a b) := by
  have inv : Involutive fun x : α × β => (set x.1 x.2, get x.1) := fun x => by simp only [h1, h2, h3]
  rw [← mean_unif_prod (fun x : α × β => g (set x.1 x.2)), ← mean_unif_equiv inv.toPerm, mean_unif_prod]
  simp only [Involutive.coe_toPerm, h1, h3, mean_const]
/-- The noise with the keys `K` at slot `a`. -/
def withKeys (e : F × Noise) (a : Slot) (K : Keys AttemptRow) : F × Noise := (e.1, e.2.1, e.2.2.1, update e.2.2.2 a K)
theorem mean_withKeys (a : Slot) (g : F × Noise → ℝ≥0∞) :
    mean (unif _) g = mean (unif _) fun e => mean (unif _) fun K => g (withKeys e a K) :=
  mean_redraw (fun e => e.2.2.2 a) (withKeys · a) (fun e => by simp [withKeys]) (fun e K => by simp [withKeys])
    (fun e K K' => by simp [withKeys]) g
theorem Joint.moves_refl (J : Joint) (sid a) : J.Moves J sid a := by
  have := J.moves_same (sid := sid) (a := a) (J.p.tries sid a)
  rwa [show J.p.setTry sid a (J.p.tries sid a) = J.p by simp [Public.setTry]] at this
/-- Keys of an attempt that its stage reads alike give secrets that agree. -/
theorem Joint.Moves.agree_keys {J' : Joint} (m : J.Moves J' sid a) (ν : ℕ → Noise) (e : F × Noise) {K K' : Keys AttemptRow}
    (h : (⟨0, 0, 0, 0, 0, J.keys sid a K⟩ : Try).Same (J'.p.tries sid a) ⟨0, 0, 0, 0, 0, J'.keys sid a K'⟩) :
    Agree J'.p (J.plus O e.1 (update ν sid (withKeys e a K).2)) (J'.plus O e.1 (update ν sid (withKeys e a K').2)) := by
  have := m.agree (O := O) e.1 ν (withKeys e a K).2 K' (by simpa only [withKeys, update_self] using h)
  simpa only [withKeys, update_idem] using this

theorem mask_refused {p : Public}
    (h : ¬ ((∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ W c, p.tries sid a = .tested W c)) :
    (∀ u, real O Q (.mask sid a v) (p, u) = PMF.pure (none, p, u)) ∧ ∀ n, simulate Q (.mask sid a v) (p, n) = pure (none, p, n) := by
  refine ⟨fun u => ?_, fun n => ?_⟩
  · simp only [real, answer, fix_pure]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, _, ‹_›⟩ h
    · rfl
  · simp only [simulate]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, _, ‹_›⟩ h
    · rfl
variable {old : ℕ} {k : kit.Pub} {pub : Slot → Digits} {d : KeyVec} {dw : Slot → Fin 768 → Fp} {W : Fin 768 → Fp} {c : Poly}
theorem real_mask {p : Public} (hb : p.batch sid = some (old, k, pub, .ready d dw)) (ht : p.tries sid a = .tested W c) (u) :
    let y := (u.batch sid).tries a
    real O Q (.mask sid a v) (p, u) = PMF.pure (some (Field.masked.of
      (∑ r, y.Δ.1 r * y.errors row (u.batch sid).M.1 d c (W - dw a) v r - y.Δ.2.1)), p.setTry sid a (.masked c), u) := by
  simp only [real, answer, hb, ht, fix_pure, Batch.masked_total]
/-- The state after round 3 has shown `y`. -/
def Joint.masked (J : Joint) (sid : ℕ) (a : Slot) (c : Poly) (v : Fp) (y : F) : Joint :=
  let x := J.n.tries sid a
  ⟨J.p.setTry sid a (.masked c), J.n.setTry sid a { x with sum := y, ok := x.ok ∧ v = x.v }, J.s, J.box⟩
theorem both_mask (hb : J.p.batch sid = some (old, k, pub, .ready d dw)) (ht : J.p.tries sid a = .tested W c) :
    both O Q (.mask sid a v) J = (unif F).map fun y => (some (Field.masked.of y), J.masked sid a c v y) := by
  rw [both_eq]
  simp only [simulate, hb, ht]
  rw [srv_bind, srv_sample, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun y => by rw [comp_apply, srv_pure, PMF.pure_map]; rfl)
/-- The distribution of the third message with the keys that stay alive. -/
theorem mean_masked (err : AttemptRow → F) (g : F → F → (Fin 429 → F) → ℝ≥0∞) (h : err = 0 → ∀ y δ Δ', g y 0 Δ' = g y δ Δ') :
    mean (unif (Keys AttemptRow)) (fun K => g (∑ r, K.1 r * err r - K.2.1) (∑ r, K.1 r * err r) K.2.2) =
      mean (unif F) fun y => mean (unif (Keys AttemptRow)) fun K => g y K.2.1 K.2.2 := by
  have e1 (δ : F) : (mean (unif F) fun φ => mean (unif _) fun Δ' => g (δ - φ) δ Δ') =
      mean (unif F) fun y => mean (unif _) fun Δ' => g y δ Δ' :=
    mean_unif_equiv (Equiv.subLeft δ) fun y => mean (unif _) fun Δ' => g y δ Δ'
  simp only [mean_unif_prod, mean_const, e1]
  by_cases he : err = 0
  · simp only [he, Pi.zero_apply, mul_zero, sum_const_zero, mean_const, ← h he]
  · rw [← mean_map (unif _) (fun Δ : AttemptRow → F => ∑ r, Δ r * err r) fun δ => mean (unif F) fun y =>
      mean (unif _) fun Δ' => g y δ Δ', show PMF.map _ _ = unif F by convert Cover.macCheck _ err he, mean_comm]

theorem step_mask (sid a v) : Step (.mask sid a v) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ W c, J.p.tries sid a = .tested W c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, W, c, ht⟩ := c
      have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
      simp only [Joint.Fits, ht] at fit
      have m (y) : J.Moves (J.masked sid a c v y) sid a := J.moves_still rfl
      have st (y) : (J.masked sid a c v y).p.tries sid a = .masked c := Public.setTry_self ..
      let clean := ((J.n.tries sid a).ok ∧ v = (J.n.tries sid a).v) ∧ Accepts row (J.n.tries sid a).v (J.held sid a).r
      have keys (y K) : (J.masked sid a c v y).keys sid a K = (K.1, (if clean then 0 else K.2.1) - y, K.2.2) := by
        have : (J.masked sid a c v y).Clean sid a = clean := by
          simp only [Joint.Clean, ((m y).held_same sid a).2.2.1]
          simp only [Joint.masked, Notes.setTry_self, clean]
        rw [Joint.keys, st, this]; simp only [Joint.masked, Notes.setTry_self]; congr
      refine le_trans (le_of_eq ?_) (le_trans (b := mean (unif Moulin.F) fun y => mean (unif (Moulin.F × Noise)) fun e =>
        G (some (Field.masked.of y), J.p.setTry sid a (.masked c), (J.masked sid a c v y).plus O e.1 (update ν sid e.2))) le_rfl ?_)
      swap
      · rw [both_mask hb ht, mean_map]
        exact (mean_mono _ fun y _ => le_after O hG ν sid (some (Field.masked.of y), J.masked sid a c v y)).trans le_self_add
      refine (mean_withKeys a _).trans (Eq.trans (congrArg _ (funext fun e => ?_))
        ((congrArg _ (funext fun y => mean_withKeys a _)).trans (mean_comm ..)).symm)
      let x := (J.plus O e.1 (update ν sid e.2)).batch sid
      let err := (x.tries a).errors row x.M.1 d c (W - dw a) v
      have herr : err = 0 ↔ clean := by
        rw [Try.errors_eq_zero, F.sum_test hb, ← fit.2.1, sub_eq_iff_eq_add']
        show W = dw a + (packed (J.A O) (J.held sid a).y - (J.n.tries sid a).dw) ∧ _ ∧ Accepts _ _ (J.held sid a).r ↔ _
        rw [← fit.1, ← fit.2.2.1]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.1 ▸ h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.1.2 ▸ h.2⟩⟩
      let g (y δ : Moulin.F) (Δ' : Fin 429 → Moulin.F) := G (some (Field.masked.of y), J.p.setTry sid a (.masked c),
        (J.masked sid a c v y).plus O e.1 (update ν sid (withKeys e a (0, δ, Δ')).2))
      refine Eq.trans (congrArg _ (funext fun K => ?_)) ((mean_masked err g fun h y δ Δ' => ?_).trans
        (congrArg _ (funext fun y => congrArg _ (funext fun K => ?_))))
      · have k0 : J.keys sid a K = K := by rw [Joint.keys, ht]
        have e1 : (((J.plus O e.1 (update ν sid (withKeys e a K).2)).batch sid).tries a).Δ = K := by
          simp only [Joint.plus, Joint.batch, withKeys, update_self, k0]
        rw [show Call.sid (.mask sid a v) = sid from rfl, real_mask hb ht, mean_pure]
        simp only [show (withKeys e a K).1 = e.1 from rfl, e1]
        refine hG.agree _ _ _ _ ((m _).agree_keys ν e ?_)
        rw [st, keys, k0]
        refine ⟨rfl, rfl, rfl, rfl, Prod.ext ?_ rfl⟩
        show K.2.1 = (if clean then 0 else ∑ r, K.1 r * err r) - (∑ r, K.1 r * err r - K.2.1)
        split_ifs with hc
        · simp [herr.2 hc]
        · ring
      · refine hG.agree _ _ _ _ (((J.masked sid a c v y).moves_refl sid a).agree_keys ν e ?_)
        rw [st, keys, keys, if_pos (herr.1 h), if_pos (herr.1 h)]; exact .rfl' ..
      · refine hG.agree _ _ _ _ (((J.masked sid a c v y).moves_refl sid a).agree_keys ν e ?_)
        rw [st, keys, keys]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact couples_of_refused O Q J ν hG none (mask_refused c).1 (by rw [both_eq, (mask_refused (O := O) c).2, srv_pure, PMF.pure_map])
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ W c, J.p.tries sid a = .tested W c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, W, c, ht⟩ := c
      intro r hr
      rw [both_mask hb ht, PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      have m : J.Moves (J.masked sid a c v y) sid a := J.moves_still rfl
      have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
      simp only [Joint.Fits, ht] at fit
      obtain ⟨-, -, -, pk, h1, h2⟩ := fit
      refine ⟨m.facts F hb ?_ ⟨F.log.1, (add_le_add le_rfl (le_self_add.trans
        (m.p.unopened (by simp [Joint.masked, Public.setTry]) (by rw [hb]; rfl)))).trans F.log.2⟩,
        m.p.budget (by rw [ht]; exact ⟨nofun, nofun⟩) rfl (by rw [hb]; rfl) zero_le⟩
      simp only [Joint.Fits, Joint.masked, Public.setTry_self, Notes.setTry_self]
      exact ⟨pk, h1, fun h => h2 h.1⟩
    · exact keeps_of_refused F (by rw [both_eq, (mask_refused (O := O) c).2, srv_pure, PMF.pure_map]) rfl
  · by_cases c : (∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ W c, p.tries sid a = .tested W c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, W, c, ht⟩ := c
      have s := (h.batch sid _ hb).2.2.2 a
      rw [ht] at s
      have e : ((u.batch sid).tries a).errors row (u.batch sid).M.1 d c (W - dw a) v =
          ((u'.batch sid).tries a).errors row (u'.batch sid).M.1 d c (W - dw a) v := by
        funext r
        cases r <;> simp only [Try.errors, Try.carried, Try.test, s.1, s.2.1, s.2.2.1, s.2.2.2.1, (h.batch sid _ hb).1]
      rw [real_mask hb ht, real_mask hb ht, mean_pure, mean_pure, e, show ((u.batch sid).tries a).Δ = _ from s.2.2.2.2]
      refine hG.agree _ _ _ _ (h.moves (p.moves_set _ p.signed) fun _ => ?_)
      simp only [Public.setTry_self]; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, congrArg Prod.snd s.2.2.2.2⟩
    · rw [(mask_refused c).1, (mask_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end Block.Core
