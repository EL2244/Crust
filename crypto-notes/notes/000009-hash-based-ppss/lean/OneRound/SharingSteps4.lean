import OneRound.SharingSteps3
import OneRound.SharingBets

/-! Theorem 5(c), step 4: the commitments for honest servers, and the sum of the steps. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server F V Key : Type} [Fintype Server] [Field F] [Fintype F]
  {π : Params Y Server F}

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V] [Fintype Key] [Nonempty Key] {PRF : Key → Label π → Alg Y F}
  {M : Finset Server} {Cl D I : Type} [Fintype Cl] [Fintype D] {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}

variable {A : (game π V PRF M Cl word typed).Adversary} {star : Sets Server π.f₀}

/-- The move is the first step of the client `c`. -/
def First (c : Cl) (s : (game π V PRF M Cl word typed).Run) (x : (game π V PRF M Cl word typed).Move) : Prop :=
  ∃ m S, x = .advance c m ∧ s.client c = some (.fresh S) ∧ ¬ s.Waits c

theorem first_unique {β : Type} (o : Calls π V Key) (cm : Strings π Cl) (d : (game π V PRF M Cl word typed).Draw) (c : Cl) {ok}
    (f : (game π V PRF M Cl word typed).Run → (game π V PRF M Cl word typed).Move → β → Prop) (one : ∀ s x a b, f s x a → f s x b → a = b) {B s a b}
    (ha : Alg.Reach (unread o cm d).step ok (fun s x => First c s x ∧ f s x a) B s)
    (hb : Alg.Reach (unread o cm d).step ok (fun s x => First c s x ∧ f s x b) B s) : a = b := by
  have moved (s : (game π V PRF M Cl word typed).Run) (m now) (e : s.client c = some now) (w : ¬ s.Waits c) :
      ∃ now, ((unread o cm d).step s (.advance c m)).2.client c = some now ∧ ∀ S, now ≠ .fresh S := by
    rw [Plain.advance_go _ e w]
    exact ⟨((unread o cm d).next c m now (s.replies c)).1, by simp [Run.moved], fun S => by cases now <;> simp [unread]⟩
  refine Alg.reach_unique (Done := fun s => ∃ now, s.client c = some now ∧ ∀ S, now ≠ .fresh S) ?_ ?_ ?_ f one B s ha hb
  · rintro s x ⟨now, e, h⟩
    cases x with
    | advance c' m =>
      obtain w | ⟨now', e', w⟩ := Plain.advance_cases s c'
      · rw [Plain.advance_skip _ w]; exact ⟨now, e, h⟩
      · by_cases hc : c = c'
        · subst hc; exact moved s m _ e' w
        · rw [Plain.advance_go _ e' w]; exact ⟨now, (Function.update_of_ne hc ..).trans e, h⟩
    | start c' S =>
      simp only [Plain.step]
      split_ifs with e'
      · exact ⟨now, (Function.update_of_ne (fun hc => by simp [← hc, e] at e') ..).trans e, h⟩
      · exact ⟨now, e, h⟩
    | _ => simp only [Plain.step]; (try split) <;> (try split_ifs) <;> exact ⟨now, e, h⟩
  · rintro s x ⟨now, e, h⟩ ⟨m, S, -, e', -⟩
    exact h S (Option.some.inj (e.symm.trans e'))
  · rintro s _ ⟨m, S, rfl, e, w⟩
    exact moved s m _ e w

/-- The same draw with other coins for the commitments. -/
def recoin (d : (game π V PRF M Cl word typed).Draw) (ρ : Cl → Server → π.Com.Rand) : (game π V PRF M Cl word typed).Draw :=
  (d.1, d.2.1, d.2.2.1, fun c => ((d.2.2.2 c).1, ρ c))

theorem step_recoin (o : Calls π V Key) (cm cm' : Strings π Cl) (d : (game π V PRF M Cl word typed).Draw) (ρ) (s : (game π V PRF M Cl word typed).Run) (x)
    (h : ∀ c m S, x = .advance c m → s.client c = some (.fresh S) → ¬ s.Waits c →
      made' M o.pub (cm' c) ((d.2.2.2 c).1, ρ c) S (typed m d.1) = made' M o.pub (cm c) (d.2.2.2 c) S (typed m d.1)) :
    (unread o cm' (recoin d ρ)).step s x = (unread o cm d).step s x := by
  refine Plain.step_congr _ _ _ _ (fun _ _ _ => rfl) rfl fun c m now e hc w => ?_
  cases now with
  | fresh S =>
    rw [show (unread o cm' (recoin d ρ)).next c m (.fresh S) (s.replies c) = (unread o cm d).next c m (.fresh S) (s.replies c)
      by simp only [unread, recoin, h c m S e hc w]]
    exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

variable (J : Finset (Cl × Fin π.T)) (i : Cl × Fin π.T)

/-- The strings when the commitment named `i` comes from `Z`. -/
noncomputable def challenged (O : Oracle Y) (Z : π.Ctx × F → π.Com.Γ) (d : (game π V PRF M Cl word typed).Draw) : Strings π Cl := fun c S k x =>
  if (c, S.1.equivFinOfCardEq S.2 k) = i then Z (π.ctx S k, x) else mixed J O d c S k x

/-- The adversary against hiding asks for one commitment only. -/
theorem run_hider (O : Oracle Y) (Z : π.Ctx × F → π.Com.Γ) (r : Coins star (game π V PRF M Cl word typed)) :
    (hider A qS qH qU star J i r).once.run (O.both Z) = hit r.2.2 (last qS qH qU
      (fun x => (ideal PRF M star r.1 r.2.1 x).run O) (challenged J i O Z r.2.2) r.2.2 A) := by
  obtain ⟨H₂, f, d⟩ := r
  have left {α : Type} (B : Alg (Value π V Key) α) (p : π.Ctx × F) :
      Sum.inr p ∉ (B.sub fun x => (ideal PRF M star H₂ f x).left).queried (O.both Z) := fun h =>
    (Alg.mem_queried_sub _ _ _ h).elim fun _ => Alg.inr_notMem_left _ _ _
  rw [Alg.run_once]
  · simp only [hider, Alg.run_map, run_blind, Alg.run_left, Alg.run_ite, Alg.run_inr]
    rfl
  let named (s : (game π V PRF M Cl word typed).Run) (x : (game π V PRF M Cl word typed).Move) (p : π.Ctx × F) := ∃ m S k, x = .advance i.1 m ∧ s.client i.1 = some (.fresh S) ∧
    S.1.equivFinOfCardEq S.2 k = i.2 ∧ p = (π.ctx S k, share π (d.2.2.2 i.1).1 (typed m d.1) k)
  intro p p' hp hp'
  simp only [hider, blind, bind, Functor.map, Alg.queried_bind, mem_union, left, false_or, Alg.run_sub, run_setup,
    Function.comp, Alg.queried, notMem_empty, or_false] at hp hp'
  have hp := Alg.reach_of_queried _ _ _ _ _ hp
  have hp' := Alg.reach_of_queried _ _ _ _ _ hp'
  simp only [Parties.run_step] at hp hp'
  erw [plain_parties] at hp hp'
  refine first_unique _ _ _ i.1 named ?_ (hp.mono ?_) (hp'.mono ?_)
  · rintro s x _ _ ⟨m, S, k, rfl, e, hk, rfl⟩ ⟨m', S', k', e₁, e', hk', rfl⟩
    obtain rfl : S = S' := by simpa [e] using e'
    obtain rfl : k = k' := (S.1.equivFinOfCardEq S.2).injective (hk.trans hk'.symm)
    obtain rfl : m = m' := by simpa using e₁
    rfl
  all_goals
    intro s x h
    obtain ⟨y, h⟩ | ⟨k, n, a, b, req, h⟩ | ⟨c, m, now, rfl, e, w, h⟩ := Parties.queried_step _ _ _ _ h
    · exact (Alg.inr_notMem_left _ _ _ h).elim
    · cases n with
      | inl => exact (left _ _ h).elim
      | inr => simp only [parties] at h; split_ifs at h <;> simp [pure, Alg.queried] at h
    · cases now with
      | done => simp [parties, pure, Alg.queried] at h
      | asked ℓ pw =>
        simp only [parties, bind, Alg.queried_bind, pure, Alg.queried, union_empty, Alg.mem_queried_each] at h
        obtain ⟨k, h⟩ := h
        split_ifs at h
        exacts [(left _ _ h).elim, by simp [Alg.queried] at h]
      | fresh S =>
        simp only [parties, bind, Alg.queried_bind, pure, Alg.queried, union_empty, Alg.mem_queried_each] at h
        obtain ⟨k, h⟩ := h
        split_ifs at h with hk hM hi <;>
          simp only [Functor.map, Alg.queried_bind, Function.comp, Alg.queried, union_empty, left, notMem_empty,
            Alg.inr_notMem_left] at h
        obtain rfl : c = i.1 := congrArg Prod.fst hi
        exact ⟨⟨m, S, rfl, e, w⟩, m, S, ⟨k, hk⟩, rfl, e, congrArg Prod.snd hi,
          by simpa [Alg.inr, Alg.mem_queried_ask, Alg.queried] using h⟩

/-- Exchanges the coins of the challenge and those of `c` for `k`. -/
noncomputable def exchange (c : Cl) (k : Server) (ω : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) :
    Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed) :=
  (ω.1, (ω.2.2.2.2.2.2.2 c).2 k, ω.2.2.1, ω.2.2.2.1,
    recoin ω.2.2.2.2 fun c' k' => if c' = c ∧ k' = k then ω.2.1 else (ω.2.2.2.2.2.2.2 c').2 k')

theorem exchange_exchange (c k) (ω : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) : exchange c k (exchange c k ω) = ω := by
  refine Prod.ext rfl (Prod.ext (ite_eq_left ⟨rfl, rfl⟩) (Prod.ext rfl (Prod.ext rfl (congrArg (recoin ω.2.2.2.2) ?_))))
  funext c' k'
  simp only [exchange, recoin]
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

/-- Each side of the game of hiding is one of the mixed games. -/
theorem Pr_challenged (J' : Finset (Cl × Fin π.T)) (g : F → F) (same : ∀ n ≠ i, n ∈ J' ↔ n ∈ J)
    (hg : ∀ x, g x = if i ∈ J' then 0 else x) :
    Pr (fun ((O, ρ, r) : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) => (hider A qS qH qU star J i r).once.run
      (O.both fun p : π.Ctx × F => ((π.Com.commit p.1 (g p.2) ρ).run O).1) = true) = Pr (HitWith qS qH qU A star J') := by
  let o (ω : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) : Calls π V Key :=
    fun x => (ideal PRF M star ω.2.2.1 ω.2.2.2.1 x).run ω.1
  let t (cm : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed) → Strings π Cl) (ω) : Bool × Set (Sets Server π.T) :=
    (hit ω.2.2.2.2 (last qS qH qU (o ω) (cm ω) ω.2.2.2.2 A),
      {S | (A.at (o ω) false ω.2.2.2.2).Reach (unread (o ω) (cm ω) ω.2.2.2.2).step (·.Within qS qH qU)
        (fun s x => First i.1 s x ∧ s.client i.1 = some (.fresh S)) (.init _)})
  let cm (ω : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) :=
    challenged J i ω.1 (fun p => ((π.Com.commit p.1 (g p.2) ω.2.1).run ω.1).1) ω.2.2.2.2
  let cm' (ω : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed)) := mixed J' ω.1 ω.2.2.2.2
  let place (S : Sets Server π.T) : Server := (S.1.equivFinOfCardEq S.2).symm i.2
  let e (a : Bool × Set (Sets Server π.T)) : Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed) → _ :=
    if h : ∃ S ∈ a.2, place S ∉ M then exchange i.1 (place h.choose) else id
  have inj (a) : Function.Injective (e a) := by
    unfold e
    split_ifs
    exacts [Function.Involutive.injective (exchange_exchange _ _), Function.injective_id]
  have agree (ω) (ρ) (h : ∀ c S k, (c = i.1 → S ∈ (t cm ω).2) → k ∈ S.1 →
      ρ c k = if c = i.1 ∧ k = place S ∧ k ∉ M then ω.2.1 else (ω.2.2.2.2.2.2.2 c).2 k) (ρ') :
      t cm' (ω.1, ρ', ω.2.2.1, ω.2.2.2.1, recoin ω.2.2.2.2 ρ) = t cm ω := by
    refine (fun this => ?_) <| Alg.drive_congr (step := (unread (o ω) (cm ω) ω.2.2.2.2).step) (ok := (·.Within qS qH qU))
      (step' := (unread (o ω) (mixed J' ω.1 (recoin ω.2.2.2.2 ρ)) (recoin ω.2.2.2.2 ρ)).step)
      (p := fun s x => ∃ S ∉ (t cm ω).2, First i.1 s x ∧ s.client i.1 = some (.fresh S))
      (fun s x good => step_recoin _ _ _ _ _ _ _ fun c m S ex hc w => funext fun k => ?_)
      (A.at (o ω) false ω.2.2.2.2) (.init _) fun r => r.exists.elim fun S r => ?_
    · exact Prod.ext (congrArg (fun u : Bool × _ => hit ω.2.2.2.2 u.2) this.1) (Set.ext fun S => this.2 _)
    · unfold made'
      split_ifs with hk hM
      · dsimp only
        rw [h c S k (fun hi => by_contra fun hS => good ⟨S, hS, ⟨m, S, hi ▸ ex, hi ▸ hc, hi ▸ w⟩, hi ▸ hc⟩) hk]
        simp [hM]
      · have := h c S k (fun hi => by_contra fun hS => good ⟨S, hS, ⟨m, S, hi ▸ ex, hi ▸ hc, hi ▸ w⟩, hi ▸ hc⟩) hk
        have name : (c, S.1.equivFinOfCardEq S.2 ⟨k, hk⟩) = i ↔ c = i.1 ∧ k = place S := by
          simp only [Prod.ext_iff, place, ← Equiv.eq_symm_apply, Subtype.ext_iff]
        simp only [mixed, recoin, cm, challenged, this, hM, not_false_eq_true, and_true, ← name, hg]
        by_cases hi : (c, S.1.equivFinOfCardEq S.2 ⟨k, hk⟩) = i
        · simp only [hi, ite_true]
        · simp only [hi, ite_false, same _ hi]
      · rfl
    · by_cases hS : S ∈ (t cm ω).2
      · exact Alg.not_reach (Done := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ h => h.1 hS) _ _ trivial r
      · exact hS (r.mono fun _ _ h => h.2)
  have prog (ω) : t cm' (e (t cm ω) ω) = t cm ω := by
    unfold e
    split_ifs with h
    · refine agree ω _ (fun c S k hS _ => if_congr (and_congr_right fun hc => ?_) rfl rfl) _
      obtain rfl : S = h.choose := first_unique _ _ _ i.1 (fun s _ S => s.client i.1 = some (.fresh S))
        (fun s _ a b ha hb => by simpa [ha] using hb) (hS hc) h.choose_spec.1
      exact ⟨fun hk => ⟨hk, hk ▸ h.choose_spec.2⟩, And.left⟩
    · exact agree ω (fun c => (ω.2.2.2.2.2.2.2 c).2) (fun c S k hS _ =>
        (ite_eq_right fun hk : c = i.1 ∧ k = place S ∧ k ∉ M => h ⟨S, hS hk.1, hk.2.1 ▸ hk.2.2⟩).symm) ω.2.1
  have := abs_Pr_sub_le_of_program (t cm) (t cm') (t cm) e (fun _ => id) inj (fun _ => Function.injective_id)
    (fun _ => True) (fun ω _ => prog ω) (fun _ _ => rfl) (·.1 = true)
  simp only [not_true, Pr_eq_card (fun _ => False), filter_false, card_empty, Nat.cast_zero, zero_div, abs_nonpos_iff,
    sub_eq_zero] at this
  rw [← Pr_marginal (C := π.Com.Rand) (A := Oracle Y × π.Com.Rand × Coins star (game π V PRF M Cl word typed))
    ⟨fun ω => ((ω.1, ω.2.2), ω.2.1), fun ω => (ω.1.1, ω.2, ω.1.2), fun _ => rfl, fun _ => rfl⟩]
  refine (Pr_congr ?_).trans (this.symm.trans (Pr_congr fun _ => .rfl))
  rintro ⟨O, ρ, r⟩
  simp only [run_hider]
  rfl

theorem Pr_hitWith_le {ε : ℝ} (hide : ∀ J i, hideAdv π.Com (hider A qS qH qU star J i) ≤ ε) :
    Pr (HitWith qS qH qU A star ∅) ≤ #J * ε + Pr (HitWith qS qH qU A star J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    have := hide J i
    rw [hideAdv, Pr_challenged J i J (fun x => x) (fun _ _ => .rfl) (by simp [hi]),
      Pr_challenged J i (insert i J) (fun _ => 0) (fun n hn => by simp [hn]) (by simp)] at this
    rw [card_insert_of_notMem hi]
    push_cast
    linarith [(abs_le.1 this).2]

theorem advantage_le_sum [∀ x, Nonempty (Y x)] [Nonempty V] [Nonempty D] (high : 2 * π.f₀ < π.T)
    (nonzero : ∀ k, π.point k ≠ 0) (star : Sets Server π.f₀) (hM : M ⊆ star.1)
    (typo : ∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) (hC : Fintype.card Cl ≤ qU)
    (A : (game π V PRF M Cl word typed).Adversary) (hA : Within A qS qH qU) {εprf εhide εbind : ℝ}
    (prf : ∀ J n, prfAdv PRF (hybrid PRF (keys A qS qH qU star) J n) ≤ εprf)
    (hide : ∀ J i, hideAdv π.Com (hider A qS qH qU star J i) ≤ εhide) (pos : 0 ≤ εhide)
    (bind : bindAdv π.Com (binder A qS qH qU star) ≤ εbind) :
    advantage A ≤ (qS / (π.T - #M) : ℕ) / Fintype.card D + qH / Fintype.card F + (qH + qU) / Fintype.card V +
      (1 + (Fintype.card Server - #M).choose 2 : ℕ) * εprf + π.T * qU * εhide + εbind := by
  have low : #M < π.T := by have := card_le_card hM; have := star.2; omega
  have h₁ := advantage_le high nonzero low hA
  have h₂ := Pr_hit_le hM prf
  have h₃ := Pr_hitWith_le univ hide
  have h₄ : Pr (HitWith qS qH qU A star univ) ≤ _ := (Pr_congr fun ⟨O, H₂, f, d⟩ => by
    simp only [HitWith, zero, run_blind, Alg.run_map]
    exact iff_of_eq (congrArg (fun cm => hit d (last qS qH qU _ cm d A) = true) (by funext; simp [mixed]))).trans_le
      (Pr_hit_zero (qS := qS) (qH := qH) (qU := qU) high nonzero star hM typo A)
  have h₅ : (#(univ : Finset (Cl × Fin π.T)) : ℝ) * εhide ≤ π.T * qU * εhide := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card Cl)]
    push_cast
    gcongr
  linarith

end OneRound.Sharing
