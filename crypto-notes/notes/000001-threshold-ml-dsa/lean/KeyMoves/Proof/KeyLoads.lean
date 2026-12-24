import KeyMoves.Proof.KeyLoadsHeld

/-! # The move of the keys: the first key, loads and reads -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}
variable {su : T.Name} {x : Setup T}
set_option linter.unusedVariables false

theorem planned_keepFirst (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {g} (H : At D C k t st tr s pre (.keepFirst p g)) :
    Planned D C κ k t st tr s (.keepFirst p g) := by
  intro acc b hb K j hK
  obtain ⟨o, s', c, -⟩ := H.taken acc
  cases c.did with | keepFirst sits birth gen kind made =>
  cases hb.symm.trans birth
  cases hK.symm.trans sits.seat
  have : (if b.dealer then C.plus b.K else C.star D b.K b.kind b.L) = C.plus b.K := by
    rw [kind]; cases e : D.large b.K.setting.profile <;> simp [Picks.star, e]
  rw [this]
  simp only [Sign.plan, Birth.kid, Design.word_H hD.names, seat_eq hD.names H.trace H.mem hK]
  rfl
theorem planned_badPoint (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {g} (H : At D C k t st tr s pre (.badPoint p g j)) :
    Planned D C κ k t st tr s (.badPoint p g j) := by
  intro acc b hb
  obtain ⟨o, s', c, -⟩ := H.taken acc
  cases c.did with | badPoint birth kept bad =>
  cases hb.symm.trans birth
  obtain ⟨⟨g', v⟩, e⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨K, i, hK, b', hb', nm, rfl, -, -, star, -⟩ := H.trace.first_point hD.names H.mem e
  obtain ⟨rfl, -⟩ := Word.first.inj (hD.names nm)
  cases hb.symm.trans hb'
  rw [star, Rings.off_mem _ ((hC.plus _ (H.trace.seat_ok H.mem hK).2.2.2).1 bad), zero_smul]
theorem planned_takeGenesis (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D)  (H : At D C k t st tr s pre (.takeGenesis p)) :
    Planned D C κ k t st tr s (.takeGenesis p) := by
  intro acc G hG hf
  obtain ⟨o, s', c, m⟩ := H.taken acc
  cases c.did with
  | genesisLater gens _ _ _ _ _ first => cases hG.symm.trans gens; simp [first] at hf
  | genesisFirst gens _ _ _ seat first =>
    cases hG.symm.trans gens
    obtain ⟨K, i, hK, b, -, nm, -⟩ := H.trace.first_point hD.names H.mem first
    have := kappa_eq (κ := κ) (p := p) (G := G) hD.names H.trace m (K := K) (j := i) (by simpa [State.put] using hK) (by simp [State.put])
    simp only [Sign.plan, nm, Birth.kid, Design.word_H hD.names, Sign.own, seat_eq hD.names H.trace H.mem hK, this]
theorem bare_moves (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).setups su = some x)
    (hK : (s.place p).seat = some (K, j)) (ha : x.admitted = true) (hk : x.kind = .whole) (R : T.Name) : (signOf (st :: tr)).own D C κ p =
      x.drawnV D ((signOf (st :: tr)).delta D C κ t) (D.at p) su (D.forest x.K x.kind x.L) j (.shift R) (·.1.1) := by
  have A := h.held hD.names hs e ha hK
  rw [A.com, A.drawn hD.names hC (by simp [hk]) _ (.inl ⟨_, rfl⟩), A.star, hk, own_eq hD.names h hs hK, ring_eq h hs hK]
  rfl
theorem planned_bare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {R su} (H : At D C k t st tr s pre (.bare p R su)) :
    Planned D C κ k t st tr s (.bare p R su) := by
  intro x e K j hK ha hk _
  exact bare_moves hD hC H.trace H.mem e hK ha hk R
theorem planned_vouch (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {R su c} (H : At D C k t st tr s pre (.vouch p R su c)) :
    Planned D C κ k t st tr s (.vouch p R su c) := by
  intro x e K j hK ha hk _
  exact bare_moves hD hC H.trace H.mem e hK ha hk R

/-- The move of `S - ϱ` has the degree of the set-up, the value 0 at 0 and zeros at the members in `C`. -/
theorem Held.gap (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {o : Order T} (H : Held D st j o.K o.su x) (hk : x.kind ≠ .pairs) (sg : Sign T) :
    Deg (D.forest o.K x.kind x.L).degree (sg.gap D C κ o) ∧ sg.gap D C κ o 0 = 0 ∧ ∀ i ∈ o.K.bad D ∩ x.L, sg.gap D C κ o ((D.ring o.K).pt i) = 0 := by
  obtain ⟨a, b, c, d⟩ := H.family hC hk
  obtain ⟨a', b', c'⟩ := hC.plus _ H.adm
  refine ⟨(((D.ring o.K).deg_offAt _).mono (c'.le.trans c)).sub (((D.ring o.K).deg_offAt _).mono (d _ a).2.le) |>.smul (Deg.const 0 _), ?_, fun i hi => ?_⟩
  · rw [Sign.gap, Design.ring, (hD.rings _).offAt_zero (H.adm.1.lines b'), (hD.rings _).offAt_zero (H.adm.1.lines (d _ a).1), sub_self, zero_smul]
  · rw [Sign.gap, ← Rings.off_eq, ← Rings.off_eq, Rings.off_mem _ (a' (mem_inter.1 hi).1), Rings.off_mem _ (b hi), sub_self, zero_smul]
/-- The weighted terms of the preparers outside `C` sum to zero. -/
theorem Held.terms (hD : D.Ok e₁ e₂ e₃) (H : Held D st j K su x) {M : Type} [AddCommGroup M] [Module T.A M] {P : List ℕ} (hP : P.Nodup)
    (hL : ∀ l ∈ P, l ∈ x.L) {d : ℕ} (hd : d < P.length) {F : T.A → M} (hF : Deg d F) (h0 : F 0 = 0) (hb : ∀ i ∈ K.bad D ∩ x.L, F ((D.ring K).pt i) = 0) :
    ∑ i ∈ P.toFinset \ K.bad D, (D.ring K).weight P.toFinset i 0 • F ((D.ring K).pt i) = 0 :=
  ((hD.rings _).terms_sum (H.adm.1.lines fun l hl => H.lines (hL l (List.mem_toFinset.1 hl))).points (by rwa [List.toFinset_card_of_nodup hP]) hF _
    fun i hi => hb i (mem_inter.2 ⟨(mem_inter.1 hi).2, hL i (List.mem_toFinset.1 (mem_inter.1 hi).1)⟩)).trans h0
theorem Trace.seat_outside (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).seat = some (K, j)) : j ∉ K.bad D := by
  have := h.seat_ok hs e; simp [Com.bad, this.1, this.2.1]
theorem planned_sendTerm (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {o} (H : At D C k t st tr s pre (.sendTerm p o)) :
    Planned D C κ k t st tr s (.sendTerm p o) := by
  intro acc x e K j hK
  obtain ⟨out, s', c, m⟩ := H.taken acc
  cases c.did with | sendTerm member admits =>
  obtain ⟨-, rfl, nd, me, -, x', e', ha, hk, sub, size, -⟩ := H.trace.load_ok hD.names m (p := p) (name := D.H (.order o)) (K := K) (j := j)
    (by simp only [State.put_self, update_self]; rfl) (by simpa using hK)
  cases e.symm.trans (by simpa using e')
  have A := H.trace.held hD.names H.mem e ha hK
  obtain ⟨a, b, c⟩ := A.gap (κ := κ) hD hC hk (signOf (st :: tr))
  rw [A.com] at size
  have w : ((signOf (st :: tr)).plan D C κ).wire p (D.H (.order o)) = (signOf (st :: tr)).gap D C κ o ((D.ring o.K).pt j) := by
    simp only [Sign.plan, Design.word_H hD.names, seat_eq hD.names H.trace H.mem hK]
  intro name
  rw [w, ring_eq H.trace H.mem hK, A.com, A.drawn hD.names hC hk _ (.inr ⟨_, rfl⟩)]
  refine ⟨by rw [Sign.gap, sub_smul]; exact congrArg (· - _) (own_eq hD.names H.trace H.mem hK).symm, ?_⟩
  exact A.padding hD.names nd sub (mem_sdiff.2 ⟨List.mem_toFinset.2 me, H.trace.seat_outside H.mem hK⟩) rfl
    (z := fun j => (D.ring o.K).weight o.preparers.toFinset j 0 • (signOf (st :: tr)).gap D C κ o ((D.ring o.K).pt j))
    (fun _ _ _ => by simp only [Sign.amount, ofVec, Sign.padMove, name, Design.word_H hD.names]) (A.terms hD nd sub (by omega) a b c)
theorem planned_sendVerdict (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {name e} (H : At D C k t st tr s pre (.sendVerdict p name e)) :
    Planned D C κ k t st tr s (.sendVerdict p name e) := by
  intro acc l hl x ex K j hK R g α y z P
  refine ⟨by rw [delta_known rfl]; rfl, fun v _ => ?_⟩
  intro b b'
  obtain ⟨rfl, rfl, nd, me, -, x', e', ha, hk, sub, size, -⟩ := H.trace.load_ok hD.names H.mem hl hK
  cases ex.symm.trans e'
  have A := H.trace.held hD.names H.mem ex ha hK
  obtain ⟨a₁, a₂, a₃⟩ := A.gap (κ := κ) hD hC hk (signOf (st :: tr))
  obtain ⟨-, -, -, card⟩ := A.family hC hk
  rw [A.com] at size
  have hR : R = D.ring l.order.K := ring_eq H.trace H.mem hK
  have hy : y = D.forest l.order.K x.kind x.L := by rw [← A.com]
  have w : ((signOf (st :: tr)).plan D C κ).wire p (D.H (.order l.order)) = (signOf (st :: tr)).gap D C κ l.order (R.pt j) := by
    simp only [Sign.plan, Design.word_H hD.names, seat_eq hD.names H.trace H.mem hK, hR]
  have hb' : b' = 0 := List.sum_eq_zero fun _ h => by
    obtain ⟨U, -, rfl⟩ := List.mem_map.1 h
    rw [delta_zero hD.names rfl]; simp
  have hb : b = (signOf (st :: tr)).blind D t l.order v (R.pt j) := by
    simp only [b, Setup.drawnV, Sign.blind, A.frame, ← hy, ← hR]
    refine list_filter _ _ _ _ fun U hU => ?_
    by_cases hj : j ∈ U
    · simp [hj, ← Rings.off_eq, Rings.off_mem _ hj]
    · rw [if_pos (by simpa using hj), A.named U (hy ▸ mem_members hU) hj]; rfl
  have deg : Deg y.degree ((signOf (st :: tr)).blind D t l.order v) := by
    unfold Sign.blind
    simp only [A.frame, ← hy]
    exact Deg.listSum _ fun U hU => (((D.ring _).deg_offAt U).smul (Deg.const 0 _)).mono (by rw [hy] at hU ⊢; exact (card U (mem_members hU)).2.le)
  have own : ((signOf (st :: tr)).plan D C κ).own p (D.H (.order l.order)) = 0 := rfl
  rw [own, ite_self, hb', add_zero, mul_add, add_sub_cancel_left, w, hb, hR]
  exact A.padding hD.names nd sub (mem_sdiff.2 ⟨List.mem_toFinset.2 me, H.trace.seat_outside H.mem hK⟩) rfl
    (z := fun j => (D.ring l.order.K).weight P.toFinset j 0 • ((signOf (st :: tr)).blind D t l.order v ((D.ring l.order.K).pt j) *
      (D.ring l.order.K).weigh α ((signOf (st :: tr)).gap D C κ l.order ((D.ring l.order.K).pt j))))
    (fun _ _ _ => by simp only [Sign.amount, ofCheck, Sign.verdictMove, g, α, P, Design.word_H hD.names])
    (A.terms hD nd sub (by rw [← hy] at size; omega) (deg.mul (hy ▸ a₁.map _)) (by simp [a₂]) fun i hi => by simp [a₃ i hi])
theorem planned_testVerdict (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {name y} (H : At D C k t st tr s pre (.testVerdict p name y)) :
    Planned D C κ k t st tr s (.testVerdict p name y) := by
  intro _; rfl
theorem planned_look (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {key w} (H : At D C k t st tr s pre (.look key w)) :
    Planned D C κ k t st tr s (.look key w) := by
  intro acc
  obtain ⟨o, s', c, -⟩ := H.taken acc
  exact delta_known ((H.trace.earlier hD.names H.mem).knows (Can.guard c).1.1)
theorem star_eq (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).setups su = some x) (ha : x.admitted = true) :
    starOf D C su = C.star D x.K x.kind x.L :=
  let ⟨_, hK⟩ := h.setup_seat hs e; (h.held hH hs e ha hK).star
theorem planned_piece (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {kid U} (H : At D C k t st tr s pre (.piece p kid U)) :
    Planned D C κ k t st tr s (.piece p kid U) := by
  intro w _ x e ha X hX key
  rw [delta_zero hD.names (amount_seed _ (by rwa [star_eq hD.names H.trace H.mem e ha]))]; rfl
theorem planned_stream (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {su U use} (H : At D C k t st tr s pre (.stream p su U use)) :
    Planned D C κ k t st tr s (.stream p su U use) := by
  intro x e ha hr key
  refine delta_zero hD.names ?_
  cases use
  case other => rfl
  all_goals exact amount_seed _ (by rwa [star_eq hD.names H.trace H.mem e ha])
theorem planned_link (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {su} (H : At D C k t st tr s pre (.link p su u n)) :
    Planned D C κ k t st tr s (.link p su u n) := by
  intro _ x _ K j _
  exact delta_zero hD.names rfl

end KeyMoves
