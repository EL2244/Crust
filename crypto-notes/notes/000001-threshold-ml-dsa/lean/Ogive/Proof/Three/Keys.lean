import Ogive.Proof.Three.KeysBooks
/-! # Keys are uniform, seals follow from them, and the halves read the sum of the hidden responses -/
noncomputable section
namespace Ogive.Three.Proof.KeysStep
open Classical Finset Function Common Common.Hop Three.Front CoreTie BareStep HalvesStep
variable {Γ : Setting} {g g' : Table Γ} {A : Mat} {x₀ : Option Pair} {β β' : Books Γ} {e : Extra Γ} {w w' : Written Γ} {T T' : Tab (Cell.Ans (Γ := Γ))}
variable {i : Γ.Party} {d pb : Hash} {key : (Γ.Party → Pair) × Vec 6 Fq} {l : Listed (Ask .three Γ)} {P : Pool Γ} {x : Attempt} {pk : Pick} {c : Told Γ × ℕ × Hash} {v : Way} {r : Γ.Party → Pair}

theorem lbs_old (k : Calls v β e i d key l P x pk pb c) (m : v.named = false) {y c'} (h : e.lbs y = some c') : (afterGave e i d c).lbs y = some c' := by
  refine (update_of_ne (fun a => ?_) ..).trans h
  rw [a, (k.unsent m).1] at h; cases h
/-- The cells that a Release may read. -/
def Touched (β' : Books Γ) (e' : Extra Γ) (i : Γ.Party) (d : Hash) (c : Told Γ × ℕ × Hash) (z : Cell Γ) : Prop :=
  (∃ a b, z = sealCell a b c.2.2 ∧ e'.lbs (b, d) = some c) ∨ (∃ pid G, z = .str pid G (.cover c.2.2)) ∨ ∃ S pid, z = .bld S pid c.2.2 ∧ (β'.sealed (i, d)).isSome
theorem Covered.after (k : Calls v β e i d key l P x pk pb c) (m : v.named = false) (h : Covered g A β e w T) {y} (h₁ : β'.lists = β.lists)
    (h₂ : β'.gave = update β.gave (i, d) (some y)) (h₃ : ∀ z, (β.sealed z).isSome → (β'.sealed z).isSome) (gr : Grown Loud (Touched β' (afterGave e i d c) i d c) T T')
    (val : ∀ g', Over Loud g T' g' → Hop.eval g' (low .late A w (covered l.pid P.S P.p c.2.2)) = y.keys) (kp : Kept β w w') :
    Covered g A β' (afterGave e i d c) w' T' := by
  have own : (afterGave e i d c).lbs (i, d) = some c := update_self ..
  refine ⟨gr.pure h.pure, fun a b lb s => ?_, fun pid G lb s => ?_, fun S pid lb s => ?_, fun d' l' q y' c' g' a₁ a₂ a₃ o => ?_⟩
  · rcases gr.2 _ s with s | ⟨-, ⟨_, _, eq, s'⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, -⟩⟩
    · obtain ⟨d', c', s, eq⟩ := h.seals _ _ _ s; exact ⟨d', c', lbs_old k m s, eq⟩
    · cases eq; exact ⟨d, c, s', rfl⟩
    all_goals cases eq
  · rcases gr.2 _ s with s | ⟨-, ⟨_, _, eq, s⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, -⟩⟩
    · obtain ⟨j, d', c', s, eq⟩ := h.covers _ _ _ s; exact ⟨j, d', c', lbs_old k m s, eq⟩
    · cases eq
    · cases eq; exact ⟨i, d, c, own, rfl⟩
    · cases eq
  · rcases gr.2 _ s with s | ⟨-, ⟨_, _, eq, s⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq, s''⟩⟩
    · obtain ⟨j, d', c', s, eq, s'⟩ := h.masks _ _ _ s; exact ⟨j, d', c', lbs_old k m s, eq, h₃ _ s'⟩
    · cases eq
    · cases eq
    · cases eq; exact ⟨i, d, c, own, rfl, s''⟩
  · rw [h₁] at a₁; rw [h₂] at a₂; rw [covered_kept kp]
    by_cases eq : (l'.more.S q, d') = (i, d)
    · obtain ⟨eq', rfl⟩ := Prod.mk.inj eq
      rw [eq'] at a₁ a₂ a₃
      cases k.list.symm.trans a₁; cases (update_self ..).symm.trans a₂; cases own.symm.trans a₃
      rw [k.set] at eq' ⊢
      cases seated_inj k.seated (eq'.trans k.own.symm)
      exact (val g' o).symm
    · exact h.keys d' l' q y' c' g' a₁ ((update_of_ne eq ..).symm.trans a₂) ((update_of_ne eq ..).symm.trans a₃) (o.back gr.1)
theorem touched_keys (k : Calls v β e i d key l P x pk pb c) (gr : Grown Loud (ForKeys P.S P.p c.2.2) T T') : Grown Loud (Touched β' (afterGave e i d c) i d c) T T' :=
  gr.mono fun _ s h => (h s).imp (fun ⟨a, eq⟩ => ⟨a, _, eq, by rw [k.own]; exact update_self ..⟩) .inl

/-! ## The halves -/
theorem quiet_low {α} {p : Three.Code Γ α} (h : Only Soft p) : Only (¬ Loud ·) (low .late A w p) := HalvesStep.only_low h
theorem quiet_nonces : Only (¬ Loud ·) (hiddenNonces A w P x) :=
  only_each fun _ => only_ite (fun _ => only_map _ (quiet_low (only_nonce (soft_streams nofun)))) fun _ => trivial
theorem quiet_known {z} : Only (¬ Loud ·) (each 3 fun q => if Hidden P.S q then pure (if q = last P.S then response z pk.c (spare r P.S) else 0) else low .late A w
    ((fun y => response (y.getD 0).1 pk.c (triple (update r Γ.u 0) P.S q)) <$> nonce A x.pid P.S x.toss x.j q) : L Γ _) :=
  only_each fun _ => only_ite (fun _ => trivial) fun _ => quiet_low (only_map _ (only_nonce (soft_streams nofun)))
theorem quiet_summed : Within (¬ Loud ·) (summed A w x₀ r l P x pk c) := within_bind quiet_nonces.within fun _ => within_bind quiet_known.within fun _ =>
  within_ite (fun _ => within_bind (quiet_low soft_common).within fun _ => trivial) fun _ => within_bind (within_sample _) fun _ => trivial
theorem halves_le (s : Seated .three P.S) (new : T (.bld P.S l.pid c.2.2) = none) :
    Le (lazyT (Cell.law true) ((lowHalves A w P.S l.pid r x₀ x pk.c c.2.2).via (fixOff Loud g)) T) (fixed g (summed A w x₀ r l P x pk c)) fun y m =>
      y.1 = m ∧ Grown Loud (· = .bld P.S l.pid c.2.2) T y.2 := by
  let y (q : Fin 3) : Pair := (Hop.eval (seen .late A g w) (nonce A x.pid P.S x.toss x.j q)).getD 0
  have e₁ : Hop.eval g (low .late A w (responses A P.S r x₀ x pk.c)) = fun q => response (y q).1 pk.c (triple (update r Γ.u (x₀.getD 0)) P.S q) := by
    simp only [eval_low, responses, eval_each, eval_map]; rfl
  rw [lowHalves, lazyT_quiet (quiet_low soft_responses), e₁, summed, fixed_quiet quiet_nonces.noDraw, trueHalves, fixed_quiet quiet_known.noDraw]
  have e₂ : Hop.eval g (each 3 fun q => if Hidden P.S q then pure (if q = last P.S then response ((∑ q, Hop.eval g (hiddenNonces A w P x) q).1 +
      scale pk.c (x₀.getD 0).1) pk.c (spare r P.S) else 0) else low .late A w
      ((fun y => response (y.getD 0).1 pk.c (triple (update r Γ.u 0) P.S q)) <$> nonce A x.pid P.S x.toss x.j q) : L Γ _) = carried (S := P.S) r (x₀.getD 0) pk.c y := by
    simp only [hiddenNonces, eval_each, eval_ite, eval_map, eval_low, eval_pure]; rfl
  rw [e₂, lowMask]
  split_ifs with hu
  · rw [lazyT_off (only_map _ (quiet_low soft_common)).within, carried_one r _ _ s hu]
    exact Le.mapLeft ((Le.same _).mono fun _ _ h => ⟨h.1, .refl _⟩)
  · rw [Common.via_map, lazyT_map, cell, via_call, fixOff_on (sp := Loud) (z := .bld P.S l.pid c.2.2) trivial, lazyT_call_none new, PMF.map_comp, carried_all r _ _ hu]
    refine (congrArg (Le _ · _) ((fixed_map ..).trans ((congrArg _ (fixed_sample _)).trans (coded_law _)))).mpr (Le.map ((Le.same (unif Resp)).mono fun v _ h => ?_))
    refine h.1 ▸ ⟨rfl, ext_update new v, fun z hz => ?_⟩
    by_cases eq : z = .bld P.S l.pid c.2.2
    · exact .inr ⟨eq ▸ trivial, eq⟩
    · exact .inl (by simpa only [comp, update_of_ne eq] using hz)

/-! ## The seals -/
theorem soft_seals {β : Books Γ} {pid lb} (s : Seated .three P.S) : Only Soft (seals β P pid d lb) := only_seals (fun _ => .inr rfl) fun hu q hq => ⟨trivial, fun _ => by
  obtain ⟨o, -, ho⟩ := mem_image.1 hu
  refine not_not.1 fun a => ?_
  have := (hidden_at s ho _).1 a
  exact hq (add_right_cancel this ▸ ho)⟩
/-- At an honest place the seal is the sum of the keys for it, with the known cover and the key from u. -/
theorem seal_eq (s : Seated .three P.S) {lb pid q} (hq : P.S q ≠ Γ.u) (o : ∀ z, ¬ Loud z → g' z = g z)
    (keys : ∀ q', q' ≠ q → P.S q' ≠ Γ.u → (β'.gave (P.S q', d)).elim 0 (·.keys q) = Hop.eval g' (low .late A w (covered pid P.S q' lb)) q) :
    Hop.eval g' (low .late A w (sealOf P.S q lb)) = Hop.eval g (low .late A w (seals β' P pid d lb)) q := by
  have inj := seated_inj s
  have n₁ : q + 1 ≠ q := by clear * -; revert q; decide
  have n₂ : q + 2 ≠ q := by clear * -; revert q; decide
  have n₃ : q + 1 ≠ q + 2 := by clear * -; revert q; decide
  have e₁ : Hop.eval g (low .late A w (seals β' P pid d lb)) q = β'.keysFor P.S d q + if Γ.u ∈ univ.image P.S then
      Hop.eval g (cover A w pid P.S (q + 1) lb) + (g (sealCell (P.S q) Γ.u lb) : Key) else 0 := by
    simp only [cover, eval_low, seals, eval_each, eval_map, eval_ite, eval_bind, eval_pure, hq, ne_eq, not_false_eq_true, true_and]; rfl
  rw [e₁, eval_sealOf, Books.keysFor, sum_congr rfl fun q' h => (keys q' (mem_filter.1 h).2.1 (mem_filter.1 h).2.2).trans (eval_keys (mem_filter.1 h).2.1.symm)]
  split_ifs with hu
  · obtain ⟨u, -, hu⟩ := mem_image.1 hu
    have uq : u ≠ q := fun a => hq (a ▸ hu)
    have cv : Hop.eval g' (cover A w pid P.S (q + 1) lb) = Hop.eval g (cover A w pid P.S (q + 1) lb) :=
      (cover_known fun a => uq (add_right_cancel ((hidden_at s hu _).1 a)).symm).eval_congr o
    rw [← o (sealCell (P.S q) Γ.u lb) fun a => a.2 rfl, ← hu]
    rcases (show u = q + 1 ∨ u = q + 2 by clear * - uq; revert u q; decide) with rfl | rfl
    · rw [show univ.filter (fun q' => q' ≠ q ∧ P.S q' ≠ P.S (q + 1)) = {q + 2} by ext q'; simp only [mem_filter, mem_univ, true_and, mem_singleton, inj.ne_iff]; clear * -; revert q q'; decide,
        sum_singleton, cv, add_assoc, ← add_assoc (Hop.eval g _), two_keys, zero_add, add_comm]
    · rw [show univ.filter (fun q' => q' ≠ q ∧ P.S q' ≠ P.S (q + 2)) = {q + 1} by ext q'; simp only [mem_filter, mem_univ, true_and, mem_singleton, inj.ne_iff]; clear * -; revert q q'; decide,
        sum_singleton, cv, add_assoc, ← add_assoc (Hop.eval g _), two_keys, zero_add]
  · have all (q') : P.S q' ≠ Γ.u := fun a => hu (mem_image.2 ⟨_, mem_univ _, a⟩)
    rw [show univ.filter (fun q' => q' ≠ q ∧ P.S q' ≠ Γ.u) = {q + 1, q + 2} by
      ext q'; simp only [mem_filter, mem_univ, true_and, all q', ne_eq, not_false_eq_true, and_true, mem_insert, mem_singleton]; clear * -; revert q q'; decide,
      sum_pair n₃, add_zero, add_add_add_comm, two_keys, add_zero]
theorem unsealed_congr {β : Books Γ} {s s' : Fin 3 → Key} (h : ∀ q, P.S q ≠ Γ.u → s q = s' q) : unsealed β P d s = unsealed β P d s' := by
  refine congrArg (fun z => ({ β with sealed := z } : Books Γ)) (funext fun y => ?_)
  split_ifs with a
  exacts [congrArg _ (h _ fun b => a.1.2 (a.2.choose_spec.symm.trans b)), rfl]
theorem unmasked_congr {β : Books Γ} {s s' : Fin 3 → Key} {m} (h : ∀ q, P.S q ≠ Γ.u → s q = s' q) : unmasked β P d s m = unmasked β P d s' m :=
  List.flatMap_congr fun q hq => by rw [h q (by simpa [honest] using (List.mem_filter.1 hq).1)]
theorem readMask_put (s : Seated .three P.S) {β : Books Γ} {k m a} : readMask (put w (unmasked β P d k m)) (P.S P.p) pb a = readMask w (P.S P.p) pb a := by
  have : put w (unmasked β P d k m) (.mask pb (P.S P.p) a) = w (.mask pb (P.S P.p) a) := put_off fun y hy eq => by
    simp only [unmasked, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨q, ⟨-, ne⟩, hy⟩ := hy
    cases h : β.gave (P.S q, d) <;> simp only [h, Option.elim, List.not_mem_nil, List.mem_singleton] at hy
    subst hy; injection eq with _ eq; exact ne (seated_inj s eq)
  simp only [readMask, H, via_call, pub, this]
end Ogive.Three.Proof.KeysStep
