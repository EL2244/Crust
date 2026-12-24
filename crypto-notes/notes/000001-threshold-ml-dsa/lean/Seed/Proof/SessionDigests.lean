import Seed.Proof.SessionDigestsCollide
import Seed.Proof.Session
import Seed.Proof.LockTree
import Common.Tools.Calls
/-! # The claims on the session with real digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  [Fintype Col] [Fintype Dg] [Nonempty Dg] {c : Code w Dg} {rule : w.Rule} {real : Bool} {N B : ℕ} {ε η : ℝ}
  {z : w.Draws Y} {e : Spare w Dg Y} {σ : w.State} {st : Dict w Dg}

/-- The simulator: an adversary against the game on objects. -/
def sim (c : Code w Dg) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) : w.Adversary Y α :=
  sample (unif (Spare w Dg Y)) >>= fun e => 𝒜.serve (handle c e) {} >>= fun r => pure r.1
theorem law_ask {β : Type} (y : w.Call) (f : y.Reply Y → β) :
    lawWith (fun y σ => PMF.pure (Frame.reply z σ real (Frame.step z σ rule y) y, Frame.step z σ rule y)) (f <$> ask
          y) σ =
      .pure (f (Frame.reply z σ real (Frame.step z σ rule y) y), Frame.step z σ rule y) := PMF.pure_bind _ _
theorem law_handle (x : Call w Dg) :
    lawWith (fun y σ => PMF.pure (Frame.reply z σ real (Frame.step z σ rule y) y, Frame.step z σ rule y))
      (handle c e x st) σ = .pure ((hreply c st rule real z e σ x, (hstep c rule z e x (σ, st)).2),
        (hstep c rule z e x (σ, st)).1) := by
  cases x with
  | hash a => rfl
  | hashKey δ => simp only [handle, hreply, hstep, lift]; cases upRun e.hash st.L δ <;> first | rfl | exact law_ask ..
  | hashPad δ => simp only [handle, hreply, hstep, lift]; cases upRun e.hash st.L δ <;> first | rfl | exact law_ask ..
  | hashStream δ =>
    simp only [handle, hreply, hstep, lift]; cases upRun e.hash st.L δ <;> first | rfl | exact law_ask ..
  | hashSeed δ => simp only [handle, hreply, hstep, lift]; cases upRun e.hash st.L δ <;> first | rfl | exact law_ask ..
  | hashWeigh δ i hd =>
    simp only [handle, hreply, hstep, lift]
    cases (upRun e.hash st.L δ).filter fun r => Cut (p := p) r.1 hd <;> first | rfl | exact law_ask ..
  | fix t => simp only [handle, hreply, hstep, lift]; cases upRun e.hash st.L t.run <;> first | rfl | exact law_ask ..
  | _ => exact law_ask ..
theorem law_serve (E : α → w.State → Prop) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) (xs : List (Call w Dg)) :
    ((lawWith (fun y σ => PMF.pure (Frame.reply z σ real (Frame.step z σ rule y) y, Frame.step z σ rule y))
      (𝒜.serve (handle c e) (hafter c rule (z, e) xs).2) (hafter c rule (z, e) xs).1).map fun r => E r.1.1 r.2) True =
      Tree.val (hrep c rule real (z, e)) (fun a ys => if E a (hafter c rule (z, e) ys).1 then 1 else 0) 𝒜 xs := by
  induction 𝒜 generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (hafter c rule (z, e) xs).1 <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun y σ => PMF.pure (Frame.reply z σ real (Frame.step z σ rule y) y,
      Frame.step z σ rule y)) (handle c e x (hafter c rule (z, e) xs).2) (fun r => (k r.1).serve (handle c e) r.2)
      (hafter c rule (z, e) xs).1
    rw [law_handle, PMF.pure_bind] at hb
    show ((lawWith _ (handle c e x _ >>= fun r => (k r.1).serve (handle c e) r.2) _).map _) True = _
    rw [hb, Tree.val]
    exact ih _ (x :: xs)
theorem play_sim (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) (E : α → w.Draws Y → w.State → Prop) :
    Frame.play rule real (sim c 𝒜) E =
      (Tree.prob (hrep c rule real) 𝒜 fun a ω xs => E a ω.1 (hafter c rule ω xs).1).toReal := by
  unfold Frame.play chance Tree.prob sim
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind, ← law_serve (fun a σ => E a z σ) 𝒜 []]
  congr 1
  simp only [lawWith_pure, PMF.pure_map]
  rfl
theorem sim_calls {𝒜 : Prog (Call w Dg) (Call.Reply Y) α} {o : Call w Dg → Bool} {o' : w.Call → Bool} {n : ℕ}
    (h : 𝒜.Calls o n) (ho : ∀ (h : In w Dg → Dg) st x, ∀ y ∈ lift c h st x, o' y → o x) : (sim c 𝒜).Calls o' n := by
  refine .sample_bind fun e => .bind_le (b := 0) (Prog.Calls.serve (k := 1) (fun x st => ?_) h _) (fun _ => trivial)
        (by simp)
  have one : ∀ {β : Type} (y : w.Call) (f : y.Reply Y → β), lift c e.hash st x = some y →
      (f <$> ask y).Calls o' (1 * (o x).toNat) := fun y f hy => ((Prog.Calls.call y).mono (by
    have := ho _ _ _ y hy
    cases h1 : o' y
    · simp
    · simp [this h1])).map
  cases x with
  | hash a => trivial
  | hashKey δ => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp [lift, *])
  | hashPad δ => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp [lift, *])
  | hashStream δ => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp [lift, *])
  | hashSeed δ => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp [lift, *])
  | hashWeigh δ => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp only [lift, *]; rfl)
  | fix t => unfold handle; dsimp only; split <;> first | trivial | exact one _ _ (by simp [lift, *])
  | _ => exact one _ _ rfl

/-- The draws of both games: those of the game on digests, and the tables on objects beside them. -/
def split' : w.Draws Y × Spare w Dg Y ≃ Draws w Dg Y × ((w.τ.Run → V → F → F → K → K) ×
    (w.τ.Run → (v : V) → F → F → K → p.Pair v) × (w.τ.Run → F → F → K → Point p w.τ) ×
    (w.τ.Run → F → (F → w.τ.PartD) → G) × (w.τ.Run → U → p.Head → Y)) where
  toFun ω := (proj ω, ω.1.key, ω.1.pad, ω.1.stream, ω.1.weigh, ω.1.seed)
  invFun a := (⟨a.1.part, a.1.blind, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2, a.1.freshSeed,
        a.1.freshTail⟩,
    ⟨a.1.hash, a.1.key, a.1.pad, a.1.stream, a.1.weigh, a.1.seed⟩)
  left_inv _ := rfl
  right_inv _ := rfl
theorem play_eq' (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) (E : α → Draws w Dg Y → State w Dg → Prop) :
    play rule real 𝒜 E = (Tree.prob (fun ω => rrep rule real (proj ω)) 𝒜
      fun a ω xs => E a (proj ω) (rafter rule (proj ω) xs)).toReal := by
  refine Eq.trans ?_ (congrArg ENNReal.toReal
    (Tree.prob_comp split' (rrep rule real) 𝒜 fun a z xs => E a z (rafter rule z xs)).symm)
  unfold play chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_both (fun x σ => step z σ rule x) {} (fun σ σ' => reply z σ real σ') (fun a s => E a z s) 𝒜 []
theorem fixed_run (hw : w.Ok N B ε η) {ω : w.Draws Y × Spare w Dg Y} {xs} (t : w.τ.Root)
    (ht : (t, true) ∈ (hafter c rule ω xs).1.fixed) : t.run.1 = t.s := by
  obtain ⟨zs, e⟩ := hafter_reach (c := c) (rule := rule) (ω := ω) (xs := xs)
  rw [e] at ht
  obtain ⟨ys, -, -, ρ, -, h⟩ := fixed_origin hw ht
  obtain ⟨g, W, -, rfl, -⟩ := ((inv_after hw).good ρ).table t h
  rfl
/-- An event on digests that gives an event on objects is no likelier than it, up to Collide. -/
theorem play_le (hw : w.Ok N B ε η) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α) {q r : ℕ} (hq : 𝒜.Calls (fun _ => true) q)
    (hr : 𝒜.Calls IsRound r) (E : α → Draws w Dg Y → State w Dg → Prop) (E' : α → w.Draws Y → w.State → Prop)
    (hE : ∀ a z z' e L J σ σ' st, Scene c z'.hash z L J σ → Match c z'.hash L σ' σ st → Agrees c L z e z' →
      (∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) → E a z' σ' → E' a z σ) :
    play rule real 𝒜 E ≤ Frame.play (bared rule) real (sim c 𝒜) E' + collide Dg N q r := by
  have h1 := Tree.good_le (rep := fun ω => rrep rule real (proj ω)) (ideal := hrep c (bared rule) real)
    (good := Fine c (bared rule)) (twin c (bared rule)) (fun xs => twin_injOn hw)
    (fun xs ω hf x ys hy => rep_agrees hw hf hy (agrees_twin hf))
    (E₁ := fun a ω xs => ¬ E a (proj ω) (rafter rule (proj ω) xs))
    (E₂ := fun a ω xs => ¬ E' a ω.1 (hafter c (bared rule) ω xs).1)
    (fun a xs ω hf hn he => hn (hE a _ _ _ _ _ _ _ _ ((agrees_twin hf).hash ▸ scene_at hw hf List.suffix_rfl)
      (match_at hw hf List.suffix_rfl (agrees_twin hf)) (agrees_twin hf) (fixed_run hw) he)) 𝒜
  have h2 := ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) h1
  rw [Tree.toReal_not, ← play_eq'] at h2
  have h3 := Tree.toReal_not (hrep c (bared rule) real) 𝒜 fun a ω xs =>
    ¬ E' a ω.1 (hafter c (bared rule) ω xs).1 ∧ Fine c (bared rule) ω xs
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Tree.prob_ne_top _ _ _, Tree.prob_ne_top _ _ _⟩)
    ((Tree.prob_mono (hrep c (bared rule) real) 𝒜 fun a ω xs (h : ¬ (¬ E' a ω.1 (hafter c (bared rule) ω xs).1 ∧
      Fine c (bared rule) ω xs)) => (not_and_or.1 h).imp_left not_not.1).trans (Tree.prob_or_le _ _ _ _))
  rw [ENNReal.toReal_add (Tree.prob_ne_top _ _ _) (Tree.prob_ne_top _ _ _), ← play_sim] at h4
  linarith [collide_le (c := c) (rule := bared rule) (real := real) hw 𝒜 q r hq hr]

section Events
variable {z' : Draws w Dg Y} {σ' : State w Dg} {L : Finset (In w Dg)} {J : Finset Dg}
  (sc : Scene c z'.hash z L J σ) (mt : Match c z'.hash L σ' σ st) (ag : Agrees c L z e z')
include mt
theorem twoRecords_of (h : TwoRecords σ') : Frame.TwoRecords σ := by
  obtain ⟨π, π', h1, h2, h3, h4, h5, h6⟩ := h
  simp only [mt.mem, mt.book] at h2 h3 h4 h5 h6
  refine ⟨π, π', h1, h2, h3, h4, h5, fun e => h6 ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only [dgM, e1, e2, h1]
theorem of_table {t : w.τ.Root} (hs : t.run.1 = t.s) {D} (hD : σ.record t.run = some D) :
    Of z' σ' t.run (dgRec c z'.hash t.run.1 D) (dgT z'.hash t) := ⟨hs, rfl, by rw [mt.record, hD]; rfl⟩
include ag
omit mt in
theorem fields_dg {t : w.τ.Root} (ht : .run t.run ∈ L) (v : V) :
    Table.Passes (τ := τ w Dg) (dgT z'.hash t) z'.pad v = Table.Passes (τ := w.τ) t z.pad v ∧
    Table.read (τ := τ w Dg) (dgT z'.hash t) z'.pad v = Table.read (τ := w.τ) t z.pad v := by
  unfold Table.Passes Table.read
  rw [show z'.pad (dgT z'.hash t).run = z.pad t.run from (ag.known _ ht).1.pad]
  exact ⟨rfl, rfl⟩
include sc
theorem otherValue_of (hs : ∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) (h : OtherValue z' σ') : Frame.OtherValue z σ :=
      by
  obtain ⟨t', h1, v, signers, Q, ks, h2, h3, h4, h5⟩ := h
  obtain ⟨t, k1, rfl, k2⟩ := mt.fixed t' h1
  simp only [Table.opened, (fields_dg ag k2 v).1, (fields_dg ag k2 v).2] at h4 h5
  exact ⟨t, k1, v, signers, Q, ks, h2, h3, fun j hj => ⟨(h4 j hj).1, fun a ha => mt.asked _ k2 _ ((h4 j hj).2 a ha)⟩,
    fun ⟨D, hD, h6⟩ => h5 ⟨_, _, of_table mt (hs t k1) hD, by rw [value, value_dg sc mt hD]; exact h6⟩⟩
omit sc mt in
theorem derived_dg {t : w.τ.Root} (ht : .run t.run ∈ L) (hs : t.run.1 = t.s) (v : V) (j : F) :
    derived z' (dgT z'.hash t).run (dgT z'.hash t).s v j = Frame.derived z t.run v j := by
  unfold derived Frame.derived
  rw [show z'.key (dgT z'.hash t).run = z.key t.run from (ag.known _ ht).1.key, hs]
  rfl
omit ag in
theorem falseTable_of (hs : ∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) (h : FalseTable z' σ') : Frame.FalseTable σ := by
  obtain ⟨t', h1, h5⟩ := h
  obtain ⟨t, k1, rfl, -⟩ := mt.fixed t' h1
  refine ⟨t, k1, fun ⟨D, hD, h6⟩ => h5 ⟨_, _, of_table mt (hs t k1) hD, (congrArg _ h6).trans ?_⟩⟩
  unfold trueTable value
  rw [truth_dg sc mt hD, value_dg sc mt hD, dom_dg]
  rfl
omit ag in
theorem falseCarry_of (h : FalseCarry z' σ') : Frame.FalseCarry z σ := by
  obtain ⟨π, y, h1, h2, h3⟩ := h
  rw [mt.mem] at h1 h2 h3
  rw [carry_dg (z := z)] at h1
  rw [mt.book] at h2
  exact ⟨π, y, h1, h2, fun ⟨D, hD, h4⟩ => h3 ⟨_, (mt.record _).trans (congrArg _ hD),
    fun v => (h4 v).trans (congrArg (fun a => (a 0 (w.point π) v).1.2) (value_dg sc mt hD).symm)⟩⟩
omit ag sc in
theorem kept_dg (r j) : kept z' σ' r j = Frame.kept z σ r j := by
  simp only [kept, Frame.kept, mt.mem, carry_dg (z := z)]
  rfl
omit ag in
theorem bent_of (h : Bent σ') : Frame.Bent σ := by
  obtain ⟨r, i, d', hn⟩ := h
  have key : ∀ j y, heldAt σ' r i d' j = some y → ∃ d ρ, Frame.heldAt σ r i d j = some y ∧ w.attempt ρ = r.1 ∧
      dgD c z'.hash r.1 d = d' ∧ (σ.mem ρ).held i = some (d, some y) := fun j y h => by
    obtain ⟨π, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h3⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨⟨d₁, o⟩, h2, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨rfl, rfl⟩ := Option.ite_none_right_eq_some.1 h4
    rw [mt.mem] at h1 h2
    obtain ⟨⟨d, u⟩, b1, b2⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨b3, rfl⟩ := Prod.mk.inj b2
    have es : w.attempt π = r.1 := congrArg Prod.fst h1.1
    refine ⟨d, π, ?_, es, es ▸ b3, b1⟩
    unfold Frame.heldAt
    rw [h0, Option.bind_some, if_pos (show (w.attempt π, (σ.mem π).joins) = r ∧ _ from h1), b1,
      Option.bind_some, if_pos rfl]
  by_contra hb
  by_cases ex : ∃ j y, heldAt σ' r i d' j = some y
  · obtain ⟨j₀, y₀, h₀⟩ := ex
    obtain ⟨d₀, ρ₀, -, a1, a2, a3⟩ := key j₀ y₀ h₀
    obtain ⟨c', hc⟩ := not_not.1 fun n => hb ⟨r, i, d₀, n⟩
    refine hn ⟨c', fun j y h => ?_⟩
    obtain ⟨d, ρ, b0, b1, b2, b3⟩ := key j y h
    obtain rfl := sc.held_inj a3 b3 (a1.trans b1.symm) (by rw [a1, a2, b2])
    exact hc j y b0
  · exact hn ⟨0, fun j y h => absurd ⟨j, y, h⟩ ex⟩
omit ag sc in
theorem few_of (hs : ∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) (h : Few z' σ') :
    Frame.FalseTable σ ∨ Frame.Few z σ := by
  obtain ⟨h0, t', h1, h5⟩ := h
  obtain ⟨t, k1, rfl, -⟩ := mt.fixed t' h1
  rcases hD : σ.record t.run with _ | D
  · exact .inl ⟨t, k1, fun ⟨D, a, _⟩ => by rw [hD] at a; cases a⟩
  · refine .inr ⟨h0, t, k1, not_lt.1 fun a => h5 ⟨_, _, of_table mt (hs t k1) hD, ?_⟩⟩
    simp only [kept_dg (z := z) mt]
    exact a
theorem falseField_of (hs : ∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) (h : FalseField z' σ') : Frame.FalseField z σ :=
      by
  obtain ⟨t', h1, v, j, h2, Q, h5⟩ := h
  obtain ⟨t, k1, rfl, k2⟩ := mt.fixed t' h1
  simp only [derived_dg ag k2 (hs t k1), (fields_dg ag k2 v).1, (fields_dg ag k2 v).2] at h5
  exact ⟨t, k1, v, j, h2, Q, h5.1, fun ⟨D, hD, h7⟩ => h5.2 ⟨_, _, of_table mt (hs t k1) hD,
    by rw [value, value_dg sc mt hD]; exact h7⟩⟩
theorem noField_of (hs : ∀ t, (t, true) ∈ σ.fixed → t.run.1 = t.s) (h : NoField z' σ') : Frame.NoField z σ := by
  obtain ⟨t', h1, v, j, h2, h3, h5⟩ := h
  obtain ⟨t, k1, rfl, k2⟩ := mt.fixed t' h1
  rw [mt.book] at h3
  simp only [derived_dg ag k2 (hs t k1), (fields_dg ag k2 v).1, (fields_dg ag k2 v).2] at h5
  exact ⟨t, k1, v, j, h2, h3, fun ⟨D, hD, Q, h6, h7⟩ => h5 ⟨_, _, of_table mt (hs t k1) hD, Q, h6,
    by rw [value, value_dg sc mt hD]; exact h7⟩⟩
end Events

/-- Free places and labels exist. -/
theorem exists_code (hw : w.Ok N B ε η) (h1 : 2 * N < Fintype.card F) (h2 : Fintype.card Dg ≤ Fintype.card (Point p
      w.τ))
    (h3 : Fintype.card Dg ≤ Fintype.card (Col → F)) : Nonempty (Code w Dg) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h2
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h3
  have : ∀ s, ∃ φ : F → F, (p.committee s : Set F) ⊆ φ ⁻¹' ((insert 0 (p.committee s))ᶜ : Finset F) ∧
      Set.InjOn φ (p.committee s) := fun s => (finite_toSet _).exists_injOn_of_encard_le (by
    have := (hw.setup.2.1 s).2.1
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, card_compl,
      card_insert_of_notMem (hw.zero s)]
    omega)
  choose φ hφ using this
  refine ⟨⟨φ, fun s j hj => ?_, fun s => (hφ s).2, fun s δ => ((w.filed (s, fun _ => none) 0 0).1, some (f δ)),
    fun y => (y.2.map (Function.invFun f)).getD (choice ‹_›), fun s δ => Function.leftInverse_invFun f.injective δ,
    g, Function.invFun g, Function.leftInverse_invFun g.injective⟩⟩
  have := (hφ s).1 hj
  simp only [Set.mem_preimage, coe_compl, coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or] at this
  exact ⟨this.2, this.1⟩

def kind : Call w Dg → ℕ | .hashPad .. => 1 | .hashWeigh .. => 2 | .hashSeed .. => 3 | _ => 0
def kind' : w.Call → ℕ | .hashPad .. => 1 | .hashWeigh .. => 2 | .hashSeed .. => 3 | _ => 0
theorem sim_kind {𝒜 : Prog (Call w Dg) (Call.Reply Y) α} {o : Call w Dg → Bool} {o' : w.Call → Bool} {n : ℕ} (t : ℕ)
    (h : 𝒜.Calls o n) (h1 : ∀ x, kind x = t → o x := by intro x a; cases x <;> first | rfl | cases a)
    (h2 : ∀ y, o' y → kind' y = t := by intro x a; cases x <;> first | rfl | cases a) : (sim c 𝒜).Calls o' n :=
  sim_calls h fun h st x y hy ho => h1 x (Eq.trans (by
    cases x <;> first
      | (obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hy; rfl)
      | (cases hy; rfl)
      | cases hy) (h2 y ho))
theorem claim (w : Frame p Pr A K G Col k) : Claim w Dg Y := by
  intro N B ε η hw h1 h2 h3
  obtain ⟨c⟩ := exists_code (Dg := Dg) hw h1 h2 h3
  obtain ⟨holds, hidden⟩ := Frame.claim (Y := Y) w N B ε η hw
  refine ⟨fun rule real 𝒜 q r n l hq hr hn hl => ?_, fun 𝒜 q r n l m hq hr hn hl hm => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := holds (bared rule) real (sim c 𝒜) n l (sim_kind 1 hn) (sim_kind 2 hl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (play_le hw 𝒜 hq hr _ (fun _ _ σ => Frame.TwoRecords σ) fun _ _ _ _ _ _ _ _ _ _ mt _ _ =>
        twoRecords_of mt).trans (by rw [k1, zero_add])
    · exact (play_le hw 𝒜 hq hr _ (fun _ z σ => Frame.FalseTable σ ∨ Frame.FalseCarry z σ ∨ Frame.NoField z σ ∨
          Frame.TwoRecords σ ∨ Frame.Bent σ ∨ Frame.Few z σ) fun _ _ _ _ _ _ _ _ _ sc mt ag hs h => by
        rcases h with h | h | h | h | h | h
        · exact .inl (falseTable_of sc mt hs h)
        · exact .inr (.inl (falseCarry_of sc mt h))
        · exact .inr (.inr (.inl (noField_of sc mt ag hs h)))
        · exact .inr (.inr (.inr (.inl (twoRecords_of mt h))))
        · exact .inr (.inr (.inr (.inr (.inl (bent_of sc mt h)))))
        · exact (few_of mt hs h).imp_right fun a => .inr (.inr (.inr (.inr a)))).trans (by linarith)
    · exact (play_le hw 𝒜 hq hr _ (fun _ z σ => Frame.OtherValue z σ)
        fun _ _ _ _ _ _ _ _ _ sc mt ag hs => otherValue_of sc mt ag hs).trans (by linarith)
    · exact (play_le hw 𝒜 hq hr _ (fun _ z σ => Frame.FalseField z σ)
        fun _ _ _ _ _ _ _ _ _ sc mt ag hs => falseField_of sc mt ag hs).trans (by linarith)
  · have k := abs_le.1 (hidden (sim c 𝒜) n l m (sim_kind 1 hn) (sim_kind 2 hl) (sim_kind 3 hm))
    have near : ∀ real, |play Safe real 𝒜 (fun b _ _ => b = true) -
        Frame.play Safe real (sim c 𝒜) (fun b _ _ => b = true)| ≤ collide Dg N q r := fun real => by
      have a1 := play_le (c := c) (rule := Safe) (real := real) hw 𝒜 hq hr (fun b _ _ => b = true)
        (fun b _ _ => b = true) fun _ _ _ _ _ _ _ _ _ _ _ _ _ => id
      have a2 := play_le (c := c) (rule := Safe) (real := real) hw 𝒜 hq hr (fun b _ _ => ¬ b = true)
        (fun b _ _ => ¬ b = true) fun _ _ _ _ _ _ _ _ _ _ _ _ _ => id
      rw [play_eq', Tree.toReal_not, ← play_eq' 𝒜 fun b _ _ => b = true, Frame.play_eq, Tree.toReal_not,
        ← Frame.play_eq real (sim c 𝒜) fun b _ _ => b = true] at a2
      rw [show bared (w := w) Safe = Safe from rfl] at a1 a2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have n1 := abs_le.1 (near true)
    have n2 := abs_le.1 (near false)
    exact abs_le.2 ⟨by linarith, by linarith⟩
end Seed.Session.Real
