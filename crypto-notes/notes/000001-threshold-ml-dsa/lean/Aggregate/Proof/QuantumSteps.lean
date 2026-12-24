import Aggregate.Proof.QuantumStepsLists
import Aggregate.Proof.QuantumLists
import Quantum.Extract.Proof.PointsShape
/-! # The named program, step by step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Quantum.Steps
open Classical Common Function Matrix _root_.Quantum
open _root_.Quantum.Extract (DB db onDB onOwn part look swap measuring empty Thin Within cell gate settled adds at_ G size)
variable {C V W Q α β : Type} [LinearOrder C] [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W]
  {A : Q → Type} {K : ℕ}

/-! ## Operations on named cells -/
theorem atCells_eq (T : Finset C) (M : C → Matrix (Option V) (Option V) ℂ) :
    atCells T M = Extract.tensor fun c => if c ∈ T then M c else 1 := by
  ext D D'
  rw [atCells, Extract.tensor, ← Finset.prod_mul_prod_compl T, Finset.prod_congr (s₁ := T) (f := fun c => (if c ∈ T then M c else 1) (D c) (D' c))
    (g := fun c => M c (D c) (D' c)) rfl fun c hc => by rw [if_pos hc]]
  split_ifs with h
  · rw [Finset.prod_eq_one (s := Tᶜ) fun c hc => by
      have := congrFun h c
      simp only [keep, hc, if_true] at this
      rw [if_neg (Finset.mem_compl.1 hc), this, one_apply_eq], mul_one]
  · obtain ⟨c, hc⟩ := ne_iff.1 h
    have m : c ∈ Tᶜ := by_contra fun n => hc (by simp only [keep, n, if_false])
    rw [Finset.prod_eq_zero m (by rw [if_neg (Finset.mem_compl.1 m), one_apply_ne fun e => hc (by simp only [keep, e])]), mul_zero]
theorem atCells_turn (T L : Finset C) : atCells T (unpack (Y := V) L) = Extract.turn (L ∪ Tᶜ) := by
  rw [atCells_eq, Extract.turn_eq]
  refine congrArg _ (funext fun c => ?_)
  by_cases h : c ∈ T <;> by_cases h' : c ∈ L <;> simp [gate, unpack, h, h']
theorem look_cell (L : Finset C) (c : C) (v : V ⊕ V) :
    look (S := regs C V W K) L c v = onDB (atCells {c} fun c => probe v * unpack L c) := by
  rw [Extract.look_eq, Extract.onDB_mul, Extract.cell_mul, atCells_eq, cell]
  refine congrArg (fun F => onDB (Extract.tensor F)) (funext fun x => ?_)
  by_cases h : x = c
  · subst h; rw [update_self, if_pos (Finset.mem_singleton_self _)]; cases v <;> rfl
  · rw [update_of_ne h, if_neg (mt Finset.mem_singleton.1 h)]
/-- The plain query, as the routine of a slot. -/
abbrev plain (A : Q → Type) (c : C) : Extract.Code C Unit V A V := .ask (.hash c) .ret
variable (L : Finset C) (l : Finset (Fin K)) (φ : (dbRegs C V W K).Basis → ℂ)
variable (A) in
theorem add_eq : add (C := C) (V := V) (W := W) l = adds (S := regs C V W K) l (plain A) := by
  ext z z'
  unfold add adds
  congr
theorem inputs_eq (z : (dbRegs C V W K).Basis) : (inputs l z).toFinset = l.image z.1 := by
  ext c; simp [inputs]
theorem reflect_apply (z) : (reflect L l *ᵥ φ) z = (onDB (Extract.turn (L ∪ (l.image z.1)ᶜ)) *ᵥ φ) z :=
  congrArg (fun M => (onDB M *ᵥ φ) z) (by rw [inputs_eq, atCells_turn])
theorem at_reflect (x) : at_ (S := regs C V W K) x (reflect L l *ᵥ φ) = onDB (Extract.turn (L ∪ (l.image x)ᶜ)) *ᵥ at_ x φ := by
  rw [← Extract.at_onDB]
  funext z
  unfold at_
  split_ifs with h
  · rw [reflect_apply, h]
  · rfl
theorem ext_at {φ φ' : (dbRegs C V W K).Basis → ℂ} (h : ∀ x, at_ (S := regs C V W K) x φ = at_ x φ') : φ = φ' :=
  funext fun z => by simpa [at_] using congrFun (h z.1) z
theorem reflect_keeps : (reflect (V := V) (W := W) L l)ᴴ * reflect L l = 1 := by
  have c : (reflect (V := V) (W := W) L l)ᴴ = reflect L l := by
    ext z z'
    by_cases h : Extract.own z = Extract.own z'
    · have e : z'.1 = z.1 := (congrArg Prod.fst h).symm
      have := congrFun (congrFun (Extract.onDB_conj (S := regs C V W K) (Extract.turn (Y := V) (L ∪ (l.image z.1)ᶜ))) z) z'
      rw [Extract.turn_conj] at this
      rw [conjTranspose_apply, reflect, reflect, inputs_eq, inputs_eq, e, atCells_turn]
      exact this
    · simp [reflect, onDB, h, Ne.symm h]
  rw [c]
  refine Extract.ext_mulVec fun φ => ext_at fun x => ?_
  rw [← mulVec_mulVec, at_reflect, at_reflect, Extract.turn_turn]
  exact congrArg _ (funext fun z => by simp [mulVec, dotProduct, one_apply])
theorem add_keeps : (add (C := C) (V := V) (W := W) l)ᴴ * add l = 1 := by
  rw [add_eq (Q := Empty) fun _ => Unit]; exact (Extract.adds_keeps _ _).trans (Extract.one_eq _ _)
variable (A) in
theorem layer_eq : Extract.query (S := regs C V W K) L l (plain A) *ᵥ φ = reflect L l *ᵥ (add l *ᵥ (reflect L l *ᵥ φ)) :=
  ext_at fun x => by
    have e : Extract.queried (S := regs C V W K) l (plain A) x = l.image x := by
      ext c; simp [Extract.queried, eq_comm]
    rw [Extract.at_query, at_reflect, add_eq A, Extract.at_adds, at_reflect, ← e]
    exact ((Extract.local C Unit Q V Unit A (regs C V W K)).1 L l (plain A) x (at_ x φ) fun z hz =>
      by_contra fun n => hz (if_neg n)).trans (Extract.query_mulVec ..)
theorem cells : Cells C V W A K := fun L => ⟨fun l => Extract.ext_mulVec fun φ => by
  rw [layer_eq, ← mulVec_mulVec, ← mulVec_mulVec], look_cell L⟩

/-- The three operations of a layer, and then t. -/
abbrev slots (t : Tree (dbRegs C V W K) Q A β) : Tree (dbRegs C V W K) Q A β :=
  .act 0 (fun _ => reflect L l) fun _ => .act 0 (fun _ => add l) fun _ => .act 0 (fun _ => reflect L l) fun _ => t
theorem alike_once {S : Regs} (M : Matrix S.Basis S.Basis ℂ) (t : Tree S Q A β) (φ) :
    Alike ((Tree.act 0 (fun _ => M) fun _ => t).shadow φ) (t.shadow (M *ᵥ φ)) := by
  have e (p : PMF (Fin (0 + 1))) : p = .pure 0 := PMF.ext fun a => by
    obtain rfl := Subsingleton.elim (α := Fin 1) a 0
    simpa using p.tsum_coe
  rw [Tree.shadow, e (born _ _)]
  exact .sure _ _
theorem alike_slots (t : Tree (dbRegs C V W K) Q A β) :
    Alike ((slots L l t).shadow φ) (t.shadow (Extract.query (S := regs C V W K) L l (plain A) *ᵥ φ)) := by
  rw [layer_eq]
  exact (alike_once _ _ _).trans ((alike_once _ _ _).trans (alike_once _ _ _))
theorem caps_slots {t : Tree (dbRegs C V W K) Q A β} {o ok q d n} (h : t.Caps o ok q d n) : (slots L l t).Caps o ok q d n :=
  ⟨(Fin.sum_univ_one _).trans ((reflect_keeps L l).trans (Extract.one_eq _ _)), fun _ =>
    ⟨(Fin.sum_univ_one _).trans ((add_keeps l).trans (Extract.one_eq _ _)), fun _ =>
      ⟨(Fin.sum_univ_one _).trans ((reflect_keeps L l).trans (Extract.one_eq _ _)), fun _ => h⟩⟩⟩

/-! ## Sizes and prices -/
variable {L l φ} {s m : ℕ} {w x y : ℕ × ℕ × ℕ}
/-- Apart from the cells that the slots name, each database has at most m entries. -/
def Near (l : Finset (Fin K)) (m : ℕ) (φ : (dbRegs C V W K).Basis → ℂ) : Prop :=
  ∀ z, φ z ≠ 0 → size (keep (l.image z.1)ᶜ (db z)) ≤ m
theorem size_keep (T : Finset C) (D : DB C V) : size (keep Tᶜ D) ≤ size D ∧ size D ≤ size (keep Tᶜ D) + T.card := by
  unfold Extract.size
  refine ⟨Finset.card_le_card fun c hc => ?_, le_trans (Finset.card_le_card fun c hc => ?_) (Finset.card_union_le _ T)⟩ <;>
    by_cases e : c ∈ T <;> simp_all [keep]
theorem near_of_within (u : Within m φ) : Near l m φ := fun z hz => (size_keep _ _).1.trans (u z hz)
theorem Near.within (u : Near l m φ) : Within (m + l.card) φ := fun z hz =>
  (size_keep _ _).2.trans (add_le_add (u z hz) Finset.card_image_le)
theorem Near.reflect (u : Near l m φ) : Near l m (reflect L l *ᵥ φ) := fun z hz => by
  rw [reflect_apply, ← atCells_turn, Extract.onDB_mulVec] at hz
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have e : keep (l.image z.1)ᶜ (db z) = keep (l.image z.1)ᶜ D := by_contra fun n => left_ne_zero_of_mul hD (if_neg n)
  rw [e]
  exact u _ (right_ne_zero_of_mul hD)
theorem Near.add (u : Near l m φ) : Near l m (add l *ᵥ φ) := fun z hz => by
  rw [add_eq (Q := Empty) fun _ => Unit, Extract.adds_mulVec] at hz
  exact u (Extract.back _ _ z) hz
theorem visit_within {xs : (dbRegs C V W K).Basis → List C} {k H : ℕ} (u : Within s φ) (h : ∀ z, (xs z).length = k)
    (hH : Nat.clog 2 k ≤ H) : visit xs φ ≤ k * (H + 2) + 3 * s := Finset.sup_le fun z hz => Finset.sup_le fun D' _ => by
  have a := (pass_spec (db z) (xs z) D').2.2.2
  have b : (listOf (db z)).length ≤ s := (length_listOf _).trans_le (u z (Finset.mem_filter.1 hz).2)
  rw [h] at a
  nlinarith
variable (s) in
/-- The run lives on the short register, and its price is at most w. -/
def Fine (B : Tree (dbRegs C V W K) Q A β) (φ : (dbRegs C V W K).Basis → ℂ) (w : ℕ × ℕ × ℕ) : Prop :=
  Lives s B φ ∧ Thin s B φ ∧ Costs B φ w
theorem fine_act {n : ℕ} {op : Fin (n + 1) → Op C V W K} {k : Fin (n + 1) → Tree (dbRegs C V W K) Q A β}
    {P : (dbRegs C V W K).Basis → Prop} (h : ∑ i, (op i)ᴴ * op i = 1)
    (keeps : ∀ φ i, (∀ z, φ z ≠ 0 → P z) → Within s (op i *ᵥ φ)) (u : ∀ z, φ z ≠ 0 → P z) (u' : Within s φ)
    (pr : Price φ op x) (hw : x + y ≤ w) (hk : ∀ i, Fine s (k i) (op i *ᵥ φ) y) : Fine s (.act n op k) φ w :=
  ⟨⟨h.trans (Extract.one_eq _ _), u', fun _ hz => stays_of keeps (u _ hz), fun i => (hk i).1⟩, ⟨u', fun i => (hk i).2.1⟩,
    .inr ⟨x, y, hw, pr, fun i => (hk i).2.2⟩⟩
theorem fine_slots {H : ℕ} {t : Tree (dbRegs C V W K) Q A β} (ht : ∀ φ, Within (m + l.card) φ → Fine s t φ y)
    (le : m + l.card ≤ s) (hH : Nat.clog 2 l.card ≤ H) (u : Within m φ)
    (hw : y + (3, 3 * l.card, 3 * (l.card * (H + 3) + 2 * L.card + 3 * s)) ≤ w) : Fine s (slots L l t) φ w := by
  have n₀ : Near l m φ := near_of_within u
  have n₁ := n₀.reflect (L := L)
  have n₂ := n₁.add
  have len (z : (dbRegs C V W K).Basis) : (inputs l z).length = l.card := by simp [inputs]
  have v₀ := visit_within (n₀.within.mono le) len hH
  have v₁ := visit_within (n₁.within.mono le) len hH
  have v₂ := visit_within (n₂.within.mono le) len hH
  let c := l.card * (H + 3) + 2 * L.card + 3 * s
  refine fine_act (y := y + (2, 2 * l.card, 2 * c)) ((Fin.sum_univ_one _).trans (reflect_keeps L l))
    (fun _ _ v => (Near.reflect v).within.mono le) n₀ (n₀.within.mono le) (.reflect L l) (le_trans ?_ hw) fun _ => ?_
  · simp only [c, Prod.le_def, Prod.fst_add, Prod.snd_add]; refine ⟨by omega, by omega, by nlinarith⟩
  refine fine_act (y := y + (1, l.card, c)) ((Fin.sum_univ_one _).trans (add_keeps l))
    (fun _ _ v => (Near.add v).within.mono le) n₁ (n₁.within.mono le) (.add l) ?_ fun _ => ?_
  · simp only [c, Prod.le_def, Prod.fst_add, Prod.snd_add]; refine ⟨by omega, by omega, by nlinarith⟩
  refine fine_act (y := y) ((Fin.sum_univ_one _).trans (reflect_keeps L l))
    (fun _ _ v => (Near.reflect v).within.mono le) n₂ (n₂.within.mono le) (.reflect L l) ?_ fun _ => ht _ n₂.reflect.within
  simp only [c, Prod.le_def, Prod.fst_add, Prod.snd_add]; refine ⟨by omega, by omega, by nlinarith⟩

/-! ## Whole runs -/
variable (out : α → (C → Option V) → DB C V → β) {ok : Prog Q A V → Prop} {p : Program C V W K Q A α} {q d n t e : ℕ}
theorem stepped_plain (l : Finset (Fin K)) (k : Program C V W K Q A α) (R L) :
    stepped out (.layer l query k) R L = slots L l (stepped out k R L) := by rw [stepped, if_pos rfl]
theorem stepped_hash (c : C) (k : V → Program C V W K Q A α) (R L) : stepped out (.ask (.inr c) k) R L =
    measuring (look L c) fun v : V ⊕ V => stepped out (k (v.elim id id)) (update R c (some (v.elim id id))) (insert c L) := by
  rw [stepped, funext (look_cell L c)]
theorem fine_stepped {r H : ℕ} (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) (u : Within m φ)
    (le : m + q + n ≤ s) (hL : L.card + n ≤ r) (hH : Nat.clog 2 q ≤ H)
    (hw : (3 * d + n, 3 * q + n, (3 * d + n) * (3 * s + 2 * r) + (3 * q + n) * (H + 3)) ≤ w) :
    Fine s (stepped out p R L) φ w := by
  have u' : Within s φ := u.mono (by omega)
  induction p generalizing q d n t e m R L φ w with
  | ret a =>
    exact ⟨(slim_named out (p := .ret a) hp R L le).lives u, thin_of_le out (p := .ret a) hp R L u le, .inl fun _ => ⟨_, .ret _, rfl, rfl⟩⟩
  | draw p k ih =>
    have h := fun b hb => ih b (hp b hb) R L u le hL hH hw u'
    exact ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2.1, fun b hb => (h b hb).2.2⟩
  | ask x k ih =>
    cases x with
    | inl x =>
      have h := fun r => ih r (hp.2 r) R L u le hL hH hw u'
      exact ⟨fun r => (h r).1, ⟨u', fun r => (h r).2.1⟩, fun r => (h r).2.2⟩
    | inr c =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hp.1).symm⟩
      have := visit_within (xs := fun _ => [c]) (k := 1) (H := H) u' (fun _ => rfl) (by simp)
      have := Finset.card_insert_le c L
      have keeps (φ : (dbRegs C V W K).Basis → ℂ) (v : V ⊕ V) (u : Within m φ) : Within (m + 1) (onDB (atCells {c} fun c => probe v * unpack L c) *ᵥ φ) :=
        look_cell (W := W) (K := K) L c v ▸ u.look L c v
      have h := Extract.look_keeps (S := regs C V W K) (Y := V) L c
      simp only [look_cell] at h
      refine fine_act (P := fun z => size (db z) ≤ m) ((Equiv.sum_comp _ fun v => (onDB (atCells {c} fun c => probe v * unpack L c))ᴴ *
        onDB (atCells {c} fun c => probe v * unpack L c)).trans (h.trans (Extract.one_eq _ _))) (fun φ _ v => (keeps φ _ v).mono (by omega)) u u'
        (.look L c _) (le_trans ?_ hw) fun i => ih _ (hp.2 _) _ _ (keeps φ _ u) (n := n) (by omega) (by omega) hH le_rfl
          ((keeps φ _ u).mono (by omega))
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]; refine ⟨by omega, by omega, by nlinarith⟩
  | act m' op k ih =>
    have keeps (φ i) (u : Within m φ) : Within m (onOwn (op i) *ᵥ φ) := ((Extract.sparse C Unit Q V A _ φ m L).2 u).2.2.2.1 _
    exact fine_act (P := fun z => size (db z) ≤ m) ((Extract.onOwn_keeps (hp.1.trans (Extract.one_eq _ _))).trans (Extract.one_eq _ _))
      (fun φ i v => (keeps φ i v).mono (by omega)) u u' (.own op) (zero_add w).le fun i =>
        ih i (hp.2 i) R L (keeps φ i u) le hL hH hw ((keeps φ i u).mono (by omega))
  | layer l f k ih =>
    rw [Spends] at hp
    split_ifs at hp with hf
    · subst hf
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + l.card := ⟨q - l.card, (Nat.sub_add_cancel hp.1).symm⟩
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hp.2.1).symm⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hp
      rw [stepped_plain]
      refine fine_slots (H := H) (fun φ v => ih hp.2.2 R L v (by omega) hL
        ((Nat.clog_mono_right 2 (Nat.le_add_right _ _)).trans hH) le_rfl (v.mono (by omega))) (by omega)
        ((Nat.clog_mono_right 2 (Nat.le_add_left _ _)).trans hH) u (le_trans ?_ hw)
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]; refine ⟨by omega, by omega, by nlinarith⟩
    · rw [stepped, if_neg hf]
      have sh (v) : Within m (shift l v φ) := ((Extract.sparse C Unit Q V A _ φ m L).2 u).2.2.2.2 _ _
      have h := fun v => ih hp.2.2.2 R L (sh v) le hL hH hw ((sh v).mono (by omega))
      exact ⟨fun v => (h v).1, ⟨u', fun v => (h v).2.1⟩, fun v => (h v).2.2⟩
theorem alike_stepped (p : Program C V W K Q A α) (R : C → Option V) (L : Finset C) (φ) :
    Alike ((named out p R L).shadow φ) ((stepped out p R L).shadow φ) := by
  induction p generalizing R L φ with
  | ret a => exact .refl _
  | draw p k ih => exact .draw p fun b _ => ih b R L φ
  | ask x k ih =>
    cases x with
    | inl x => exact .ask x fun r => ih r R L φ
    | inr c => rw [stepped_hash]; exact .draw _ fun i _ => ih _ _ _ _
  | act m op k ih => exact .draw _ fun i _ => ih i R L _
  | layer l f k ih =>
    by_cases hf : f = query
    · subst hf
      rw [named, if_pos rfl, stepped_plain]
      exact (alike_once _ _ _).trans ((ih R L _).trans (alike_slots L l φ (stepped out k R L)).symm)
    · rw [named, stepped, if_neg hf, if_neg hf]
      exact Alike.bind_right _ fun v => ih R L _
theorem caps_stepped (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) :
    (stepped out p R L).Caps (fun _ => false) ok t e 0 := by
  induction p generalizing q d n t e R L with
  | ret a => exact caps_named out (p := .ret a) hp R L
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨le_rfl, fun r => ih r (hp.2 r) R L⟩
    | inr c =>
      rw [stepped_hash]
      exact Extract.caps_measuring ((Extract.look_keeps L c).trans (Extract.one_eq _ _)) fun v => ih _ (hp.2 _) _ _
  | act m op k ih =>
    exact ⟨(Extract.onOwn_keeps (hp.1.trans (Extract.one_eq _ _))).trans (Extract.one_eq _ _), fun i => ih i (hp.2 i) R L⟩
  | layer l f k ih =>
    rw [Spends] at hp
    split_ifs at hp with hf
    · subst hf; rw [stepped_plain]; exact caps_slots L _ (ih hp.2.2 R L)
    · rw [stepped, if_neg hf]; exact ⟨fun x => (hp.1 x).1, hp.2.1, hp.2.2.1, ih hp.2.2.2 R L⟩
theorem calls_stepped {o : Q → Bool} {h : ℕ} (hp : Law.Calls (Sum.elim o fun _ => false) p.skel h) (R : C → Option V)
    (L : Finset C) : Law.Calls o (stepped out p R L).skel h := by
  induction p generalizing h R L with
  | ret a => exact calls_measuring fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨hp.1, fun r => ih r (hp.2 r) R L⟩
    | inr c => exact calls_measuring fun v => ih _ (hp.2 _) _ _
  | act m' op k ih => exact fun i hi => ih i (hp i hi) R L
  | layer l f k ih =>
    by_cases hf : f = query
    · subst hf; rw [stepped_plain]; exact fun _ _ _ _ _ _ => ih hp R L
    · rw [stepped, if_neg hf]; exact ih hp R L
theorem acts_named {a : ℕ} (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) (le : d + n + 1 ≤ a) :
    Acts (named out p R L) a := by
  induction p generalizing q d n t e a R L with
  | ret a => exact .inr ⟨by omega, fun _ => trivial⟩
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L le
  | ask x k ih =>
    cases x with
    | inl x => exact fun r => ih r (hp.2 r) R L le
    | inr c =>
      have : 1 ≤ n := hp.1
      exact .inr ⟨by omega, fun _ => ih _ (hp.2 _) _ _ (by simp; omega)⟩
  | act m op k ih => exact .inl ⟨fun _ => ⟨_, rfl⟩, fun i => ih i (hp.2 i) R L le⟩
  | layer l f k ih =>
    rw [Spends] at hp
    rw [named]
    split_ifs at hp ⊢
    · have := hp.2.1
      exact .inr ⟨by omega, fun _ => ih hp.2.2 R L (by omega)⟩
    · exact ih hp.2.2.2 R L le
theorem passes {S : Regs} {B : Tree (Extract.regs S C V) Q A β} {φ} (hB : Lives s B φ) : Passes (shorten s B) (φ ∘ widen s) := by
  induction B generalizing φ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hB b hb)
  | ask x k ih => exact fun r => ih r (hB r)
  | act n op k ih =>
    obtain ⟨-, u, st, hk⟩ := hB
    rw [shorten_act]
    refine ⟨cut_zero st, Fin.cases ?_ fun i => ?_⟩
    · rw [cut_zero st]; exact ih 0 (hk 0).zero
    · rw [cut_succ u st]; exact ih i (hk i)
  | layer l f k ih => exact fun v => ih (hB v)
theorem runs : Runs C V W α β A K := by
  intro out p ψ ok q d n t e hp s φ B B'
  have f := fine_stepped out hp (fun _ => none) ∅ (within_empty ψ) (s := s) (r := n) (by omega) (by simp) le_rfl le_rfl
  exact ⟨acts_named out hp _ _ le_rfl, fun _ h s => (alike_stepped out p _ _ _).lawWith_eq h s,
    fun o h hc => caps_of_skel (caps_stepped out hp _ _) (calls_stepped out hc _ _), f.2.1, f.2.2,
    passes ((slim_named out hp _ _ (by omega)).lives (within_empty ψ)), passes f.1, fun _ h s => f.1.alike.lawWith_eq h s⟩

/-! ## Code around a priced tree -/
section Keeps
variable {G Z σ γ κ : Type} {RG : G → Type} {E : Z → Type} {S : Regs} (h : (x : Q) → σ → Prog G RG (A x × σ))
  (fin : β → σ → Prog G RG γ) (g : (z : Z) → E z)
theorem shorten_after (r : Prog Q A γ) (k : γ → Tree (Extract.regs S C V) Q A β) :
    shorten s (after r k) = after r fun x => shorten s (k x) := by
  induction r with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
theorem shorten_serve (t : Tree (Extract.regs S C V) Q A β) (x : σ) :
    shorten s (t.serve h fin x) = (shorten s t).serve h fin x := by
  induction t generalizing x with
  | ret a => exact shorten_after _ _
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext fun b => ih b x)
  | ask y k ih => exact (shorten_after _ _).trans (congrArg (after _) (funext fun r => ih r.1 r.2))
  | act m op k ih => exact congrArg (Tree.act _ _) (funext fun i => Fin.cases (ih 0 x) (fun i => ih i x) i)
  | layer l f k ih => simp only [Tree.serve, shorten, ih]
theorem shorten_fix (t : Tree (Extract.regs S C V) (Q ⊕ Z) (Two A E) β) :
    shorten s (t.fixSide g) = (shorten s t).fixSide g := by
  induction t with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask y k ih => rcases y with y | z; exacts [congrArg (Tree.ask y) (funext ih), ih _]
  | act m op k ih => exact congrArg (Tree.act _ _) (funext fun i => Fin.cases (ih 0) (fun i => ih i) i)
  | layer l f k ih => simp only [Tree.fixSide, shorten, ih]
theorem after_after (r : Prog Q A κ) (f : κ → Prog Q A β) :
    (after r fun x => after (f x) .ret : Tree S Q A β) = after (r.bind f) .ret := by
  induction r with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
theorem serve_after (r : Prog Q A β) (x : σ) : ∃ r', (after r .ret : Tree S Q A β).serve h fin x = after r' .ret := by
  induction r generalizing x with
  | ret a => exact ⟨_, rfl⟩
  | draw μ f ih => choose r' e using ih; exact ⟨.draw μ fun b => r' b x, congrArg (Tree.draw μ) (funext fun b => e b x)⟩
  | ask y f ih =>
    choose r' e using ih
    exact ⟨_, (congrArg (after (h y x)) (funext fun r => e r.1 r.2)).trans (after_after _ _)⟩
theorem fix_after (r : Prog (Q ⊕ Z) (Two A E) β) :
    (after r .ret : Tree S _ _ β).fixSide g = after (fixSide g r) .ret := by
  induction r with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask y f ih => rcases y with y | z; exacts [congrArg (Tree.ask y) (funext ih), ih _]
theorem costs_after (r : Prog Q A γ) {k : γ → Tree (dbRegs C V W K) Q A β} {φ w} (u : ∀ x, Costs (k x) φ w) :
    Costs (after r k) φ w := by
  induction r with
  | ret a => exact u a
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih => exact ih
theorem passes_after (r : Prog Q A γ) {k : γ → Tree S Q A β} {φ} (u : ∀ x, Passes (k x) φ) : Passes (after r k) φ := by
  induction r with
  | ret a => exact u a
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih => exact ih
theorem costs_serve {t : Tree (dbRegs C V W K) Q A β} {φ w} (u : Costs t φ w) (x : σ) : Costs (t.serve h fin x) φ w := by
  induction t generalizing φ w x with
  | ret a => exact costs_after _ fun _ => trivial
  | draw μ k ih => exact fun b hb => ih b (u b hb) x
  | ask y k ih => exact costs_after _ fun r => ih r.1 (u r.1) r.2
  | act m op k ih =>
    refine u.imp (fun u o => ?_) fun ⟨a, b, le, pr, u⟩ => ⟨a, b, le, pr, fun o => ih o (u o) x⟩
    obtain ⟨D, r, e, e'⟩ := u o
    obtain ⟨r', e''⟩ := serve_after (S := dbRegs C V W K) h fin r x
    exact ⟨D, r', e, by rw [← e'', ← e']⟩
  | layer l f k ih => exact fun v => ih (u v) x
theorem passes_serve {t : Tree S Q A β} {φ} (u : Passes t φ) (x : σ) : Passes (t.serve h fin x) φ := by
  induction t generalizing φ x with
  | ret a => exact passes_after _ fun _ => trivial
  | draw μ k ih => exact fun b hb => ih b (u b hb) x
  | ask y k ih => exact passes_after _ fun r => ih r.1 (u r.1) r.2
  | act m op k ih => exact ⟨u.1, fun o => ih o (u.2 o) x⟩
  | layer l f k ih => exact fun v => ih (u v) x
theorem costs_fix {t : Tree (dbRegs C V W K) (Q ⊕ Z) (Two A E) β} {φ w} (u : Costs t φ w) : Costs (t.fixSide g) φ w := by
  induction t generalizing φ w with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (u b hb)
  | ask y k ih => rcases y with y | z; exacts [fun r => ih r (u r), ih _ (u _)]
  | act m op k ih =>
    refine u.imp (fun u o => ?_) fun ⟨a, b, le, pr, u⟩ => ⟨a, b, le, pr, fun o => ih o (u o)⟩
    obtain ⟨D, r, e, e'⟩ := u o
    exact ⟨D, fixSide g r, e, by rw [← fix_after, ← e']⟩
  | layer l f k ih => exact fun v => ih (u v)
theorem passes_fix {t : Tree S (Q ⊕ Z) (Two A E) β} {φ} (u : Passes t φ) : Passes (t.fixSide g) φ := by
  induction t generalizing φ with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (u b hb)
  | ask y k ih => rcases y with y | z; exacts [fun r => ih r (u r), ih _ (u _)]
  | act m op k ih => exact ⟨u.1, fun o => ih o (u.2 o)⟩
  | layer l f k ih => exact fun v => ih (u v)
end Keeps
theorem keeps : Keeps C V W K := by
  refine fun s w φ I Q β A => ⟨fun t J G γ RG c ht j => ?_, fun Z κ E t ω tab ht i => ?_⟩
  · choose B e cost pass using ht
    refine ⟨after (c.first j) fun y => (B y.1).serve c.host c.last y.2, ?_,
      costs_after _ fun y => costs_serve _ _ (cost y.1) _, passes_after _ fun y => passes_serve _ _ (pass y.1) _⟩
    simp only [shorten_after, shorten_serve, ← e]; rfl
  · obtain ⟨B, e, cost, pass⟩ := ht i
    refine ⟨.draw ω fun k => B.fixSide (tab k), ?_, fun k _ => costs_fix _ cost, fun k _ => passes_fix _ pass⟩
    simp only [shorten, shorten_fix, ← e]; rfl
end Aggregate.Quantum.Steps
