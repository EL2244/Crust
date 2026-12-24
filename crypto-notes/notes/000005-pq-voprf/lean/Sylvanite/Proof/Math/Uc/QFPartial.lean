import Sylvanite.Proof.Math.Uc.QFLeftDefs
/-! Compressing two oracles is compressing the left one and averaging over the right one. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {K Y : Type} {R : K → Type} {R₂ : Y → Type} {M : Reg (K ⊕ Y)} {α β : Type}
  [DecidableEq K] [DecidableEq Y] [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)]
  [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)]

namespace Partial

/-! ### Vectors with empty right registers -/

abbrev inD (k : M.left.D) : M.D := ⟨.inl k.1, Finset.mem_toLeft.1 k.2⟩
def dl (db : Db (SumR R R₂) M) : Db R M.left := fun k => db (inD k)
def Empty (db : Db (SumR R R₂) M) : Prop := ∀ y h, db ⟨.inr y, h⟩ = none

theorem inD_inj : Injective (inD (M := M)) := fun _ _ h =>
  Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))

theorem dl_update (db : Db (SumR R R₂) M) (k o) :
    dl (update db (inD k) o) = update (dl db) k o := by
  funext k'
  by_cases e : k' = k
  · subst e; exact (update_self ..).trans (update_self (f := dl db) ..).symm
  · exact (update_of_ne (inD_inj.ne e) ..).trans (update_of_ne (f := dl db) e ..).symm

theorem empty_update (db : Db (SumR R R₂) M) (k o) : Empty (update db (inD k) o) ↔ Empty db :=
  forall₂_congr fun y h => by rw [update_of_ne (by simp [inD])]

open Classical in
noncomputable def J (φ : Vec (Bas R M.left)) : Vec (Bas (SumR R R₂) M) := fun b =>
  if Empty b.2 then φ (b.1, dl b.2) else 0

variable {φ : Vec (Bas R M.left)} {b : Bas (SumR R R₂) M}

theorem J_pos (h : Empty b.2) : J φ b = φ (b.1, dl b.2) := if_pos h
theorem J_neg (h : ¬ Empty b.2) : J φ b = 0 := if_neg h

theorem J_put (k o) (h : Empty b.2) : J φ (put b (inD k) o) = φ (put (b.1, dl b.2) k o) := by
  exact (J_pos (b := put b (inD k) o) ((empty_update ..).2 h)).trans
    (congrArg (fun d => φ (b.1, d)) (dl_update ..))

theorem J_put_neg (k o) (h : ¬ Empty b.2) : J φ (put b (inD k) o) = 0 :=
  J_neg fun e => h ((empty_update ..).1 e)

theorem swap_J (k) : swap (inD k) (J (R₂ := R₂) φ) = J (swap k φ) := by
  funext b
  by_cases h : Empty b.2
  · rw [swap_apply, J_pos h, J_pos h, swap_apply]
    simp only [J_put _ _ h]
    have : ∀ o : Option (R k.1), vec (R := SumR R R₂) (inD k).1 o = vec k.1 o := by
      rintro (_ | _) <;> rfl
    exact congrArg _ (congrArg₂ _ (this _) (Finset.sum_congr rfl fun o _ => congrArg (· * _) (this o)))
  · rw [swap_apply, J_neg h, J_neg h]; simp [J_put_neg _ _ h]

theorem take_J (k r) : take (inD k) r (J (R₂ := R₂) φ) = J (take k r φ) := by
  funext b
  by_cases h : Empty b.2
  · rw [take_apply, J_pos h, J_put _ _ h]; rfl
  · rw [take_apply, J_neg h, J_put_neg _ _ h, ite_self]

theorem onW_J (A) : onW A (J (R₂ := R₂) φ) = J (onW (M := M.left) A φ) := by
  funext b
  by_cases h : Empty b.2 <;> simp [J, onW, h]

theorem J_right (y h) (b : Bas (SumR R R₂) M) (hb : b.2 ⟨.inr y, h⟩ ≠ none) : J φ b = 0 :=
  J_neg fun e => hb (e y h)

def ext (db : Db R M.left) : Db (SumR R R₂) M
  | ⟨.inl k, h⟩ => db ⟨k, Finset.mem_toLeft.2 h⟩
  | ⟨.inr _, _⟩ => none

theorem ext_dl {db : Db (SumR R R₂) M} (h : Empty db) : ext (dl db) = db := by
  funext ⟨x, hx⟩; cases x
  exacts [rfl, (h _ _).symm]

theorem nsq_J : nsq (J (R₂ := R₂) φ) = nsq φ := by
  classical
  symm
  refine Finset.sum_of_injOn (fun b => (b.1, ext b.2)) (fun a _ a' _ e => ?_) (by simp)
    (fun b _ hb => ?_) fun b _ => ?_
  · exact congrArg (fun p : Bas (SumR R R₂) M => ((p.1, dl p.2) : Bas R M.left)) e
  · rw [J_neg fun e => hb ⟨(b.1, dl b.2), by simp, by simp [ext_dl e]⟩]; simp
  · rw [J_pos fun _ _ => rfl]; rfl

theorem J_start : J (start R M.left) = start (SumR R R₂) M := by
  classical
  funext b
  by_cases h : Empty b.2
  · rw [J_pos h]
    have : (dl b.2 = fun _ => none) ↔ b.2 = fun _ => none := by
      refine ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
      rw [← ext_dl h, e]
      funext ⟨x, _⟩; cases x <;> rfl
    simp only [start, this]
  · rw [J_neg h]; exact (if_neg fun e => h (by rw [e]; exact fun _ _ => rfl)).symm

/-- The table `L` holds `L₁` and `L₂`. -/
structure Jn (L : Log (K ⊕ Y) (SumR R R₂)) (L₁ : Log K R) (L₂ : Log Y R₂) : Prop where
  l : ∀ k, L.get (.inl k) = L₁.get k
  r : ∀ y, L.get (.inr y) = L₂.get y

variable {L : Log (K ⊕ Y) (SumR R R₂)} {L₁ : Log K R} {L₂ : Log Y R₂}

theorem Jn.consL (h : Jn L L₁ L₂) (k r) : Jn (⟨.inl k, r⟩ :: L) (⟨k, r⟩ :: L₁) L₂ :=
  ⟨fun k' => by
    by_cases e : k' = k
    · subst e; exact (Log.get_cons_self ..).trans (Log.get_cons_self (R := R) k' r L₁).symm
    · rw [Log.get_cons_ne (by simpa using e), Log.get_cons_ne e, h.l],
   fun y => by rw [Log.get_cons_ne (by simp), h.r]⟩

theorem Jn.consR (h : Jn L L₁ L₂) (y r) : Jn (⟨.inr y, r⟩ :: L) L₁ (⟨y, r⟩ :: L₂) :=
  ⟨fun y => by rw [Log.get_cons_ne (by simp), h.l], fun k' => by
    by_cases e : k' = y
    · subst e; exact (Log.get_cons_self ..).trans (Log.get_cons_self (R := R₂) k' r L₂).symm
    · rw [Log.get_cons_ne (by simpa using e), Log.get_cons_ne e, h.r]⟩

theorem Jn.view (h : Jn L L₁ L₂) (db : Db (SumR R R₂) M) :
    Part.left (view L db) = view L₁ (dl db) := by
  funext k
  simp only [Part.left, Quantum.view, h.l]
  congr 1
  by_cases e : Sum.inl k ∈ M.D
  · rw [dif_pos e, dif_pos (show k ∈ M.left.D from Finset.mem_toLeft.2 e)]; rfl
  · rw [dif_neg e, dif_neg (show k ∉ M.left.D from fun e' => e (Finset.mem_toLeft.1 e'))]

theorem Jn.proj (h : Jn L L₁ L₂) (p : Part R → Prop) :
    proj (fun b => p (Part.left (Quantum.view L b.2))) (J (R₂ := R₂) φ) =
      J (Quantum.proj (fun b => p (Quantum.view L₁ b.2)) φ) := by
  classical
  funext b
  by_cases e : Empty b.2
  · rw [proj_apply, J_pos e, J_pos e, proj_apply, h.view]
  · rw [proj_apply, J_neg e, J_neg e, ite_self]

theorem Jn.cquery (h : Jn L L₁ L₂) {q : Query (SumR R R₂) M} {H : ∀ y, R₂ y}
    (hq : ∀ w y, q.at' w = some (.inr y) → L₂.get y = some (H y)) (φ : Vec (Bas R M.left)) :
    cquery L q (J φ) = J (Quantum.cquery L₁ (q.left H) φ) := by
  have s : ∀ φ, swapAt L q (J φ) = J (swapAt L₁ (q.left H) φ) := fun φ => by
    funext b
    cases e : target L₁ (q.left H) b.1 with
    | some k =>
      have e' := target_eq_some.1 e
      have : target L q b.1 = some (inD k) := target_eq_some.2 ⟨by
        have := e'.1
        simp only [Query.left] at this
        rcases e₀ : q.at' b.1 with _ | c | c <;> simp [e₀] at this
        simp [this], (h.l _).trans e'.2⟩
      rw [swapAt_of_some this, swap_J]
      by_cases hb : Empty b.2
      · rw [J_pos hb, J_pos hb]; exact (swapAt_of_some (M := M.left) (b := (b.1, dl b.2)) e _).symm
      · rw [J_neg hb, J_neg hb]
    | none =>
      have : target L q b.1 = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨x, hx⟩ e' => by
        obtain ⟨e₁, e₂⟩ := target_eq_some.1 e'
        cases x with
        | inl k =>
          have : target L₁ (q.left H) b.1 = some ⟨k, Finset.mem_toLeft.2 hx⟩ :=
            target_eq_some.2 ⟨by simp [Query.left, e₁], (h.l _).symm.trans e₂⟩
          cases e.symm.trans this
        | inr y => cases (hq _ _ e₁).symm.trans ((h.r _).symm.trans e₂)
      rw [swapAt_of_none this]
      by_cases hb : Empty b.2
      · rw [J_pos hb, J_pos hb]; exact (swapAt_of_none (M := M.left) (b := (b.1, dl b.2)) e _).symm
      · rw [J_neg hb, J_neg hb]
  have c : ∀ φ, ctrl L q (J φ) = J (ctrl L₁ (q.left H) φ) := fun φ => by
    funext b
    by_cases hb : Empty b.2
    · rw [ctrl_apply, J_pos hb, J_pos (b := (src L q b, b.2)) hb, ctrl_apply]
      congr 2
      refine q.reads_symm fun c e => ?_
      cases c with
      | inl k => exact congrArg (fun p : Part R => p.total k) (h.view b.2)
      | inr y => simp [Part.total, view_of_get ((h.r y).trans (hq _ _ e)), joinH]
    · rw [ctrl_apply, J_neg hb, J_neg (b := (src L q b, b.2)) hb]
  rw [cquery_eq, cquery_eq, s, c, s]

/-! ### The flat game -/

variable {g : α → ℝ≥0∞} {ψ : Vec (Bas (SumR R R₂) M)}

noncomputable def F (c : LG R R₂ M β α) (g : α → ℝ≥0∞) (L : Log (K ⊕ Y) (SumR R R₂))
    (ψ : Vec (Bas (SumR R R₂) M)) : ℝ≥0∞ :=
  wp ((c.subst flatL).sim coX L) (out fun o => g o.1) ψ

theorem F_query (x k) : F (.query x k : LG R R₂ M β α) g L ψ =
    wp ((flatL x).sim coX L) (fun o φ => F (k o.1) g o.2 φ) ψ := wp_sim_bind ..

theorem wp_askX {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {M : Reg Q} (x : CX R M β) (L f ψ) : wp ((askX x).sim coX L) f ψ = wp (coX x L) f ψ := by
  rw [askX, Comp.sim_ask]

theorem F_act (I k) : F (.query (.inl (.inl (.inl (.act I)))) k : LG R R₂ M β α) g L ψ =
    ∑ j : Fin I.n, F (k j) g L (onW (I.K j) ψ) := (F_query ..).trans (wp_askX ..)

theorem F_cquery (q k) : F (.query (.inl (.inl (.inl (.query q)))) k : LG R R₂ M β α) g L ψ =
    F (k ()) g L (cquery L q ψ) := (F_query ..).trans ((wp_askX ..).trans (wp_co_query ..))

theorem F_askL (q k) : F (.query (.inl (.inl (.inr (.ask q)))) k : LG R R₂ M β α) g L ψ =
    wp (cread (.inl q) L) (fun o φ => F (k o.1) g o.2 φ) ψ := (F_query ..).trans (wp_askX ..)

theorem F_prog (q r k) : F (.query (.inl (.inl (.inr (.prog q r)))) k : LG R R₂ M β α) g L ψ =
    F (k ()) g (⟨.inl q, r⟩ :: L) ψ := (F_query ..).trans (wp_askX ..)

open Classical in
theorem F_meas (e k) : F (.query (.inl (.inr e)) k : LG R R₂ M β α) g L ψ =
    ∑ i ∈ Finset.univ.image fun db : Db (SumR R R₂) M => e (Part.left (view L db)),
      F (k i) g L (proj (fun b => e (Part.left (view L b.2)) = i) ψ) :=
  (F_query ..).trans ((wp_askX ..).trans ((wp_map ..).trans (wp_cmeas ..)))

theorem F_askR (y k) : F (.query (.inr y) k : LG R R₂ M β α) g L ψ =
    wp (cread (.inr y) L) (fun o φ => F (k o.1) g o.2 φ) ψ := (F_query ..).trans (wp_askX ..)

theorem F_same {L'} (c : LG R R₂ M β α) (h : L.Same L') : F c g L ψ = F c g L' ψ :=
  wp_coX_same (fun _ _ _ _ => rfl) _ h ψ

theorem F_smul (c : LG R R₂ M β α) (a : ℂ) : F c g L (a • ψ) = ‖a‖ₑ ^ 2 * F c g L ψ := by
  unfold F
  generalize (c.subst flatL).sim coX L = m
  induction m generalizing ψ with
  | pure o => simp [wp, out, nsq, Finset.mul_sum, mul_pow, mul_left_comm]
  | query i k ih => simp only [wp, map_smul, ih, Finset.mul_sum]
  | sample p k ih => simp only [wp, ih, ← ENNReal.tsum_mul_left, mul_left_comm]

theorem F_cread {q} (h : L.get q = none) (k : SumR R R₂ q → LG R R₂ M β α) :
    wp (cread q L) (fun o φ => F (k o.1) g o.2 φ) ψ =
      ∑ r, F (k r) g (⟨q, r⟩ :: L) (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · rw [wp_cread_in ⟨q, hq⟩ h]; simp only [rd_in ⟨q, hq⟩]
  · rw [wp_cread_out hq h, ex_unif_eq]; simp only [rd_out hq, F_smul]

theorem left_update (L : Log (K ⊕ Y) (SumR R R₂)) (db : Db (SumR R R₂) M) (y h o) :
    Part.left (view L (update db ⟨.inr y, h⟩ o)) = Part.left (view L db) :=
  funext fun _ => view_update_ne (by simp) ..

theorem left_cons (L : Log (K ⊕ Y) (SumR R R₂)) (db : Db (SumR R R₂) M) (y r) :
    Part.left (view (⟨.inr y, r⟩ :: L) db) = Part.left (view L db) :=
  funext fun _ => view_cons_ne (by simp) ..

theorem rd_proj (y r) (p : Part R → Prop) :
    rd (.inr y) r (proj (fun b => p (Part.left (view L b.2))) ψ) =
      proj (fun b => p (Part.left (view L b.2))) (rd (.inr y) r ψ) := by
  classical
  by_cases hq : Sum.inr y ∈ M.D
  · rw [rd_in ⟨_, hq⟩, rd_in ⟨_, hq⟩, swap_proj _ fun b o => by simp only [left_update]]
    funext b
    simp only [take_apply, proj_apply, put, left_update]
    split_ifs <;> rfl
  · simp only [rd_out hq, map_smul]

theorem F_rd {y} (c : LG R R₂ M β α) (hL : L.get (.inr y) = none) (h : ValidQ (.inr y) ψ) :
    ∑ r, F c g (⟨.inr y, r⟩ :: L) (rd (.inr y) r ψ) = F c g L ψ := by
  classical
  induction c generalizing L ψ with
  | pure a => exact (Finset.mul_sum ..).symm.trans (congrArg (g a * ·) h.nsq)
  | sample p k ih =>
    show ∑ r, Ex p (fun b => F (k b) g _ _) = Ex p fun b => F (k b) g L ψ
    simp only [Ex, ← ih _ hL h, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | query x k ih =>
    have rdq : ∀ q' (k : SumR R R₂ q' → LG R R₂ M β α), (∀ r {L : Log (K ⊕ Y) (SumR R R₂)} {ψ}, L.get (.inr y) = none →
        ValidQ (.inr y) ψ → ∑ r', F (k r) g (⟨.inr y, r'⟩ :: L) (rd (.inr y) r' ψ) = F (k r) g L ψ) →
        ∑ r, wp (cread q' (⟨.inr y, r⟩ :: L)) (fun o φ => F (k o.1) g o.2 φ) (rd (.inr y) r ψ) =
          wp (cread q' L) (fun o φ => F (k o.1) g o.2 φ) ψ := fun q' k ih => by
      by_cases ne : q' = .inr y
      · subst ne
        rw [F_cread hL]
        exact Finset.sum_congr rfl fun r _ => by rw [cread_of_some (Log.get_cons_self ..)]; rfl
      have eg : ∀ r, Log.get (⟨.inr y, r⟩ :: L) q' = L.get q' := fun r => Log.get_cons_ne ne ..
      cases e : L.get q' with
      | some r' => simp only [cread_of_some e, cread_of_some ((eg _).trans e)]; exact ih r' hL h
      | none =>
        simp only [F_cread e, F_cread ((eg _).trans e), rd_rd ne]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [← ih r' ((Log.get_cons_ne (Ne.symm ne) ..).trans hL) (h.rd ne r')]
        exact Finset.sum_congr rfl fun r _ => F_same _ (Log.same_swap ne _ _ _)
    rcases x with (((I | qy) | (q' | ⟨q', r'⟩)) | e) | y'
    · simp only [F_act, ← rd_onW]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih j hL fun hq => (h hq).onW _
    · simp only [F_cquery, ← rd_cquery hL]
      exact ih _ hL fun hq => (h hq).cquery _ _
    · simp only [F_askL]; exact rdq (.inl q') k ih
    · simp only [F_prog]
      rw [← ih () ((Log.get_cons_ne (by simp) ..).trans hL) h]
      exact Finset.sum_congr rfl fun r _ => F_same _ (Log.same_swap (by simp) _ _ _)
    · simp only [F_meas, left_cons]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← rd_proj y _ (e · = i)]
      refine ih i hL fun hq b hb => ?_
      rw [swap_proj _ fun b o => by simp only [left_update], proj_apply, h hq b hb, ite_self]
    · simp only [F_askR]; exact rdq (.inr y') k ih

theorem valid_J (y) : ValidQ (.inr y) (J (R₂ := R₂) φ) := fun h => validAt_empty (J_right y h)

theorem ro_cread (h : Jn L L₁ L₂) (y) (k : R₂ y → LG R R₂ M β α) {G : R₂ y × Log Y R₂ → ℝ≥0∞}
    (hG : ∀ o ∈ (ro (unif R₂) y L₂).support, ∀ L', Jn L' L₁ o.2 → G o = F (k o.1) g L' (J φ)) :
    Ex (ro (unif R₂) y L₂) G = wp (cread (.inr y) L) (fun o ψ => F (k o.1) g o.2 ψ) (J φ) := by
  cases e : L₂.get y with
  | some r =>
    rw [ro_of_some _ e] at hG ⊢
    rw [cread_of_some ((h.r y).trans e), ex_pure]; exact hG _ (by simp) _ h
  | none =>
    rw [ro_of_none _ e] at hG ⊢
    rw [ex_map, F_cread (q := .inr y) ((h.r y).trans e), ex_unif_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hG _ (by simp [unif]) _ (h.consR y r)]
    by_cases hq : Sum.inr y ∈ M.D
    · rw [rd_in ⟨_, hq⟩, take_swap_empty (J_right y hq), F_smul, enorm_neg]; rfl
    · rw [rd_out hq, F_smul]; rfl

theorem F_read (y) (c : LG R R₂ M β α) :
    wp (cread (.inr y) L) (fun o ψ => F c g o.2 ψ) (J φ) = F c g L (J φ) := by
  cases e : L.get (.inr y) with
  | some r => rw [cread_of_some e]; rfl
  | none => exact (F_cread e fun _ => c).trans (F_rd c e (valid_J y))

theorem readAll_F (c : LG R R₂ M β α) (l : List Y) (h : Jn L L₁ L₂)
    {G : (∀ y, R₂ y) × Log Y R₂ → ℝ≥0∞}
    (hG : ∀ H L₂' L', Jn L' L₁ L₂' → L₂.Le L₂' → (∀ x ∈ l, L₂'.get x = some (H x)) →
      G (H, L₂') = F c g L' (J φ)) :
    Ex ((readAll Comp.ask l).run (ro (unif R₂)) L₂) G = F c g L (J φ) := by
  induction l generalizing L L₂ G with
  | nil => exact (ex_pure ..).trans (hG _ _ _ h (.refl _) nofun)
  | cons q l ih =>
    rw [← F_read q c]
    simp only [readAll, Comp.run_bind, Comp.run_ask, ex_bind]
    refine ro_cread h q (fun _ => c) fun o ho L' hL' => ?_
    refine ih hL' fun H L₂' L'' h₀ h₁ h₂ => ?_
    refine (ex_pure ..).trans <| hG _ _ _ h₀ ((ro_le _ ho).trans h₁) fun x hx => ?_
    by_cases e : x = q
    · subst e; rw [update_self]; exact h₁ _ _ (ro_get _ ho)
    · rw [update_of_ne e]; exact h₂ x ((List.mem_cons.1 hx).resolve_left e)

theorem lazy_eq (c : LG R R₂ M β α) (h : Jn L L₁ L₂) (φ : Vec (Bas R M.left)) :
    wp (c.sim (coY₁ Comp.ask (ro (unif R₂))) (L₁, L₂)) (out fun o => g o.1) φ = F c g L (J φ) := by
  classical
  induction c generalizing L L₁ L₂ φ with
  | pure a => exact congrArg (g a * ·) nsq_J.symm
  | sample p k ih => exact ex_congr _ fun b _ => ih b h φ
  | query x k ih =>
    rw [wp_sim_query]
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | e) | y
    · rw [F_act, coY₁, wp_map, wp_co_act]
      exact Finset.sum_congr rfl fun j _ => by rw [onW_J]; exact ih j h _
    · rw [coY₁, wp_map, Mixed.co]
      split_ifs with hr
      · rw [wp_map, wp_apply, F_cquery, h.cquery (H := fun _ => Classical.arbitrary _) fun w y e => by
          simpa [Mixed.ofSum, e] using hr w]
        exact ih () h _
      · rw [wp_sample]
        refine readAll_F _ _ h fun H L₂' L' h' _ hH => ?_
        rw [wp_map, wp_apply, F_cquery, h'.cquery (H := H) fun w y e =>
          hH y (by simpa using q.dom w _ e)]
        exact ih () h' _
    · rw [F_askL, coY₁, wp_map, wp_co_ask]
      cases e : L₁.get q with
      | some r => rw [cread_of_some e, cread_of_some ((h.l q).trans e)]; exact ih r h φ
      | none =>
        by_cases hq : q ∈ M.left.D
        · rw [wp_cread_in ⟨q, hq⟩ e]
          refine .trans ?_ (wp_cread_in (inD ⟨q, hq⟩) ((h.l q).trans e) _).symm
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [swap_J, take_J]; exact ih r (h.consL q r) _
        · rw [wp_cread_out hq e]
          refine .trans ?_ (wp_cread_out (q := Sum.inl q) (fun e => hq (Finset.mem_toLeft.2 e))
            ((h.l q).trans e) _).symm
          exact ex_congr _ fun r _ => ih r (h.consL q r) _
    · rw [F_prog, coY₁, wp_map, wp_co_prog]; exact ih () (h.consL q r) φ
    · rw [F_meas, coY₁, wp_map, wp_cmeas]
      refine Finset.sum_congr ?_ fun i _ => ?_
      · ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, h.view]
        exact ⟨fun ⟨db, e⟩ => ⟨ext db, e⟩, fun ⟨db, e⟩ => ⟨dl db, e⟩⟩
      · rw [h.proj (e · = i)]; exact ih i h _
    · rw [F_askR, coY₁, wp_map, wp_coin]
      exact ro_cread h y k fun o _ L' hL' => ih o.1 hL' φ

theorem at_eq (c : LG R R₂ M β α) (H : ∀ y, R₂ y) (L₁ φ) (f : α → ℝ≥0∞) :
    wp (c.sim (coY₁ Comp.ask fun y (u : Unit) => PMF.pure (H y, u)) (L₁, ())) (out fun o => f o.1) φ =
      wp ((c.subst (fixL H)).sim coX L₁) (out fun o => f o.1) φ := by
  classical
  induction c generalizing L₁ φ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L₁ φ
  | query x k ih =>
    rw [wp_sim_query]
    refine .trans ?_ (wp_sim_bind ..).symm
    simp only [← ih]
    rcases x with (((I | q) | x) | e) | y
    · rw [fixL, wp_askX, coY₁, wp_map]; rfl
    · rw [fixL, wp_askX, coY₁, wp_map, Mixed.co]
      refine .trans ?_ (wp_co_query ..).symm
      have hq : ∀ H', (∀ c ∈ M.D.toRight, H' c = H c) ∨ (∀ w, (Mixed.ofSum q).rgt w = none) →
          q.left H' = q.left H := fun H' h => by
        have : (q.left H').σ = (q.left H).σ := funext fun G => Equiv.ext fun w =>
          (Mixed.ofSum q).reads G _ _ w fun c e =>
            h.elim (fun h => h c ((Mixed.ofSum q).dom w c e)) fun h => by simp [h w] at e
        simp only [Query.left] at this ⊢
        congr
      split_ifs with hr
      · rw [wp_map, wp_apply]
        exact congrArg (fun q => wp _ _ (cquery L₁ q φ)) (hq _ (.inr hr))
      · obtain ⟨H', e, hH⟩ := run_readAll (hash := Comp.ask)
          (h := fun y (u : Unit) => PMF.pure (H y, u)) (s := ()) (H := H) (fun _ => Comp.run_ask ..)
          M.D.toRight.toList
        rw [wp_sample, e, ex_pure, wp_map, wp_apply]
        exact congrArg (fun q => wp _ _ (cquery L₁ q φ))
          (hq _ (.inl fun c hc => hH c (Finset.mem_toList.2 hc)))
    · rw [fixL, wp_askX, coY₁, wp_map]; rfl
    · rw [fixL, wp_askX, coY₁, wp_map, coX, wp_map]
    · rw [coY₁, wp_map, wp_coin, ex_pure]; rfl

/-- The compiled program. -/
noncomputable def prog (c : LG R R₂ M β α) : Comp Y R₂ (Option α) :=
  Option.map Prod.fst <$> den Comp.ask (alg₁ c []).run

theorem ex_prog {τ : Type} (c : LG R R₂ M β α) (h : ∀ y, τ → PMF (R₂ y × τ)) (t) :
    Ex ((prog c).run h t) (fun o => o.1.elim 0 g) =
      wp (c.sim (coY₁ Comp.ask h) ([], t)) (out fun o => g o.1) (start R M.left) := by
  rw [← ex_alg₁, prog, Comp.run_map, ex_map]
  exact ex_congr _ fun o _ => by rcases o with ⟨_ | _, _⟩ <;> rfl

theorem eval_prog (c : LG R R₂ M β α) (g : α → ℝ≥0∞) (H) :
    valAt c g H = Ex ((prog c).eval H) fun o => o.elim 0 g := by
  rw [valAt, ← at_eq, ← ex_prog]
  generalize prog c = C
  induction C with
  | pure a => simp [ex_pure]
  | query q k ih => simp [ih]
  | sample p k ih => simp [ex_bind, ih]

end Partial
open Partial

/-- The value is that of a program over the right oracle. -/
theorem valAt_prog (c : LG R R₂ M β α) : ∃ C : Comp Y R₂ (Option α), ∀ (g : α → ℝ≥0∞) H,
    valAt c g H = Ex (C.eval H) fun o => o.elim 0 g := ⟨prog c, eval_prog c⟩

/-- Compressing both oracles is compressing the left one and averaging over the right one. -/
theorem mean_valAt (c : LG R R₂ M β α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (valAt c g) (valFlat c g) := by
  have := mean_out (prog c) (g := fun o => o.elim 0 g) (by rintro (_ | a) <;> simp [hg]) []
  rw [Sylvanite.out, ex_map, ex_prog, lazy_eq (L := []) c ⟨fun _ => rfl, fun _ => rfl⟩, J_start] at this
  exact this.congr fun H => by rw [Log.overlay_nil, eval_prog]

end Sylvanite.Quantum
