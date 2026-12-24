import Model.S2.Draw2
namespace E2E.S2.Dr
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2 E2E.SB.D
variable {K : Kem1} {R : OReg K} {α β : Type} {s s' : ISt K} {g g' : D.Gh K} {k k' : D.KS K} {F F' : D.RS K → Rat} {N : Rat}
attribute [local irreducible] lazy unifT

theorem U_add (F F' : D.RS K → Rat) : D.U s g k (fun r => F r + F' r) = D.U s g k F + D.U s g k F' := by
  unfold D.U; rw [← E_add]
  refine E_congr _ fun G => ?_
  unfold D.Vg; split
  · rfl
  · exact (Rat.add_zero 0).symm
theorem U_smul (a : Rat) (F : D.RS K → Rat) : D.U s g k (fun r => a * F r) = a * D.U s g k F := by
  unfold D.U; rw [← E_mul_left]
  refine E_congr _ fun G => ?_
  unfold D.Vg; split
  · rfl
  · exact (Rat.mul_zero a).symm
theorem U_lsum {ι : Type} (l : List ι) (F : ι → D.RS K → Rat) :
    D.U s g k (fun r => Skel.lsum l fun i => F i r) = Skel.lsum l fun i => D.U s g k (F i) := by
  unfold D.U; rw [← E_lsum]
  refine E_congr _ fun G => ?_
  unfold D.Vg; split
  · rfl
  · exact (Skel.lsum_zero l).symm
theorem U_E {ι : Type} (d : Dist ι) (F : ι → D.RS K → Rat) : D.U s g k (fun r => d.E fun i => F i r) = d.E fun i => D.U s g k (F i) := by
  unfold D.U; rw [E_comm d]
  refine E_congr _ fun G => ?_
  unfold D.Vg; split
  · rfl
  · exact (E_zero d).symm
structure FnN (N : Rat) (F : D.RS K → Rat) : Prop where
  resp : ∀ r r' k, D.Same r r' → F (r, k) = F (r', k)
  nn : ∀ r, 0 ≤ F r
  le : ∀ r, F r ≤ N
theorem FnN.scale (hF : FnN N F) {S : Rat} (h0 : 0 < S) (hS : N ≤ S) : D.Fn fun r => S⁻¹ * F r :=
  have i := inv_nonneg' (Rat.le_of_lt h0)
  ⟨fun r r' k h => by show S⁻¹ * F (r, k) = S⁻¹ * F (r', k); rw [hF.resp r r' k h], fun r => Rat.mul_nonneg i (hF.nn r), fun r => by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (hF.le r) hS) i
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt h0)] at this⟩
theorem unscale {S a b x : Rat} (h0 : 0 < S) (h : S⁻¹ * a ≤ S⁻¹ * b + x) : a ≤ b + x * S := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h0)
  have e := Rat.mul_inv_cancel S (Rat.ne_of_gt h0)
  have e1 : S * (S⁻¹ * a) = a := by rw [← Rat.mul_assoc, e, Rat.one_mul]
  have e2 : S * (S⁻¹ * b + x) = b + x * S := by rw [Rat.mul_add, ← Rat.mul_assoc, e, Rat.one_mul, Rat.mul_comm]
  rwa [e1, e2] at h1
theorem U_nn (h : ∀ r, 0 ≤ F r) : 0 ≤ D.U s g k F := E_nonneg _ fun _ => D.Vg_nonneg h
theorem pos_or (h : 0 ≤ N) : N = 0 ∨ 0 < N := (Rat.le_iff_lt_or_eq.1 h).symm.imp Eq.symm id
theorem U_probeN (H : D.Inv s g) (hF : FnN N F) (c : Call K) : D.U s g k F ≤ D.U s (g.addK c) k F + s.names.length * ww * N := by
  rcases pos_or (Rat.le_trans (hF.nn ({}, k)) (hF.le _)) with e | e
  · subst e; rw [Rat.mul_zero, Rat.add_zero]
    exact Rat.le_trans (D.U_le_const Rat.le_refl fun _ _ r _ => hF.le r) (U_nn hF.nn)
  · have := D.U_probe (k := k) H (hF.scale e Rat.le_refl) c
    rw [U_smul, U_smul] at this; exact unscale e this
theorem look_addK {c : Call K} {G : D.GV K} {r : D.RS K} (hg : D.Good s (g.addK c) G) (hr : D.Rel s (g.addK c) k G r) :
    look r.1.ro c = look s.ro c := by
  cases c with
  | pub c => exact hr.pub c
  | key v c => exact hr.out v c fun n hn a e => hg.2 n hn a (e ▸ List.mem_cons_self)
theorem unscale0 (hN : 0 ≤ N) {a b : Rat} (h : (N + 1)⁻¹ * a ≤ (N + 1)⁻¹ * b) : a ≤ b := by
  have := unscale (S := N + 1) (x := 0) (by grind) (by rw [Rat.add_zero]; exact h)
  rwa [Rat.zero_mul, Rat.add_zero] at this
theorem U_write (hF : FnN N F) (c : Call K) (b : Big) :
    D.U s (g.addK c) k (fun r => F (putR r.1 ((c, b) :: r.1.ro), r.2)) ≤ D.U (putJ s ((c, b) :: s.ro)) (g.addK c) k F := by
  have hN := Rat.le_trans (hF.nn ({}, k)) (hF.le _)
  refine unscale0 hN ?_
  rw [← U_smul, ← U_smul]
  refine D.U_move (hF.scale (S := N + 1) (by grind) (by grind)) rfl fun G hg r hr => ⟨hg, (putR r.1 ((c, b) :: r.1.ro), r.2),
    ⟨hr.τ, fun c0 => ?_, fun n hn a c0 => ?_, fun v c0 h => ?_, hr.vals, hr.hedges, hr.cnt, hr.kem⟩, Rat.le_refl⟩
  · show look (_ :: r.1.ro) _ = look (_ :: s.ro) _
    rw [D.look_cons, D.look_cons, hr.pub]
  · show look (_ :: r.1.ro) _ = D.ent s _ G _
    rw [D.look_cons, if_neg fun e => hg.2 n hn a (by subst e; exact List.mem_cons_self), hr.sec n hn a]
  · show look (_ :: r.1.ro) _ = look (_ :: s.ro) _
    rw [D.look_cons, D.look_cons, hr.out v c0 h]
theorem inv_write (H : D.Inv s g) (c : Call K) (b : Big) : D.Inv (putJ s ((c, b) :: s.ro)) (g.addK c) :=
  have H' := H.addK c
  ⟨H'.sl, H'.der, H'.priv, H'.rev, fun v c0 b hm => by
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact List.mem_cons_self
    · exact H'.ks v c0 b e⟩
theorem U_give (hF : FnN N F) (v : Bytes) : D.U s g k (fun r => F (D.pushV r.1 v, r.2)) ≤ D.U (D.push s (.val v)) g k F := by
  have hN := Rat.le_trans (hF.nn ({}, k)) (hF.le _)
  refine unscale0 hN ?_
  rw [← U_smul, ← U_smul]
  exact D.U_old (.inl ⟨v, rfl⟩) (hF.scale (S := N + 1) (by grind) (by grind)) fun _ _ _ _ => Rat.le_refl
theorem U_diff (H : D.Inv s g) (x : Call K) :
    D.U s g k (fun r => if look r.1.ro x = look s.ro x then 0 else 1) ≤ s.names.length * ww := by
  cases x with
  | pub c =>
    refine D.U_le_const (D.cast_nn _ ww_nn) fun _ _ r hr => ?_
    rw [if_pos (by rw [hr.pub])]; exact D.cast_nn _ ww_nn
  | key v c =>
    refine Rat.le_trans (D.U_le (X := fun G => I (∃ n ∈ s.names, isTree n ∧ D.val G n = v)) (fun _ => I_nonneg _) fun G _ r hr => ?_)
      (P_exists (slots g.sl) s.names (fun n G => isTree n ∧ D.val G n = v) (w := ww) fun n hn => ?_)
    · by_cases b : ∃ n ∈ s.names, isTree n ∧ D.val G n = v
      · rw [I_pos b]; split <;> decide
      · rw [I_neg b, if_pos (by rw [hr.out v c fun n hn a e => b ⟨n, hn, a, e⟩])]; exact Rat.le_refl
    · by_cases a : isTree n
      · exact Rat.le_trans (P_mono _ fun _ h => h.2) (D.hit (H.sl n hn a) a (fun _ => v) fun _ _ => rfl)
      · rw [P_false _ fun _ h => a h.1]; exact ww_nn
def keyIs (x : Call K) (v : Bytes) : Prop := ∃ c, x = .key v c
theorem U_key (H : D.Inv s g) {a : Nat} (ha : a < s.names.length) (ht : isTree (s.name a)) (x : Call K) :
    D.U s g k (fun r => if keyIs x (r.1.val a) then 1 else 0) ≤ ww := by
  cases x with
  | pub c => exact D.U_le_const ww_nn fun _ _ r _ => by rw [if_neg fun ⟨_, e⟩ => by cases e]; exact ww_nn
  | key v c =>
    refine Rat.le_trans (D.U_le (X := fun G => I (D.val G (s.name a) = v)) (fun _ => I_nonneg _) fun G _ r hr => ?_)
      (D.hit (H.sl _ (D.name_mem ha) ht) ht (fun _ => v) fun _ _ => rfl)
    split
    · rename_i z; obtain ⟨c', e⟩ := z
      rw [I_pos ((hr.val_at a).symm.trans (Call.key.inj e).1.symm)]; exact Rat.le_refl
    · exact I_nonneg _

variable {γ : Call K → Big} {ok : Call K → Prop}
theorem EP_bd {Z : α → Tab K → Rat} {B : Rat} (hB : 0 ≤ B) (h : ∀ a t, 0 ≤ Z a t ∧ Z a t ≤ B) (P : OP K α) (t : Tab K) :
    0 ≤ EP γ ok Z P t ∧ EP γ ok Z P t ≤ B := by
  induction P generalizing t with
  | ret a => exact h a t
  | coin d f ih => exact ⟨E_nonneg _ fun b => (ih b t).1, E_le_const _ hB fun b _ => (ih b t).2⟩
  | ask c f ih =>
    simp only [EP]; split
    · exact ⟨Rat.le_refl, hB⟩
    · split <;> exact ih ..
def AllP (p : α → Prop) : OP K α → Prop
  | .ret a => p a
  | .ask _ f => ∀ b, AllP p (f b)
  | .coin _ f => ∀ b, AllP p (f b)
def Wt' {τ : Type} (C : (Call K → Big) → τ → R.V → Rat) : Prop := ∀ γ x v, 0 ≤ C γ x v ∧ C γ x v ≤ R.nrm v
theorem EP_zero {τ : Type} {C : α → (Call K → Big) → τ → R.V → Rat} (hC : ∀ o, Wt' (C o)) (φ : Tab K → τ) (P : OP K α) (t : Tab K) :
    EP γ ok (fun o t => C o γ (φ t) fun _ => 0) P t = 0 :=
  have := EP_bd (γ := γ) (ok := ok) (Z := fun o t => C o γ (φ t) fun _ => 0) Rat.le_refl
    (fun o t => ⟨(hC o ..).1, Rat.le_trans (hC o ..).2 (le_of_eq' Reg.nrm_zero)⟩) P t
  Rat.le_antisymm this.2 this.1
section
variable (zs : List (Call K)) (CR : α → (Call K → Big) → D.RS K → R.V → Rat) (CJ : α → (Call K → Big) → Tab K → R.V → Rat)
noncomputable def PR (P : OP K α) (Ψ : Fam R) (r : D.RS K) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun γ => EP γ (· ∈ zs) (fun o t => CR o γ (putR r.1 t, r.2) (Ψ γ)) P r.1.ro
noncomputable def PJ (P : OP K α) (Ψ : Fam R) (t : Tab K) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun γ => EP γ (· ∈ zs) (fun o t => CJ o γ t (Ψ γ)) P t
variable {zs CR CJ}
theorem PR_fn (hR : ∀ o, Wt' (CR o)) (rs : ∀ o γ r r' k v, D.Same r r' → CR o γ (r, k) v = CR o γ (r', k) v) (P : OP K α) (Ψ : Fam R) :
    FnN (Nf (univ Big) zs Ψ) (PR zs CR P Ψ) :=
  ⟨fun _ _ k h => E_congr _ fun γ => EP_congr (fun o _ _ ht => rs o γ _ _ k _ (same_put h ht)) P _ _ h.ro,
   fun _ => E_nonneg _ fun γ => (EP_bd (R.nrm_nonneg (Ψ γ)) (fun o _ => hR o ..) P _).1,
   fun _ => E_mono _ fun γ => (EP_bd (R.nrm_nonneg (Ψ γ)) (fun o _ => hR o ..) P _).2⟩
theorem PJ_nn (hJ : ∀ o, Wt' (CJ o)) (P : OP K α) (Ψ : Fam R) (t : Tab K) : 0 ≤ PJ zs CJ P Ψ t :=
  E_nonneg _ fun γ => (EP_bd (R.nrm_nonneg (Ψ γ)) (fun o _ => hJ o ..) P _).1
end
def bd (M X N D a C j : Rat) : Rat := M * (X + N * a + C * (D + j * N))
theorem bd_nn {M X N D a C j : Rat} (hM : 0 ≤ M) (hX : 0 ≤ X) (hN : 0 ≤ N) (hD : 0 ≤ D) (ha : 0 ≤ a) (hC : 0 ≤ C) (hj : 0 ≤ j) :
    0 ≤ bd M X N D a C j :=
  Rat.mul_nonneg hM (Rat.add_nonneg (Rat.add_nonneg hX (Rat.mul_nonneg hN ha)) (Rat.mul_nonneg hC (Rat.add_nonneg hD (Rat.mul_nonneg hj hN))))
theorem bd_sum {ι : Type} (l : List ι) (M a C j : Rat) (X N D : ι → Rat) : Skel.lsum l (fun i => bd M (X i) (N i) (D i) a C j) =
    bd M (Skel.lsum l X) (Skel.lsum l N) (Skel.lsum l D) a C j := by
  unfold bd; simp only [lsum_mul_left, lsum_add, lsum_mul_right]
theorem bd_E {ι : Type} (d : Dist ι) {M N D a C j : Rat} (X : ι → Rat) (hM : 0 ≤ M) (h : 0 ≤ N * a + C * (D + j * N)) :
    d.E (fun i => bd M (X i) N D a C j) ≤ bd M (d.E X) N D a C j := by
  unfold bd; rw [E_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ hM
  simp only [Rat.add_assoc]; exact SB.D.E_add_le d X h
theorem bd_mono {M X N D a C j M' X' N' D' a' C' j' x : Rat} (hM : 1 ≤ M) (hX : 0 ≤ X) (hN : 0 ≤ N) (hD : 0 ≤ D) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hj : 0 ≤ j) (hx : 0 ≤ x) (m : M ≤ M') (h : X + N * a + C * (D + j * N) + x ≤ X' + N' * a' + C' * (D' + j' * N')) :
    bd M X N D a C j + x ≤ bd M' X' N' D' a' C' j' := by
  have p := bd_nn zero_le_one' hX hN hD ha hC hj
  unfold bd at *
  rw [Rat.one_mul] at p
  generalize X + N * a + C * (D + j * N) = u at *
  generalize X' + N' * a' + C' * (D' + j' * N') = u' at *
  have a1 := Rat.mul_le_mul_of_nonneg_right hM hx
  have a2 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans zero_le_one' hM)
  have a3 := Rat.mul_le_mul_of_nonneg_right m (Rat.le_trans (Rat.add_nonneg p hx) h)
  grind

end E2E.S2.Dr
