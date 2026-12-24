import Model.S2.Draw3
namespace E2E.S2.Dr
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2 E2E.SB.D
variable {K : Kem1} {R : OReg K} {α : Type} {zs : List (Call K)}
attribute [local irreducible] lazy unifT D.U

theorem cast_succ {m : Nat} (h : 1 ≤ m) : (m : Rat) = ((m - 1 : Nat) : Rat) + 1 := by
  have : m = (m - 1) + 1 := by omega
  conv => lhs; rw [this, Rat.natCast_add]
  rfl
theorem arP {X SN SD N D' a w C j m : Rat} (s1 : SN ≤ N) (s2 : SD ≤ D' + 4 * 1 * N) (h1 : 0 ≤ a + m * w) (h2 : 0 ≤ j + 4 * m) (hC : 0 ≤ C) :
    X + SN * (a + m * w) + C * (SD + (j + 4 * m) * SN) + w * N ≤ X + N * (a + (m + 1) * w) + C * (D' + (j + 4 * (m + 1)) * N) := by
  have a1 := Rat.mul_le_mul_of_nonneg_right s1 h1
  have a2 := Rat.mul_le_mul_of_nonneg_left s1 h2
  have a3 := Rat.mul_le_mul_of_nonneg_left (show SD + (j + 4 * m) * SN ≤ D' + (j + 4 * (m + 1)) * N by grind) hC
  grind
theorem pub_le (hn : zs.Nodup) {CR : α → (Call K → Big) → D.RS K → R.V → Rat} {CJ : α → (Call K → Big) → Tab K → R.V → Rat}
    (hR : ∀ o, Wt' (CR o)) (rs : ∀ o γ r r' k v, D.Same r r' → CR o γ (r, k) v = CR o γ (r', k) v) (hJ : ∀ o, Wt' (CJ o))
    {nk cm n e cmax : Nat} {h : BH K} {s : ISt K} {k : D.KS K} {p : α → Prop} {M a C j : Rat} (hM : 1 ≤ M) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hj : 0 ≤ j) (hc : cmax ≤ n)
    (fin : ∀ o t g c (Ψ : Fam R), p o → D.Full nk cm h (putJ s t) g k c e → c ≤ cmax →
      D.U (putJ s t) g k (PR zs CR (.ret o) Ψ) ≤ bd M (PJ zs CJ (.ret o) Ψ t) (Nf (univ Big) zs Ψ) (Df (univ Big) zs Ψ) a C j)
    (P : OP K α) : ∀ (t : Tab K) g c (m : Nat) (Ψ : Fam R), AllP p P → Prog.Budget (fun _ => 1) P m → D.Full nk cm h (putJ s t) g k c e →
      c + m ≤ cmax → D.U (putJ s t) g k (PR zs CR P Ψ) ≤
        bd M (PJ zs CJ P Ψ t) (Nf (univ Big) zs Ψ) (Df (univ Big) zs Ψ) (a + m * (n * ww)) C (j + 4 * m) := by
  have M0 := Rat.le_trans zero_le_one' hM
  have w0 := D.cast_nn n ww_nn
  have z : ∀ m : Nat, 0 ≤ a + m * (n * ww) ∧ 0 ≤ j + 4 * (m : Rat) := fun m =>
    ⟨Rat.add_nonneg ha (D.cast_nn m w0), Rat.add_nonneg hj (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)⟩
  induction P with
  | ret o =>
    intro t g c m Ψ hp _ H hm
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    refine Rat.le_trans (fin o t g c Ψ hp H (by omega)) (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm)
      (bd_mono hM (PJ_nn hJ ..) N0 (Df_nonneg _) ha hC hj Rat.le_refl Rat.le_refl ?_))
    have a1 := Rat.mul_nonneg N0 (D.cast_nn m w0)
    have a2 := Rat.mul_nonneg hC (Rat.mul_nonneg (show (0 : Rat) ≤ m from Rat.natCast_nonneg) N0)
    grind
  | coin d f ih =>
    intro t g c m Ψ hp hb H hm
    have e1 : PR zs CR (.coin d f) Ψ = fun r => d.E fun b => PR zs CR (f b) Ψ r := funext fun r => E_comm _ _ _
    have e2 : PJ zs CJ (.coin d f) Ψ t = d.E fun b => PJ zs CJ (f b) Ψ t := E_comm _ _ _
    rw [e1, e2, U_E]
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    exact Rat.le_trans (E_mono_supp fun b hb' => ih b t g c m Ψ (hp b) (hb b hb') H hm) (bd_E d _ M0 (Rat.add_nonneg
      (Rat.mul_nonneg N0 (z m).1) (Rat.mul_nonneg hC (Rat.add_nonneg (Df_nonneg _) (Rat.mul_nonneg (z m).2 N0)))))
  | ask x f ih =>
    intro t g c m Ψ hp hb H hm
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    have D0 := Df_nonneg (uY := univ Big) (zs := zs) Ψ
    have m1 : 1 ≤ m := hb.1
    by_cases hz : x ∈ zs
    case neg =>
      refine Rat.le_trans (D.U_le_const Rat.le_refl fun _ _ r _ => le_of_eq' ?_) (bd_nn M0 (PJ_nn hJ ..) N0 D0 (z m).1 hC (z m).2)
      simp only [PR, EP, hz, not_false_eq_true, if_true, E_zero]
    have pr := U_probeN (k := k) H.inv (PR_fn (zs := zs) hR rs (.ask x f) Ψ) x
    have cn : ((putJ s t).names.length : Rat) * ww * Nf (univ Big) zs Ψ ≤ n * ww * Nf (univ Big) zs Ψ :=
      Rat.mul_le_mul_of_nonneg_right (D.cast_le (by have := H.cn; omega) ww_nn) N0
    have x0 := Rat.mul_nonneg w0 N0
    have F1 : ∀ t', D.Inv (putJ s t') (g.addK x) → D.Full nk cm h (putJ s t') (g.addK x) k (c + 1) e := fun t' hi =>
      H.mid hi rfl rfl rfl (D.addK_rev x) (Nat.le_succ _) (Nat.le_trans (D.addK_len x) (Nat.succ_le_succ H.ck)) H.cd
    refine Rat.le_trans pr (Rat.le_trans (Rat.add_le_add_left.2 cn) ?_)
    have em := cast_succ m1
    cases lk : look t x with
    | some b =>
      have e1 : D.U (putJ s t) (g.addK x) k (PR zs CR (.ask x f) Ψ) ≤ D.U (putJ s t) (g.addK x) k (PR zs CR (f b) Ψ) :=
        D.U_mono' fun G hg r hr => le_of_eq' (by
          have : look r.1.ro x = some b := by rw [← lk, look_addK hg hr]
          simp only [PR, EP, hz, not_true, if_false, this])
      have e2 : PJ zs CJ (.ask x f) Ψ t = PJ zs CJ (f b) Ψ t := by simp only [PJ, EP, hz, not_true, if_false, lk]
      rw [e2]
      refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans e1 (ih b t _ (c + 1) (m - 1) Ψ (hp b) (hb.2 b) (F1 t (H.inv.addK x)) (by omega))))
        (bd_mono hM (PJ_nn hJ ..) N0 D0 (z _).1 hC (z _).2 x0 Rat.le_refl ?_)
      have a2 := Rat.mul_nonneg hC N0
      rw [em]; grind
    | none =>
      have e1 : D.U (putJ s t) (g.addK x) k (PR zs CR (.ask x f) Ψ) ≤ D.U (putJ s t) (g.addK x) k fun r => Skel.lsum (univ Big) fun b =>
          PR zs CR (f b) (cut (fun γ => γ x) b Ψ) (putR r.1 ((x, b) :: r.1.ro), r.2) :=
        D.U_mono' fun G hg r hr => le_of_eq' (by
          have : look r.1.ro x = none := by rw [← lk, look_addK hg hr]
          simp only [PR, EP, hz, not_true, if_false, this]
          exact E_cut nodup_univ (fun γ => γ x) (fun _ => mem_univ _) _
            (fun b γ v => EP γ (· ∈ zs) (fun o t => CR o γ (putR r.1 t, r.2) v) (f b) ((x, b) :: r.1.ro))
            (fun b γ => EP_zero hR (fun t => (putR r.1 t, r.2)) _ _) Ψ)
      have e2 : PJ zs CJ (.ask x f) Ψ t = Skel.lsum (univ Big) fun b => PJ zs CJ (f b) (cut (fun γ => γ x) b Ψ) ((x, b) :: t) := by
        simp only [PJ, EP, hz, not_true, if_false, lk]
        exact E_cut nodup_univ (fun γ => γ x) (fun _ => mem_univ _) _
          (fun b γ v => EP γ (· ∈ zs) (fun o t => CJ o γ t v) (f b) ((x, b) :: t)) (fun b γ => EP_zero hJ id _ _) Ψ
      rw [U_lsum] at e1
      have e3 := Rat.le_trans e1 (lsum_le fun b _ => Rat.le_trans (U_write (PR_fn hR rs (f b) _) x b)
        (ih b ((x, b) :: t) _ (c + 1) (m - 1) _ (hp b) (hb.2 b) (F1 _ (inv_write H.inv x b)) (by omega)))
      rw [bd_sum, ← e2] at e3
      have s1 := Nf_cut (uY := univ Big) (zs := zs) nodup_univ (fun γ => γ x) Ψ
      have s2 := Df_cut (zs := zs) nodup_univ (fun γ : Call K → Big => γ x) fullB hn [x]
        (fun γ y b hy => setAt_ne _ _ fun e => hy (e ▸ List.mem_cons_self)) Ψ
      refine Rat.le_trans (Rat.add_le_add_right.2 e3) (bd_mono hM (PJ_nn hJ ..) (lsum_nonneg fun _ _ => Nf_nonneg _)
        (lsum_nonneg fun _ _ => Df_nonneg _) (z _).1 hC (z _).2 x0 Rat.le_refl ?_)
      rw [em]; exact arP s1 s2 (z (m - 1)).1 (z (m - 1)).2 hC

section
variable (zs) (cd : Codec) (nk cm : Nat)
noncomputable abbrev TR (γ : Call K → Big) (T : QP R (BQ K) (BA K) Bool) := TV cd (boxP cd cm) (·.ro) putR (D.kst K nk 0) (· ∈ zs) γ T
noncomputable abbrev TJ (γ : Call K → Big) (T : QP R (BQ K) (BA K) Bool) := TV cd (boxJP cd) (·.ro) putJ (D.kst K nk cm) (· ∈ zs) γ T
noncomputable def FR (T : QP R (BQ K) (BA K) Bool) (h : BH K) (Ψ : Fam R) (r : D.RS K) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun γ => TR zs cd nk cm γ T h r.1 r.2 (Ψ γ)
noncomputable def XI (T : QP R (BQ K) (BA K) Bool) (h : BH K) (Ψ : Fam R) (s : ISt K) (k : D.KS K) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun γ => TJ zs cd nk cm γ T h s k (Ψ γ)
noncomputable def row (Ψ : Fam R) (v : Bytes) : Rat := Skel.lsum zs fun x => (if keyIs x v then 1 else 0) * Dx (univ Big) zs x Ψ
end
variable {cd : Codec} {nk cm : Nat}
theorem FR_fn (T : QP R (BQ K) (BA K) Bool) (h : BH K) (Ψ : Fam R) : FnN (Nf (univ Big) zs Ψ) (FR zs cd nk cm T h Ψ) :=
  ⟨fun _ _ k z => E_congr _ fun _ => TV_same cd cm T h z k _, fun _ => E_nonneg _ fun _ => TV_nn .., fun _ => E_mono _ fun _ => TV_le ..⟩
theorem XI_nn (T : QP R (BQ K) (BA K) Bool) (h Ψ s k) : 0 ≤ XI zs cd nk cm T h Ψ s k := E_nonneg _ fun _ => TV_nn ..
theorem term_nn (Ψ : Fam R) (v : Bytes) (x : Call K) : 0 ≤ (if keyIs x v then (1 : Rat) else 0) * Dx (univ Big) zs x Ψ :=
  Rat.mul_nonneg (by split <;> decide) (Dx_nonneg _ _)
theorem row_nn (Ψ : Fam R) (v : Bytes) : 0 ≤ row zs Ψ v := lsum_nonneg fun x _ => term_nn Ψ v x
theorem one_le_sum {ι : Type} {l : List ι} {f : ι → Rat} (h : ∀ x, 0 ≤ f x) {a : ι} (ha : a ∈ l) : f a ≤ Skel.lsum l f := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [lsum_cons]
    have z := lsum_nonneg (u := l) fun y _ => h y
    rcases List.mem_cons.1 ha with e | e
    · subst e; grind
    · have := ih e; have := h x; grind
theorem cell_row (Ψ : Fam R) (v : Bytes) (c : KCall K) :
    (if Call.key v c ∈ zs then Dx (univ Big) zs (.key v c) Ψ else 0) ≤ row zs Ψ v := by
  split
  · rename_i hz
    have := one_le_sum (term_nn (zs := zs) Ψ v) hz
    rwa [if_pos ⟨c, rfl⟩, Rat.one_mul] at this
  · exact row_nn Ψ v
theorem U_row {s : ISt K} {g : D.Gh K} {k : D.KS K} (H : D.Inv s g) {a : Nat} (ha : a < s.names.length) (ht : isTree (s.name a)) (Ψ : Fam R) :
    D.U s g k (fun r => row zs Ψ (r.1.val a)) ≤ ww * Df (univ Big) zs Ψ := by
  unfold row Df
  rw [U_lsum, ← lsum_mul_left]
  refine lsum_le fun x _ => ?_
  simp only [Rat.mul_comm _ (Dx (univ Big) zs x Ψ)]
  rw [U_smul]
  exact Rat.mul_le_mul_of_nonneg_left (U_key H ha ht x) (Dx_nonneg _ _)

variable {e : Rat} {q : BQ K} {f : BA K → QP R (BQ K) (BA K) Bool} {h : BH K} {Ψ : Fam R}
theorem one_read (hn : zs.Nodup) (he : 0 < e) (v : Bytes) {c : KCall K} (ρ : Big → BA K × BSt K) (t : Tab K) (k : D.KS K) :
    (tabs (univ Big) R.y0 zs).E (fun γ => EG γ (D.kst K nk 0) (· ∈ zs)
      (fun y t k' => TR zs cd nk cm γ (f y.1) ((q, y.1) :: h) (putR y.2 t) k' (Ψ γ)) (rd (.key v c) fun b => .ret (ρ b)) t k) ≤
    (1 + e) * (lazy (univ Big) t (.key v c)).E (fun z => FR zs cd nk cm (f (ρ z.1).1) ((q, (ρ z.1).1) :: h) Ψ (putR (ρ z.1).2 z.2, k)) +
      (1 + e⁻¹) * row zs Ψ v :=
  Rat.le_trans (le_of_eq' (E_congr _ fun _ => EG_upO _ ρ (.ask _ .ret) t k)) <| Rat.le_trans (hid1 hn he Ψ t (fun γ b t v => TR zs cd nk cm γ (f (ρ b).1) ((q, (ρ b).1) :: h) (putR (ρ b).2 t) k v)
      (fun _ _ _ _ => TV_nn ..) (fun _ _ _ _ _ => TV_near he ..) fun _ y _ _ _ z => TV_ins (fun _ _ => rfl) y _ _ _ _ _ z)
    (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (cell_row Ψ v c) (Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he)))))
def hd : BQ K → Nat | .derive a _ => a | .eval a _ => a | .enc a .. => a | .encTo a .. => a | _ => 0
def once : BQ K → Prop | .derive .. => True | .eval .. => True | .enc .. => True | .encTo .. => True | _ => False
theorem once_le (hn : zs.Nodup) (he : 0 < e) (hf : Fair cd h q) (ho : once q) (r : D.RS K) :
    FR zs cd nk cm (.ask q f) h Ψ r ≤ (1 + e) * D.V (D.kst K nk 0) (box cd cm r.1 q) r.2
      (fun y => FR zs cd nk cm (f y.1.1) ((q, y.1.1) :: h) Ψ (y.1.2, y.2)) + (1 + e⁻¹) * row zs Ψ (r.1.val (hd q)) := by
  have e1 : (0 : Rat) ≤ 1 + e := Rat.add_nonneg zero_le_one' (Rat.le_of_lt he)
  have e2 := Rat.mul_nonneg (Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he))) (row_nn (zs := zs) Ψ (r.1.val (hd q)))
  have enc : ∀ (u : BSt K) cv tk i j ek (k : D.KS K), u.ro = r.1.ro → (tabs (univ Big) R.y0 zs).E (fun γ => EG γ (D.kst K nk 0) (· ∈ zs)
      (fun y t k' => TR zs cd nk cm γ (f y.1) ((q, y.1) :: h) (putR y.2 t) k' (Ψ γ)) (encP u cv tk i j ek) r.1.ro k) ≤
      (1 + e) * D.V (D.kst K nk 0) (encOn u cv tk i j ek) k (fun y => FR zs cd nk cm (f y.1.1) ((q, y.1.1) :: h) Ψ (y.1.2, y.2)) +
        (1 + e⁻¹) * row zs Ψ (u.val cv) := fun u cv tk i j ek k z => by
    unfold encOn; rw [D.V_roAt, z]; simp only [D.V_ret]
    exact one_read hn he (u.val cv) (c := .coins tk i j ek)
      (fun x => (.ct (K.encI ek (coinsOf x)).1 u.vals.length, D.pushV u (bytesOf (K.encI ek (coinsOf x)).2))) _ _
  unfold FR; simp only [TV, if_pos hf]
  cases q with
  | derive a c =>
    simp only [box, D.V_roAt, BSt.give, D.V_ret]
    exact one_read hn he _ (fun x => (.h r.1.vals.length, D.pushV r.1 (x.take c.len))) _ _
  | eval a c =>
    simp only [box, D.V_roAt, D.V_ret]
    exact one_read hn he _ (fun x => (.big x, r.1)) _ _
  | encTo cv tk i j ek => exact enc r.1 cv tk i j ek r.2 rfl
  | enc cv tk i j p =>
    simp only [box, boxP, EG, D.V_ask]
    rw [E_comm, ← E_mul_left]
    refine D.E_le_add _ e2 fun y _ => ?_
    cases y.1 with
    | ek ek =>
      simp only
      split
      · exact enc r.1 cv tk i j ek y.2 rfl
      · split
        · simp only [EG_fail, E_zero, D.V_fail, Rat.mul_zero, Rat.zero_add]; exact e2
        · exact enc _ cv tk i j ek y.2 rfl
    | _ => simp only [EG_fail, E_zero, D.V_fail, Rat.mul_zero, Rat.zero_add]; exact e2
  | _ => exact ho.elim
theorem quiet_eq (hf : Fair cd h q) (ho : quiet q) (r : D.RS K) : FR zs cd nk cm (.ask q f) h Ψ r =
    D.V (D.kst K nk 0) (box cd cm r.1 q) r.2 fun y => FR zs cd nk cm (f y.1.1) ((q, y.1.1) :: h) Ψ (y.1.2, y.2) := by
  unfold FR; simp only [TV, if_pos hf]
  refine (E_congr _ fun γ => box_quiet cd cm r.1 ho r.2 fun y => TR zs cd nk cm γ (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2 (Ψ γ)).trans ?_
  exact E_comm _ _ _
theorem XI_other (hf : Fair cd h q) {s : ISt K} (ho : ¬ open' s q) (k : D.KS K) : XI zs cd nk cm (.ask q f) h Ψ s k =
    D.V (D.kst K nk cm) (boxJ cd s q) k fun y => XI zs cd nk cm (f y.1.1) ((q, y.1.1) :: h) Ψ y.1.2 y.2 := by
  unfold XI; simp only [TV, if_pos hf]
  rw [boxJP_other cd s ho]
  refine (E_congr _ fun γ => (EG_upK ..).trans
    (boxJ_ro cd s ho k fun y => TJ zs cd nk cm γ (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2 (Ψ γ))).trans ?_
  exact E_comm _ _ _

end E2E.S2.Dr
