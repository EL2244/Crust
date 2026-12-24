import Model.S2.Draw4
namespace E2E.S2.Dr
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2 E2E.SB.D
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm n nd : Nat} {cγ : Rat}
  {h : BH K} {s : ISt K} {g : D.Gh K} {k : D.KS K} {c e : Nat} {q : BQ K}
attribute [local irreducible] lazy unifT D.U

def okO (q : BQ K) : BA K ⊕ Bytes → Prop
  | .inl a => isH a = false
  | .inr _ => (∀ kd, q.hk = some kd → treeK kd = false) ∧ 1 ≤ q.isCall
theorem tags_all {α : Type} {p : α → Prop} (v th i w) (l : List (Id × Nat)) : ∀ f : List Bytes → OP K α, (∀ r, AllP p (f r)) → AllP p (tagsO v th i w l f) := by
  induction l with
  | nil => exact fun f hf => hf []
  | cons x l ih => exact fun f hf a => ih _ fun r => hf _
theorem tags_bud {α : Type} (v th i w) (l : List (Id × Nat)) (m : Nat) : ∀ f : List Bytes → OP K α, (∀ r, Prog.Budget (fun _ => 1) (f r) m) →
    Prog.Budget (fun _ => 1) (tagsO v th i w l f) (l.length + m) := by
  induction l with
  | nil => exact fun f hf => (hf []).mono (by omega)
  | cons x l ih => exact fun f hf => ⟨by simp only [List.length_cons]; omega, fun a => (ih _ fun r => hf _).mono (by simp only [List.length_cons]; omega)⟩
theorem tags_congr {α : Type} {v v' : Nat → Bytes} (th i w) (l : List (Id × Nat)) (hl : ∀ x ∈ l, v x.2 = v' x.2) (f : List Bytes → OP K α) :
    tagsO v th i w l f = tagsO v' th i w l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp only [tagsO]; rw [hl x List.mem_cons_self]; exact congrArg _ (funext fun a => ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _)
theorem pub_bud (v : Nat → Bytes) (q : BQ K) : Prog.Budget (fun _ => 1) (pubP v cd q) q.isCall := by
  cases q with
  | vkey th i w l => exact (tags_bud v th i w l 0 (fun tg => .ret (Sum.inr (sumOf tg))) fun _ => trivial).mono (Nat.le_succ _)
  | pair => exact ⟨Nat.le_succ 1, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
  | «seal» => exact ⟨Nat.le_add_left 1 _, fun _ => trivial⟩
  | _ => first | exact ⟨Nat.le_refl _, fun _ => trivial⟩ | trivial
theorem tree_of (H : D.Full nk cm h s g k c e) {a : Nat} {kd : HK} (hk : kindAt h a = some kd) (ht : treeK kd = true) : isTree (s.name a) := by
  have := H.hf.shape a kd hk; simp only [ShJ, ht, if_true] at this; exact this
theorem pub_all (H : D.Full nk cm h s g k c e) (hf : Fair cd h q) (ho : open' s q) (v : Nat → Bytes) : AllP (okO q) (pubP v cd q) := by
  cases q with
  | derive a x =>
    obtain ⟨y, o, f1, f2⟩ := hf
    obtain ⟨u, hu⟩ := ho
    refine fun _ => ⟨fun kd z => ?_, Nat.le_refl _⟩
    simp only [BQ.hk, f1, Option.map_some, Option.some.injEq] at z
    rcases makes_kind f1 with ⟨_, ho⟩ | ⟨t1, _⟩ | ⟨rfl, _⟩
    · subst z; rcases ho with rfl | rfl <;> rfl
    · exact absurd hu (D.tree_not_val (tree_of H f2 t1) u)
    · exact absurd hu (D.tree_not_val (tree_of H f2 rfl) u)
  | pair => exact fun _ _ => ⟨fun kd z => by cases z; rfl, Nat.le_succ 1⟩
  | vkey th i w l => exact tags_all v th i w l _ fun _ => ⟨fun kd z => by cases z; rfl, Nat.le_add_left _ _⟩
  | ro => exact fun _ => rfl
  | eval => exact fun _ => rfl
  | check => exact fun _ => rfl
  | «seal» => exact fun _ => rfl
  | sum => exact rfl
  | _ => exact ho.elim
theorem pub_same (H : D.Full nk cm h s g k c e) (hf : Fair cd h q) (ho : open' s q) {g' G} {r : D.RS K} (hr : D.Rel s g' k G r) :
    pubP r.1.val cd q = pubP (jval s) cd q := by
  have vv : ∀ a u, s.name a = .val u → r.1.val a = jval s a := fun a u z => by rw [hr.val_at]; unfold jval; rw [z]; rfl
  have kv : ∀ a kd, kindAt h a = some kd → treeK kd = false → r.1.val a = jval s a := fun a kd z t => vv a _ (H.v z t)
  cases q with
  | derive a x => obtain ⟨u, z⟩ := ho; simp only [pubP, vv a u z]
  | eval a x => obtain ⟨u, z⟩ := ho; simp only [pubP, vv a u z]
  | pair a b => simp only [pubP, kv a _ hf.2.1 rfl, kv b _ hf.2.2.1 rfl]
  | check a x m tag =>
    cases x <;> first | exact hf.elim | simp only [pubP, kv a _ hf.1 rfl]
  | vkey th i w l => exact tags_congr th i w l (fun x hx => kv _ _ (hf.2 x hx) rfl) _
  | «seal» a th i w m hs =>
    obtain ⟨⟨l, z⟩, fh, _⟩ := hf
    have e : hs.map r.1.val = hs.map (jval s) := List.map_congr_left fun y hy => (fh y hy).elim (fun u => kv y _ u rfl) fun u => kv y _ u rfl
    simp only [pubP, kv a .sk (by unfold kindAt; rw [z]; rfl) rfl, e]
  | sum a b => simp only [pubP, kv a .sk hf rfl]
  | _ => rfl
theorem kinds (H : D.Full nk cm h s g k c e) (hf : Fair cd h q) (ho : ¬ open' s q) :
    quiet q ∨ (once q ∧ q.isCall = 1 ∧ hd q < s.names.length ∧ isTree (s.name (hd q))) := by
  have key : ∀ a kd, kindAt h a = some kd → (¬ ∃ v, s.name a = .val v) → a < s.names.length ∧ isTree (s.name a) := fun a kd z nv =>
    ⟨H.hf.lt z, tree_of H z (by
      cases t : treeK kd with
      | true => rfl
      | false => exact absurd ⟨_, H.v z t⟩ nv)⟩
  cases q with
  | derive a x => obtain ⟨y, o, _, f2⟩ := hf; exact .inr ⟨trivial, rfl, key a y f2 ho⟩
  | eval a x =>
    obtain ⟨kd, z⟩ := Option.ne_none_iff_exists'.1 hf.2
    exact .inr ⟨trivial, rfl, key a kd (hf.1.trans z) ho⟩
  | enc a => exact .inr ⟨trivial, rfl, H.hf.lt hf.1, tree_of H hf.1 rfl⟩
  | encTo a => exact .inr ⟨trivial, rfl, H.hf.lt hf.1, tree_of H hf.1 rfl⟩
  | _ => first | exact .inl trivial | exact absurd trivial ho

theorem step_N {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (hc : cγ = ((nk * cm + nd : Nat) : Rat) * γ) (H : D.Full nk cm h s g k c e)
    (hf : Fair cd h q) (h1 : c + q.isCall ≤ n) (h2 : e + q.isDec ≤ nd) {N M D' a C j : Rat} {F : BA K → D.RS K → Rat} (hF : ∀ x, FnN N (F x))
    {X : IΨ K} (hX : ∀ y, 0 ≤ X y) (hM : 1 ≤ M) (hD : 0 ≤ D') (ha : 0 ≤ a) (hC : 0 ≤ C) (hj : 0 ≤ j)
    (ih : ∀ x s' g' k', D.Full nk cm ((q, x) :: h) s' g' k' (c + q.isCall) (e + q.isDec) →
      D.U s' g' k' (F x) ≤ bd M (X ((x, s'), k')) N D' (a + pot cγ (nk * cm) s'.made.length) C j) :
    D.U s g k (fun r => D.V (D.kst K nk 0) (box cd cm r.1 q) r.2 fun y => F y.1.1 (y.1.2, y.2)) ≤
      bd M (D.V (D.kst K nk cm) (boxJ cd s q) k X) N D' (a + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww)) C j := by
  have zγ : 0 ≤ cγ := hc ▸ D.cast_nn _ hγ
  have N0 : 0 ≤ N := Rat.le_trans ((hF (.bit true)).nn ({}, k)) ((hF _).le _)
  have M0 : 0 < M := by grind
  have w0 := D.cast_nn n ww_nn
  have p0 : 0 ≤ a + pot cγ (nk * cm) s.made.length + q.isCall * (n * ww + n * ww) :=
    Rat.add_nonneg (Rat.add_nonneg ha (D.cast_nn _ zγ)) (D.cast_nn _ (Rat.add_nonneg w0 w0))
  rcases pos_or N0 with z | z
  · subst z
    exact Rat.le_trans (D.U_le_const Rat.le_refl fun _ _ r _ => E_le_const _ Rat.le_refl fun y _ => (hF _).le _)
      (bd_nn (Rat.le_of_lt M0) (D.V_nn _ _ hX) Rat.le_refl hD p0 hC hj)
  have S0 : 0 < M * N := Rat.mul_pos M0 z
  have SN : N ≤ M * N := by have := Rat.mul_le_mul_of_nonneg_right hM N0; grind
  have iN := inv_nonneg' N0
  have eN := Rat.mul_inv_cancel N (Rat.ne_of_gt z)
  have eS := Rat.inv_mul_cancel (M * N) (Rat.ne_of_gt S0)
  have iS := inv_nonneg' (Rat.le_of_lt S0)
  have st := D.step_all (cd := cd) (n := n) (Φ := fun y => (M * N)⁻¹ * F y.1.1 (y.1.2, y.2)) (Ψ := fun y => N⁻¹ * X y)
    (B := a + N⁻¹ * (C * (D' + j * N))) hK hγ hc
    ⟨⟨fun x r r' k w => ((hF x).scale S0 SN).resp r r' k w, fun y => ((hF _).scale S0 SN).nn _, fun y => ((hF _).scale S0 SN).le _⟩,
      Rat.add_nonneg ha (Rat.mul_nonneg iN (Rat.mul_nonneg hC (Rat.add_nonneg hD (Rat.mul_nonneg hj N0)))), zγ, h1, h2, hf,
      fun x s' g' k' H' => by
        show D.U s' g' k' (fun r => (M * N)⁻¹ * F x r) ≤ _
        rw [U_smul]
        refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (ih x s' g' k' H') iS) (le_of_eq' ?_)
        unfold bd
        generalize (M * N)⁻¹ = S' at *
        generalize N⁻¹ = N' at *
        have e3 : S' * M = N' := by grind
        grind⟩ H
  have l1 : RV (D.kst K nk 0) (fun b => box cd cm b q) (fun y => (M * N)⁻¹ * F y.1.1 (y.1.2, y.2)) =
      fun r => (M * N)⁻¹ * D.V (D.kst K nk 0) (box cd cm r.1 q) r.2 fun y => F y.1.1 (y.1.2, y.2) := funext fun r => by
    unfold RV D.V; exact E_mul_left _ _ _
  have l2 : D.V (D.kst K nk cm) (boxJ cd s q) k (fun y => N⁻¹ * X y) = N⁻¹ * D.V (D.kst K nk cm) (boxJ cd s q) k X := E_mul_left ..
  rw [l1, l2, U_smul] at st
  have := Rat.mul_le_mul_of_nonneg_left st (Rat.le_of_lt S0)
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (le_of_eq' ?_))
  · rw [← Rat.mul_assoc, Rat.mul_comm (M * N), eS, Rat.one_mul]
  · unfold bd
    generalize N⁻¹ = N' at *
    grind

def Mx (e₁ e₃ : Rat) (q b : Nat) : Rat := (1 + e₁) ^ q * (1 + e₃) ^ b
theorem Mx_one {e₁ e₃ : Rat} (h₁ : 0 < e₁) (h₃ : 0 < e₃) (q b : Nat) : 1 ≤ Mx e₁ e₃ q b := by
  have a := one_le_pow (show 1 ≤ 1 + e₁ by grind) q
  have b' := one_le_pow (show 1 ≤ 1 + e₃ by grind) b
  have := mul_le_mul' a b' zero_le_one' zero_le_one'
  rwa [Rat.one_mul] at this
theorem Mx_mono {e₁ e₃ : Rat} (h₁ : 0 < e₁) (h₃ : 0 < e₃) (q : Nat) {b b' : Nat} (h : b ≤ b') : Mx e₁ e₃ q b ≤ Mx e₁ e₃ q b' :=
  Rat.mul_le_mul_of_nonneg_left (pow_le_pow_right (by grind) h) (Rat.pow_nonneg (by grind))
theorem bd_scale (y M X N D a C j : Rat) : y * bd M X N D a C j = bd (y * M) X N D a C j := by unfold bd; rw [Rat.mul_assoc]
theorem split_cast {b i : Nat} (h : i ≤ b) : (b : Rat) = ((b - i : Nat) : Rat) + i := by rw [← Rat.natCast_add]; congr 1; omega

theorem run_le {δ γ e₁ e₃ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (hc : cγ = ((nk * cm + nd : Nat) : Rat) * γ) (h₁ : 0 < e₁) (h₃ : 0 < e₃)
    (hn : zs.Nodup) (T : QP R (BQ K) (BA K) Bool) : ∀ (h : BH K) s g k c e (q a b : Nat) (Ψ : Fam R), D.Full nk cm h s g k c e →
    T.Budget (fun _ => 0) 1 q → T.Budget BQ.isDec 0 a → T.Budget BQ.isCall 0 b → c + b ≤ n → e + a ≤ nd →
    D.U s g k (FR zs cd nk cm T h Ψ) ≤ bd (Mx e₁ e₃ q b) (XI zs cd nk cm T h Ψ s k) (Nf (univ Big) zs Ψ) (Df (univ Big) zs Ψ)
      (b * (n * ww + n * ww) + q * ((1 + e₁⁻¹) * (4 * (n * ww))) + pot cγ (nk * cm) s.made.length) (b * ((1 + e₃⁻¹) * ww)) (4 * q + 4 * b) := by
  have zγ : 0 ≤ cγ := hc ▸ D.cast_nn _ hγ
  have w0 := D.cast_nn n ww_nn
  have w2 := Rat.add_nonneg w0 w0
  have i₁ : 0 ≤ 1 + e₁⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt h₁))
  have i₃ : 0 ≤ 1 + e₃⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt h₃))
  have A0 : 0 ≤ (1 + e₁⁻¹) * (4 * (n * ww)) := Rat.mul_nonneg i₁ (Rat.mul_nonneg (by decide) w0)
  have C0 : 0 ≤ (1 + e₃⁻¹) * ww := Rat.mul_nonneg i₃ ww_nn
  have a1 : ∀ q b : Nat, 0 ≤ (b : Rat) * (n * ww + n * ww) + q * ((1 + e₁⁻¹) * (4 * (n * ww))) := fun q b =>
    Rat.add_nonneg (D.cast_nn _ w2) (D.cast_nn _ A0)
  have a2 : ∀ q b m : Nat, 0 ≤ (b : Rat) * (n * ww + n * ww) + q * ((1 + e₁⁻¹) * (4 * (n * ww))) + pot cγ (nk * cm) m := fun q b m =>
    Rat.add_nonneg (a1 q b) (D.cast_nn _ zγ)
  have j0 : ∀ q b : Nat, 0 ≤ 4 * (q : Rat) + 4 * b := fun q b =>
    Rat.add_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have M1 := Mx_one h₁ h₃
  have M0 := fun q b => Rat.le_trans zero_le_one' (M1 q b)
  generalize hA : (1 + e₁⁻¹) * (4 * (n * ww)) = A at *
  induction T with
  | ret x =>
    intro h s g k c e q a b Ψ _ _ _ _ _ _
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    have X0 := XI_nn (zs := zs) (cd := cd) (nk := nk) (cm := cm) (.ret x) h Ψ s k
    refine Rat.le_trans (D.U_le_const X0 fun _ _ r _ => Rat.le_refl) ?_
    have := bd_mono (M := 1) (N := 0) (D := 0) (a := 0) (C := 0) (j := 0) (x := 0) Rat.le_refl X0 Rat.le_refl Rat.le_refl Rat.le_refl
      Rat.le_refl Rat.le_refl Rat.le_refl (M1 q b) (X' := XI zs cd nk cm (.ret x) h Ψ s k) (N' := Nf (univ Big) zs Ψ) (D' := Df (univ Big) zs Ψ)
      (a' := b * (n * ww + n * ww) + q * A + pot cγ (nk * cm) s.made.length) (C' := b * ((1 + e₃⁻¹) * ww)) (j' := 4 * q + 4 * b) (by
        have := Rat.mul_nonneg N0 (a2 q b s.made.length)
        have := Rat.mul_nonneg (D.cast_nn b C0) (Rat.add_nonneg (Df_nonneg (uY := univ Big) (zs := zs) Ψ) (Rat.mul_nonneg (j0 q b) N0))
        grind)
    refine Rat.le_trans (le_of_eq' ?_) this
    unfold bd; grind
  | coin d f ih =>
    intro h s g k c e q a b Ψ H hq ha hb h1 h2
    have e1 : FR zs cd nk cm (.coin d f) h Ψ = fun r => d.E fun x => FR zs cd nk cm (f x) h Ψ r := funext fun r => E_comm _ _ _
    have e2 : XI zs cd nk cm (.coin d f) h Ψ s k = d.E fun x => XI zs cd nk cm (f x) h Ψ s k := E_comm _ _ _
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    rw [e1, e2, U_E]
    exact Rat.le_trans (E_mono_supp fun x hx => ih x h s g k c e q a b Ψ H (hq x hx) (ha x hx) (hb x hx) h1 h2) (bd_E d _ (M0 q b)
      (Rat.add_nonneg (Rat.mul_nonneg N0 (a2 ..)) (Rat.mul_nonneg (D.cast_nn b C0) (Rat.add_nonneg (Df_nonneg _) (Rat.mul_nonneg (j0 q b) N0)))))
  | meas I f ih =>
    intro h s g k c e q a b Ψ H hq ha hb h1 h2
    have e1 : FR zs cd nk cm (.meas I f) h Ψ = fun r => Skel.lsum I.l fun o => FR zs cd nk cm (f o) h (fun γ => R.app (I.M o) (Ψ γ)) r :=
      funext fun r => E_lsum _ _ _
    have e2 : XI zs cd nk cm (.meas I f) h Ψ s k = Skel.lsum I.l fun o => XI zs cd nk cm (f o) h (fun γ => R.app (I.M o) (Ψ γ)) s k := E_lsum _ _ _
    rw [e1, e2, U_lsum]
    refine Rat.le_trans (lsum_le fun o _ => ih o h s g k c e q a b _ H (hq o) (ha o) (hb o) h1 h2) ?_
    rw [bd_sum]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (M0 q b)
    have s1 := Nf_meas (uY := univ Big) (zs := zs) I Ψ
    have s2 := Df_meas (uY := univ Big) (zs := zs) I Ψ
    have b1 := Rat.mul_le_mul_of_nonneg_right s1 (a2 q b s.made.length)
    have b2 := Rat.mul_le_mul_of_nonneg_left s1 (j0 q b)
    have b3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.add_le_add_right.2 s2) (Rat.add_le_add_left.2 b2)) (D.cast_nn b C0)
    exact Rat.le_trans (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 b1)) (Rat.add_le_add_left.2 b3)
  | qry u T ih =>
    intro h s g k c e q a b Ψ H hq ha hb h1 h2
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    have D0 := Df_nonneg (uY := univ Big) (zs := zs) Ψ
    have I := ih h s g k c e (q - 1) a b (fun γ => R.orc (Q.over (u ++ s.ro) γ) (Ψ γ)) H hq.2 ha.2 hb.2 h1 h2
    rw [Nf_qry] at I
    have dq := Df_qry (zs := zs) fullB hn (tb := fun γ => Q.over (u ++ s.ro) γ) (fun γ x y z hz => over_set_ne _ _ _ hz) Ψ
    have p : ∀ r : D.RS K, FR zs cd nk cm (.qry u T) h Ψ r ≤
        (1 + e₁) * FR zs cd nk cm T h (fun γ => R.orc (Q.over (u ++ s.ro) γ) (Ψ γ)) r + (1 + e₁⁻¹) * (4 * (tabs (univ Big) R.y0 zs).E fun γ =>
          Skel.lsum R.uB fun x => (Ψ γ x * Ψ γ x) * if look r.1.ro (R.pt x) = look s.ro (R.pt x) then 0 else 1) := fun r => by
      unfold FR
      rw [← E_mul_left, ← E_mul_left, ← E_mul_left, ← E_add]
      refine E_mono _ fun γ => Rat.le_trans (TV_near h₁ T h r.1 r.2 _ (R.orc (Q.over (u ++ s.ro) γ) (Ψ γ)))
        (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left ?_ i₁))
      simp only [Rat.mul_comm (Ψ γ _ * Ψ γ _)]
      exact orc_other (fun z => look r.1.ro z = look s.ro z)
        (fun z w => by rw [over_append, over_append]; unfold Q.over; rw [w]) (Ψ γ)
    have p2 : D.U s g k (fun r => (tabs (univ Big) R.y0 zs).E fun γ => Skel.lsum R.uB fun x =>
        (Ψ γ x * Ψ γ x) * if look r.1.ro (R.pt x) = look s.ro (R.pt x) then 0 else 1) ≤ n * ww * Nf (univ Big) zs Ψ := by
      unfold Nf Reg.nrm
      rw [U_E, ← E_mul_left]
      refine E_mono _ fun γ => ?_
      rw [U_lsum, ← lsum_mul_left]
      refine lsum_le fun x _ => ?_
      rw [U_smul, Rat.mul_comm]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (U_diff H.inv _) (D.cast_le (by have := H.cn; omega) ww_nn)) (fam_sq _)
    have u1 := D.U_mono' (s := s) (g := g) (k := k) fun _ _ r _ => p r
    rw [U_add, U_smul, U_smul, U_smul] at u1
    have e1 : (0 : Rat) ≤ 1 + e₁ := by grind
    have u2 := Rat.mul_le_mul_of_nonneg_left I e1
    have u3 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left p2 (show (0 : Rat) ≤ 4 by decide)) i₁
    rw [bd_scale] at u2
    have em := cast_succ hq.1
    have mq : (1 + e₁) * Mx e₁ e₃ (q - 1) b = Mx e₁ e₃ q b := by
      have : q = (q - 1) + 1 := by have := hq.1; omega
      unfold Mx; conv => rhs; rw [this, Rat.pow_succ]
      grind
    rw [mq] at u2
    refine Rat.le_trans u1 (Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 u2) (Rat.add_le_add_left.2 u3))
      (bd_mono (M1 q b) (XI_nn ..) N0 (Df_nonneg _) (a2 ..) (D.cast_nn b C0) (j0 ..)
        (Rat.mul_nonneg i₁ (Rat.mul_nonneg (by decide) (Rat.mul_nonneg w0 N0))) Rat.le_refl ?_))
    have c1 := Rat.mul_le_mul_of_nonneg_left dq (D.cast_nn b C0)
    show XI zs cd nk cm (.qry u T) h Ψ s k + _ + _ + _ ≤ _
    rw [em, ← hA]; grind
  | ask q' f ih =>
    intro h s g k c e q a b Ψ H hq ha hb h1 h2
    have N0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    have D0 := Df_nonneg (uY := univ Big) (zs := zs) Ψ
    have X0 := XI_nn (zs := zs) (cd := cd) (nk := nk) (cm := cm) (.ask q' f) h Ψ s k
    have b1 := hb.1; have a1' := ha.1
    have eb := split_cast b1
    have i0 : (0 : Rat) ≤ q'.isCall := Rat.natCast_nonneg
    by_cases hf : Fair cd h q'
    case neg =>
      refine Rat.le_trans (D.U_le_const Rat.le_refl fun _ _ r _ => le_of_eq' ?_)
        (bd_nn (M0 q b) X0 N0 D0 (a2 ..) (D.cast_nn b C0) (j0 q b))
      simp only [FR, TV, if_neg hf, E_zero]
    have IH := fun x s' g' k' Ψ' (H' : D.Full nk cm ((q', x) :: h) s' g' k' (c + q'.isCall) (e + q'.isDec)) =>
      ih x _ s' g' k' _ _ q (a - q'.isDec) (b - q'.isCall) Ψ' H' (hq.2 x) (ha.2 x) (hb.2 x) (by omega) (by omega)
    have mm := Mx_mono h₁ h₃ q (Nat.sub_le b q'.isCall)
    have Cb := D.cast_nn (b - q'.isCall) C0
    have t1 := Rat.mul_nonneg i0 C0
    by_cases ho : open' s q'
    · have P := pub_le (zs := zs) (n := n) (cmax := c + q'.isCall) (s := s) (p := okO q') hn
        (CR := fun o γ r v => TR zs cd nk cm γ (f (finR r.1 o).1) ((q', (finR r.1 o).1) :: h) (finR r.1 o).2 r.2 v)
        (CJ := fun o γ t v => TJ zs cd nk cm γ (f (finJ (putJ s t) o).1) ((q', (finJ (putJ s t) o).1) :: h) (finJ (putJ s t) o).2 k v)
        (fun _ _ _ _ => ⟨TV_nn .., TV_le ..⟩) (fun o γ r r' k v w => by
          cases o with
          | inl x => exact TV_same cd cm _ _ w k v
          | inr x => simp only [finR, w.vals]; exact TV_same cd cm _ _ (w.push x) k v)
        (fun _ _ _ _ => ⟨TV_nn .., TV_le ..⟩) (M1 q (b - q'.isCall)) (a2 q (b - q'.isCall) s.made.length) Cb (j0 q (b - q'.isCall)) (by omega)
        (fun o t g' c' Ψ' po H' hc' => by
          cases o with
          | inl x => exact IH x _ g' k Ψ' ((H'.up hc' (Nat.le_add_right _ _)).same po)
          | inr v =>
            refine Rat.le_trans (D.U_mono' (F' := fun r => FR zs cd nk cm (f (.h s.names.length)) ((q', .h s.names.length) :: h) Ψ' (D.pushV r.1 v, r.2))
              fun G _ r hr => le_of_eq' ?_) (Rat.le_trans (U_give (FR_fn ..) v) (IH _ _ g' k Ψ'
                (H'.one (H'.inv.old (.inl ⟨v, rfl⟩)) rfl rfl (by have := H.cn; have := po.2; show s.names.length + 1 ≤ _; omega) hc'
                  (Nat.le_add_right _ _) rfl (fun kd z => by simp only [ShJ, po.1 kd z]; exact ⟨v, rfl⟩) fun z => z.elim)))
            have : r.1.vals.length = s.names.length := hr.len
            simp only [PR, EP, finR, this]; rfl)
        (pubP (jval s) cd q') s.ro g c q'.isCall Ψ (pub_all H hf ho _) (pub_bud _ _) H (Nat.le_refl _)
      have e1 : D.U s g k (FR zs cd nk cm (.ask q' f) h Ψ) ≤ _ := Rat.le_trans (D.U_mono' fun G _ r hr => le_of_eq' (by
        simp only [FR, PR, TV, if_pos hf]
        rw [boxP_pub cd cm r.1 (open_reads ho), pub_same H hf ho hr]
        exact E_congr _ fun γ => (EG_upO ..).trans (congrArg (fun Z => EP γ _ Z _ _) (funext fun o => funext fun t => by cases o <;> rfl)))) P
      have e2 : XI zs cd nk cm (.ask q' f) h Ψ s k = PJ zs
          (fun o γ t v => TJ zs cd nk cm γ (f (finJ (putJ s t) o).1) ((q', (finJ (putJ s t) o).1) :: h) (finJ (putJ s t) o).2 k v)
          (pubP (jval s) cd q') Ψ s.ro := by
        simp only [XI, PJ, TV, if_pos hf]
        rw [boxJP_pub cd s ho]
        exact E_congr _ fun γ => (EG_upO ..).trans (congrArg (fun Z => EP γ _ Z _ _) (funext fun o => funext fun t => by cases o <;> rfl))
      rw [← e2] at e1
      refine Rat.le_trans e1 (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (bd_mono (M1 ..) X0 N0 D0
        (Rat.add_nonneg (a2 ..) (D.cast_nn _ w0)) Cb (Rat.add_nonneg (j0 ..) (Rat.mul_nonneg (by decide) i0)) Rat.le_refl mm ?_))
      have t2 := Rat.mul_nonneg N0 (Rat.mul_nonneg i0 w0)
      have t3 := Rat.mul_nonneg t1 (Rat.add_nonneg D0 (Rat.mul_nonneg (j0 q b) N0))
      rw [eb] at t3 ⊢; grind
    · have S := step_N (n := n) hK hγ hc H hf (by omega) (by omega) (fun x => FR_fn (zs := zs) (cd := cd) (nk := nk) (cm := cm) (f x) ((q', x) :: h) Ψ)
        (X := fun y => XI zs cd nk cm (f y.1.1) ((q', y.1.1) :: h) Ψ y.1.2 y.2) (fun _ => XI_nn ..) (M1 q (b - q'.isCall)) D0
        (a1 q (b - q'.isCall)) Cb (j0 q (b - q'.isCall)) fun x s' g' k' H' => IH x s' g' k' Ψ H'
      rw [← XI_other hf ho] at S
      have p0 := Rat.add_nonneg (a2 q (b - q'.isCall) s.made.length) (Rat.mul_nonneg i0 w2)
      have t3 := Rat.mul_nonneg t1 (Rat.add_nonneg D0 (Rat.mul_nonneg (j0 q b) N0))
      have t4 := Rat.mul_nonneg Cb (Rat.mul_nonneg i0 N0)
      rcases kinds H hf ho with z | ⟨z, one, lt, tr⟩
      · refine Rat.le_trans (D.U_mono' fun _ _ r _ => le_of_eq' (quiet_eq hf z r)) (Rat.le_trans S
          (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (bd_mono (M1 ..) X0 N0 D0 p0 Cb (j0 ..) Rat.le_refl mm ?_)))
        rw [eb] at t3 ⊢; grind
      · have u1 := D.U_mono' (s := s) (g := g) (k := k) fun _ _ r _ => once_le (f := f) (Ψ := Ψ) (nk := nk) (cm := cm) hn h₃ hf z r
        rw [U_add, U_smul, U_smul] at u1
        have u2 := Rat.mul_le_mul_of_nonneg_left S (show 0 ≤ 1 + e₃ by grind)
        have u3 := Rat.mul_le_mul_of_nonneg_left (U_row (k := k) (zs := zs) H.inv lt tr Ψ) i₃
        have mb : (1 + e₃) * Mx e₁ e₃ q (b - q'.isCall) = Mx e₁ e₃ q b := by
          have : b = (b - q'.isCall) + 1 := by omega
          unfold Mx; conv => rhs; rw [this, Rat.pow_succ]
          grind
        rw [bd_scale, mb] at u2
        refine Rat.le_trans u1 (Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 u2) (Rat.add_le_add_left.2 u3))
          (bd_mono (M1 q b) X0 N0 D0 p0 Cb (j0 ..) (Rat.mul_nonneg i₃ (Rat.mul_nonneg ww_nn D0)) Rat.le_refl ?_))
        have e1 : ((q'.isCall : Nat) : Rat) = 1 := by rw [one]; rfl
        have t5 := Rat.mul_nonneg C0 (Rat.mul_nonneg (j0 q b) N0)
        rw [eb, e1] at t5 ⊢; rw [e1] at t4; grind
end E2E.S2.Dr

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.SB.D E2E.S2.Dr
theorem hopDrawQ (K : Kem1) : StmtDrawQ K := by
  intro cd δ γ hK e₁ e₃ h₁ h₃ R nk cm q n nd T hq hn hd zs hz τ
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := some_supp hK.gen_mass
    obtain ⟨r, _⟩ := some_supp (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : D.Full (K := K) nk cm [] { τ := τ } {} {} 0 0 :=
    ⟨⟨by simp, by simp, by simp [look], by simp [look], by simp⟩, HF.nil, by simp, by simp [look], by simp [look], by simp [look],
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, rfl, [], rfl, Nat.zero_le _, by simp, Nat.le_refl _, fun _ => Nat.zero_le _⟩
  have h1 := run_le (cd := cd) (n := n) (nd := nd) hK hγ rfl h₁ h₃ hz T [] { τ := τ } {} {} 0 0 q nd n (fun _ => R.v0) H hq hd hn
    (by omega) (by omega)
  have f := FR_fn (zs := zs) (cd := cd) (nk := nk) (cm := cm) T [] fun _ => R.v0
  rw [Nf_v0 fullB] at h1 f
  have h2 : FR zs cd nk cm T [] (fun _ => R.v0) ({ τ := τ }, {}) ≤ D.U { τ := τ } {} {} (FR zs cd nk cm T [] fun _ => R.v0) := by
    show _ ≤ (Dist.pure _).E _
    rw [E_pure]
    exact D.Vg_ge (r := ({ τ := τ }, {})) ⟨f.resp, f.nn, f.le⟩ ⟨by simp, by simp⟩
      ⟨rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, rfl, fun _ => by simp [look], rfl, rfl⟩
  have e1 : mean R zs (realT cd nk cm T (· ∈ zs) [] ({ τ := τ }, {})) = FR zs cd nk cm T [] (fun _ => R.v0) ({ τ := τ }, {}) :=
    E_congr _ fun γ => TV_ev (P := boxP cd cm) (ro := (·.ro)) (put := putR) T [] _ _ _
  have e2 : mean R zs (plainT cd nk cm T true (· ∈ zs) [] ({ τ := τ }, {})) = XI zs cd nk cm T [] (fun _ => R.v0) { τ := τ } {} :=
    E_congr _ fun γ => TV_ev (P := boxJP cd) (ro := (·.ro)) (put := putJ) T [] _ _ _
  rw [e1, e2]
  refine Rat.le_trans h2 (Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.le_trans zero_le_one' (Mx_one h₁ h₃ q n))))
  rw [Df_const]
  unfold errD pot
  rw [← ww_eq]
  have z1 := D.cast_nn n (D.cast_nn n ww_nn)
  have z2 := D.cast_nn q (Rat.mul_nonneg (Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt h₁))) (D.cast_nn n ww_nn))
  simp only [List.length_nil, Nat.sub_zero, Rat.natCast_add, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]
  generalize e₁⁻¹ = i₁ at *
  generalize e₃⁻¹ = i₃ at *
  grind

end E2E.S2
