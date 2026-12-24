import Model.SB.Step2
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}
variable {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N M : Nat} {F : BA K → RS K → Rat}
  {X : BA K × (ISt K × KS K) → Rat} {B : Rat}

theorem step_dec {p ct} (C : Ctx cd h s g k c o N M (.dec p ct) F X B) : Goal cd nk cm s g k (.dec p ct) F X B (cB N) := by
  unfold Goal; rw [I_def]; simp only [R_dec, boxI, IV, Prog.run, E_bind]
  rw [K_dec]
  have H := C.full.inv; have b := C.bd
  have h1 := U_bind (s := s) (g := g) (k := k) (F := fun r => (wk nk r.2 p).E fun y => F (.h r.1.names.length)
      (pushN ({ r.1 with decd := ct :: r.1.decd }, y.1) (.val (bytesOf (decKey y.1 p ct y.2)))))
    (wk nk k p) (fun _ => { s with decd := ct :: s.decd }) (fun _ => g) (fun _ => rfl) (fun y => y.1)
    (fun y r => F (.h s.names.length) (pushN r (.val (bytesOf (decKey r.2 p ct y.2)))))
    (fun y => ⟨fun r r' h => by show F _ _ = F _ _; rw [h.kem]; exact (C.fn _).resp _ _ (h.pushN _), fun _ => (C.fn _).nn _,
      fun _ => (C.fn _).le _⟩)
    fun G hg r hr => ⟨fun y => ({ r.1 with decd := ct :: r.1.decd }, kemOf s y.1 G),
      by rw [hr.kem, wk_kemOf, hr.len]; exact Rat.le_refl, fun y _ => ⟨good_upd H hg _ _, by
        have a := rel_upd H hr s.τ (ct :: s.decd) y.1
        exact ⟨hr.τ, a.pub, a.sec, a.out, a.names, a.priv, a.encs, a.made, congrArg (ct :: ·) hr.decd, rfl⟩⟩⟩
  refine Rat.le_trans h1 (Rat.le_trans (E_le_add _ (B3 C.hB N) fun y hy => ?_)
    (lemE Rat.le_refl Rat.le_refl))
  obtain ⟨w1, _, w3⟩ := wk_supp C.full.keys hy
  have hd : ∀ G, decKey (kemOf s y.1 G) p ct y.2 = match s.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
      | some e => pre 32 (by decide) (G (e.2.2, none)) | none => K.dec y.2.2 ct := fun G => by
    unfold decKey kemOf; simp only [List.find?_map]
    have : ((fun e : Party × K.CT × (Fin 32 → Fin 256) => decide (e.1 = p ∧ e.2.1 = ct)) ∘ fun e : Party × K.CT × KN K =>
        (e.1, e.2.1, pre 32 (by decide) (G (e.2.2, none)))) = fun e => decide (e.1 = p ∧ e.2.1 = ct) := rfl
    rw [this]
    cases s.made.find? fun e => decide (e.1 = p ∧ e.2.1 = ct) <;> rfl
  have go := fun (nm : KN K) => C.pushed (nm := nm) (Nat.le_refl _) (.h s.names.length) rfl (inv_upd H s.τ (ct :: s.decd))
    (calm_upd C.full.calm s.τ (ct :: s.decd)) rfl ⟨b.names, b.ro, b.seen, b.oc⟩ rfl rfl w1 w3
  simp only [true_and]
  cases ef : s.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
  | some en =>
    simp only [ISt.give, Prog.run, E_pure]
    have me := List.mem_of_find?_eq_some ef
    have hm := H.made en me
    obtain ⟨m, em⟩ : ∃ m, en.2.2 = .base m := by cases z : en.2.2 <;> rw [z] at hm <;> first | exact ⟨_, rfl⟩ | exact hm.2.elim
    refine go en.2.2 ((inv_upd H s.τ (ct :: s.decd)).wf _ hm.1) (.inl hm.1) (fun kd z => by cases z; exact .inr hm.2) nofun (fun _ _ z => by
        rcases car_one z with e | ⟨⟨_, e⟩, e'⟩ <;> cases e
        cases e'
        exact ⟨rfl, fun m _ => ⟨en, me, rfl, by have := List.find?_some ef; simp only [decide_eq_true_eq] at this; exact this.2⟩⟩)
      _ fun G _ r hr => ?_
    rw [hr.kem]; show KN.val (bytesOf (decKey (kemOf s y.1 G) p ct y.2)) = _
    rw [hd, ef]; simp only [em, rn, isTree, if_false, val, bytesOf_pre]
  | none =>
    simp only [ISt.give, Prog.run, E_pure]
    have hn : decKey y.1 p ct y.2 = K.dec y.2.2 ct := by
      have a1 := congrArg (List.find? fun e : Party × K.CT => decide (e.1 = p ∧ e.2 = ct)) C.full.kmade
      rw [List.find?_map, List.find?_map] at a1
      have a2 : (s.made.find? ((fun e : Party × K.CT => decide (e.1 = p ∧ e.2 = ct)) ∘ fun x => (x.1, x.2.1))) = none := ef
      rw [a2] at a1
      have a3 : (k.made.find? fun e => decide (e.1 = p ∧ e.2.1 = ct)) = none := Option.map_eq_none_iff.1 a1
      unfold decKey; rw [w1, a3]
    refine go (.val (bytesOf (decKey y.1 p ct y.2))) trivial (fresh_val _) (fun kd z => by cases z; exact .inl trivial) nofun
      (fun _ _ z => by
        rcases car_one z with e | ⟨⟨_, e⟩, e'⟩ <;> cases e
        cases e'
        exact ⟨rfl, fun _ e => nomatch e⟩) _ fun G _ r hr => ?_
    rw [hr.kem, rn_val]; show KN.val (bytesOf (decKey (kemOf s y.1 G) p ct y.2)) = _
    rw [hd, ef, hn]

theorem E_count {ek : K.EK} {γ : Rat} (hs : ∀ ct, (K.enc ek).Pr (fun r => decide (r.1 = ct)) ≤ γ) (l : List K.CT) :
    (K.enc ek).E (fun x => ((l.filter (· = x.1)).length : Rat)) ≤ l.length * γ := by
  induction l with
  | nil => simp [E_zero]
  | cons y l ih =>
    have e : ∀ x : K.CT × (Fin 32 → Fin 256), (((y :: l).filter (· = x.1)).length : Rat) =
        ind (decide (x.1 = y)) + ((l.filter (· = x.1)).length : Rat) := fun x => by
      by_cases c : x.1 = y
      · rw [List.filter_cons_of_pos (by simp [c]), List.length_cons, Rat.natCast_add, decide_eq_true c, ind_true, Rat.add_comm]; rfl
      · rw [List.filter_cons_of_neg (by simpa using fun z => c z.symm), decide_eq_false c, ind_false, Rat.zero_add]
    rw [E_congr _ e, E_add, List.length_cons, Rat.natCast_add, Rat.add_mul]
    have := hs y; unfold Dist.Pr at this
    simp only [Rat.natCast_ofNat, Rat.one_mul]; grind
theorem lemH {a b c B x : Rat} (h1 : a ≤ b + x) (h2 : b ≤ c + B) : a ≤ c + x + B := by grind
theorem lemI {a b c B x y : Rat} (h1 : a ≤ b) (h2 : b ≤ c + x + B) (h3 : x ≤ y) : a ≤ c + (B + y) := by grind
theorem step_enc {cv tk i j p} {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (C : Ctx cd h s g k c o N M (.enc cv tk i j p) F X B) :
    Goal cd nk cm s g k (.enc cv tk i j p) F X B (cO γ N) := by
  unfold Goal; rw [I_def]; simp only [boxI]
  have t : isTree (s.name cv) := C.full.shape cv _ C.fair.1
  have H := C.full.inv; have z2 := cast_nn N w384_nn; have z3 := C.hB
  have z1 := Rat.mul_nonneg (cast_nn N hγ) w256_nn
  have t1 : cB N ≤ cO γ N ∧ 2 * (N * γ * w256) ≤ cO γ N ∧ 0 ≤ B + cO γ N := by
    clear C H t; unfold cO cB; generalize (N : Rat) * γ * w256 = u at *; generalize (N : Rat) * w384 = y at *; grind
  cases e : look s.encs ((s.name cv, tk), i, j, .inl p) with
  | some x =>
    have := C.again (Nat.le_refl _) rfl (fun _ _ z => nomatch z) e
      (Z := fun r => (rstep cd nk cm r (.enc cv tk i j p)).E fun y => F y.1 y.2) fun G r hr => by
        rw [R_enc, hr.name_tree t, hr.encs, e]; rfl
    simp only [ISt.again, IV_ret]; exact lemE this t1.1
  | none =>
    simp only [IV, Prog.run, E_bind]; rw [K_enc]
    let y0 : (KN K × Tk) × Id × Id × (Party ⊕ K.EK) := ((s.name cv, tk), i, j, .inl p)
    let A : K.CT → RS K → Rat := fun ct r => (unifT (Fin 32 → Fin 256)).E fun κ =>
      F (.ct ct s.names.length) (withEnc r.1 y0 p ct (.val (bytesOf κ)), { r.2 with made := (p, ct, κ) :: r.2.made })
    have hA : ∀ ct, Fn (A ct) := fun ct =>
      ⟨fun r r' h => E_congr _ fun κ => by rw [h.kem]; exact (C.fn _).resp _ _ (h.withEnc _ _ _ _ _),
       fun _ => E_nonneg _ fun _ => (C.fn _).nn _, fun _ => E_le_const _ (by decide) fun _ _ => (C.fn _).le _⟩
    let bad : K.CT → Prop := fun ct => ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd
    let A1 : K.CT → RS K → Rat := fun ct r => if bad ct then 0 else A ct r
    have f0 : Fn (K := K) fun _ => 0 := ⟨fun _ _ _ => rfl, fun _ => Rat.le_refl, fun _ => by decide⟩
    have hA1 : ∀ ct, Fn (A1 ct) := fun ct => by
      by_cases z : bad ct <;> simp only [A1, z, if_true, if_false]
      · exact f0
      · exact hA ct
    let A2 : KS K × (K.EK × K.DK) → RS K → Rat := fun y r => if cm ≤ y.1.cnt p then 0 else (K.enc y.2.1).E fun x => A1 x.1 r
    have hA2 : ∀ y, Fn (A2 y) := fun y => by
      by_cases z : cm ≤ y.1.cnt p <;> simp only [A2, z, if_true, if_false]
      · exact f0
      · exact ⟨fun r r' h => E_congr _ fun x => (hA1 _).resp _ _ h, fun _ => E_nonneg _ fun _ => (hA1 _).nn _,
          fun _ => E_le_const _ (by decide) fun _ _ => (hA1 _).le _⟩
    have h1 := U_bind (s := s) (g := g) (k := k) (F := fun r => (rstep cd nk cm r (.enc cv tk i j p)).E fun y => F y.1 y.2)
      (wk nk k p) (fun _ => s) (fun _ => g) (fun _ => rfl) (fun y => bump y.1 p) A2 hA2
      fun G hg r hr => ⟨fun y => (r.1, kemOf s (bump y.1 p) G), by
        rw [R_enc, hr.name_tree t, hr.encs, e]; simp only [Option.map_none]
        rw [hr.kem, wk_kemOf, hr.len, hr.made, hr.decd]; exact Rat.le_refl, fun y _ => ⟨hg, rel_kem hr _⟩⟩
    have z4 := t1.2.2
    rw [Rat.add_assoc]
    refine Rat.le_trans h1 (E_le_add _ z4 fun y hy => ?_)
    obtain ⟨w1, w2, w3⟩ := wk_supp C.full.keys hy
    by_cases cc : cm ≤ y.1.cnt p
    · simp only [A2, cc, if_true]
      exact Rat.le_trans (U_le_const Rat.le_refl fun _ => Rat.le_refl) (by rw [Rat.zero_add]; exact z4)
    simp only [A2, cc, if_false]
    have h2 := U_coin (s := s) (g := g) (k := bump y.1 p) (K.enc y.2.1) (F := fun x => A1 x.1) fun _ => hA1 _
    let Z : K.CT → Rat := fun ct => if bad ct then 0 else (unifT (Fin 32 → Fin 256)).E fun κ => X (.ct ct s.names.length,
      (withEnc s y0 p ct (.base s.names.length), { bump y.1 p with made := (p, ct, κ) :: y.1.made }))
    have h3 := E_le_add (K.enc y.2.1) (A := fun x => U s g (bump y.1 p) (A1 x.1))
      (Z := fun x => Z x.1 + (((named s).filter (· = x.1)).length : Rat) * w256) z3 fun x _ => by
        have z5 := cast_nn ((named s).filter (· = x.1)).length w256_nn
        by_cases hx : bad x.1
        · have : U s g (bump y.1 p) (A1 x.1) ≤ 0 := U_le_const Rat.le_refl fun _ => by simp only [A1, hx, if_true]; exact Rat.le_refl
          simp only [Z, hx, if_true]; exact Rat.le_trans this (by rw [Rat.zero_add]; exact Rat.add_nonneg z5 z3)
        · have hct := fun z => hx (.inl z)
          have b1 := U_enc (k := bump y.1 p) H (C.fn (.ct x.1 s.names.length)) y0 p x.1 hct
          have b := C.bd; have b0 := C.full.bd.names
          have b3 := E_le_add (unifT (Fin 32 → Fin 256)) (A := fun _ => U (withEnc s y0 p x.1 (.base s.names.length))
              (g.addS (.base s.names.length, none)) (bump y.1 p) (F (.ct x.1 s.names.length))) (Z := fun κ => X (.ct x.1 s.names.length,
              (withEnc s y0 p x.1 (.base s.names.length), { bump y.1 p with made := (p, x.1, κ) :: y.1.made }))) z3 fun κ _ =>
            Rat.le_trans (U_made (C.fn _) ((p, x.1, κ) :: y.1.made)) (C.ih _ _ _ _ (C.full.one rfl (H.enc y0 p x.1 hct)
              (C.full.calm.enc y0 p x.1 _) rfl
              ⟨by show (s.names ++ [_]).length ≤ o + 1; simp; omega, b.ro, b.seen, b.oc⟩ rfl
              (fun kd z => by cases z; exact .inr trivial) nofun (congrArg ((p, x.1) :: ·) (w1 ▸ C.full.kmade)) w3
              (fun _ h => List.mem_cons_of_mem _ h) fun _ _ z => by
                rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e
                exact ⟨rfl, fun _ _ => ⟨_, List.mem_cons_self, rfl, rfl⟩⟩))
          rw [PF.E_one PF.unifT_mass] at b3
          simp only [A1, Z, A, hx, if_false]; exact lemH b1 b3
    have h5 : (K.enc y.2.1).E (fun x => (((named s).filter (· = x.1)).length : Rat) * w256) ≤ 2 * (N * γ * w256) := by
      have b1 := named_len s; have b2 := C.full.bd.ro; have b3 := C.cN.1; have := H.op_le; have := C.full.bd.names; have := C.full.bd.oc
      have b4 := Rat.le_trans (E_count (hK.spread _ w2) (named s)) (cast_le (show (named s).length ≤ 2 * N by omega) hγ)
      have b5 := Rat.mul_le_mul_of_nonneg_right b4 w256_nn
      rw [E_congr _ fun x => Rat.mul_comm _ _, E_mul_left, Rat.mul_comm]
      refine Rat.le_trans b5 (le_of_eq' ?_)
      rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]; rfl
    rw [E_add] at h3
    rw [E_congr (K.enc y.2.1) (g := fun x => Z x.1) fun x => by
      by_cases z : bad x.1
      · simp only [Z, if_pos z, if_pos (show x.1 ∈ s.made.map (·.2.1) ∨ x.1 ∈ s.decd from z), E_fail, E_zero]
      · simp only [Z, if_neg z, if_neg (show ¬ (x.1 ∈ s.made.map (·.2.1) ∨ x.1 ∈ s.decd) from z), if_true, ISt.again, Prog.run, E_pure]
        rfl]
    exact lemI h2 h3 (Rat.le_trans h5 t1.2.1)

end E2E.SB
