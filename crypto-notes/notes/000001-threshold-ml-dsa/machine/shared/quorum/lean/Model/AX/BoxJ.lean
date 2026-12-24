import Model.AX.BoxEnc
/-! The steps on boxJ read only what Same keeps; static calls and reads. -/
namespace E2E.AX.BJ
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

def NoEnc (x : BQ K) : Prop := ∀ sv tk i j p, x ≠ .enc sv tk i j p
section
variable (bx : ISt K → BQ K → KP K (BA K × ISt K)) (s : ISt K) (k : KS K) (l : Lg K) (Φ : BAX K × (ISt K × KX K) → Rat)
theorem x_q {x : BQ K} (h : NoEnc x) : (xstep bx nk cm (s, k, l) (.q x)).E Φ =
    (Prog.wrap bx (kst K nk cm) (s, k) x).E fun y => Φ (.a y.1, y.2.1, y.2.2, l) := by
  unfold Prog.wrap; rw [E_map]
  cases x <;> first | exact absurd rfl (h _ _ _ _ _) | exact E_map _ _ _
theorem x_trees : (xstep bx nk cm (s, k, l) .trees).E Φ = Φ (.names (s.names.map fun n => if isTree n then n else .val []), s, k, l) := E_pure _ _
theorem x_log : (xstep bx nk cm (s, k, l) .log).E Φ = Φ (.log l, s, k, l) := E_pure _ _
theorem x_key (p) : (xstep bx nk cm (s, k, l) (.key p)).E Φ = (wk nk k p).E fun y => Φ (.key y.2.1 y.2.2, s, y.1, l) :=
  (E_withKey k p _ Φ).trans (E_congr _ fun _ => E_pure _ _)
end

theorem enc_or (x : BQ K) : NoEnc x ∨ ∃ sv tk i j p, x = .enc sv tk i j p := by
  cases x <;> first | exact .inr ⟨_, _, _, _, _, rfl⟩ | exact .inl fun _ _ _ _ _ e => nomatch e
variable {F : BAX K → Lg K → RS K → Rat}
theorem l_q {x : BQ K} (h : NoEnc x) (l : Lg K) :
    stepL cd nk cm (.q x) F l = fun r => (rstep cd nk cm r x).E fun y => F (.a y.1) l y.2 := funext fun r => by
  simp only [stepL, x_q _ _ _ _ _ h]; rfl
theorem fn_stepL (hF : ∀ a l, Fn (F a l)) (q : BQX K) (l : Lg K) : Fn (stepL cd nk cm q F l) := by
  have b : ∀ (d : Dist (BAX K × (ISt K × KX K))), 0 ≤ d.E (fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)) ∧
      d.E (fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)) ≤ 1 := fun d =>
    ⟨E_nonneg _ fun _ => (hF _ _).nn _, E_le_const _ (by decide) fun _ _ => (hF _ _).le _⟩
  have bd : ∀ r, 0 ≤ stepL cd nk cm q F l r ∧ stepL cd nk cm q F l r ≤ 1 := fun r => by
    cases q <;> first | exact b _ | skip
    unfold stepL; dsimp only; split
    · exact ⟨(hF _ _).nn _, (hF _ _).le _⟩
    · exact ⟨by decide, Rat.le_refl⟩
  refine ⟨fun r r' h => ?_, fun r => (bd r).1, fun r => (bd r).2⟩
  cases q with
  | q x =>
    rcases enc_or x with e | ⟨cv, tk, i, j, p, rfl⟩
    · rw [l_q e]; exact (Fn.step (fun a => hF (.a a) l) x).resp r r' h
    · exact (fn_enc hF l cv tk i j p).resp r r' h
  | pad => simp only [stepL, X_pad]; exact (Fn.pushH (fun a => hF (.a a) l) _).resp r r' h
  | give v => simp only [stepL, X_give]; exact (Fn.pushH (fun a => hF (.a a) l) _).resp r r' h
  | dup a =>
    simp only [stepL, X_dup]
    rw [← h.name]; exact (Fn.pushH (fun a => hF (.a a) l) _).resp r r' h
  | «open» a =>
    unfold stepL; dsimp only; rw [← h.name]; split
    · exact (hF _ _).resp _ _ h
    · rfl
  | plant sv tk i j e m => exact (fn_plant hF l sv tk i j e m).resp r r' h
  | trees =>
    simp only [stepL, x_trees]
    rw [← h.names]; exact (hF _ _).resp _ _ h
  | key p =>
    simp only [stepL, x_key]
    rw [← h.kem]; exact E_congr _ fun y => (hF _ _).resp _ _ (h.kem' _)
  | log => simp only [stepL, x_log]; exact (hF _ _).resp r r' h

theorem st_q {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) {x : BQ K} (e : NoEnc x) {h s g k l c o N M X B}
    (C : CtxX cd h s g k c o N M (.q x) F X B) : GoalX cd nk cm s g k l (.q x) F X B (cost γ N M x) := by
  unfold GoalX; rw [l_q e, x_q _ s k l X e]
  exact step_all (F := fun a => F (.a a) l) (X := fun y => X (.a y.1, y.2.1, y.2.2, l)) hK hγ
    ⟨C.full, fun a => C.fn _ l, fun _ => C.hX _, C.hB, C.hc, C.ho, C.fair.1, fun a s' g' k' H => C.ih (.a a) l s' g' k' H⟩
    fun a z => absurd z (C.fair.2.1 a)
theorem st_trees : StX (K := K) .trees fun _ => 0 := fun cd nk cm h s g k l c o N M F X B C => by
  unfold GoalX; rw [x_trees, Rat.add_zero]
  refine Rat.le_trans (U_mono fun G _ r hr => le_of_eq' ?_) (C.ih _ l s g k C.full)
  simp only [stepL, x_trees]
  rw [hr.names, List.map_map]
  refine congrArg (fun z => F (.names z) l r) (List.map_congr_left fun n _ => ?_)
  show (if isTree (rn s g G n) then rn s g G n else _) = _
  unfold rn; by_cases t : isTree n
  · simp only [if_pos t]
  · simp only [if_neg t]; exact if_neg id
theorem st_log : StX (K := K) .log fun _ => 0 := fun cd nk cm h s g k l c o N M F X B C => by
  unfold GoalX; rw [x_log, Rat.add_zero]
  exact Rat.le_trans (U_mono fun G _ r _ => le_of_eq' (by simp only [stepL, x_log])) (C.ih _ l s g k C.full)
theorem st_key (p) : StX (K := K) (.key p) fun _ => 0 := fun cd nk cm h s g k l c o N M F X B C => by
  unfold GoalX; rw [x_key, Rat.add_zero]
  have H := C.full
  refine Rat.le_trans (U_bind (wk nk k p) (fun _ => s) (fun _ => g) (fun _ => rfl) (fun y => y.1) (fun y => F (.key y.2.1 y.2.2) l)
    (fun _ => C.fn _ _) fun G hg r hr => ⟨fun y => (r.1, kemOf s y.1 G), le_of_eq' ?_, fun y _ => ⟨hg, rel_kem hr _⟩⟩)
    (E_le_add _ C.hB fun y hy => C.ih _ l s g y.1
      ⟨H.inv, H.calm, H.cd, H.bd, H.len, H.shape, (wk_supp H.keys hy).1 ▸ H.kmade, (wk_supp H.keys hy).2.2, H.card, H.vkat⟩)
  simp only [stepL, x_key]; rw [hr.kem, wk_kemOf]

end E2E.AX.BJ
