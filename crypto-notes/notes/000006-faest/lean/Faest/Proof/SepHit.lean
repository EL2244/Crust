import Faest.Proof.SepHitKeys
/-! Among trees with uniform roots and IVs, some hidden leaf key is weak. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal Tree
variable {C : Ctx} {β : Type}

namespace Hit

abbrev TS (C : Ctx) (β : Type) : Sig := ⟨C.Chal, fun _ => β⟩
abbrev Out (C : Ctx) (β : Type) := C.Chal → Block → Fresh C → β

def hOut (out : Out C β) : Handler (TS C β) (ChalSig C.P.lam) Unit := fun δ _ =>
  (bits 128).bind fun iv => C.fresh.bind fun f => (grow C δ iv 0 (items C δ) f).bind fun f => .pure (out δ iv f, ())

def wide (δ : C.Chal) : Bool := C.P.Topen < (C.revealed δ).length

theorem call_eq (out : Out C β) (D : Draw) (δ) : call (hOut out) D δ () = (bits 128).bind fun iv => C.fresh.bind fun f =>
    ((grow C δ iv 0 (items C δ) f).simulate (logged D) []).bind fun g => .pure ((out δ iv g.1, ()), g.2) := by
  have e : (C.fresh : Prog (ChalSig C.P.lam) _) = (C.fresh (S := Sig.empty)).embed := (C.lift_fresh _).symm
  simp only [call, hOut, e, simulate_bind, simulate_bits, pi_simulate_embed, pi_embed_empty, bind_assoc', pure_bind',
    simulate_pure]

theorem call_exp (out : Out C β) (D : Draw) (δ F) : (call (hOut out) D δ ()).expect F = avg fun iv => avg fun f =>
    ((grow C δ iv 0 (items C δ) f).simulate (logged D) []).expect fun g => F ((out δ iv g.1, ()), g.2) := by
  simp only [call_eq, expect_bind, expect_bits, expect_pure, C.isUnif_fresh _]

theorem all_grow' (D : Draw) (δ iv f) : All (fun g => (g.2.map (·.ins)).reverse =
    (items C δ).map fun it => pts iv (C.levelSet it.1 it.2)) ((grow C δ iv 0 (items C δ) f).simulate (logged D) []) :=
  (Sz.all_grow D δ iv 0 _ f []).mono fun _ h => by simpa using h

theorem narrow {δ : C.Chal} (h : wide δ = false) : (C.revealed δ).length ≤ C.P.Topen := by simpa [wide] using h

theorem sized (hP : ParamsOK C.P) (out : Out C β) :
    Sized (hOut out) (fun _ => True) wide (fun _ => true) C.nu C.bStar C.muBlocks where
  small δ _ _ _ := by
    refine (atMost_bits _ 0).bind (m := 0) fun iv => (atMost_fresh _).bind (m := 0) fun f =>
      (Sz.atMost_grow δ _ _ (fun it hi k => ?_) f).map _
    have h1 := Sz.pts_nodup iv (Sz.set_nodup hP hi) fun tj h => allSets_lt hP δ tj (List.mem_flatMap.2 ⟨it, hi, h⟩)
    have h2 : (pts iv (C.levelSet it.1 it.2)).length ≤ C.muBlocks := by simpa [pts] using levelSet_length it.1 it.2
    simp [h1, h2]
  all D δ _ hw _ := by
    rw [call_eq]
    refine all_bind.2 (all_of_forall (fun iv => all_bind.2 (all_of_forall (fun f =>
      (all_grow' D δ iv f).bind fun g h2 => ?_) _)) _)
    refine ⟨trivial, ?_, ?_, ?_⟩
    · exact (Sz.flat_perm h2).nodup_iff.2 (Sz.pts_nodup _ (allSets_nodup hP δ) (allSets_lt hP δ))
    · have := congrArg List.length h2
      simp only [List.length_reverse, List.length_map] at this
      simpa [this] using items_length hP (narrow hw)
    · show (g.2.flatMap (·.ins)).length ≤ _
      rw [(Sz.flat_perm h2).length_eq]; simpa [pts] using allSets_length hP (narrow hw)

theorem spread (hP : ParamsOK C.P) (out : Out C β) (D : Draw) :
    Spread (hOut out) D (fun _ => True) wide (2 * C.bStar / 2 ^ 128) := by
  intro δ _ hw _ x
  rw [call_exp]
  refine Rat.le_trans (avg_mono (g := fun iv => ind (∃ tj ∈ allSets C δ, ivAdd iv tj.1 tj.2 = x)) fun iv =>
    avg_le fun f => expect_le_on (all_grow' D δ iv f) fun g h =>
      ind_mono fun hx => List.mem_map.1 ((Sz.flat_perm h).mem_iff.1 hx)) ?_
  refine Rat.le_trans (avg_ind_exists_le_mul (ε := 1 / 2 ^ 128) _ _ fun tj _ => ?_) ?_
  · have := avg_ind_le_of_unique (p := fun iv : Block => ivAdd iv tj.1 tj.2 = x)
      fun a b ha hb => Sz.ivAdd_left_inj (ha.trans hb.symm)
    rwa [card_bitVec, Rat.natCast_pow] at this
  · have h1 : ((allSets C δ).length : Rat) ≤ C.bStar := Rat.natCast_le_natCast.2 (allSets_length hP (narrow hw))
    have h2 : (0 : Rat) ≤ C.bStar := Rat.natCast_nonneg
    grind

theorem hidden (hP : ParamsOK C.P) :
    Hidden (hOut (C := C) fun _ _ _ => ()) drawUnif (fun _ => True) wide C.bStar where
  key δ _ _ _ g _ := by
    rw [call_exp, call_exp]
    exact avg_mono fun iv => Hid.le_of_eq' (Hid.key_sum hP 0 (fun _ => g ((), ())) _ fun _ h => h)
  pair δ _ hw _ := by
    rw [call_exp]
    exact avg_le fun iv => Hid.pair_sum hP (narrow hw)

/-- Ask for the trees, and test the answers. -/
def calls (t : β → Bool) : List C.Chal → C.Adv (TS C β) Bool
  | [] => .pure true
  | δ :: l => .query (.inl δ) fun b => (calls t l).bind fun r => .pure (t b && r)

theorem calls_atMost (t : β → Bool) (P : ((TS C β).cipher C.P.lam 128).Q → Bool) (l : List C.Chal) :
    (calls t l).AtMost P (l.countP fun δ => P (.inl δ)) := by
  induction l with
  | nil => trivial
  | cons δ l ih =>
    refine atMost_query.2 ⟨fun h => by simp [h], fun b => AtMost.map ?_ _⟩
    cases h : P (.inl δ) <;> simpa [List.countP_cons, h] using ih

theorem forget (out : Out C β) (t) (φ : Tab C.P.lam 128 → List (Chal C.P.lam) → Rat) (l : List C.Chal) (T cs) :
    ((calls t l).simulate (world (hOut out) drawUnif) ((), T, cs)).expect (fun r => φ r.2.2.1 r.2.2.2) =
      ((calls (fun _ => true) l).simulate (world (hOut fun _ _ _ => ()) drawUnif) ((), T, cs)).expect
        fun r => φ r.2.2.1 r.2.2.2 := by
  induction l generalizing cs with
  | nil => rfl
  | cons δ l ih =>
    simp only [calls, simulate_query, world, expect_bind, simulate_bind, simulate_pure, expect_pure, ih]
    rw [call_exp, call_exp]

theorem unif {t : β → Bool} {out : Out C β} {x : Rat}
    (h : ∀ δ, avg (fun iv => avg fun f => ind (t (out δ iv f) = true)) = x) (l : List C.Chal) (T cs) :
    ((calls t l).simulate (world (hOut out) drawUnif) ((), T, cs)).expect (fun r => ind (r.1 = true)) = x ^ l.length := by
  induction l generalizing cs with
  | nil => exact (ind_true rfl).trans (Rat.pow_zero x).symm
  | cons δ l ih =>
    simp only [calls, simulate_query, world, expect_bind, simulate_bind, simulate_pure, expect_pure,
      Bool.and_eq_true, ind_and, expect_mul_left, ih]
    rw [call_exp, List.length_cons, Rat.pow_succ, Rat.mul_comm]
    generalize x ^ l.length = y
    rw [← h δ, ← avg_mul_right]
    refine avg_congr fun iv => ?_
    rw [← avg_mul_right]
    exact Hid.G_fresh _ fun f => ind (t (out δ iv f) = true) * y

theorem real_call (hP : ParamsOK C.P) (a : Nat) (E : C.Ciph) (δ) (F : Bool → Rat) :
    (real (hOut (flag C a)) E δ ()).expect (fun r => F r.1) =
      (seed C δ).expect fun z => F (@decide (Hit (C.withE E) a z) (Classical.propDecidable _)) := by
  simp only [real, hOut, lift_bind, lift_bits, lift_fresh, lift_pure, expect_bind, expect_bits, expect_pure,
    isUnif_fresh C _, seed]
  refine avg_congr fun iv => ?_
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  rw [← avg_head (α := C.Key) (n := 2 * C.P.L - 1) (by omega) 0, avg_fresh]
  refine avg_congr fun T => ?_
  refine (avg_congr fun u => (avg_congr fun v => (avg_congr fun w => (avg_congr fun z => ?_).trans (avg_const _)).trans
    (avg_const _)).trans (avg_const _)).trans (avg_const _)
  obtain ⟨f', h1, h2⟩ := grow_real E δ iv 0 (items C δ) ⟨T, u, v, w, z⟩
  rw [show (fun c : (ChalSig C.P.lam).Q => Prog.pure (c.2.map (E.enc c.1))) = Link.realAns E from rfl, h1, expect_pure]
  congr 1
  have k (i) (hi : i < C.P.tau) : f'.keys.getD (C.P.pos i (C.idx δ i)) 0 =
      leafKey (C.withE E) ⟨T.toArray.getD 0 0, iv, δ⟩ i :=
    (congrArg (fun f : Fresh (C.withE E) => f.keys.getD (C.P.pos i (C.idx δ i)) 0) h2).trans (keys_full (C := C.withE E) hP _ _
      ((hidden_pos_iff hP δ hi (idx_lt δ i)).2 rfl))
  rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]
  simp only [flag, Hit, Bool.and_eq_true, List.any_eq_true, List.mem_range]
  exact and_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => by rw [k i hi]; rfl)

theorem real_calls (hP : ParamsOK C.P) (a : Nat) (E : C.Ciph) (l : List C.Chal) :
    (((calls (!·) l).given E).simulate (real (hOut (flag C a)) E) ()).expect (fun r => ind (r.1 = true)) =
      (mapList (seed C) l).expect fun zs => ind (∀ z ∈ zs, ¬Hit (C.withE E) a z) := by
  induction l with
  | nil => exact (ind_true rfl).trans (ind_true (by simp)).symm
  | cons δ l ih =>
    have e : (calls (!·) (δ :: l)).given E = .query δ fun b => ((calls (!·) l).given E).bind fun r => .pure (!b && r) := by
      simp only [calls, given, lift_query, ask, query_bind, pure_bind', lift_bind, lift_pure]
    simp only [e, simulate_query, expect_bind, simulate_bind, simulate_pure, expect_pure, Bool.and_eq_true, ind_and,
      expect_mul_left, ih, mapList, List.forall_mem_cons]
    rw [real_call hP a E δ fun b => ind ((!b) = true) * _]
    simp

end Hit
open Hit

theorem someHit (h : Good C) (a : Nat) (ha : a < C.P.lam) : SomeHit C a := by
  intro l hl hq
  have hP := h.params
  obtain ⟨-, s1, s2, -⟩ := h.sizes
  have hw {β} (t : β → Bool) : (calls t l).Asks wide 0 := (calls_atMost t _ l).mono (Nat.le_of_eq
    (List.countP_eq_zero.2 fun δ hδ => by have := hl δ hδ; simpa [wide, Narrow] using this))
  have hc {β} (t : β → Bool) : (calls t l).Asks (fun _ => true) l.length :=
    (calls_atMost t _ l).mono List.countP_le_length
  have h0 {β} (t : β → Bool) : (calls t l).Calls 0 := (calls_atMost t _ l).mono (by simp)
  have hn : l.length * C.bStar * C.muBlocks ≤ 2 ^ 64 * 2 ^ 11 * 32 := Nat.mul_le_mul (Nat.mul_le_mul hq s1) s2
  have hn' : l.length * C.bStar * C.muBlocks < 2 ^ 128 := by omega
  have a1 := real_le (s := ()) (sized hP (flag C a)) (hw (!·)) trivial
  have a2 := perm_le_unif (s := ()) (sized hP (flag C a)) (hw (!·)) (hc _) trivial hn'
    (f := fun o t cs => ind (o = true) + ind (Bad t cs)) fun _ _ _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  have a3 := bad_bound (s := ()) drawUnif_ok (sized hP _) (spread hP _ _) Rat.le_refl (hidden hP) (hw fun _ => true) (hc _) (h0 _) trivial
  have a4 := chosen_bound (s := ()) drawUnif_ok (sized hP fun _ _ _ => ()) (spread hP _ _) Rat.le_refl (hw fun _ => true) (hc _) (h0 _) trivial
  have a5 := unif (t := (!·)) (out := flag C a) (fun δ => by simpa using avg_flag h ha δ) l [] []
  have a6 := forget (flag C a) (!·) (fun t cs => ind (Bad t cs)) l [] []
  unfold pWith at a1
  simp only [real_calls hP] at a1
  refine Rat.le_trans a1 (Rat.le_trans a2 ?_)
  unfold eWorld at a3 a4 ⊢
  dsimp only at a3 a4 ⊢
  rw [expect_add, a5, a6]
  clear a1 a2 a5 a6
  have γ0 := gamma_nonneg hn'
  have γ2 : gammaHidden C.bStar C.muBlocks l.length ≤ 2 := by
    have x : ((l.length * C.bStar * C.muBlocks : Nat) : Rat) ≤ ((2 ^ 64 * 2 ^ 11 * 32 : Nat) : Rat) :=
      Rat.natCast_le_natCast.2 hn
    rw [show ((2 ^ 64 * 2 ^ 11 * 32 : Nat) : Rat) = 2 ^ 80 by decide +kernel] at x
    unfold gammaHidden
    generalize ((l.length * C.bStar * C.muBlocks : Nat) : Rat) = y at x
    have := inv_anti (a := 1 / 2) (b := 1 - y / 2 ^ 128) (by decide +kernel) (by grind)
    rw [Rat.div_def 1, Rat.one_mul]
    exact Rat.le_trans this (by decide +kernel)
  have b1 : ((l.length * C.bStar : Nat) : Rat) ≤ ((2 ^ 64 * 2 ^ 11 : Nat) : Rat) :=
    Rat.natCast_le_natCast.2 (Nat.mul_le_mul hq s1)
  rw [show ((2 ^ 64 * 2 ^ 11 : Nat) : Rat) = 2 ^ 75 by decide +kernel, Rat.natCast_mul] at b1
  have b0 : (0 : Rat) ≤ l.length * C.bStar := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have b2 : (l.length * C.bStar : Rat) * (l.length * C.bStar) ≤ 2 ^ 75 * 2 ^ 75 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b1 b0) (Rat.mul_le_mul_of_nonneg_right b1 (by decide +kernel))
  have c1 : ((2 : Rat) ^ C.P.lam)⁻¹ ≤ ((2 : Rat) ^ 128)⁻¹ :=
    inv_anti (by decide +kernel) (pi_pow_mono (ρ := 2) (by decide) hP.lam_ge)
  have c0 : 0 ≤ ((2 : Rat) ^ C.P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
  generalize Prog.expect _ (fun r => ind (Bad _ _)) = X at a3 ⊢
  generalize Prog.expect _ (fun r => chosen _ _) = Y at a3 a4
  have d1 : X ≤ 1 / 2 ^ 61 := by
    refine Rat.le_trans a3 ?_
    rw [Rat.div_def]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (b := 2 ^ 23) (by simp at a4 ⊢; grind) c0) ?_
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left c1 (by decide +kernel)) (by decide +kernel)
  have d2 := Rat.mul_le_mul_of_nonneg_left d1 γ0
  grind

end Faest.Sep
