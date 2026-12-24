import Faest.QProof.IcmTreeDefs
import Faest.Proof.IdealTreeHidden
/-! A2*: the call is the tree oracle in both worlds. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap Tree
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.TreeSig d Bool} {p c qs b K : Nat}

theorem U_tcall (mu δ) : U (tcall C H (mu, δ)) = (bits 128).bind fun ivpre => C.fresh.bind fun f =>
    (Hid.G δ (ivOf C H ivpre mu) (uhOf C H (ivOf C H ivpre mu)) (items C δ) f []).bind fun g =>
      .pure (outOf C δ ivpre g.1, g.2) := by
  have e : (C.fresh : Prog (ChalSig C.P.lam) _) = (C.fresh (S := Sig.empty)).embed := (C.lift_fresh _).symm
  simp only [U, tcall, body, e, simulate_bind, simulate_bits, pi_simulate_embed, pi_embed_empty, bind_assoc', pure_bind',
    simulate_pure]

theorem expect_tcall (mu δ F) : (U (tcall C H (mu, δ))).expect F = avg fun ivpre => avg fun f =>
    (Hid.G δ (ivOf C H ivpre mu) (uhOf C H (ivOf C H ivpre mu)) (items C δ) f []).expect fun g =>
      F (outOf C δ ivpre g.1, g.2) := by
  simp only [U_tcall, expect_bind, expect_bits, expect_pure, C.isUnif_fresh _]

theorem all_unif (xs : List Block) : All (·.length = xs.length) (drawUnif xs) := by
  induction xs with
  | nil => exact rfl
  | cons x xs ih =>
    simp only [drawUnif, mapList] at ih ⊢
    exact all_bind.2 (all_of_forall (fun _ => ih.bind fun _ e => all_pure.2 (congrArg (· + 1) e)) _)

theorem all_outs {κ : Nat} {β : Type} (P : Prog (ChalSig κ) β) (cs) (h : ∀ c ∈ cs, c.outs.length = c.ins.length) :
    All (fun r => ∀ c ∈ r.2, c.outs.length = c.ins.length) (P.simulate (logged drawUnif) cs) := by
  refine all_simulate (I := fun cs : List (Chal κ) => ∀ c ∈ cs, c.outs.length = c.ins.length) (fun q cs h => ?_) P h
  exact (all_unif q.2).bind fun ys e => List.forall_mem_cons.2 ⟨e, h⟩

theorem all_ins (mu δ) : All (fun r => (r.2.flatMap (·.ins)).Perm (pts (ivOf C H r.1.ivpre mu) (allSets C δ)))
    (U (tcall C H (mu, δ))) := by
  rw [U_tcall]
  refine all_bind.2 (all_of_forall (fun ivpre => all_bind.2 (all_of_forall (fun f => ?_) _)) _)
  exact (Sz.all_grow drawUnif δ _ _ _ f []).bind fun g hg => Sz.flat_perm (by simpa [outOf] using hg)

theorem callOK (hP : ParamsOK C.P) (hs : Spread C K H) {mu δ} (h : C.isWideTree (.tree mu δ) = false) :
    CallOK (tcall C H (mu, δ)) C.bStar K := by
  have hw : (C.revealed δ).length ≤ C.P.Topen := by simpa [isWideTree] using h
  refine ⟨((all_ins mu δ).and (all_outs _ [] (by simp))).mono fun r ⟨h1, h2⟩ => ⟨?_, ?_, h2⟩, fun x => ?_, fun g => ?_⟩
  · exact h1.nodup_iff.2 (Sz.pts_nodup _ (allSets_nodup hP δ) (allSets_lt hP δ))
  · rw [h1.length_eq]; simpa [pts] using allSets_length hP hw
  · have hK : (0 : Rat) ≤ K / 2 ^ 128 := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (hs mu 0)
    refine Rat.le_trans (expect_mono_on (g := fun r => ind (∃ tj ∈ allSets C δ,
      ivAdd (ivOf C H r.1.ivpre mu) tj.1 tj.2 = x)) (all_ins mu δ) fun r h =>
        ind_mono fun hx => List.mem_map.1 (h.mem_iff.1 hx)) ?_
    simp only [expect_tcall, outOf, expect_const, avg_const]
    refine Rat.le_trans (avg_ind_exists_le_mul (ε := K / 2 ^ 128) _ _ fun tj _ => ?_) ?_
    · by_cases h : ∃ v, ivAdd v tj.1 tj.2 = x
      · obtain ⟨v, rfl⟩ := h
        exact Rat.le_trans (avg_mono fun p => ind_mono Sz.ivAdd_left_inj) (hs mu v)
      · exact avg_le fun p => by rw [ind_false fun h' => h ⟨_, h'⟩]; exact hK
    · exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (allSets_length hP hw)) hK
  · rw [expect_tcall, expect_tcall]
    exact avg_congr fun ivpre => Hid.key_sum hP ivpre g _ fun _ h => h

theorem ev_uhash (iv f) : (C.uhash iv).ev H f = f (uhOf C H iv) := by
  unfold uhash uhOf; split <;> rfl

theorem link_real (hP : ParamsOK C.P) (E : C.Ciph) (mu δ) (F) :
    (fixH H (C.treeRealE E (.tree mu δ))).expect F = (Rl (tcall C H (mu, δ)) E).expect F := by
  have hb (ivpre iv uh) (g : TreeOut C → Rat) :
      ((body δ ivpre iv uh).lift (S := ChalSig C.P.lam) (Link.realAns E)).expect g =
        avg fun f => g (down E ((C.withE E).hybOut 0 δ ivpre iv uh (up E f))) := by
    simp only [body, lift_bind, lift_fresh, expect_bind, isUnif_fresh C _]
    refine avg_congr fun f => ?_
    obtain ⟨f', h1, h2⟩ := grow_real E δ iv uh (items C δ) f
    rw [h1, ← all_real (C := C.withE E) hP]
    exact congrArg g (congrArg (fun x => down E (outOf (C.withE E) δ ivpre x)) h2)
  have e : Rl (tcall C H (mu, δ)) E = (tcall C H (mu, δ)).lift (S := ChalSig C.P.lam) (Link.realAns E) := rfl
  have eu (iv f) : ((C.withE E).uhash iv).ev H f = f (uhOf C H iv) := ev_uhash (C := C) iv f
  have eh (ivpre f) : ((C.withE E).hash .H4 ((C.withE E).zH4 ivpre mu) 128).ev H f = f (ivOf C H ivpre mu) := rfl
  rw [e, expect_fixH]
  simp only [tcall, lift_bind, lift_bits, expect_bind, expect_bits, hb, treeRealE, treeReal, Bind.bind, Pure.pure,
    ev_bind, ev_bits, ev_pure, eh, eu, hybOut_zero (C := C.withE E) hP]
  refine avg_congr fun ivpre => ?_
  rw [avg_fresh]
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  simp only [up, avg_const]
  generalize ivOf C H ivpre mu = iv
  generalize uhOf C H iv = uh
  exact (avg_head (α := C.Key) (n := 2 * C.P.L - 1) (by omega) 0 fun k => F (down E
    { ivpre := ivpre
      nodes := (C.revealed δ).map fun α => ((C.withE E).fullKeys iv k).getD α 0
      uhi := (C.withE E).prg k iv (2 ^ 31 - 1) _
      coms := Vector.ofFn fun i => ((C.withE E).leafCommit uh iv i
        (((C.withE E).fullKeys iv k).getD (C.P.pos i (C.idx δ i)) 0)).2
      hid := Vector.ofFn fun i => (C.withE E).stream iv i ((C.withE E).leafCommit uh iv i
        (((C.withE E).fullKeys iv k).getD (C.P.pos i (C.idx δ i)) 0)).1 })).symm

set_option linter.unusedVariables false in
theorem link_unif (hP : ParamsOK C.P) (mu δ) (F) :
    (fixH H (C.treeIdeal (.tree mu δ))).expect F = (U (tcall C H (mu, δ))).expect fun r => F r.1 := by
  rw [expect_fixH, expect_tcall]
  simp only [treeIdeal, Bind.bind, Pure.pure, ev_bind, ev_bits, ev_pure, ev_vec_bits]
  refine avg_congr fun ivpre => ?_
  rw [Hid.G_fresh _ fun f => F (outOf C δ ivpre f), avg_fresh]
  simp only [outOf, avg_const]
  exact (avg_select (C.revealed δ) (revealed_nodup δ) (fun a ha => ((mem_revealed δ a).1 ha).2.1) 0
    fun l => avg fun b => avg fun d => avg fun e => F ⟨ivpre, l, b, d, e⟩).symm

end Faest.QI.Tr
