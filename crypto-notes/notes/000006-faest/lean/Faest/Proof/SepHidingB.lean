import Faest.Proof.SepHidingA
import Faest.Proof.SepSimIntro
import Faest.Proof.IdealPrp
/-! A2 and A2* fail relative to the oracle. -/
namespace Faest.Sep.Hiding
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge
variable {C : Ctx} {a : Nat}

theorem lift_ro {S : Sig} {α : Type} {g : Query → Prog S C.Ans} {O : (q : S.Q) → Prog C.O (S.R q)}
    (h : ∀ q, (g q).lift O = ask (S := C.O) q) (p : Prog C.O α) : (p.lift (S := C.O) g).lift O = p := by
  rw [lift_lift]; exact (congrArg (p.lift ·) (funext h)).trans (lift_id p)

theorem atMost_h4 (p : Block) {mu mu' : C.Mu} (h : mu ≠ mu') (n) :
    (C.hash .H4 (C.zH4 p mu) n).AtMost (S := C.O) (isMu C mu') 0 :=
  (SimBad.atMost_hash ..).mono (by simp [isMu_zH4, h])

theorem atMost_uhash (iv) (mu : C.Mu) : (C.uhash iv).AtMost (S := C.O) (isMu C mu) 0 := by
  unfold uhash; split
  · trivial
  · exact (SimBad.atMost_hash ..).mono (by simp [isMu])

/-! ### A2 -/

def leafSet (C : Ctx) (i : Nat) : List (Nat × Nat) := prgSet (i + C.P.L - 1) (if C.P.em then C.P.ncom else 4 * C.P.lam)

def comOf (C : Ctx) (b : List Block) : C.Com :=
  if C.P.em then join _ 0 b else
    let s := join (4 * C.P.lam) 0 b
    (C.leafHash 0 (s.extractLsb' 0 C.P.lam) (s.extractLsb' C.P.lam _)).setWidth _

theorem comOf_real (iv r i) : comOf C (C.realBlocks iv r (leafSet C i)) = (C.leafCommit 0 iv i r).2 := by
  unfold comOf leafSet leafCommit
  split <;> simp only [sr_join00]

def muRound (C : Ctx) (mu : C.Mu) : Prog C.MuSig (List (Item C)) :=
  (ask (S := C.MuSig) (.new mu ((List.range C.P.tau).map (leafSet C)))).bind fun o =>
    ((C.hash .H4 (C.zH4 o.1 mu) 128).lift (S := C.O) fun q => ask (S := C.MuSig) (.ro q)).bind fun iv =>
      .pure (((List.range C.P.tau).zip o.2).map fun ib => (0, iv, ib.1, comOf C ib.2))

theorem muRound_length (mu) : All (·.length ≤ C.P.tau) (muRound C mu) :=
  all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => by simp; omega) _)) _)

theorem muRound_asks {P : MuQ C → Bool} (h : ∀ q, P (.ro q) = false) (mu) :
    (muRound C mu).AtMost P (if P (.new mu ((List.range C.P.tau).map (leafSet C))) then 1 else 0) :=
  (atMost_ask (S := C.MuSig) _).bind (m := 0) fun _ =>
    AtMost.map (atMost_lift_zero (S := C.O) (fun q => (atMost_ask (S := C.MuSig) (.ro q)).mono (by simp [h])) _) _

theorem muRound_ro (g mu) : (muRound C mu).AtMost (isMuRO g) 1 :=
  AtMost.bind0 (atMost_ask (S := C.MuSig) _) fun _ => AtMost.map
    (((atMost_ask (S := C.MuSig) (.ro _)).mono (by split <;> omega)).map _) _

theorem sets_ok (hg : Good C) (mu) : C.badNew C.muBlocks (.new mu ((List.range C.P.tau).map (leafSet C))) = false := by
  have := hg.params.L_lt; have := hg.params.lam_le; have := Params.L_ge hg.params; have := hg.params.tau_ge
  have hb : nblk (if C.P.em then C.P.ncom else 4 * C.P.lam) ≤ nblk (4 * C.P.lam) := by
    unfold nblk Params.ncom; split <;> omega
  simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
    List.length_range, Nat.le_refl, true_and, List.mem_map, List.mem_range, ← List.flatMap_def]
  refine ⟨⟨?_, nodup_flatMap_of List.nodup_range (fun _ => prgSet_nodup _ _) fun i j b h h' => ?_⟩, fun x hx => ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    rw [leafSet, prgSet_length]; unfold muBlocks; omega
  · have := (mem_prgSet.1 h).1; have := (mem_prgSet.1 h').1; omega
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    have := List.mem_range.1 hi
    have := mem_prgSet.1 hx
    unfold nblk at *; omega

theorem one_sub_nonneg (a : Nat) : (0 : Rat) ≤ 1 - 1 / 2 ^ a ∧ (1 - 1 / 2 ^ a : Rat) ≤ 1 := by
  have h := avg_low (Nat.le_refl a)
  have h1 := avg_le (f := fun r : BitVec a => ind ((r.toNat % 2 ^ a == 0) = true)) fun _ => ind_le_one _
  have h2 := avg_nonneg (f := fun r : BitVec a => ind ((r.toNat % 2 ^ a == 0) = true)) fun _ => ind_nonneg _
  grind

theorem avg_not {β : Type} [Enum β] [Nonempty β] (P : β → Prop) : avg (fun b => ind (¬P b)) = 1 - avg fun b => ind (P b) := by
  rw [← Prp.avg_not]
  exact avg_congr fun b => by by_cases h : P b <;> simp only [ind, h] <;> grind

theorem keys_le (ha : a < C.P.lam) (iv) (l : List Nat) (c : Cache C.P.M) {F : List (List Block) × Cache C.P.M → Rat} {k : Rat}
    (hk : 0 ≤ k)
    (hF : ∀ bs, F (bs, c) ≤ k * ind (¬∃ ib ∈ l.zip bs, ∃ r, C.weak a r = true ∧ ib.2 = C.realBlocks iv r (leafSet C ib.1))) :
    wp (mapList (C.encSet iv) (l.map (leafSet C))) c F ≤ k * (1 - 1 / 2 ^ a) ^ l.length := by
  induction l generalizing F k with
  | nil => exact Rat.le_trans (hF _) (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (ind_le_one _) (by simp)) hk)
  | cons i l ih =>
    simp only [List.map_cons, mapList, encSet, wp_bind, wp_bits, wp_pure]
    refine Rat.le_trans (avg_mono fun r => ih (k := k * ind (¬C.weak a r = true)) (Rat.mul_nonneg hk (ind_nonneg _))
      fun bs => Rat.le_trans (hF _) ?_) ?_
    · rw [Rat.mul_assoc, ← ind_and]
      exact Rat.mul_le_mul_of_nonneg_left (ind_mono fun h =>
        ⟨fun w => h ⟨_, .head _, r, w, rfl⟩, fun ⟨ib, x, y⟩ => h ⟨ib, .tail _ x, y⟩⟩) hk
    · rw [avg_mul_right, avg_mul_left, avg_not, List.length_cons, Rat.pow_succ]
      unfold weak
      rw [avg_low (Nat.le_of_lt ha)]
      exact Tree.Hid.le_of_eq' (by grind)

theorem p1_le (a : Nat) : 0 ≤ 1 - C.p1 a := by
  have h := one_sub_nonneg a
  have h1 : 0 ≤ (1 - 1 / 2 ^ a : Rat) ^ C.P.tau := Rat.pow_nonneg h.1
  have h2 := (one_sub_nonneg C.g).1
  have h3 := (one_sub_nonneg C.g).2
  have := Rat.mul_nonneg h1 (show (0 : Rat) ≤ 1 / 2 ^ C.g by grind)
  unfold p1
  grind

theorem muRound_real (E : C.Ciph) (mu) : (muRound C mu).lift (C.muReal E) = (bits 128).bind fun p =>
    (C.hash .H4 (C.zH4 p mu) 128).bind fun iv =>
      (mapList ((C.withE E).encSet iv) ((List.range C.P.tau).map (leafSet C))).bind fun bs =>
        (C.hash .H4 (C.zH4 p mu) 128).bind fun iv =>
          .pure (((List.range C.P.tau).zip bs).map fun ib => (0, iv, ib.1, comOf C ib.2)) := by
  have e {α} (p : Prog C.O α) : (p.lift (S := C.O) fun q => ask (S := C.MuSig) (.ro q)).lift (C.muReal E) = p :=
    lift_ro (fun q => lift_ask (S := C.MuSig) _ _) p
  rw [muRound, lift_bind, lift_ask (S := C.MuSig)]
  simp only [lift_bind, e, lift_pure, muReal, muOracle, bind_eq, pure_eq, ite_true, bind_assoc', pure_bind']
  rfl

theorem mu_round (hg : Good C) (ha : a < C.P.lam) (E : C.Ciph) (mu c) (h : Fresh mu c) :
    wp ((muRound C mu).lift (C.muReal E)) c (fun r => ind (¬∃ x ∈ r.1, Opens C a E x)) ≤ 1 - C.p1 a := by
  simp only [muRound_real, wp_bind, wp_bits, wp_pure]
  refine avg_le fun ivpre => Rat.le_trans (wp_iv hg h ivpre
    (G := fun iv => 1 - ind (C.aligned iv = true) * (1 - (1 - 1 / 2 ^ a) ^ C.P.tau)) fun iv c' he => ?_) ?_
  · by_cases hal : C.aligned iv = true
    · refine Rat.le_trans (keys_le (C := C.withE E) (k := 1) ha iv _ c' (by decide) fun bs => ?_) ?_
      · rw [Rat.one_mul]
        refine Rat.le_trans (Tree.Hid.le_of_eq' (wp_of_evalIn he _)) (ind_mono fun h' ⟨ib, x, r, w, e⟩ => h' ?_)
        exact ⟨_, List.mem_map.2 ⟨ib, x, rfl⟩, hal, r, w, by rw [e]; exact (comOf_real (C := C.withE E) ..).symm⟩
      · rw [ind_true hal, List.length_range]; grind
    · rw [ind_false hal, Rat.zero_mul]
      exact wp_le _ _ fun _ => wp_le _ _ fun _ => Rat.le_trans (ind_le_one _) (by grind)
  · rw [Prp.avg_not, avg_mul_right]
    unfold aligned p1
    rw [avg_low (g_le hg)]
    exact Tree.Hid.le_of_eq' (by grind)

theorem mu_quiet (E : C.Ciph) (mu mu') (h : mu ≠ mu') : ((muRound C mu).lift (C.muReal E)).AtMost (isMu C mu') 0 := by
  rw [muRound_real]
  refine AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_h4 _ h _) fun _ => AtMost.bind0 ?_
    fun _ => (atMost_h4 _ h _).map _
  exact (atMost_mapList (n := 0) fun _ _ => (atMost_bits _ _).map _).mono (by simp)

/-! ### A2* -/

def treeRound (C : Ctx) (mu : C.Mu) : Prog C.TreeSig (List (Item C)) :=
  (ask (S := C.TreeSig) (.tree mu 0)).bind fun o =>
    ((C.hash .H4 (C.zH4 o.ivpre mu) 128).lift (S := C.O) fun q => ask (S := C.TreeSig) (.ro q)).bind fun iv =>
    ((C.uhash iv).lift (S := C.O) fun q => ask (S := C.TreeSig) (.ro q)).bind fun uh =>
      .pure ((List.range C.P.tau).map fun i => (uh, iv, i, o.coms.getD i 0))

theorem treeRound_length (mu) : All (·.length ≤ C.P.tau) (treeRound C mu) :=
  all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => by simp) _)) _)) _)

theorem treeRound_asks {P : TreeQ C → Bool} (h : ∀ q, P (.ro q) = false) (mu) :
    (treeRound C mu).AtMost P (if P (.tree mu 0) then 1 else 0) :=
  have z {α} (p : Prog C.O α) : (p.lift (S := C.O) fun q => ask (S := C.TreeSig) (.ro q)).AtMost P 0 :=
    atMost_lift_zero (S := C.O) (fun q => (atMost_ask (S := C.TreeSig) (.ro q)).mono (by simp [h])) _
  (atMost_ask (S := C.TreeSig) _).bind (m := 0) fun _ => AtMost.bind0 (z _) fun _ => (z _).map _

theorem treeRound_ro (g mu) : (treeRound C mu).AtMost (isTreeRO g) 1 := by
  refine AtMost.bind0 (atMost_ask (S := C.TreeSig) _) fun _ => ?_
  unfold uhash
  cases C.P.em <;> cases g <;> simp [Ctx.hash, ask, Prog.lift, Prog.bind, AtMost, isTreeRO]

theorem narrow_zero (hg : Good C) : Narrow C 0 := by simpa [Narrow] using ((admissible_iff hg.params _).1 hg.zero).2

noncomputable def miss (C : Ctx) (a : Nat) (E : C.Ciph) : Rat := (seed C 0).expect fun z => ind (¬Hit (C.withE E) a z)

theorem miss_pow (E : C.Ciph) (n : Nat) : (mapList (seed C) (List.replicate n 0)).expect
    (fun zs => ind (∀ z ∈ zs, ¬Hit (C.withE E) a z)) = miss C a E ^ n := by
  induction n with
  | zero => exact (ind_true (by simp)).trans (by simp)
  | succ n ih =>
    simp only [List.replicate_succ, mapList, expect_bind, expect_pure, List.forall_mem_cons, ind_and, expect_mul_left, ih,
      Rat.mul_comm _ (miss C a E ^ n), Rat.pow_succ]
    rfl

theorem treeRound_real (E : C.Ciph) (mu) : (treeRound C mu).lift (C.treeRealE E) = (bits 128).bind fun p =>
    (bits C.P.lam).bind fun r => (C.hash .H4 (C.zH4 p mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
      (C.hash .H4 (C.zH4 p mu) 128).bind fun iv' => (C.uhash iv').bind fun uh' =>
        .pure ((List.range C.P.tau).map fun i => (uh', iv', i, (Vector.ofFn fun i : Fin C.P.tau =>
          ((C.withE E).leafCommit uh iv i (leafKey (C.withE E) ⟨r, iv, 0⟩ i)).2).getD i 0)) := by
  have e {α} (p : Prog C.O α) : (p.lift (S := C.O) fun q => ask (S := C.TreeSig) (.ro q)).lift (C.treeRealE E) = p :=
    lift_ro (fun q => lift_ask (S := C.TreeSig) _ _) p
  rw [treeRound, lift_bind, lift_ask (S := C.TreeSig)]
  simp only [lift_bind, e, lift_pure, treeRealE, treeReal, bind_eq, pure_eq, bind_assoc', pure_bind']
  rfl

theorem tree_round (hg : Good C) (E : C.Ciph) (mu c) (h : Fresh mu c) :
    wp ((treeRound C mu).lift (C.treeRealE E)) c (fun r => ind (¬∃ x ∈ r.1, Opens C a E x)) ≤ miss C a E := by
  simp only [treeRound_real, wp_bind, wp_bits, wp_pure, miss, seed, expect_bind, expect_bits, expect_pure]
  refine avg_le fun ivpre => ?_
  rw [avg_comm]
  refine avg_mono fun r => wp_iv hg h ivpre fun iv c' he => ?_
  refine expect_le_on ((run_evalIn (noCoin_uhash iv) c').and (run_suffix _ c')) fun u hu => ?_
  refine Rat.le_trans (Tree.Hid.le_of_eq' ((wp_of_evalIn (evalIn_ext hu.2.2 he).1 _).trans (wp_of_evalIn hu.1 _)))
    (ind_mono fun h' ⟨hal, i, hi, w⟩ => h' ?_)
  exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hal, _, w, by
    dsimp only; rw [vector_ofFn_getD _ _ hi]⟩

theorem tree_quiet (E : C.Ciph) (mu mu') (h : mu ≠ mu') : ((treeRound C mu).lift (C.treeRealE E)).AtMost (isMu C mu') 0 := by
  rw [treeRound_real]
  exact AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_h4 _ h _) fun _ => AtMost.bind0 (atMost_uhash _ _) fun _ =>
    AtMost.bind0 (atMost_h4 _ h _) fun _ => (atMost_uhash _ _).map _

end Faest.Sep.Hiding

namespace Faest.Sep
open Prog Ctx Ideal Ideal.Forge Sep.Hiding

theorem brkBreaksHiding_of (hW : ∀ C, Good C → Window C) (hK : ∀ C, Good C → ∀ a, a < C.P.lam → SomeHit C a) :
    BrkBreaksHiding := forBrk_of fun _ C a hg h1 ha qs hq => by
  intro pr Cheap
  have lm := collect_length (muRound_length (C := C)) qs
  have lt := collect_length (treeRound_length (C := C)) qs
  refine ⟨⟨up (test C a (collect (muRound C) qs)), ⟨calls_up _, test_uses lm, test_asks ?_, test_asks ?_,
      fun g => test_asks (by simpa using collect_asks (c := 1) (muRound_ro g) qs)⟩, ?_, ?_, ?_⟩,
    up (test C a (collect (treeRound C) qs)), ⟨calls_up _, test_uses lt, test_asks ?_, test_asks ?_,
      fun g => test_asks (by simpa using collect_asks (c := 1) (treeRound_ro g) qs)⟩, ?_, ?_⟩
  · simpa using collect_asks (c := 1) (fun mu => muRound_asks (P := C.isNew) (fun _ => rfl) mu) qs
  · simpa using collect_asks (c := 0) (fun mu => (muRound_asks (P := C.badNew C.muBlocks) (fun _ => rfl) mu).mono
      (by simp [sets_ok hg])) qs
  · refine Rat.le_trans ?_ (Tree.Hid.le_of_eq' (pr_test _).symm)
    refine Rat.le_trans ?_ (icm_mono fun E => real_ge hg hq (p1_le a) (mu_round hg ha E) (mu_quiet E))
    rw [icm, expect_const]; exact Rat.le_refl
  · exact Rat.le_trans (Tree.Hid.le_of_eq' (pr_test _)) (ideal_le hg (hW C hg) h1 ha hq (all_lift lm _))
  · exact Rat.le_trans (Tree.Hid.le_of_eq' (pr_test _)) (ideal_le hg (hW C hg) h1 ha hq (all_lift lm _))
  · simpa using collect_asks (c := 1) (fun mu => treeRound_asks (P := C.isTree) (fun _ => rfl) mu) qs
  · have := narrow_zero hg
    simpa using collect_asks (c := 0) (fun mu => (treeRound_asks (P := C.isWideTree) (fun _ => rfl) mu).mono
      (by rw [isWideTree, decide_eq_false (Nat.not_lt.2 this)]; exact Nat.le_refl _)) qs
  · refine Rat.le_trans ?_ (Tree.Hid.le_of_eq' (pr_test _).symm)
    have k := hK C hg a ha (List.replicate qs 0) (fun δ h => (List.mem_replicate.1 h).2 ▸ narrow_zero hg) (by simpa using hq)
    simp only [miss_pow, List.length_replicate] at k
    refine Rat.le_trans ?_ (icm_mono fun E => real_ge hg hq (q := miss C a E) (expect_nonneg _ fun _ => ind_nonneg _)
      (tree_round hg E) (tree_quiet E))
    rw [icm, Prp.expect_not]
    have : (1 : Rat) / 2 ^ 60 ≤ 1 / 2 ^ 50 := by decide +kernel
    unfold icm at k
    grind
  · exact Rat.le_trans (Tree.Hid.le_of_eq' (pr_test _)) (ideal_le hg (hW C hg) h1 ha hq (all_lift lt _))

end Faest.Sep
