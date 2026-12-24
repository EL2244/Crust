import Model.PF2.LazyRead
/-! Draws at Sample can be put off until a phase reads them. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.U E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws unifNat batchDraw baseLaw bases iid pickSeed muProg encRespProg tab

variable (E : Env) (k : FKey) (n : Nat) (O : Bytes → Y)
def StepAt (s : StL) (q : Q2) : Prop := ∀ G : A2 × St2 → Rat, (bases n).E (fun β => (under O (fun2 E k n (comp s β) q)).E G) =
  (under O (funL E k n s q)).E fun r => (bases n).E fun β => G (r.1, comp r.2 β)
theorem step_of {s q} (h : ∀ β G, (under O (fun2 E k n (comp s β) q)).E G = (under O (funL E k n s q)).E fun r => G (r.1, comp r.2 β)) :
    StepAt E k n O s q := fun G => by rw [E_congr _ fun β => h β G, E_comm]

theorem comp_K (s : StL) (β) : (comp s β).bats.map (·.K / 4) = (s.bats.map (·.K)).map (· / 4) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, bats_comp, Option.map_map]; rfl
theorem comp_congr (s : StL) {phs : List LPh} {β β' : Nat → Base} (h : ∀ b B, s.bats[b]? = some B → lay s.phs b (glue B (β b)) = lay phs b (glue B (β' b))) :
    (comp s β).bats = s.bats.mapIdx fun b B => lay phs b (glue B (β' b)) := by
  refine List.ext_getElem? fun i => ?_
  rw [bats_comp, List.getElem?_mapIdx]
  cases e : s.bats[i]? with
  | none => rfl
  | some B => exact congrArg some (h i B e)

theorem step_sample {s} (h : Inv n s) (f K H xk) : StepAt E k n O s (.sample f K H xk) := fun G => by
  by_cases c : SampleOk n f K s.kr H (s.bats.map (·.K))
  · have c' : ∀ β, 1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ (comp s β).kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧
        ((comp s β).bats.map (·.K / 4)).sum + K / 4 ≤ n := fun β => by rw [comp_K]; exact c
    have kk := sample_K c
    have lt : s.bats.length < n := by have := h.len; have := c.2.2.2.2.2.2; omega
    simp only [fun2, funL, eq_false (not_not_intro c), fun β => eq_false (not_not_intro (c' β)), if_false, under_coin, under_ret]
    let F : St2 → HBat → Rat := fun t B => G (.drawn B.d.sh (wsOf E k B), { t with bats := t.bats ++ [B] })
    refine (E_congr _ fun β => sample_law f K H xk (F (comp s β))).trans ?_
    rw [E_comm]
    refine E_congr _ fun d => ?_
    refine Eq.trans (E_comm _ _ _) (Eq.trans ?_ (bases_res lt _).symm)
    refine E_congr _ fun x => E_congr _ fun β => congrArg G ?_
    have e : (comp s β).bats = s.bats.mapIdx fun b B => lay s.phs b (glue B (setAt β s.bats.length x b)) :=
      comp_congr s fun b B hb => by rw [setAt_ne _ _ (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 hb).1)]
    refine Prod.ext ?_ ?_
    · simp only [wsOf, w_glue] <;> rfl
    · show St2.mk _ ((comp s β).bats ++ [_]) _ _ _ = St2.mk _ (List.mapIdx _ (s.bats ++ [_])) _ _ _
      rw [e, List.mapIdx_append]
      simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add, setAt_self, lay_none fun φ m => Nat.ne_of_lt (h.ph φ m).1] <;> rfl
  · have c' : ∀ β, ¬ (1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ (comp s β).kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧
        ((comp s β).bats.map (·.K / 4)).sum + K / 4 ≤ n) := fun β => by rw [comp_K]; exact c
    simp only [fun2, funL, c, c', not_false_eq_true, if_true, under_fail, E_zero]

theorem psi_iff (s : StL) (β K b I ts) : (Shape I ∧ phNo I < nPh ∧ (∀ a ∈ nonces I, a < K) ∧ ts.length = (nonces I).length ∧
    ts.Nodup ∧ (∀ t ∈ ts, t < nKit K) ∧ (∀ φ ∈ (comp s β).phs, φ.b = b → (∀ c ∈ I, c ∉ φ.I) ∧ ∀ t ∈ ts, t ∉ φ.ts) ∧
    ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ (comp s β).ret) ↔ PsiOk K b I ts (s.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.ret := by
  simp only [PsiOk, comp, List.forall_mem_map]; rfl

theorem step_psi {s} (h : Inv n s) (b I M kn ts) : StepAt E k n O s (.psi b I M kn ts) := fun G => by
  have kr : ∀ β, (comp s β).kr = s.kr := fun _ => rfl
  cases hB : s.bats[b]? with
  | none => simp only [fun2, funL, bats_comp, hB, Option.map_none, under_fail, E_zero]
  | some B =>
  cases he : s.kr.e with
  | none => simp only [fun2, funL, bats_comp, hB, kr, he, Option.map_some, under_fail, E_zero]
  | some sh =>
    have K : ∀ x, (lay s.phs b (glue B x)).K = B.K := fun _ => rfl
    by_cases c : PsiOk B.K b I ts (s.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.ret
    · have a := psi_apart h c
      have lt : b < n := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hB).1 h.cap
      have kk := nKit_le (K := B.K)
      rw [lift_mix _ (base_psi (p := phNo I) c.1.2.2.2.2.1 fun t m => by have := c.2.2.2.2.2.1 t m; omega) lt]
      simp only [funL, hB, he, c, not_true_eq_false, if_false, under_coin, under_bind, under_map]
      refine E_congr _ fun x => E_congr _ fun er => ?_
      have key : ∀ β, (under O (fun2 E k n (comp s (setAt β b (mixP (phNo I) ts x er (β b)))) (.psi b I M kn ts))).E G =
          (under O (muProg (k.key E sh) M)).E fun μ => (under O (pickSeed E (E.xa k.rho) μ (tab 10 fun e => (x e : FP))
            (((nonces I).map fun a m => B.w E k a m + kn a m).zipIdx))).E fun o => G (.p (tab 10 fun e => (x e : FP)),
              comp { s with phs := s.phs ++ [{ b := b, I := I, ts := ts, ψ := x, er := er, o := (o.mapM id).map flatP }], msgs := M :: s.msgs } β) := by
        intro β
        have ψ : (tab 10 fun e => (((lay s.phs b (glue B (mixP (phNo I) ts x er (β b)))).d.ex (8192 * phNo I + e) : Nat) : FP)) =
            tab 10 fun e => (x e : FP) := by
          unfold tab
          refine List.map_congr_left fun e m => congrArg _ ?_
          have m := List.mem_range.1 m
          have q : (8192 * phNo I + e) / 8192 = phNo I := by omega
          have r : (8192 * phNo I + e) % 8192 = e := by omega
          simp only [lay]
          rw [own_none fun φ m p => (a φ m p.1).1 (p.2.trans q)]
          simp only [Option.map_none, Option.getD_none, glue, mixP, q, r, Nat.zero_le, Nat.zero_add, m, and_self, if_true, Nat.sub_zero]
        simp only [fun2, bats_comp, hB, Option.map_some, setAt_self, kr, he, K, psi_iff, c, not_true_eq_false, if_false, under_bind, under_map, w_lay, ψ]
        refine E_congr _ fun μ => E_congr _ fun o => congrArg G (Prod.ext rfl ?_)
        let φ : LPh := { b := b, I := I, ts := ts, ψ := x, er := er, o := (o.mapM id).map flatP }
        have e := comp_congr s (phs := s.phs ++ [φ]) (β := setAt β b (mixP (phNo I) ts x er (β b))) (β' := β) fun b' B' hb => by
          by_cases z : b' = b
          · subst z; rw [hB] at hb; cases hb; rw [setAt_self]
            exact lay_psi (φ := φ) rfl B (β b') (fun ψ m e => (a ψ m e).1) c.2.2.2.2.2.1
          · rw [setAt_ne _ _ z, lay_other _ (φ := φ) (Ne.symm z)]
        show St2.mk _ (comp s _).bats _ _ _ = _
        rw [e]; simp only [comp, List.map_append] <;> rfl
      rw [E_congr _ key, E_comm]
      exact E_congr _ fun μ => E_comm _ _ _
    · simp only [fun2, funL, bats_comp, hB, Option.map_some, kr, he, K, psi_iff, c, not_false_eq_true, if_true, under_fail, E_zero]

theorem step_chalIx {s} (h : Inv n s) (b I g) : StepAt E k n O s (.chalIx b I g) := fun G => by
  rcases at_cases s b I with ⟨e, e'⟩ | ⟨B, φ, u, hB, hu, rfl, rfl, e, e'⟩
  · simp only [fun2, funL, e, e', under_fail, E_zero]
  · have m := List.mem_of_getElem? hu
    have p := (h.ph φ m).2.1.2.2.2.2.1
    have iff : ∀ x, (φ.hph.o ≠ none ∧ φ.hph.g = none ∧ g.Ok (lay s.phs φ.b (glue B x)).H) ↔
        (φ.o ≠ none ∧ φ.g = none ∧ g.Ok (φ.over B).H) := fun x => by simp only [LPh.hph, Option.map_eq_none_iff]; rfl
    by_cases c : φ.o ≠ none ∧ φ.g = none ∧ g.Ok (φ.over B).H
    · rw [lift_mix _ (base_chalIx p) (Nat.lt_of_lt_of_le (h.ph φ m).1 h.cap)]
      simp only [funL, e, if_neg (not_not_intro c), under_coin, under_ret]
      refine E_congr _ fun al => E_congr _ fun lt => E_congr _ fun β => ?_
      simp only [fun2, e', if_neg (not_not_intro ((iff _).2 c)), under_ret, setAt_self]
      let φ' : LPh := { φ with g := some (g, al, lt) }
      have m' : φ' ∈ s.phs.set u φ' := List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hu).1)
      refine congrArg G (Prod.ext (congrArg A2.terms ?_) ?_)
      · rw [lay_chalIx h.apart hu c.2.1 g, over_over c.2.1]
        exact (same_lay (h.apart.set hu _) m' B (β φ.b)).terms k (h.ph φ m).2.2 (by simp [φ']) p g c.2.2.1
      · have e := comp_congr s (phs := s.phs.set u φ') (β := setAt β φ.b (mixG (phNo φ.I) al lt (β φ.b))) (β' := β) fun b' B' hb => by
          by_cases z : b' = φ.b
          · subst z; rw [setAt_self]; exact lay_chalIx h.apart hu c.2.1 g al lt B' _
          · rw [setAt_ne _ _ z, lay_set_other hu _ (Ne.symm z)]
        show St2.mk _ (comp s _).bats _ _ _ = _
        rw [e]; simp only [comp, List.map_set] <;> rfl
    · simp only [fun2, funL, e, e', if_pos c, if_pos fun z => c ((iff _).1 z), under_fail, E_zero]

theorem step_test {s} (h : Inv n s) (b I) : StepAt E k n O s (.test b I) := step_of E k n O fun β G => by
  rcases at_cases s b I with ⟨e, e'⟩ | ⟨B, φ, u, hB, hu, rfl, rfl, e, e'⟩
  · simp only [fun2, funL, e, e', under_fail]
  · simp only [fun2, funL, e, e', (same_lay h.apart (List.mem_of_getElem? hu) B _).vs k (h.ph φ (List.mem_of_getElem? hu)).2.2]
    show (under O (if φ.o = none then _ else _)).E G = _
    split
    · simp only [under_fail]
    · simp only [under_ret]

theorem step_encResp {s} (h : Inv n s) (b I i j) : StepAt E k n O s (.encResp b I i j) := step_of E k n O fun β G => by
  rcases at_cases s b I with ⟨e, e'⟩ | ⟨B, φ, u, hB, hu, rfl, rfl, e, e'⟩
  · simp only [fun2, funL, e, e', under_fail]
  · have m := List.mem_of_getElem? hu
    have S := same_lay h.apart m B (β φ.b)
    have sh := (h.ph φ m).2.1; have ft := (h.ph φ m).2.2
    simp only [fun2, funL, e, e']
    cases hg : φ.g with
    | none => have : φ.hph.g = none := by simp only [LPh.hph, hg]; rfl
              simp only [this, under_fail]
    | some x =>
      have : φ.hph.g = some x.1 := by simp only [LPh.hph, hg]; rfl
      simp only [this]
      cases hr : φ.hph.rows[j]? with
      | none => simp only [under_fail]
      | some y =>
        have lt : j < 6 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hr).1 (rows_le ft)
        simp only [S.keyAt (by simp [hg]) sh.2.2.2.2.1 x.1 i lt, S.z k, S.H]
        split
        · simp only [under_fail]
        · simp only [under_map]

theorem step_key {s} (h : Inv n s) (b I i j x) : StepAt E k n O s (.key b I i j x) := step_of E k n O fun β G => by
  rcases at_cases s b I with ⟨e, e'⟩ | ⟨B, φ, u, hB, hu, rfl, rfl, e, e'⟩
  · simp only [fun2, funL, e, e', under_fail]
  · have m := List.mem_of_getElem? hu
    have S := same_lay h.apart m B (β φ.b)
    have sh := (h.ph φ m).2.1; have ft := (h.ph φ m).2.2
    simp only [fun2, funL, e, e']
    cases hg : φ.g with
    | none => have : φ.hph.g = none := by simp only [LPh.hph, hg]; rfl
              simp only [this, under_fail]
    | some y =>
      have : φ.hph.g = some y.1 := by simp only [LPh.hph, hg]; rfl
      simp only [this, S.H]
      by_cases c : i ∈ (φ.over B).H ∧ j < φ.hph.rows.length
      · simp only [if_neg (not_not_intro c), S.keyAt (by simp [hg]) sh.2.2.2.2.1 y.1 i (Nat.lt_of_lt_of_le c.2 (rows_le ft))]
        split <;> simp only [under_ret] <;> rfl
      · simp only [if_pos c, under_fail]

theorem step_all {s} (h : Inv n s) (q) : StepAt E k n O s q := by
  cases q with
  | hash x => exact step_of E k n O fun β G => by simp only [fun2, funL, under_map]
  | kg q => exact step_of E k n O fun β G => by simp only [fun2, funL, under_coin, under_ret]; rfl
  | sample f K H xk => exact step_sample E k n O h f K H xk
  | psi b I M kn ts => exact step_psi E k n O h b I M kn ts
  | test b I => exact step_test E k n O h b I
  | chalIx b I g => exact step_chalIx E k n O h b I g
  | encResp b I i j => exact step_encResp E k n O h b I i j
  | key b I i j x => exact step_key E k n O h b I i j x

theorem «lazy» : StLazy := fun E k n A O => by
  unfold game2 gameL
  simp only [under_bind, under_via]
  have := ksim_down (st := fun t q => under O (funL E k n t q)) (st' := fun t q => under O (fun2 E k n t q))
    (fun s => (bases n).map (comp s)) (Inv n) (fun s q r h hr => (inv_keep E k n s q h).supp O hr)
    (fun s q h G _ => by simp only [E_map]; exact le_of_eq' (step_all E k n O h q G)) A {}
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
    (fun r => (under O (finish E k r.2.kr r.1 r.2.msgs)).E ind) fun _ => E_nonneg _ ind_nonneg
  simp only [E_map] at this
  have e : ∀ β, comp {} β = {} := fun _ => rfl
  have e' : ∀ s β, (comp s β).msgs = s.msgs := fun _ _ => rfl
  have e'' : ∀ s β, (comp s β).kr = s.kr := fun _ _ => rfl
  simpa only [e, e', e'', E_one (bases_mass n)] using this

end E2E.PF2
