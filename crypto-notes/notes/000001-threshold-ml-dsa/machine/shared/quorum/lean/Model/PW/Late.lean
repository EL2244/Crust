import Model.PW.Stmt
import Model.PF2.LinkA
/-! Draws at Sample can be put off until the batch turns ready. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local irreducible] unifT draws unifNat batchDraw baseLaw bases pickSeed muProg shut tab form back keyOf
namespace Late

theorem w_glue (E k) (B : HBat) (x : Base) : (glue B x).w E k = B.w E k := rfl
noncomputable def lay (s : StH) (β : Nat → Base) (b : Nat) (B : HBat) : HBat := if s.vw b = none then glue B (β b) else B
noncomputable def comp (s : StH) (β : Nat → Base) : StH := { s with bats := s.bats.mapIdx (lay s β) }
theorem comp_get (s : StH) (β b) : (comp s β).bats[b]? = (s.bats[b]?).map (lay s β b) := List.getElem?_mapIdx
theorem comp_K (s : StH) (β) : (comp s β).bats.map (·.K / 4) = (s.bats.map (·.K)).map (· / 4) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, comp_get, Option.map_map]
  refine congrArg (Option.map · _) (funext fun B => ?_)
  simp only [Function.comp, lay]; split <;> rfl
structure Inv (n : Nat) (s : StH) : Prop where
  len : s.bats.length ≤ ((s.bats.map (·.K)).map (· / 4)).sum
  cap : s.bats.length ≤ n
  vw : ∀ b, s.bats.length ≤ b → s.vw b = none

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {sh : Nat → Fq}
theorem work_only (s : StH) (b B V i w) : Only O (fun r => r.2.bats = s.bats ∧ r.2.vw = s.vw) (work E k sh s b B V i w) := by
  cases w with
  | test I cs =>
    simp only [work]; split
    · refine only_bind _ fun μ => only_bind _ fun o => ?_
      split
      · exact only_fail
      · exact ⟨rfl, rfl⟩
    · exact only_fail
  | _ => simp only [work]; repeat' split
         all_goals first | exact only_fail | exact only_map _ fun _ => ⟨rfl, rfl⟩ | exact ⟨rfl, rfl⟩
theorem work_bats (s : StH) (l b B V i w) (G : AH × StH → Rat) : (under O (work E k sh { s with bats := l } b B V i w)).E G =
    (under O (work E k sh s b B V i w)).E fun r => G (r.1, { r.2 with bats := l }) := by
  have a : ∀ I, StH.at { s with bats := l } b I = s.at b I := fun _ => rfl
  cases w with
  | test I cs =>
    simp only [work, a]; split
    · simp only [under_bind]
      refine E_congr _ fun μ => E_congr _ fun o => ?_
      split <;> simp only [under_fail, under_ret]
    · simp only [under_fail]
  | _ => simp only [work, a]; repeat' split
         all_goals simp only [under_fail, under_ret, under_map]

theorem sample_K {n f K kr H Ks} (h : SampleOk n f K kr H Ks) : K = 32 := h.2.2.1
theorem set_K {l : List HBat} {b B} (h : l[b]? = some B) (x) : (l.set b (glue B x)).map (·.K) = l.map (·.K) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · next e => subst e; rw [if_pos (List.getElem?_eq_some_iff.1 h).1, h]; rfl
  · rfl
theorem keep (s : StH) (q) (h : Inv n s) : Only O (fun r => Inv n r.2) (funR E k n s q) := by
  cases q with
  | hash x => exact only_map _ fun _ => h
  | kg q => exact fun _ _ => ⟨h.len, h.cap, h.vw⟩
  | sample f K H xk =>
    simp only [funR]; split
    · exact only_fail
    · next c =>
      have c := Classical.not_not.1 c
      have k := sample_K c; have l := h.len; have c6 := c.2.2.2.2.2.2
      refine fun d _ => ⟨?_, ?_, fun b m => h.vw b ?_⟩
      · simp only [List.length_append, List.map_append, List.sum_append, List.length_cons, List.length_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append] at m; omega
  | ready b V =>
    simp only [funR]; split
    · next B hB =>
      split
      · exact only_fail
      · refine fun x _ => ⟨?_, ?_, fun b' m => ?_⟩
        · simp only [set_K hB, List.length_set]; exact h.len
        · simp only [List.length_set]; exact h.cap
        · simp only [List.length_set] at m
          have := (List.getElem?_eq_some_iff.1 hB).1
          exact (if_neg (by omega)).trans (h.vw b' m)
    · exact only_fail
  | job b i w =>
    simp only [funR, funH]; split
    · split
      · next B V sh _ _ _ _ =>
        have := work_only (O := O) (E := E) (k := k) (sh := sh) s b B V i w
        generalize work E k sh s b B V i w = T at this
        induction T with
        | ret a => exact ⟨this.1 ▸ h.len, this.1 ▸ h.cap, this.1 ▸ this.2 ▸ h.vw⟩
        | ask x f ih => exact ih _ this
        | coin d f ih => exact fun z hz => ih z (this z hz)
      · exact only_fail
    · exact only_fail

theorem step {s : StH} (h : Inv n s) (q) (G : AH × StH → Rat) : (bases n).E (fun β => (under O (funH E k n (comp s β) q)).E G) =
    (under O (funR E k n s q)).E fun r => (bases n).E fun β => G (r.1, comp r.2 β) := by
  cases q with
  | hash x => rw [E_comm]; simp only [funR, funH, under_map]
  | kg q => rw [E_comm]; simp only [funR, funH, under_coin, under_ret]; rfl
  | sample f K H xk =>
    by_cases c : SampleOk n f K s.kr H (s.bats.map (·.K))
    · have c' : ∀ β, 1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ (comp s β).kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧
          ((comp s β).bats.map (·.K / 4)).sum + K / 4 ≤ n := fun β => by rw [comp_K]; exact c
      have kk := sample_K c
      have lt : s.bats.length < n := by have := h.len; have := c.2.2.2.2.2.2; omega
      simp only [funH, funR, eq_false (not_not_intro c), fun β => eq_false (not_not_intro (c' β)), if_false, under_coin, under_ret]
      let F : StH → HBat → Rat := fun t B => G (.drawn B.d.sh (wsOf E k B), { t with bats := t.bats ++ [B] })
      refine (E_congr _ fun β => sample_law f K H xk (F (comp s β))).trans ?_
      rw [E_comm]
      refine E_congr _ fun d => ?_
      refine Eq.trans (E_comm _ _ _) (Eq.trans ?_ (bases_res lt _).symm)
      refine E_congr _ fun x => E_congr _ fun β => congrArg G (Prod.ext ?_ ?_)
      · simp only [wsOf, w_glue] <;> rfl
      · have e : s.bats.mapIdx (lay s β) = s.bats.mapIdx (lay s (setAt β s.bats.length x)) := List.ext_getElem? fun i => by
          rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
          cases hb : s.bats[i]? with
          | none => rfl
          | some B => simp only [Option.map_some, lay, setAt_ne _ _ (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 hb).1)]
        show StH.mk _ (s.bats.mapIdx (lay s β) ++ [_]) _ _ _ _ = StH.mk _ (List.mapIdx (lay s _) (s.bats ++ [_])) _ _ _ _
        rw [e, List.mapIdx_append]
        simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add, lay, setAt_self, h.vw _ (Nat.le_refl _), if_true] <;> rfl
    · have c' : ∀ β, ¬ (1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ (comp s β).kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧
          ((comp s β).bats.map (·.K / 4)).sum + K / 4 ≤ n) := fun β => by rw [comp_K]; exact c
      simp only [funH, funR, c, c', not_false_eq_true, if_true, under_fail, E_zero]
  | ready b V =>
    cases hB : s.bats[b]? with
    | none => simp only [funH, funR, comp_get, hB, Option.map_none, under_fail, E_zero]
    | some B =>
      have iff : ∀ β, ((comp s β).vw b = none ∧ V.Ok (lay s β b B)) ↔ (s.vw b = none ∧ V.Ok B) := fun β => by
        refine and_congr Iff.rfl ?_
        unfold lay; split
        · exact ⟨fun x => ⟨x.sets, x.vt, x.ins, x.fit, x.zero⟩, fun x => ⟨x.sets, x.vt, x.ins, x.fit, x.zero⟩⟩
        · exact Iff.rfl
      have bl := (List.getElem?_eq_some_iff.1 hB).1
      by_cases c : s.vw b = none ∧ V.Ok B
      · simp only [funH, funR, comp_get, hB, Option.map_some, fun β => eq_true ((iff β).2 c), if_true, if_neg (not_not_intro c), under_coin, under_ret]
        rw [bases_res (Nat.lt_of_lt_of_le bl h.cap)]
        refine E_congr _ fun x => E_congr _ fun β => congrArg G (Prod.ext rfl ?_)
        refine congrArg (fun l => StH.mk s.kr l (upd s.vw b (some V)) s.phs s.ret s.msgs) (List.ext_getElem? fun i => ?_)
        show (List.mapIdx _ _)[i]? = (List.mapIdx _ (s.bats.set b _))[i]?
        rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_set]
        by_cases e : b = i
        · subst e; simp only [if_true, bl, hB, Option.map_some, lay, c.1, setAt_self, E2E.upd, reduceCtorEq, if_false]
        · rw [if_neg e]
          refine congrArg (Option.map · _) (funext fun B' => ?_)
          simp only [lay, E2E.upd, if_neg (Ne.symm e), setAt_ne _ _ (Ne.symm e)]
      · simp only [funH, funR, comp_get, hB, Option.map_some, fun β => eq_false fun z => c ((iff β).1 z), if_false, if_pos c, under_fail, E_zero]
  | job b i w =>
    rw [E_comm]
    refine E_congr _ fun β => ?_
    have v : (comp s β).vw = s.vw := rfl
    have v' : (comp s β).kr = s.kr := rfl
    simp only [funR, funH, comp_get, v, v']
    cases hB : s.bats[b]? with
    | none => simp only [Option.map_none, under_fail]
    | some B =>
      cases hV : s.vw b with
      | none => simp only [Option.map_some, under_fail]
      | some V =>
        rcases hs : s.kr.e with _ | sh
        · simp only [Option.map_some, under_fail]
        simp only [Option.map_some, lay, hV, reduceCtorEq, if_false]
        split
        · refine (work_bats s _ b B V i w G).trans (E_congr_supp fun r hr => ?_)
          obtain ⟨a, c⟩ := (work_only s b B V i w).supp hr
          unfold comp lay
          simp only [a, c]
        · simp only [under_fail]
end Late
open Late

theorem late : StLate := fun E k n A O => by
  unfold gameH gameR
  simp only [under_bind, under_via]
  have := ksim_down (st := fun t q => under O (funR E k n t q)) (st' := fun t q => under O (funH E k n t q))
    (fun s => (bases n).map (comp s)) (Inv n) (fun s q r h hr => (Late.keep s q h).supp hr)
    (fun s q h G _ => by simp only [E_map]; exact le_of_eq' (Late.step h q G)) A {} ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl⟩
    (fun r => (under O (finish E k r.2.kr r.1 r.2.msgs)).E ind) fun _ => E_nonneg _ ind_nonneg
  simp only [E_map] at this
  have e : ∀ β, comp {} β = {} := fun _ => rfl
  have e' : ∀ s β, (comp s β).msgs = s.msgs := fun _ _ => rfl
  have e'' : ∀ s β, (comp s β).kr = s.kr := fun _ _ => rfl
  simpa only [e, e', e'', PF.E_one (bases_mass n)] using this

end E2E.PW
