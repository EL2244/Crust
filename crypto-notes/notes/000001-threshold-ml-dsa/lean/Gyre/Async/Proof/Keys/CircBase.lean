import Gyre.Async.Proof.Keys.ShapeImage
import Gyre.Async.Proof.Keys.ShapeSigs
import Gyre.Async.Proof.Runs.Own
import Gyre.Async.Proof.Signing.RelEval
import Gyre.Async.Proof.Signing.TrueDefs
import Gyre.Async.Proof.Signing.TrueIdeal
import Gyre.Async.Proof.Signing.TrueOpens
open Gyre.Async.Arith Gyre.Async.Circuit Common Common.Coin
noncomputable section
set_option linter.unusedSectionVars false
namespace Gyre.Async
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
section
def preOf (H : Bytes → Common.Out) (k : Key) (sup : ℕ → Fq) := stepsOn H sup 28 (prepare k.A, 0)
def finOf (H : Bytes → Common.Out) (k : Key) (s1 : Vec 5 Fq) (sup : ℕ → Fq) (m : Bytes) : List (List Fq) :=
  match (preOf H k sup).2.1 with
  | .ret (some rd) => (stepsOn H sup 4 (finish k.A k.t s1 rd (muOf H k m), (preOf H k sup).2.2)).1
  | _ => []
theorem fin_cases {f} (pre : (Bytes → Common.Out) → Key → (ℕ → Fq) → List (List Fq) × Arith.Circ Fq (Option (Ready Fq)) × ℕ)
    (e : f = fun H k s1 sup m => match (pre H k sup).2.1 with
      | .ret (some rd) => (stepsOn H sup 4 (finish k.A k.t s1 rd (muOf H k m), (pre H k sup).2.2)).1
      | _ => []) (H k s1 sup m) :
    (∀ rd, (pre H k sup).2.1 = .ret (some rd) →
      f H k s1 sup m = (stepsOn H sup 4 (finish k.A k.t s1 rd (muOf H k m), (pre H k sup).2.2)).1) ∧
    ((∀ rd, (pre H k sup).2.1 ≠ .ret (some rd)) → f H k s1 sup m = []) := by
  subst e
  refine ⟨fun _ h => by simp only [h], fun h => ?_⟩
  dsimp only
  split
  exacts [(h _ ‹_›).elim, rfl]
theorem finOf_ret {H k sup rd} (h : (preOf H k sup).2.1 = .ret (some rd)) (s1 m) :
    finOf H k s1 sup m = (stepsOn H sup 4 (finish k.A k.t s1 rd (muOf H k m), (preOf H k sup).2.2)).1 :=
  (fin_cases (f := finOf) preOf (by delta finOf; rfl) H k s1 sup m).1 rd h
theorem finOf_nil {H k sup} (h : ∀ rd, (preOf H k sup).2.1 ≠ .ret (some rd)) (s1 m) : finOf H k s1 sup m = [] :=
  (fin_cases (f := finOf) preOf (by delta finOf; rfl) H k s1 sup m).2 h
end
section
theorem preOf_ne (H : Bytes → Common.Out) (k : Key) (sup : ℕ → Fq) : (preOf H k sup).1 ≠ [] := fun e => by
  have := stepsOn_length H sup 28 (prepare k.A, 0)
  rw [show (stepsOn H sup 28 (prepare k.A, 0)).1 = [] from e] at this
  cases this
end
section
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (H : Bytes → Common.Out) (k : Key)
def mayRead (η : Shape) (r : ℕ) (w : Wire) : Prop :=
  (∃ k, w = .key k) ∨ ∃ u < 137077, w = Plan.wireAt (Plan.placeIn 1 η.eta (r * 137077 + u))
variable {p H k} {η : Shape} {r : ℕ}
theorem mask_prepare (ans : List (List Fq)) :
    (opens H (own η r) (prepare k.A) 0 ans).map (mapOp (mask (mayRead η r))) = opens H (own η r) (prepare k.A) 0 ans ∧
    (ends H (own η r) (prepare k.A) 0 ans).map (Option.map (Ready.map (mask (mayRead η r)))) =
      ends H (own η r) (prepare k.A) 0 ans := by
  have hI := opens_image ((natural Sv Sv (mask (mayRead η r)) (mask_one _) k.A).2.1) H (own η r) 0 ans
  have hs := supply_congr H (follows_prepare k.A) (sup := mask (mayRead η r) ∘ own η r) (sup' := own η r) 0 ans
    fun i hi => by
      rw [freshTotal_prepare] at hi
      exact mask_coord (.inr ⟨0 + i, by omega, rfl⟩) _
  exact ⟨hI.1.symm.trans hs.1, hI.2.symm.trans hs.2⟩
def mulCount (i : ℕ) : ℕ := match (openSigs prepareSigs)[i]? with
  | some (.multiply n) => n
  | _ => 0
theorem mulCount_group (j : ℕ) : ((group j).map mulCount).sum ≤ [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD j 1536 := by
  by_cases hj : j < 11
  · unfold mulCount
    rw [openSigs_prepare]
    interval_cases j <;> decide
  · have : group j = [] := List.filter_eq_nil_iff.2 fun i hi => by
      have := stage_lt (List.mem_range.1 hi)
      simp; omega
    simp [this]
end
section
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key)
variable (φ : Sv →ₗ[Fq] Fq) (η : Shape)
def tAns (r : ℕ) : List (List Fq) := trueAns φ H (own η r) (prepare k.A) 0 28
def tOps (r : ℕ) : List (Op Sv) := opens H (own η r) (prepare k.A) 0 (tAns H k φ η r)
def tCalls (τ j : ℕ) : List ((ℕ × ℕ) × Op Sv) :=
  (List.range τ).flatMap fun r => (group j).filterMap fun i => (tOps H k φ η r)[i]?.map ((r, i), ·)
def tList (τ j : ℕ) : List (V L) := (tCalls H k φ η τ j).flatMap fun c => lifted (value φ c.2)
end
section
theorem opens_known (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape) (r : ℕ) {i : ℕ} (hi : i < 28)
    (a : ℕ → List Fq) (ha : ∀ i' < i, stepAt i' < need (stepAt i) → a i' = (tAns H k φ η r).getD i' []) :
    (opens H (own η r) (prepare k.A) 0 ((List.range i).map a))[i]? = (tOps H k φ η r)[i]? := by
  rw [tOps, tAns, ← opens_fill H (own η r) φ _ 0 hi]
  have use {n j : ℕ} (h : n = 0 ∧ j = 10 ∨ n = 11 ∧ j = 5 ∨ (n = 17 ∨ n = 19 ∨ n = 21) ∧ j = 1) (h1 : n + 3 ≤ i)
      (h2 : i ≤ n + 3 + j) := (prepare_blind H (own η r) k.A h).same 0 h1 h2 (a := a) (a' := ((tAns H k φ η r).getD · []))
    fun i' h' => by
      by_cases e : i' < i
      · refine ha i' e ?_
        unfold need stepAt
        split_ifs <;> omega
      · omega
  by_cases h1 : 3 ≤ i ∧ i ≤ 13
  · exact use (.inl ⟨rfl, rfl⟩) h1.1 h1.2
  by_cases h2 : 14 ≤ i ∧ i ≤ 19
  · exact use (.inr (.inl ⟨rfl, rfl⟩)) h2.1 h2.2
  by_cases h3 : 20 ≤ i ∧ i ≤ 25
  · exact use (n := i / 2 * 2 - 3) (j := 1) (.inr (.inr ⟨by omega, rfl⟩)) (by omega) (by omega)
  refine congrArg (fun X => (opens H (own η r) (prepare k.A) 0 X)[i]?) (List.map_congr_left fun i' hi' => ?_)
  have := List.mem_range.1 hi'
  refine ha i' this ?_
  unfold need stepAt
  split_ifs <;> omega
end
section
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
def EarlierTrue (τ j f : ℕ) (vals : List (Step × List (V L))) : Prop :=
  ∀ j' < j, valsAt vals (.pre j') = padded f (tList H k φ η τ j')
variable {H k φ η}
theorem mem_tCalls {τ j : ℕ} {c : (ℕ × ℕ) × Op Sv} : c ∈ tCalls H k φ η τ j ↔
    c.1.1 < τ ∧ c.1.2 < 28 ∧ stepAt c.1.2 = j ∧ (tOps H k φ η c.1.1)[c.1.2]? = some c.2 := by
  obtain ⟨⟨r, i⟩, op⟩ := c
  simp only [tCalls, List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.map_eq_some_iff, mem_group,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, i', ⟨hi, hs⟩, op', hop, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hr, hi, hs, hop⟩
  · rintro ⟨hr, hi, hs, hop⟩
    exact ⟨r, hr, i, ⟨hi, hs⟩, op, hop, ⟨rfl, rfl⟩, rfl⟩
theorem tAns_getD {r i : ℕ} (hi : i < 28) :
    (tAns H k φ η r).getD i [] = ((tOps H k φ η r)[i]?.map (value φ)).getD [] := getD_true H _ φ _ 0 hi
theorem tList_eq (τ j : ℕ) : (tList H k φ η τ j : List (V L)) = lifted ((tCalls H k φ η τ j).flatMap fun c => value φ c.2) := by
  simp only [tList, lifted, List.map_flatMap]
theorem calls_true {τ j : ℕ} {a : ℕ × ℕ → List Fq}
    (ha : ∀ r < τ, ∀ i < 28, stepAt i < need j → a (r, i) = (tAns H k φ η r).getD i []) :
    calls H k η τ j a = tCalls H k φ η τ j := by
  refine List.flatMap_congr fun r hr => List.filterMap_congr fun i hi => ?_
  obtain ⟨hi, hs⟩ := mem_group.1 hi
  rw [opens_known H k φ η r hi (fun i' => a (r, i')) fun i' h1 h2 => ha r (List.mem_range.1 hr) i' (by omega) (hs ▸ h2)]
theorem sig_tCalls {τ j : ℕ} {c : (ℕ × ℕ) × Op Sv} (hc : c ∈ tCalls H k φ η τ j) :
    if j = 3 then ∃ n v, c.2 = .reveal n v else ∃ n x y l, c.2 = .multiply n x y l := by
  obtain ⟨⟨r, i⟩, op⟩ := c
  obtain ⟨-, h2, h3, h4⟩ := mem_tCalls.1 hc
  have hs := sig_of_opens H (follows_prepare k.A) (own η r) 0 _ i op h4
  rw [openSigs_prepare] at hs
  simp only at h2 h3
  subst h3
  interval_cases i <;> cases op <;> simp_all [stepAt, sig, List.replicate]
end
section
variable (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
attribute [local irreducible] passing
theorem preOf_true (hφ : φ 1 = 1) (r : ℕ) :
    (∀ i < 28, ((preOf H k (fun u => φ (own η r u))).1).getD i [] = (tAns H k φ η r).getD i []) ∧
    ∃ z, ends H (own η r) (prepare k.A) 0 (tAns H k φ η r) = some z ∧
      (preOf H k (fun u => φ (own η r u))).2.1 = .ret (z.map (Ready.map φ)) := by
  have hI := (natural Sv Fq φ hφ k.A).2.1
  rw [show (fun u => φ (own η r u)) = φ ∘ own η r from rfl]
  unfold preOf tAns
  have hF := follows_prepare (S := Sv) k.A
  have hF' := follows_prepare (S := Fq) k.A
  generalize (prepare k.A : Arith.Circ Sv _) = c at hI hF ⊢
  generalize (prepare k.A : Arith.Circ Fq _) = c' at hI hF' ⊢
  exact ⟨fun i _ => (stepsOn_image φ H (own η r) 28 hI 0).1 i, stepsOn_end φ H (own η r) hF hF'
    (by simp [prepareSigs, products, EndsOpen]) hI (by rw [openSigs_prepare]; rfl) 0⟩
theorem finOf_true (hφ : φ 1 = 1) (s1 : Vec 5 Fq) (hs : ∀ c, φ (keyS1 c) = s1 c) (r : ℕ) (rd : Ready Sv)
    (hr : ends H (own η r) (prepare k.A) 0 (tAns H k φ η r) = some (some rd)) (m : Bytes) :
    ∀ i < 4, (finOf H k s1 (fun u => φ (own η r u)) m).getD i [] =
      (trueAns φ H (own η r) (finish k.A k.t keyS1 rd (muOf H k m)) 0 4).getD i [] := by
  intro i _
  obtain ⟨-, z, hz, he⟩ := preOf_true H k φ η hφ r
  rw [hr, Option.some.injEq] at hz
  have e1 : φ ∘ keyS1 = s1 := funext hs
  have hI := (natural Sv Fq φ hφ k.A).2.2 k.t keyS1 rd (muOf H k m)
  have e2 := trueAns_place φ H (own η r) (opens_place H (own η r) (follows_finish k.A k.t keyS1 rd (muOf H k m))
    (by simp [finishSigs]) (preOf H k fun u => φ (own η r u)).2.2 0) 4
  have e3 := (stepsOn_image φ H (own η r) 4 hI (preOf H k fun u => φ (own η r u)).2.2).1 i
  rw [← hz, Option.map_some] at he
  rw [e1, e2] at e3
  rw [← e3, finOf_ret he]
  rfl
theorem preOf_congr {sup sup' : ℕ → Fq} (h : ∀ u < 137077, sup u = sup' u) : preOf H k sup = preOf H k sup' :=
  stepsOn_congr H 28 (follows_prepare k.A) 0 fun i hi => by
    rw [Nat.zero_add]; exact h i (by rwa [freshTotal_prepare] at hi)
theorem finOf_congr {sup sup' : ℕ → Fq} (h : ∀ u < 137077, sup u = sup' u) (s1 : Vec 5 Fq) (m : Bytes) :
    finOf H k s1 sup m = finOf H k s1 sup' m := by
  have e := preOf_congr H k h
  by_cases c : ∃ rd, (preOf H k sup).2.1 = .ret (some rd)
  · obtain ⟨rd, c⟩ := c
    rw [finOf_ret c, finOf_ret (e ▸ c), e, stepsOn_congr H (sup := sup) (sup' := sup') 4 (follows_finish ..) _ fun i hi => by
      rw [freshTotal_finish] at hi; omega]
  · rw [finOf_nil (not_exists.1 c), finOf_nil (e ▸ not_exists.1 c)]
end
section
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
@[irreducible] def tReady (r : ℕ) : Option (Ready Sv) := (ends H (own η r) (prepare k.A) 0 (tAns H k φ η r)).bind id
def tFin (r : ℕ) (mu : Bytes) : List (List Fq) :=
  (tReady H k φ η r).elim [] fun rd =>
    trueAns φ H (own η r) (finish k.A k.t keyS1 rd mu) 0 4
def tStep (τ : ℕ) (mu : Bytes) : Step → List Fq
  | .pre j => (tCalls H k φ η τ j).flatMap fun c => value φ c.2
  | .w r => (tFin H k φ η r mu).getD 0 [] ++ (tReady H k φ η r).elim [] fun _ => List.ofFn (muVals mu)
  | .psi r => (tFin H k φ η r mu).getD 1 [] ++ (tFin H k φ η r mu).getD 2 []
  | .lam r => (tFin H k φ η r mu).getD 3 []
  | _ => []
def sooner : Step → List Step
  | .pre j => (List.range (need j)).map .pre
  | .w _ => (List.range 11).map .pre
  | .psi r => (List.range 11).map .pre ++ [.w r]
  | .lam r => (List.range 11).map .pre ++ [.w r, .psi r]
  | _ => []
def InPlan (τ : ℕ) : Step → Prop
  | .pre j => j < 11 ∧ 0 < τ
  | .w r | .psi r | .lam r => r < τ
  | _ => False
variable {H k φ η}
section Finish
variable (sup : ℕ → Sv) (rd : Ready Sv)
theorem fin_two (mu : Bytes) (a b b' : List Fq) : (opens H sup (finish k.A k.t keyS1 rd mu) 0 [a, b])[2]? =
    (opens H sup (finish k.A k.t keyS1 rd mu) 0 [a, b'])[2]? := by
  simp only [finish, reveal, Coin.call, bind, Coin.Prog.bind, opens, List.getElem?_cons_succ, List.getElem?_cons_zero]
theorem fin_reveal {mu : Bytes} {X : List (List Fq)} {i : ℕ} {op : Op Sv}
    (h : (opens H sup (finish k.A k.t keyS1 rd mu) 0 X)[i]? = some op) : (∃ n v, op = .reveal n v) ∧ (i = 1 → Forms.size op = 1280) := by
  have hs := sig_of_opens H (follows_finish k.A k.t keyS1 rd mu) sup 0 X i op h
  rw [openSigs_finish] at hs
  have hi : i < 4 := (List.getElem?_eq_some_iff.1 hs).1
  interval_cases i <;> cases op <;> simp_all [sig, Forms.size]
theorem fin_drop (mu : Bytes) {l : List Fq} (h : (trueAns φ H sup (finish k.A k.t keyS1 rd mu) 0 4).getD 1 [] ++
    (trueAns φ H sup (finish k.A k.t keyS1 rd mu) 0 4).getD 2 [] <+: l) :
    (trueAns φ H sup (finish k.A k.t keyS1 rd mu) 0 4).getD 2 [] <+: l.drop 1280 := by
  rw [getD_true H sup φ _ 0 (show 1 < 4 by omega), getD_true H sup φ _ 0 (show 2 < 4 by omega)] at *
  rcases h1 : (opens H sup (finish k.A k.t keyS1 rd mu) 0 (trueAns φ H sup (finish k.A k.t keyS1 rd mu) 0 4))[1]? with _ | op
  · rw [List.getElem?_eq_none (le_trans (List.getElem?_eq_none_iff.1 h1) (by omega))]
    exact List.nil_prefix
  · obtain ⟨rest, rfl⟩ := h
    rw [h1, List.append_assoc, List.drop_left' (by simpa [value_length] using (fin_reveal sup rd h1).2 rfl)]
    exact List.prefix_append _ _
end Finish
variable {vals : List (Step × List (V L))} {f r : ℕ}
theorem earlierTrue_of {τ j : ℕ} {mu : Bytes}
    (h : ∀ u ∈ (List.range j).map Step.pre, valsAt vals u = padded f (lifted (tStep H k φ η τ mu u))) :
    EarlierTrue H k φ η τ j f vals := fun j' hj => by
  rw [h _ (List.mem_map_of_mem (List.mem_range.2 hj)), tList_eq]
  rfl
end
section
theorem flatMap_calls {H k φ η r} : ∀ l : List ℕ, (∀ i ∈ l, i < 28) → (l.flatMap fun i => (tAns H k φ η r).getD i []) =
    (l.filterMap fun i => (tOps H k φ η r)[i]?.map ((r, i), ·)).flatMap fun c => value φ c.2
  | [], _ => rfl
  | i :: l, h => by
    rw [List.flatMap_cons, flatMap_calls l fun j hj => h j (List.mem_cons_of_mem _ hj), tAns_getD (h i List.mem_cons_self),
      List.filterMap_cons]
    rcases (tOps H k φ η r)[i]? with _ | op <;> rfl
end
end Gyre.Async
