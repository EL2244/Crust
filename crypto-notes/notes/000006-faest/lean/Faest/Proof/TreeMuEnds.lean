import Faest.Proof.TreeMuDefs
/-! The first and last tree hybrids. -/
namespace Faest
open Prog hiding pure bind

section generic
variable {m : Nat} {α β : Type} {S : Sig}

theorem wp_query_ends (q : Query) (k : BitVec m → Prog (RO m) α) (c : Cache m) (f) :
    wp (Prog.query (S := RO m) q k) c f = wp (ask (S := RO m) q) c fun r => wp (k r.1) r.2 f :=
  wp_bind (ask (S := RO m) q) k c f

theorem wp_lookup_ext (p : Prog (RO m) α) (F : α → Rat) {c c' : Cache m}
    (h : ∀ q, c.lookup q = c'.lookup q) : wp p c (fun r => F r.1) = wp p c' fun r => F r.1 := by
  induction p generalizing c c' with
  | pure a => rfl
  | unif n k ih => simp only [wp_unif]; exact avg_congr fun i => ih i h
  | query q k ih =>
    rw [wp_query_ends, wp_query_ends]
    cases hq : c.lookup q with
    | some a => rw [wp_ask_hit hq, wp_ask_hit (h q ▸ hq)]; exact ih a h
    | none =>
      rw [wp_ask_miss hq, wp_ask_miss (h q ▸ hq)]
      refine avg_congr fun a => ih a fun q' => ?_
      by_cases e : q' = q
      · subst e; rw [lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne e, lookup_cons_ne e, h]

theorem wp_presample (p : Prog (RO m) α) (F : α → Rat) {c : Cache m} {q₀ : Query}
    (h : c.lookup q₀ = none) :
    avg (fun a => wp p ((q₀, a) :: c) fun r => F r.1) = wp p c fun r => F r.1 := by
  induction p generalizing c with
  | pure a => simp only [wp_pure, avg_const]
  | unif n k ih => simp only [wp_unif]; rw [avg_comm]; exact avg_congr fun i => ih i h
  | query q k ih =>
    simp only [wp_query_ends]
    by_cases e : q = q₀
    · subst e
      rw [wp_ask_miss h]
      exact avg_congr fun a => wp_ask_hit (lookup_cons_self q a c) _
    · cases hq : c.lookup q with
      | some b =>
        rw [wp_ask_hit hq, ← ih b h]
        exact avg_congr fun a => wp_ask_hit ((lookup_cons_ne e a c).trans hq) _
      | none =>
        rw [wp_ask_miss hq]
        have : ∀ a, wp (ask (S := RO m) q) ((q₀, a) :: c) (fun r => wp (k r.1) r.2 fun r => F r.1) =
            avg fun b => wp (k b) ((q₀, a) :: (q, b) :: c) fun r => F r.1 := fun a => by
          rw [wp_ask_miss ((lookup_cons_ne e a c).trans hq)]
          refine avg_congr fun b => wp_lookup_ext _ F fun q' => ?_
          by_cases e1 : q' = q
          · subst e1; rw [lookup_cons_self, lookup_cons_ne e, lookup_cons_self]
          · by_cases e2 : q' = q₀
            · subst e2; rw [lookup_cons_ne e1, lookup_cons_self, lookup_cons_self]
            · rw [lookup_cons_ne e1, lookup_cons_ne e2, lookup_cons_ne e2, lookup_cons_ne e1]
        simp only [this]
        rw [avg_comm]
        exact avg_congr fun b => ih b ((lookup_cons_ne (Ne.symm e) b c).trans h)

/-- Queries whose answers are not used do not matter. -/
theorem wp_ghost (e : Prog (RO m) β) (p : Prog (RO m) α) (F : α → Rat) (c : Cache m) :
    wp e c (fun r => wp p r.2 fun r => F r.1) = wp p c fun r => F r.1 := by
  induction e generalizing c with
  | pure a => rfl
  | unif n k ih => simp only [wp_unif, ih]; exact avg_const _
  | query q k ih =>
    rw [wp_query_ends]
    simp only [ih]
    cases hq : c.lookup q with
    | some a => rw [wp_ask_hit hq]
    | none => rw [wp_ask_miss hq]; exact wp_presample p F hq

theorem probROM_lift_congr {g₁ g₂ : (q : S.Q) → Prog (RO m) (S.R q)}
    (h : ∀ q c (k : S.R q → Prog (RO m) Bool) (F : Bool → Rat),
      wp (g₁ q) c (fun r => wp (k r.1) r.2 fun r => F r.1) =
        wp (g₂ q) c fun r => wp (k r.1) r.2 fun r => F r.1) (B : Prog S Bool) :
    probROM (B.lift g₁) = probROM (B.lift g₂) := by
  rw [probROM_eq, probROM_eq]
  generalize ([] : Cache m) = c
  induction B generalizing c with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, wp_unif]; exact avg_congr fun i => ih i c
  | query q k ih =>
    simp only [lift_query, wp_bind, ih]
    exact h q c (fun r => (k r).lift g₂) fun b => ind (b = true)

theorem avg_select [Enum α] [Nonempty α] {n : Nat} (l : List Nat) (hl : l.Nodup) (hb : ∀ a ∈ l, a < n)
    (d : α) (g : List α → Rat) :
    avg (fun T : Vector α n => g (l.map fun a => T.toArray.getD a d)) =
      avg fun v : Vector α l.length => g v.toList := by
  have hr := (Reg.ofFn (α := α) (m := l.length)).comp
    ((Reg.restrict (β := α) (pt := fun i : Fin l.length => (⟨l[i], hb _ (List.getElem_mem _)⟩ : Fin n))
      fun i j h => Fin.ext ((List.Nodup.getElem_inj hl).1 (congrArg Fin.val h))).comp Reg.vecToFun)
  rw [← hr fun v => g v.toList]
  refine avg_congr fun T => congrArg g ?_
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have : l[i]'(by simpa using h1) < n := hb _ (List.getElem_mem _)
  simp [this]

theorem avg_head [Enum α] [Nonempty α] {n : Nat} (hn : 0 < n) (d : α) (g : α → Rat) :
    avg (fun T : Vector α n => g (T.toArray.getD 0 d)) = avg g := by
  have hr := (Reg.of_bij (e := fun v : Unit → α => v ()) (fun a b h => funext fun _ => h)
    fun b => ⟨fun _ => b, rfl⟩).comp
    ((Reg.restrict (β := α) (pt := fun _ : Unit => (⟨0, hn⟩ : Fin n)) fun _ _ _ => rfl).comp Reg.vecToFun)
  rw [← hr g]
  exact avg_congr fun T => congrArg g (by simp [hn])

end generic

namespace Ctx
variable {C : Ctx}

theorem expand0_eq (hP : ParamsOK C.P) (iv : BitVec 128) (T : Vector C.Key (2 * C.P.L - 1)) (β : Nat)
    (hβ : β < 2 * C.P.L - 1) :
    (C.expandTree iv (fun α => depth α < 0) T.toArray).getD β 0 =
      (C.fullKeys iv (T.toArray.getD 0 0)).getD β 0 := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    rw [expandTree_getD]
    by_cases h0 : β = 0
    · subst h0; rw [fullKeys_zero hP]; simp
    · rw [ite_eq_left ⟨by omega, by simpa using hβ, by omega, by simp⟩,
        fullKeys_child _ _ (by omega) hβ, ih _ (by omega) (by omega)]

theorem nh_gt (C : Ctx) : C.D < C.nh := by unfold nh; split <;> omega

theorem hybOut_zero (hP : ParamsOK C.P) (δ : C.Chal) (ivpre iv uh) (f : Fresh C) :
    C.hybOut 0 δ ivpre iv uh f =
      let r := f.keys.toArray.getD 0 0
      let keys := C.fullKeys iv r
      let leaf (i : Nat) := C.leafCommit uh iv i (keys.getD (C.P.pos i (C.idx δ i)) 0)
      { ivpre := ivpre
        nodes := (C.revealed δ).map fun α => keys.getD α 0
        uhi := C.prg r iv (2 ^ 31 - 1) _
        coms := Vector.ofFn fun i => (leaf i).2
        hid := Vector.ofFn fun i => C.stream iv i (leaf i).1 } := by
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  have hpos : ∀ i : Fin C.P.tau, _ := fun i =>
    expand0_eq hP iv f.keys _ (Params.pos_lt hP i.isLt (idx_lt δ i))
  have hn : 0 < C.nh := Nat.lt_of_le_of_lt (Nat.zero_le _) C.nh_gt
  simp only [hybOut, Nat.zero_le, ite_true, hn, hpos, TreeOut.mk.injEq, true_and, and_true]
  refine ⟨List.map_congr_left fun α hα => expand0_eq hP iv _ _ ((mem_revealed δ α).1 hα).2.1, ?_⟩
  rw [expand0_eq hP iv _ 0 (by omega), fullKeys_zero hP]

theorem expandLast_eq (iv : BitVec 128) (k : Array C.Key) (β : Nat) :
    (C.expandTree iv (fun α => depth α < C.nh) k).getD β 0 = k.getD β 0 := by
  rw [expandTree_getD, ite_eq_right]
  rintro ⟨-, -, h, hS⟩
  have h1 : depth ((β - 1) / 2) ≤ C.D := by
    unfold D depth
    have hne : 2 * C.P.L - 2 + 1 ≠ 0 := by omega
    have h2 := (Nat.le_log2 (k := ((β - 1) / 2 + 1).log2) hne).2
      (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    exact h2
  have := C.nh_gt
  simp at hS; omega

theorem hybOut_last (δ : C.Chal) (ivpre iv uh) (f : Fresh C) :
    C.hybOut C.nh δ ivpre iv uh f =
      ⟨ivpre, (C.revealed δ).map fun α => f.keys.toArray.getD α 0, f.uhi, f.coms, f.hid⟩ := by
  have h := C.nh_gt
  have h1 : ¬ C.nh ≤ C.D := by omega
  have h2 : C.nh ≠ 0 := by omega
  simp only [hybOut, expandLast_eq, h1, h2, ite_false, Nat.lt_irrefl, TreeOut.mk.injEq, true_and]
  constructor <;> (ext i hi; simp [Vector.getD])

theorem hyb_zero (hP : ParamsOK C.P) (B : Prog C.TreeSig Bool) :
    probROM (B.lift (C.hybHandler 0)) = probROM (B.lift C.treeReal) := by
  refine probROM_lift_congr (fun q c k F => ?_) B
  cases q with
  | ro q => rfl
  | tree mu δ =>
    generalize (fun r : C.TreeSig.R (.tree mu δ) × Cache C.P.M => wp (k r.1) r.2 fun r => F r.1) = G
    simp only [hybHandler, treeReal, Bind.bind, Pure.pure, wp_bind, wp_bits, wp_fresh, wp_pure,
      hybOut_zero hP]
    refine avg_congr fun ivpre => ?_
    rw [← wp_avg_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [← wp_avg_comm]
    refine congrArg _ (funext fun r' => ?_)
    rw [avg_fresh]
    simp only [avg_const]
    have hL := Params.L_ge hP
    have ht := hP.tau_ge
    exact avg_head (α := C.Key) (n := 2 * C.P.L - 1) (by omega) 0 fun k => G
      ({ ivpre := ivpre
         nodes := (C.revealed δ).map fun α => (C.fullKeys r.1 k).getD α 0
         uhi := C.prg k r.1 (2 ^ 31 - 1) _
         coms := Vector.ofFn fun i =>
           (C.leafCommit r'.1 r.1 i ((C.fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).2
         hid := Vector.ofFn fun i => C.stream r.1 i
           (C.leafCommit r'.1 r.1 i ((C.fullKeys r.1 k).getD (C.P.pos i (C.idx δ i)) 0)).1 }, r'.2)

set_option linter.unusedVariables false in
theorem hyb_last (hP : ParamsOK C.P) (B : Prog C.TreeSig Bool) :
    probROM (B.lift (C.hybHandler C.nh)) = probROM (B.lift C.treeIdeal) := by
  refine probROM_lift_congr (fun q c k F => ?_) B
  cases q with
  | ro q => rfl
  | tree mu δ =>
    simp only [hybHandler, treeIdeal, Bind.bind, Pure.pure, wp_bind, wp_bits, wp_fresh, wp_pure,
      hybOut_last, ((wUnif_bits _).vec _) _ _]
    refine avg_congr fun ivpre => ?_
    simp only [wp_avg_comm, wp_ghost]
    rw [avg_fresh]
    simp only [avg_const]
    exact avg_select (C.revealed δ) (revealed_nodup δ) (fun a ha => ((mem_revealed δ a).1 ha).2.1) 0
      fun l => avg fun b => avg fun d => avg fun e => wp (k ⟨ivpre, l, b, d, e⟩) c fun r => F r.1

end Ctx
end Faest
