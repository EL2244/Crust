import Potluck.Spec.TightStatement
import Potluck.Tight.Defs
import Potluck.Quantum.Resources
/-! Oracle calls of the tests. -/
namespace Faest.Tight.Calls
open Prog hiding pure bind
open Quantum Quantum.Res
open Ctx (tg hasTag)
open Single (openingOf)
variable {m d : Nat} {α β : Type} {C : Ctx} {S : Sig} {A : C.QPreForger} {q qs qp : Nat} {t : Tag}

theorem both_ways {γ : Type} {P : γ → Prop} {c : Prop} [Decidable c] {a b : γ} (ha : P a) (hb : P b) : P (if c then a else b) := by
  split <;> assumption

theorem either {p : S.Q → Bool} {p' n} {c : Prop} [Decidable c] {a b : QProg S m d α} (ha : a.AtMost p p' n) (hb : b.AtMost p p' n) :
    (if c then a else b).AtMost p p' n := by split <;> assumption

theorem prefixed_tag (b c x) : hasTag t (prefixed b c x) = hasTag t x := by
  unfold prefixed; split <;> simp [hasTag, *]

theorem divert_tag (od cs c x) : hasTag t (divert C od cs c x) = hasTag t x := by
  unfold divert; split <;> exact prefixed_tag ..

theorem divert_touches (od cs) (x : Fin d → Query) :
    QProg.touches (hasTag t) (fun w => divert C od cs (qubit w) (x (rest w))) = QProg.touches (hasTag t) x := by
  rw [Bool.eq_iff_iff]; simp only [QProg.touches, List.any_eq_true, List.mem_finRange, true_and, divert_tag]
  exact ⟨fun ⟨w, h⟩ => ⟨_, h⟩, fun ⟨w, h⟩ => ⟨join false w, by rwa [rest_join]⟩⟩

theorem ask_then {p : S.Q → Bool} {p'} {x} {k : S.R x → QProg S m d α} {n} (h : ∀ r, (k r).AtMost p p' n) :
    (QProg.query x k).AtMost p p' ((if p x then 1 else 0) + n) := (QProg.atMost_ofProg (atMost_ask x)).bind h

theorem watch_quantum {P} {B : QProg C.PreSig C.P.M d α} {n} (h : B.AtMost P (hasTag t) n) (od pk cs s) :
    (watch C od pk cs B s).AtMost (fun _ => false) (hasTag t) n := by
  induction B generalizing n s with
  | pure a => exact fun _ => trivial
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i) s
  | gate _ _ _ ih => exact ih h s
  | qquery x _ _ _ ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    rw [watch, QProg.atMost_qquery, divert_touches]; exact ⟨a, ih b s⟩
  | query x k ih =>
    have go := fun r s => ih r (((QProg.atMost_query.1 h).2 r).mono (n' := n) (by split <;> omega)) s
    cases x with
    | ro x =>
      rw [watch]; intro y0 y1
      exact either (go _ _) fun _ => go _ _
    | _ => simp only [watch]; exact pre0 (never _ _) fun _ => go _ _

theorem skip {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem watch_count {cs : List (Card C)} {cf} (hf : ∀ c ∈ cs, ∀ mu, (c.ses.fin mu).AtMost (hasTag t) cf)
    {B : QProg C.PreSig C.P.M d α} {n} (h : B.AtMost (Ctx.PreQ.isRO t) (hasTag t) n) (od pk s) :
    (watch C od pk cs B s).AtMost (hasTag t) (hasTag t) (2 * n + (tg .H20 t + cf) * (List.range cs.length).countP (· ∉ s.used)) := by
  induction B generalizing n s with
  | pure a => exact fun _ => trivial
  | unif _ _ ih | measure _ _ ih => exact fun i => ih i (h i) s
  | gate _ _ _ ih => exact ih h s
  | qquery x _ _ _ ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    rw [watch, QProg.atMost_qquery, divert_touches]
    refine ⟨fun e => by have := a e; omega, (ih b s).mono ?_⟩
    split <;> rename_i e
    · have := a e; omega
    · omega
  | query x k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    cases x with
    | sign _ _ => exact ih _ (b _) s
    | pre => exact ih _ (b _) { s with count := s.count + 1 }
    | ro x =>
      rw [watch]
      refine QProg.AtMost.mono (ask_then fun y0 => ask_then (n := 2 * (if Ctx.PreQ.isRO (C := C) t (.ro x) then n - 1 else n) +
        (tg .H20 t + cf) * (List.range cs.length).countP (· ∉ s.used)) fun y1 => ?_) ?_
      · exact either (ih _ (b _) s) fun _ => ih _ (b _) s
      rw [divert_tag, divert_tag]
      by_cases e : x.tag = t
      · have := a (by simp [Ctx.PreQ.isRO, e])
        simp only [Ctx.PreQ.isRO, hasTag, e, decide_true, ite_true]; omega
      · simp only [Ctx.PreQ.isRO, hasTag, e, decide_false, Bool.false_eq_true, ite_false]; omega
    | fin j msg =>
      simp only [watch, oracles]
      split
      · exact ih _ (b _) s
      · rename_i x hx
        obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h2)
        refine (Count.bind_on (P := fun r => r.2.used = j :: s.used)
          (n' := 2 * n + (tg .H20 t + cf) * (List.range cs.length).countP (· ∉ j :: s.used))
          (Prog.AtMost.lift (S := C.O) (p := hasTag t) (fun y => ?_) ((Ctx.atMost_hash ..).bind fun mu => (hf c hc mu).map _)) ?_
          fun r e => by rw [← e]; exact ih r.1 (b _) r.2).mono ?_
        · rw [← prefixed_tag false false y]; exact atMost_ask (S := C.O) _
        · simp only [lift_bind, lift_pure]; exact skip fun _ => skip fun _ => rfl
        · have := Nat.mul_le_mul_left (tg .H20 t + cf) (Count.unused_lt h1.2 (List.getElem?_eq_some_iff.1 h2).1)
          rw [Nat.mul_succ, List.length_map] at this; omega

theorem early_count {P : Query → Bool} {p : Prog C.O α} {n} (h : p.AtMost P n) (ch1) : (early C ch1 p).AtMost P n := by
  refine (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun x tb => ?_) h (never _ 0) _).mono (by omega)
  by_cases e : x.tag = .H21
  · rw [ite_eq_left e]; trivial
  · rw [ite_eq_right e]; exact ((atMost_ask (S := C.O) x).map _).mono (Nat.le_add_right _ _)

theorem second_coins (P : S.Q → Bool) (δ n) : (second C δ n).AtMost P 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => both_ways (P := fun p : Prog S _ => p.AtMost P 0) trivial ih

theorem partner_coins (P : S.Q → Bool) (ans) : (partner C ans).AtMost P 0 := by
  unfold partner; generalize 2 ^ 32 = n; split
  · exact second_coins ..
  · trivial

theorem card_count {P : C.TreeQ → Bool} {n k pk} (hc : ∀ ch1 ans o f, (chosen C k pk ch1 ans o f).AtMost P n)
    (ho : ∀ ch1, ((early C ch1 (C.freshPresig k pk)).lift (treeRO C)).AtMost P n) (w l dc) : (card C w l dc k pk).AtMost P n := by
  unfold card; generalize 2 ^ 32 = f
  refine Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  split
  · refine Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil f) fun _ => ?_
    split
    · exact Ctx.AtMost.bind0 (partner_coins ..) fun _ => Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => hc _ _ _ _
    · exact hc _ _ _ _
  · exact (ho _).map _

theorem card_fin (t w l dc k pk) :
    All (fun c => ∀ mu, (c.ses.fin mu).AtMost (hasTag t) (2 ^ 32 * tg .H23 t)) (card C w l dc k pk) := by
  have hs := Count.session_count (C := C) t w
  unfold card; generalize 2 ^ 32 = f at hs ⊢
  have hc : ∀ ch1 ans o g, All (fun c => ∀ mu, (c.ses.fin mu).AtMost (hasTag t) (f * tg .H23 t)) (chosen C k pk ch1 ans o g) :=
    fun _ _ _ _ => skip fun _ => skip fun _ => skip fun _ _ => trivial
  refine skip fun _ => skip fun _ => ?_
  split
  · refine skip fun _ => ?_
    split
    · exact skip fun _ => skip fun _ => hc _ _ _ _
    · exact hc _ _ _ _
  · exact skip fun _ => hs _

open Ctx in
theorem card_ro (w l dc k pk) : (card C w l dc k pk).AtMost (Ctx.isTreeRO t) (Count.costPre C t) := by
  have ro : ∀ x, (Quantum.treeRO C x).AtMost (Ctx.isTreeRO t) (if hasTag t x then 1 else 0) := fun x => atMost_ask (S := C.TreeSig) (.ro x)
  refine card_count (fun ch1 ans o f => ?_) (fun _ => Prog.AtMost.lift (S := C.O) ro (early_count (Count.fresh_count t k pk) _)) w l dc
  unfold chosen Count.costPre label
  refine (Prog.AtMost.lift (S := C.O) ro (atMost_hash ..)).bind fun l =>
    Ctx.AtMost.bind0 (atMost_ask (S := C.TreeSig) (p := Ctx.isTreeRO t) (.tree l _)) fun o =>
      (Prog.AtMost.lift (S := C.O) ro (early_count ?_ _)).map _
  unfold treeDraft
  simp only [bind_eq, pure_eq]
  refine (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => Prog.AtMost.bind ?_ fun _ => Prog.AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _
  · exact (atMost_hashComs _).mono (by rw [length_openedComs', length_leaves']; exact Nat.le_refl _)
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']

theorem trees {P : C.TreeQ → Bool} (h : ∀ x, P (.ro x) = false) {c}
    (hc : ∀ l ans, (if P (.tree l (openingOf C ans)) then 1 else 0) ≤ c) (A : Family C d) (qp) :
    (clashAdv C qp).AtMost P (fun _ => false) (qp * c) ∧ ∀ w l dc od, (testing C A qp w l dc od).AtMost P (fun _ => false) (qp * c) := by
  have ro : ∀ x, (treeRO C x).AtMost P 0 := fun x => (atMost_ask (S := C.TreeSig) (.ro x)).mono (by simp [h])
  refine ⟨QProg.atMost_ofProg (Ctx.AtMost.bind0 (Ctx.atMost_keyGen _ _) fun kp => (atMost_vec ?_ qp).map _), fun w l dc od =>
    pre0 (Ctx.atMost_keyGen _ _) fun kp => (QProg.atMost_ofProg (atMost_vec ?_ qp)).bind (n' := 0) fun _ => lift_none ro _⟩
  · unfold treeToken; generalize 2 ^ 32 = n
    simp only [bind_eq, pure_eq]
    exact Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil n) fun ans => Ctx.AtMost.bind0 (atMost_lift_zero ro _) fun l =>
      ((atMost_ask (S := C.TreeSig) (.tree l _)).mono (hc l ans)).bind (m := 0) fun _ => (atMost_lift_zero ro _).map _
  · refine card_count (fun _ ans _ _ => ?_) (fun _ => (atMost_lift_zero ro _).mono (Nat.zero_le _)) w l dc
    exact Ctx.AtMost.bind0 (atMost_lift_zero ro _) fun l =>
      ((atMost_ask (S := C.TreeSig) (.tree l _)).mono (hc l ans)).bind (m := 0) fun _ => (atMost_lift_zero ro _).map _

theorem narrow (hP : Ctx.ParamsOK C.P) (h0 : C.admissible 0 = true) (l ans) :
    (if C.isWideTree (.tree l (openingOf C ans)) then 1 else 0) ≤ 0 := by
  have : (C.revealed (openingOf C ans)).length ≤ C.P.Topen := by
    unfold openingOf; split <;> rename_i h
    · exact ((Ctx.admissible_iff hP _).1 h).2
    · simpa using ((Ctx.admissible_iff hP _).1 h0).2
  simp [Ctx.isWideTree, Nat.not_lt.2 this]

theorem every {P : α → Prop} {p : Prog S α} (h : All P p) (n) : All (fun v => ∀ x ∈ v.toList, P x) (vec p n) := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    refine ih.bind fun v hv => h.bind fun a ha x hx => ?_
    rw [Vector.toList_push, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (hv x) (· ▸ ha)

theorem run_count {pk} (hA : (A.run pk).AtMost (Ctx.PreQ.isRO t) (hasTag t) q) {cs : List (Card C)} {cf}
    (hf : ∀ c ∈ cs, ∀ mu, (c.ses.fin mu).AtMost (hasTag t) cf) (od) :
    (runOn C od A pk cs).AtMost (hasTag t) (hasTag t) (2 * q + (tg .H20 t + cf) * cs.length) := by
  unfold runOn; split
  · trivial
  · exact (watch_count hf hA od pk _).mono (by simp)

theorem tester_ro (hS : Small C) {F : Family C d} {n} (hF : ∀ k pk, Both (Ctx.PreQ.isRO t) t (F k pk) n q) (w l dc od) :
    Both (S := C.TreeSig) (Ctx.isTreeRO t) t (testing C F qp w l dc od) (2 * n + 2 ^ 11 * qp + if t = .H23 then 2 ^ 32 * qp else 0) q := by
  refine Both.coins (Ctx.atMost_keyGen _ _) fun kp => ⟨?_, pre0 (never _ _) fun cs =>
    QProg.AtMost.lift (p := fun _ => false) (fun _ => never _ _) ?_⟩
  · refine (Count.bind_on (n' := 2 * n + (tg .H20 t + 2 ^ 32 * tg .H23 t) * qp)
      (atMost_vec ((card_ro w l dc kp.1 kp.2).mono (hS.costs t).1) qp) (every (card_fin t w l dc kp.1 kp.2) qp) fun cs h => ?_).mono ?_
    · have := run_count (A := F.at kp.1) (hF kp.1 kp.2).1 h od
      rw [Vector.length_toList] at this
      exact this.lift (P := Ctx.isTreeRO t) (g := treeRO C) fun x => atMost_ask (S := C.TreeSig) (.ro x)
    · cases t <;> simp [tg] <;> omega
  · unfold runAt runOn; split
    · trivial
    · exact watch_quantum (hF _ _).2 od _ _ _

theorem classical_free {p : S.Q → Bool} {p' n} {B : QProg S m d α} (h : B.AtMost p p' n) : B.AtMost (fun _ => false) p' n := by
  have := h.lift (P := fun _ => false) (g := ask) fun _ => never _ _
  have e : ∀ B : QProg S m d α, B.lift ask = B := fun B => by
    induction B with
    | query q k ih => exact congrArg (QProg.query q) (funext ih)
    | _ => simp only [QProg.lift, *]
  rwa [e] at this

theorem clash_ro (hS : Small C) (qp t) : Both (S := C.TreeSig) (Ctx.isTreeRO t) t (clashAdv C qp) (qp * 2000) 0 :=
  ⟨QProg.atMost_ofProg (Ctx.AtMost.bind0 (Ctx.atMost_keyGen _ _) fun kp =>
    (atMost_vec ((treeToken_ro kp.1 kp.2).mono (hS.costs t).1) qp).map _), QProg.atMost_ofProg (never _ _)⟩

theorem opposite {B : QProg C.TreeSig C.P.M d Bool} (h : Frugal C q qp B) : Frugal C q qp (B.bind fun b => .pure (!b)) :=
  ⟨h.1.map _, h.2.1.map _, fun t => ⟨(h.2.2 t).1.map _, (h.2.2 t).2.map _⟩⟩

end Calls
open Calls

theorem resources : Resources := fun s T b _ hT _ A q qp hA _ => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  have hS := Quantum.Res.small s T b
  generalize faest s T b = C at *
  have a := trees (P := C.isTree) (c := 1) (fun _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ => A.run) qp
  have n := trees (P := C.isWideTree) (fun _ => rfl) (narrow hP h0) (fun _ => A.run) qp
  rw [Nat.mul_one] at a
  refine ⟨⟨a.1, n.1, fun t => (clash_ro hS qp t).mono (by dsimp only; omega)⟩, fun w l B hB => ?_⟩
  have h : ∀ dc od, Frugal C q qp (tester C A qp w l dc od) := fun dc od => ⟨a.2 w l dc od, n.2 w l dc od, fun t =>
    tester_ro hS (F := fun _ => A.run) (fun _ pk => ⟨(hA pk).1 t, classical_free ((hA pk).1 t)⟩) w l dc od⟩
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact h ..
  · exact h ..
  · exact opposite (h ..)

end Faest.Tight
