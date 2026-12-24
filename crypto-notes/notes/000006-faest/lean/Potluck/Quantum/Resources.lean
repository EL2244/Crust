import Potluck.Spec.QuantumStatement
import Potluck.Quantum.Count
import Potluck.Quantum.NoKeyDefs
import Potluck.Marked.Quantum
import Faest.QProof.QRes
/-! Oracle calls of the quantum reductions. -/
namespace Faest.Quantum.Res
open Prog hiding pure bind
open Ctx (tg hasTag)
open Single (openingOf)
variable {m d : Nat} {α β : Type} {C : Ctx} {S : Sig} {A : C.QPreForger} {q qs qp : Nat} {t : Tag}

theorem never (a : Prog S α) (n) : a.AtMost (fun _ => false) n := Ctx.atMost_false a n

theorem pre0 {p : S.Q → Bool} {p'} {a : Prog S α} {f : α → QProg S m d β} {n} (h : a.AtMost p 0)
    (hf : ∀ x, (f x).AtMost p p' n) : ((QProg.ofProg a).bind f).AtMost p p' n := (QProg.atMost_ofProg h).bind0 hf

/-- Both counts at once. -/
def Both (p : S.Q → Bool) (t : Tag) (B : QProg S m d α) (n q : Nat) : Prop :=
  B.AtMost p (hasTag t) n ∧ B.AtMost (fun _ => false) (hasTag t) q

theorem Both.pre {p : S.Q → Bool} {a : Prog S α} {f : α → QProg S m d β} {c n} (h : a.AtMost p c)
    (hf : ∀ x, Both p t (f x) n q) : Both p t ((QProg.ofProg a).bind f) (c + n) q :=
  ⟨(QProg.atMost_ofProg h).bind fun x => (hf x).1, pre0 (never _ _) fun x => (hf x).2⟩

theorem Both.mono {p : S.Q → Bool} {B : QProg S m d α} {n n'} (h : Both p t B n q) (e : n ≤ n') : Both p t B n' q :=
  ⟨h.1.mono e, h.2⟩

theorem Both.coins {p : S.Q → Bool} {a : Prog S α} {f : α → QProg S m d β} {n} (h : a.AtMost p 0)
    (hf : ∀ x, Both p t (f x) n q) : Both p t ((QProg.ofProg a).bind f) n q := (Both.pre h hf).mono (by omega)

theorem Both.lift {S' : Sig} {p : S.Q → Bool} {P : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)} {B : QProg S m d α} {n}
    (h : Both p t B n q) (hg : ∀ q, (g q).AtMost P (if p q then 1 else 0)) : Both P t (B.lift g) n q :=
  ⟨h.1.lift hg, h.2.lift fun _ => never _ _⟩

theorem lift_none {P : S.Q → Bool} {g : Query → Prog S (BitVec m)} (hg : ∀ q, (g q).AtMost P 0) (B : QProg (RO m) m d α) :
    (B.lift g).AtMost P (fun _ => false) 0 := (QProg.atMost_false B 0).lift hg

theorem online_then (hA : C.QPreBounded A q qs qp) (pk) {ι} (v : Vector ι qp) (g : ι → Single.Token C) {f : _ → Prog C.O α} {c}
    (hf : ∀ r, (f r).AtMost (hasTag t) c) :
    Both (S := C.O) (hasTag t) t ((online C pk (v.toList.map fun x => fixed C (g x)) (A.run pk)).bind fun r => .ofProg (f r)) (q + qp + c) q := by
  refine ⟨QProg.AtMost.bind ((Count.online_count (cd := 1) (cf := 0) (fun _ => (Ctx.atMost_hash ..).mono (by unfold tg; split <;> omega))
    (fun x hx _ => ?_) (Count.hits_tag (C := C) t ▸ (hA pk).1 t)).mono (by simp)) fun r => QProg.atMost_ofProg (hf r),
    (QProg.atMost_sim_q ((hA pk).1 t) _).bind (n' := 0) fun _ => QProg.atMost_ofProg (never _ _)⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; trivial

structure Small (C : Ctx) : Prop where
  tau : C.P.tau ≤ 33
  nmult : C.P.nmult ≤ 704

theorem small (s T b) : Small (faest s T b) :=
  ⟨by show s.params.tau ≤ _; cases s <;> decide, by show s.params.nmult ≤ _; cases s <;> decide⟩

theorem Small.costs (h : Small C) (t) : Count.costPre C t ≤ 2000 ∧ tg .Hlbl t + NoKey.costSimDraft C t ≤ 2000 ∧
    Single.Count.costVerify C t ≤ 1000 ∧ tg .Hlbl t + (tg .H4 t + tg .H0 t) ≤ 3 ∧ Marked.hashCost C t ≤ 2000 := by
  have := h.tau; have := h.nmult
  cases t <;> simp [Count.costPre, NoKey.costSimDraft, Single.Count.costVerify, Ctx.costRec, Marked.hashCost, tg] <;> omega

theorem treeToken_calls {P : C.TreeQ → Bool} (h : ∀ x, P (.ro x) = false) {c}
    (hc : ∀ l ans, (if P (.tree l (openingOf C ans)) then 1 else 0) ≤ c) (strong) (A : C.QPreForger) (qp) :
    (treeAdv C strong A qp).AtMost P (fun _ => false) (qp * c) := by
  have ro : ∀ x, (treeRO C x).AtMost P 0 := fun x => (atMost_ask (S := C.TreeSig) (.ro x)).mono (by simp [h])
  refine pre0 (Ctx.atMost_keyGen _ _) fun kp => (QProg.atMost_ofProg (atMost_vec ?_ qp)).bind (n' := 0) fun _ => lift_none ro _
  unfold treeToken; generalize 2 ^ 32 = n
  simp only [bind_eq, pure_eq]
  exact Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil n) fun ans => Ctx.AtMost.bind0 (atMost_lift_zero ro _) fun l =>
    ((atMost_ask (S := C.TreeSig) (.tree l _)).mono (hc l ans)).bind (m := 0) fun _ => (atMost_lift_zero ro _).map _

theorem tree_calls (strong) (A : C.QPreForger) (qp) : (treeAdv C strong A qp).AtMost C.isTree (fun _ => false) qp :=
  (treeToken_calls (P := C.isTree) (c := 1) (fun _ => rfl) (fun _ _ => Nat.le_refl _) strong A qp).mono (by omega)

theorem tree_narrow (hP : Ctx.ParamsOK C.P) (h0 : C.admissible 0 = true) (strong) (A : C.QPreForger) (qp) :
    (treeAdv C strong A qp).AtMost C.isWideTree (fun _ => false) 0 := by
  refine treeToken_calls (P := C.isWideTree) (c := 0) (fun _ => rfl) (fun l ans => ?_) strong A qp
  have : (C.revealed (openingOf C ans)).length ≤ C.P.Topen := by
    unfold openingOf; split <;> rename_i h
    · exact ((Ctx.admissible_iff hP _).1 h).2
    · simpa using ((Ctx.admissible_iff hP _).1 h0).2
  simp [Ctx.isWideTree, Nat.not_lt.2 this]

open Ctx in
theorem treeToken_ro (k pk) : (treeToken C k pk).AtMost (Ctx.isTreeRO t) (Count.costPre C t) := by
  have ro : ∀ x, (treeRO C x).AtMost (Ctx.isTreeRO t) (if hasTag t x then 1 else 0) := fun x => atMost_ask (S := C.TreeSig) (.ro x)
  unfold treeToken Count.costPre label; generalize 2 ^ 32 = n
  simp only [bind_eq, pure_eq]
  refine Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil n) fun ans => (Prog.AtMost.lift (S := C.O) ro (atMost_hash ..)).bind fun l =>
    Ctx.AtMost.bind0 (atMost_ask (S := C.TreeSig) (p := Ctx.isTreeRO t) (.tree l _)) fun o => (Prog.AtMost.lift (S := C.O) ro ?_).map _
  unfold treeDraft
  simp only [bind_eq, pure_eq]
  refine (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => Prog.AtMost.bind ?_ fun _ => Prog.AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _
  · exact (atMost_hashComs _).mono (by rw [length_openedComs', length_leaves']; exact Nat.le_refl _)
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']

theorem spr_ro (x) : (C.sprRO x).AtMost (Ctx.sprTag t) (if hasTag t x then 1 else 0) := atMost_ask (S := C.SprSig) (.ro x)

theorem spr_answer (x) : (C.sprAnswer x).AtMost (hasTag t) (if Ctx.sprTag t x then 1 else 0) := by
  cases x with
  | ro x => exact atMost_ask (S := C.O) x
  | new l δ => exact Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => (Ctx.atMost_vec0 (atMost_bits _ _) _).map _

variable (hS : Small C) (hA : C.QPreBounded A q qs qp)
include hS

theorem simToken_ro (pk) : (simToken C pk).AtMost (Ctx.sprTag t) 2000 := by
  refine Prog.AtMost.mono ?_ (hS.costs t).2.1
  rw [NoKey.simToken_eq]; generalize 2 ^ 32 = n
  exact Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil n) fun ans => (Prog.AtMost.lift (S := C.O) spr_ro (Ctx.atMost_hash ..)).bind fun l =>
    Ctx.AtMost.bind0 (atMost_ask (S := C.SprSig) (p := Ctx.sprTag t) (.new l _)) fun o =>
      (Prog.AtMost.lift (S := C.O) spr_ro (NoKey.atMost_simDraft ..)).map _

theorem wins_ro (strong pk r) : (wins C strong pk r).AtMost (hasTag t) 1000 := (NoKey.atMost_wins ..).mono (hS.costs t).2.2.1
theorem reopen_ro (pk σ) : (Single.reopen C pk σ).AtMost (hasTag t) 3 := (Single.Count.reopened ..).mono (hS.costs t).2.2.2.1

include hA

theorem tree_ro (strong t) : Both (S := C.TreeSig) (Ctx.isTreeRO t) t (treeAdv C strong A qp) (q + 2 ^ 11 * (qp + 2)) q :=
  Both.coins (Ctx.atMost_keyGen _ _) fun kp => (Both.pre (atMost_vec ((treeToken_ro kp.1 kp.2).mono (hS.costs t).1) qp) fun v =>
    (online_then hA kp.2 v id (wins_ro hS strong kp.2)).lift (P := Ctx.isTreeRO t) (g := treeRO C)
      fun x => atMost_ask (S := C.TreeSig) (.ro x)).mono (by omega)

theorem keyless_ro {f : _ → _ → Prog C.O α} (hf : ∀ pk r, (f pk r).AtMost (hasTag t) 1003) :
    Both (S := C.SprSig) (Ctx.sprTag t) t (keyless C A qp f) (q + 2 ^ 11 * (qp + 2)) q :=
  Both.coins (atMost_bits _ _) fun x => Both.coins (atMost_bits _ _) fun y => (Both.pre (atMost_vec (simToken_ro hS ⟨x, y⟩) qp) fun v =>
    (online_then hA ⟨x, y⟩ v (·.1) (hf _)).lift spr_ro).mono (by omega)

theorem pk_ro (strong pk t) : Both (S := C.O) (hasTag t) t (pkAdv C strong A qp pk) (q + 2 ^ 11 * (qp + 2)) q := by
  have : ∀ sel, Both (S := C.O) (hasTag t) t (simGame C strong A qp pk sel) (q + 2 ^ 11 * (qp + 2)) q := fun sel => by
    refine (Both.pre (n := q + qp + 1000) (atMost_vec ((simToken_ro hS pk).lift spr_answer) qp) fun v => ?_).mono (by omega)
    have h := online_then (t := t) hA pk v (·.1) (wins_ro hS strong pk)
    unfold overwrite play
    refine ⟨QProg.AtMost.map (QProg.atMost_simulate (S' := C.O) (c := 0) (fun x _ => ?_) h.1 (QProg.atMost_false _ 0) _) _,
      (QProg.atMost_sim_q h.2 _).map _⟩
    exact ((Count.askOver_count (C := C) (hasTag t) _ x).map _).mono (Nat.le_add_right _ _)
  exact ⟨fun _ => pre0 (atMost_bits _ _) fun _ => pre0 (atMost_bits _ _) fun _ => (this _).1,
    fun _ => pre0 (atMost_bits _ _) fun _ => pre0 (atMost_bits _ _) fun _ => (this _).2⟩

omit hS hA in
theorem probe_count {P B} {p : QProg (RO m) m d Bool} {n} (h : p.AtMost P (hasTag t) n) : (probe B p).AtMost P (hasTag t) n := by
  induction p generalizing n with
  | pure b => cases b; trivial; exact fun _ => trivial
  | unif _ k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | query x k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    rw [probe]; split
    · trivial
    · exact QProg.atMost_query.2 ⟨a, fun r => ih r (b r)⟩
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    have tag : ∀ b y, (route B b y).tag = y.tag := fun b y => by unfold route; split <;> rfl
    have e : QProg.touches (hasTag t) (fun w => route B (qubit w) (x (rest w))) = QProg.touches (hasTag t) x := by
      rw [Bool.eq_iff_iff]; simp only [QProg.touches, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, tag]
      exact ⟨fun ⟨w, h⟩ => ⟨_, h⟩, fun ⟨w, h⟩ => ⟨join false w, by simpa using h⟩⟩
    refine QProg.atMost_qquery.2 ?_
    rw [e]; exact ⟨a, ih b⟩

theorem prp_ro (w j J t) : Both (S := C.QPrpSig) (isPrpRO t) t (prpAdv C A qp w j J)
    (q + 2 ^ 11 * (qp + 2) + if t = .H23 then 2 ^ 32 * qp else 0) q := by
  have : ∀ k pk x, Both (S := C.O) (hasTag t) t (test C w A qp j k pk x) (qp * 2000 + (q + (tg .H20 t + 2 ^ 32 * tg .H23 t) * qp)) q :=
    fun k pk x => Both.pre (atMost_vec ((Count.fresh_count t k pk).mono (hS.costs t).1) qp) fun v => by
      unfold testOn; split
      · exact ⟨trivial, trivial⟩
      · exact ⟨probe_count ((Count.halted_count hA t w j pk _).mono (by rw [List.length_set, Vector.length_toList]; exact Nat.le_refl _)),
          probe_count ((QProg.atMost_sim_q (Count.halt_count ((hA pk).1 t) j 0) _).map _)⟩
  refine Both.coins (Ctx.atMost_keyGen _ _) fun kp => (Both.pre ((Marked.marked_hash_queries (p := isPrpRO t) t (fun _ => rfl) (fun _ => rfl) J kp.1 kp.2).mono
    (hS.costs t).2.2.2.2) fun x => (this kp.1 kp.2 x).lift (P := isPrpRO t) (g := C.prpRO) fun x => atMost_ask (S := C.QPrpSig) (.ro x)).mono ?_
  cases t <;> simp [tg] <;> omega

omit hS hA in
theorem keyless_calls (f : _ → _ → Prog C.O α) : (keyless C A qp f).AtMost C.isSprNew (fun _ => false) qp := by
  have ro : ∀ x, (C.sprRO x).AtMost C.isSprNew 0 := fun x => atMost_ask (S := C.SprSig) (p := C.isSprNew) (.ro x)
  refine pre0 (atMost_bits _ _) fun _ => pre0 (atMost_bits _ _) fun _ =>
    (QProg.atMost_ofProg ((atMost_vec (n := 1) ?_ qp).mono (n' := qp) (by omega))).bind (n' := 0) fun _ => lift_none ro _
  rw [NoKey.simToken_eq]; generalize 2 ^ 32 = n
  exact Ctx.AtMost.bind0 (Ctx.atMost_sampleUntil n) fun ans => Ctx.AtMost.bind0 (atMost_lift_zero ro _) fun l =>
    (atMost_ask (S := C.SprSig) (p := C.isSprNew) (.new l _)).bind (m := 0) fun _ => (atMost_lift_zero ro _).map _

end Faest.Quantum.Res

namespace Faest
open Quantum Quantum.Res Ctx

theorem qPreResources : QPreResources := fun s T b strong hT _ A q qp hA _ => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  have hS := small s T b
  have hM : Marked.OK (faest s T b).P := Marked.ok s
  have hν : 18 * (faest s T b).nMarked ≤ 17 * ((faest s T b).P.Topen + 3 * (faest s T b).P.tau) :=
    (show ∀ s : ParamSet, 18 * s.params.marked.length ≤ 17 * (s.params.Topen + 3 * s.params.tau) from
      fun s => by cases s <;> decide +kernel) s
  generalize faest s T b = C at *
  have tc := tree_calls strong A qp
  have tr := tree_ro hS hA strong
  refine ⟨tc, tree_narrow hP h0 strong A qp, tr, fun l J => ⟨qPrpAdv_atMost (qMuAdv_bounded hP tc l).2 J, fun t =>
      ⟨(cc_prp_ro t (cc_mu_ro t (tr t).1 tc l) (qMuAdv_bounded hP tc l).1 J).mono (by dsimp only; omega),
        qPrpAdv_quantum (qMuAdv_quantum (tr t).2 l) J⟩⟩,
    pk_ro hS hA strong, fun t => (keyless_ro hS hA fun pk r => ?_).lift spr_answer, keyless_calls _,
    fun t => keyless_ro hS hA fun pk r => ?_, hM.count.2.1, hν, fun w j J => ⟨?_, prp_ro hS hA w j J⟩⟩
  · exact (wins_ro hS ..).bind (m := 3) fun _ => (reopen_ro hS ..).bind (m := 0) fun _ => trivial
  · exact (reopen_ro hS ..).bind (m := 1000) fun _ => trivial
  · exact pre0 (Ctx.atMost_keyGen _ _) fun kp => (QProg.atMost_ofProg (Marked.marked_prp_queries hM J kp.1 kp.2)).bind (n' := 0)
      fun _ => lift_none (fun x => Prog.atMost_ask (S := C.QPrpSig) (p := QPrpQ.isPrp) (.ro x)) _

end Faest
