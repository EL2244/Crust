import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.Step
import Gyre.Async.Proof.Digests.ViewKeygen
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {t : Tabs L} {σ : State ℕ (V L)}
namespace View
open Gyre.Async.Rename.View
theorem mv_cor : (mv p t).c.cor = p.cor := rfl
theorem pair_iff {s : Sd L} {i l : ℕ} : p.pair s i l ↔ (mv p t).c.honest s i = true ∧ (mv p t).c.honest s l = true := by
  simp [Setup.pair, Ctx.honest, mv_cor]
theorem hidden_iff {lf : Leaf ℕ (V L)} : Hidden p lf ↔ (mv p t).c.honest lf.sid lf.i = true ∧
    (mv p t).c.honest lf.sid lf.l = true ∧ (lf.h = 0 ∨ (mv p t).c.honest lf.sid lf.h = true) := by
  simp only [Hidden, pair_iff (t := t), and_self, and_assoc]

def Keeps (φ : Fact ℕ (V L) → Fact ℕ (V L)) : Prop := ∀ (x : Proc ℕ (V L)) s b,
  ({ x with mem := x.mem.map φ } : Proc ℕ (V L)).dealtKeys s b = x.dealtKeys s b ∧
    positionOf { x with mem := x.mem.map φ } s = positionOf x s
theorem keeps_of {φ : Fact ℕ (V L) → Fact ℕ (V L)} (h : ∀ y, (∃ s j sh sh', y = .joined s j sh ∧ φ y = .joined s j sh') ∨
    (∃ s ks H, y = .dealt s ks H ∧ φ y = y) ∨
    ((∀ s j sh, y ≠ .joined s j sh ∧ φ y ≠ .joined s j sh) ∧ ∀ s ks H, y ≠ .dealt s ks H ∧ φ y ≠ .dealt s ks H)) :
    Keeps φ := fun x s b => by
  constructor
  · simp only [Proc.dealtKeys, Proc.dealtAt, List.findSome?_map]
    congr 2
    funext y
    rcases h y with ⟨_, _, _, _, rfl, e⟩ | ⟨_, _, _, rfl, e⟩ | ⟨-, e⟩
    · simp only [Function.comp_apply, e]
    · simp only [Function.comp_apply, e]
    · simp only [Function.comp_apply]
      split
      · rename_i k; exact absurd k (e _ _ _).2
      · split
        · exact absurd rfl (e _ _ _).1
        · rfl
  · simp only [positionOf, Proc.joinedAt, List.findSome?_map, List.map_findSome?]
    congr 2
    funext y
    rcases h y with ⟨_, _, _, _, rfl, e⟩ | ⟨_, _, _, rfl, e⟩ | ⟨e, -⟩
    · simp only [Function.comp_apply, e]
      split <;> rfl
    · simp only [Function.comp_apply, e]
    · simp only [Function.comp_apply]
      split
      · rename_i k; exact absurd k (e _ _ _).2
      · split
        · exact absurd rfl (e _ _ _).1
        · rfl
theorem partOf_map {φ : Proc ℕ (V L) → Fact ℕ (V L) → Fact ℕ (V L)} (h : ∀ x, Keeps (φ x)) (xs : List (Proc ℕ (V L))) (lf) :
    partOf (xs.map fun x => { x with mem := x.mem.map (φ x) }) lf = partOf xs lf := by
  simp only [partOf, List.findSome?_map]
  congr 1
  funext x
  simp only [Function.comp_apply, (h x x _ _).1, (h x x _ lf.b).2]
theorem partOf_hide (lf) : partOf (p.hide σ).procs lf = partOf σ.procs lf := by
  simp only [Setup.hide, Setup.blank₂, blank]
  rw [partOf_map, partOf_map, partOf_map]
  · exact fun x => keeps_of fun y => by cases y <;> simp [Setup.veilFact]
  · exact fun _ => keeps_of fun y => by cases y <;> simp
  · exact fun _ => keeps_of fun y => by cases y <;> simp

theorem partOf_moved (hB : Blind p) (hr : (first p t).Reachable .none σ) {lf : Leaf ℕ (V L)} (e : Hidden p lf) :
    partOf ((mv p t).state σ).procs lf =
        (partOf σ.procs lf).map (· + (mv p t).lag lf.sid lf.h • (mv p t).d lf.sid lf.b lf.i lf.l) ∧
      ((partOf σ.procs lf).isSome → (mv p t).ok lf.sid) := by
  have R := rel (t := t) hB
  obtain ⟨e1, e2, e3⟩ := (hidden_iff (t := t)).1 e
  have key : ∀ x ∈ σ.procs, ∀ ks, x.dealtKeys lf.sid lf.b = some ks → (mv p t).ok lf.sid ∧
      Mv.position x.party lf.sid = positionOf x lf.sid ∧ ks.length = lf.sid.n ∧ ∀ k ∈ ks, k.length = lf.sid.f + 1 := by
    intro x hx ks hk
    have X := here_of_reach R hr hx
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨y, hy, hf⟩ := List.exists_of_findSome?_eq_some hz
    split at hf
    · rename_i s' ks H
      split at hf
      · rename_i es
        obtain ⟨rfl, -⟩ := es
        cases hf
        obtain ⟨h1, h2⟩ := X.dealt _ _ _ hy
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h1
        exact ⟨X.ok _ _ hw, by rw [X.position _ _ hw, positionOf, hw]; rfl, h2⟩
      · cases hf
    · cases hf
  constructor
  · simp only [partOf, Mv.state, List.findSome?_map]
    refine findSome_image fun x hx => ?_
    have hs : positionOf ((mv p t).proc x) lf.sid = positionOf x lf.sid := by simp only [positionOf, joinedAt_proc]
    simp only [Function.comp_apply, dealtKeys_proc, hs]
    cases hk : x.dealtKeys lf.sid lf.b with
    | none => rfl
    | some ks =>
      obtain ⟨k1, k2, k3⟩ := key x hx ks hk
      by_cases hi : positionOf x lf.sid = lf.i
      · simp only [Option.map_some, hi, decide_true, Option.filter_some, if_true, k2]
        exact congrArg some (part_moved R ⟨k1, e1, e2⟩ (e3.elim (fun e0 => by omega) fun e0 => (honest_position e0).2) k3)
      · simp [hi]
  · intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some ha
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.1 hf
    exact (key x hx ks (Option.filter_eq_some_iff.1 hk).1).1

theorem digest_mv : digest p ∘ (mv p t).leaf = digest p := funext digest_leaf
theorem veil_onPay (g s j hide) (y : Pay ℕ (V L)) : p.veilPay s j hide (onPay g y) = onPay g (p.veilPay s j hide y) := by
  cases y <;> first | rfl | (simp only [Setup.veilPay, onPay]; split <;> rfl)
theorem shut_moved (s src dst hide) (y : Pay ℕ (V L)) :
    onPay (digest p) (shut (p.veilPay s src hide ((mv p t).pay true s src dst y))) =
      onPay (digest p) (shut (p.veilPay s src hide y)) := by
  cases y with
  | forward i H lf =>
    have : ({ (mv p t).leaf lf with part := 0, frag := [] } : Leaf ℕ (V L)) = { lf with part := 0, frag := [] } := by
      unfold Mv.leaf
      split <;> rfl
    simp only [Mv.pay, Setup.veilPay, shut, onPay, hd_comp, digest_mv, Mv.whole, if_true, this]
  | help i b k lf =>
    have : ({ (mv p t).leaf lf with part := 0, frag := [] } : Leaf ℕ (V L)) = { lf with part := 0, frag := [] } := by
      unfold Mv.leaf
      split <;> rfl
    simp only [Mv.pay, Setup.veilPay, shut, onPay, Mv.whole, if_true, this]
  | mulVec st xs salt => rfl
  | proof st pf => exact congrArg (Pay.proof st) ((proof_comp _ _ (p.veil s src pf)).trans (by rw [digest_mv]))
  | proofEcho st run j pf =>
    exact congrArg (Pay.proofEcho st run j) ((proof_comp _ _ (p.veil s j pf)).trans (by rw [digest_mv]))
  | _ => simp only [Mv.pay, Setup.veilPay, shut, onPay, hd_comp, sts_comp, stmt_comp, entry_comp, digest_comp,
      proof_comp, digest_mv]
end View
open Gyre.Async.Digests.View Gyre.Async.Rename.View

theorem behind_hide (lf) : behind p (p.hide σ).procs lf = behind p σ.procs lf := by
  simp only [behind, partOf_hide]
theorem behind_held (hB : Blind p) (hr : (first p t).Reachable .none σ) (lf) :
    behind p (held p t σ) lf = (mv p t).leaf (behind p σ.procs lf) := by
  have R := rel (t := t) hB
  rw [held, behind_hide]
  unfold behind
  split
  · rename_i e
    obtain ⟨h1, h2⟩ := partOf_moved hB hr e
    obtain ⟨e1, e2, e3⟩ := (hidden_iff (t := t)).1 e
    rw [h1]
    cases hp : partOf σ.procs lf with
    | none =>
      refine (leaf_open R fun a => ?_).symm
      have := (honest_position a.2.1).1
      simp at this
    | some a =>
      have b : (mv p t).At lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions) :=
        ⟨⟨h2 (by rw [hp]; rfl), e1, e2⟩, e3.imp_right fun e0 => Dealing.mem_positions.2 (honest_position e0)⟩
      simp only [Option.map_some, Option.elim_some, Mv.leaf]
      exact (if_pos b).symm
  · rename_i e
    exact (leaf_open R fun a => e ((hidden_iff (t := t)).2 a)).symm
theorem cover_view (h : Fits p t) (hr : (first p t).Reachable .none σ) :
    cover p (p.hide ((mv p t).state σ)) = cover p (p.hide σ) := by
  simp only [cover, Setup.hide, Setup.blank₂, blank, Mv.state, List.map_map, Function.comp_def, signed_comp]
  refine congrArg (·, []) (congrArg₂ (State.mk []) (List.map_congr_left fun y hy => ?_) (by simp only [digest_leaf]))
  have hc := fun fr e => pay_corrupt (rel (t := t) h.blind) h.good hr hy (fr := fr) e
  obtain ⟨pid, q', q, y⟩ := y
  cases y with
  | obj q' b => simp only [Mv.msg, onMsg, signed_comp, digest_mv]
  | give s j v => rfl
  | frame fr =>
    cases hq : p.cor q with
    | false => simp only [Mv.msg, hq, onMsg, Bool.false_eq_true, if_false, shut_moved]
    | true => simp only [Mv.msg, hq, onMsg, if_true, hc fr rfl hq, veil_onPay, pay_comp, digest_mv]
theorem keysIn_key (hB : Blind p) (hr : (first p t).Reachable .none σ) :
    p.keysIn t.u (second p t) ((mv p t).state σ) = p.keysIn t.u (first p t) σ := by
  have R := rel (t := t) hB
  have hu : used ((mv p t).state σ) = (used σ).map fun z => (z.1, z.2.1, (mv p t).pub z.2.2) := by
    simp only [used, Mv.state, List.flatMap_map, List.map_flatMap, Mv.proc, List.filterMap_map, List.map_filterMap]
    congr 1
    funext x
    congr 1
    funext y
    cases y <;> rfl
  have hm : ∀ f : Sd L → ℕ → Option Bytes, (((mv p t).state σ).procs.flatMap (·.mem.filterMap fun
      | .held (.msg s' _ m) => f s' m | _ => none)) =
      σ.procs.flatMap (·.mem.filterMap fun | .held (.msg s' _ m) => f s' m | _ => none) := fun f => by
    simp only [Mv.state, List.flatMap_map, Mv.proc, List.filterMap_map]
    congr 1
    funext x
    congr 1
    funext y
    cases y <;> first | rfl | (rename_i e; cases e <;> rfl)
  unfold Setup.keysIn
  rw [hu, List.filterMap_map]
  refine List.filterMap_congr fun z hz => ?_
  obtain ⟨s, st, pub⟩ := z
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hz
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hy
  have hs : (mv p t).ok s ∧ s.f + 1 ≤ s.m := by
    split at e
    · cases e
      exact ok_of_used R hr hx hy
    · cases e
  cases st with
  | pub =>
    have e2 := stepVals_key R s pub .pub (truePt_key R hs.1 hs.2 0)
    simp only [Function.comp_apply, e2]
    exact congrArg some (Prod.ext rfl (hm _))
  | _ => rfl
theorem vectorAt_state (x) : vectorAt ((mv p t).state σ) x = vectorAt σ x := by
  obtain ⟨s, st, j, k⟩ := x
  simp only [vectorAt, Mv.state, List.findSome?_map, Function.comp_def, Mv.proc]
  congr 2
  funext x
  congr 1
  funext y
  cases y <;> first | rfl | (rename_i run _ _; rcases run with _ | _ | _ | _ <;> rfl)
end Gyre.Async.Digests
