import Gyre.Async.Proof.Digests.View
import Gyre.Async.Witness.Chance.Defs
import Gyre.Async.Witness.Digests.Long
import Gyre.Async.Witness.Digests.Once
import Gyre.Async.Witness.Keygen.Plain
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Basic Gyre.Async.Rename Gyre.Async.Corrupt Classical
open Gyre.Async.Base
open Gyre.Async.Wit48
variable {c : Ctx Fq U ℕ} {σ : State ℕ U}

theorem steps_keys (h : Kg.Steps c .none .init σ) :
    ∀ x ∈ σ.procs, ∀ s ks H, Fact.dealt s ks H ∈ x.mem → ks = constKeys s 0 := by
  induction h with
  | refl => simp [State.init]
  | tail _ h ih =>
    obtain ⟨a, hn, h⟩ := h
    intro x' hx' s ks H hy
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx'
    rcases mem_origin h hn' hy with ⟨x, hx, hy⟩ | ⟨x, fs, hx, hA, hy⟩
    · exact ih x (List.mem_of_getElem? hx) _ _ _ hy
    have took : ∀ au q m, Fact.dealt s ks H ∉ c.take .none au x q m := fun au q m hy => by
      have := take_kinds _ hy
      simp [factKind] at this
    cases a with
    | loc _ b =>
      obtain ⟨-, r, hr, rfl⟩ := hA
      have hk := act_kinds hr _ hy
      rcases b with a | a | a | a | _ | _ | _ | _
      · cases a
        case deal s' b ks' N =>
          simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at hr
          obtain ⟨y, -, prev, -, hr⟩ := hr
          obtain ⟨-, rfl⟩ := ite_some hr
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false, reduceCtorEq, and_false,
            exists_false, Fact.dealt.injEq] at hy
          obtain ⟨rfl, rfl, -⟩ := hy
          exact hn
        all_goals simp [actKinds, dealKinds, factKind] at hk
      all_goals first | (simp [actKinds, factKind] at hk; done) | (cases a <;> simp [actKinds, calcKinds, outKinds, factKind] at hk)
    | approve => obtain ⟨-, -, rfl⟩ := hA; simp at hy
    | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; exact (took _ _ _ hy).elim
    | inject => obtain ⟨-, -, rfl⟩ := hA; exact (took _ _ _ hy).elim
    | _ => exact hA.elim

variable (hG : c.Good) (hI : c.I = nodes) (h : Kg.Steps c .none .init σ)
include hG hI h in
theorem leaf_dealt {s i H} (d : Dealing.Dealt σ s i H) :
    ∀ r ∈ H.roots, ∀ lf ∈ r, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.part = 0 := fun r hr lf hl => by
  have J := Dealing.inv_reach hG h.reach
  obtain ⟨x, hx, ks, sh, h1, h2⟩ := d
  obtain ⟨-, j, sh', h3, hw⟩ := J.facts x hx _ h2
  obtain ⟨rfl, rfl⟩ := (J.once x hx).2 _ _ _ _ _ h1 h3
  obtain rfl := steps_keys h x hx _ _ _ h2
  rw [hw.hd] at hr
  obtain ⟨h1, h2, h3, h4⟩ := Once.mem_roots hr hl
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with h4 | ⟨-, h4⟩ | ⟨-, h4⟩
  · rw [h4]
    simp only [Ctx.evalAt, hI]
    exact Long.interp_zero _ _ _ _
  · rw [h4, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, Long.key_zero]
  · exact h4
theorem hd_fixed {g : Leaf ℕ U → Leaf ℕ U} {H : Header ℕ U} (e : ∀ r ∈ H.roots, ∀ lf ∈ r, g lf = lf) : onHd g H = H := by
  have : H.roots.map (·.map g) = H.roots :=
    (List.map_congr_left fun r hr => (List.map_congr_left (e r hr)).trans (List.map_id _)).trans (List.map_id _)
  rw [onHd, this]
include hG hI h in
theorem fixes_digest (p : Game.Setup K48) : Fixes σ (digest p) := fun s i H d => hd_fixed fun r hr lf hl => by
  unfold digest
  split
  · rw [← (leaf_dealt hG hI h d r hr lf hl).2.2.2]
  · rfl
include hG hI h in
theorem fixes_behind {p : Game.Setup K48} (hp : p.cor 3 = true) :
    Fixes σ (behind p (p.hide (asCorrupt 3 4 σ)).procs) := fun s i H d => hd_fixed fun r hr lf hl => by
  have J := Dealing.inv_reach hG h.reach
  obtain ⟨e1, e2, e3, e4⟩ := leaf_dealt hG hI h d r hr lf hl
  obtain ⟨x, hx, ks, sh, h1, h2⟩ := d
  rw [behind_hide]
  unfold behind
  split
  next hid =>
    have : partOf (asCorrupt 3 4 σ).procs lf = some 0 := by
      unfold partOf
      generalize hw : List.findSome? _ _ = w
      cases w with
      | none =>
        have hpair := hid.1 lf.i (by simp)
        rw [e1, e3, (J.facts x hx _ h1).1] at hpair
        have ne : x.party ≠ 3 := fun e => by simp [e, hp] at hpair
        have k := List.findSome?_eq_none_iff.1 hw x (List.mem_map.2 ⟨x, hx, by simp [idle, ne]⟩)
        have k1 : positionOf x s = i := by
          unfold positionOf
          cases e : x.joinedAt s with
          | none => simpa using List.findSome?_eq_none_iff.1 e _ h1
          | some y => exact ((J.once x hx).2 _ _ _ _ _ (Dealing.joinedAt_mem e) h1).1
        simp only [e1, e2, e3, k1, Option.map_eq_none_iff, decide_true, Proc.dealtKeys, Proc.dealtAt] at k
        have k3 (o : Option (List (List U))) (e : o.filter (fun _ => true) = none) : o = none := by cases o <;> simp_all
        simpa using List.findSome?_eq_none_iff.1 (Option.map_eq_none_iff.1 (k3 _ k)) _ h2
      | some a =>
        obtain ⟨x', hx', e⟩ := List.exists_of_findSome?_eq_some hw
        obtain ⟨ks', e5, e6⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨d, e7, e8⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 e5).1
        rw [← e6, ← e8]
        obtain ⟨z, hz, e9⟩ := List.exists_of_findSome?_eq_some e7
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx'
        have hz0 : z ∈ x0.mem := by
          unfold idle at hz
          split at hz
          exacts [(nomatch hz), hz]
        split at e9
        · obtain ⟨-, rfl⟩ := ite_some e9
          simp only [steps_keys h x0 hx0 _ _ _ hz0, Long.interp_zero]
        · cases e9
    rw [this, ← e4]; rfl
  next => rfl
end Gyre.Async.Digests.Witness
