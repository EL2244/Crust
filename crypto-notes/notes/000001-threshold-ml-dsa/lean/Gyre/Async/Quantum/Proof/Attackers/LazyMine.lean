import Gyre.Async.Quantum.Proof.Attackers.LazyStreams
open Gyre.Async.Base Gyre.Async.Game Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {c : C L} {s : Sd L} {u w μ₀ μ : ℕ}
variable {ok : Sd L → Prop} {o : ((i : ι) → X i) → C L}

namespace Rds
variable (h : Rds ok c μ₀ μ o) (hs : ok s) (hz : Sized c u w s)
include h hz
theorem bound (i H prev) {js : List ℕ} :
    Rd (64 * u) fun t => (c.layout s prev).map fun v => c.I.interp (js.take (s.f + 1)) ((tab c (o t)).boundPt s i H · v) 0 := by
  refine Rd.list (L := js.take (s.f + 1)) (f := fun t j => (c.layout s prev).map ((tab c (o t)).boundPt s i H j))
    (fun j _ => ?_) (by have := hz.f; simp; omega) fun t t' e => List.map_congr_left fun v hv =>
      congrFun (interp_congr c.I fun j hj => List.map_inj_left.1 (e j hj) v hv) 0
  simpa using Rd.map (k := u) (n := 1) (f := fun t v => (tab c (o t)).boundPt s i H j v)
    (fun v _ => h.ptFrom (s := s) i H j (c.boundKey s H j) (c.itemFrom s i H j (headLeaves s H j)) v) (hz.layout prev).le
include hs
theorem zero (i H prev) : Rd (128 * (5 * u + 16 * μ₀)) fun t => (c.layout s prev).map (Base.atZero (tab c (o t)) s i H) := by
  by_cases hi : c.honest s i = true
  · have e (t) : Base.atZero (tab c (o t)) s i H = fun v =>
        c.I.interp ((s.members.erase i).take (s.f + 1)) ((tab c (o t)).boundPt s i H · v) 0 := funext fun v => if_pos hi
    simp only [e]
    exact (h.bound hz i H prev).mono (by omega)
  · have e (t) : Base.atZero (tab c (o t)) s i H = fun v =>
        c.I.interp (((tab c (o t)).passers s i H).take (s.f + 1)) ((tab c (o t)).boundPt s i H · v) 0 := funext fun v => if_neg hi
    have p : Rd (128 * (2 * u + 6 * μ₀)) fun t => (tab c (o t)).passers s i H :=
      Rd.list (f := fun t l => (tab c (o t)).rebuilds s i H l (headLeaves s H l)) (fun l _ => by
        have := h.pass hs hz i H l (c.keyFrom s (headLeaves s H l)) (c.itemFrom s i H l (headLeaves s H l))
        rw [if_neg hi] at this
        exact this.mono (by omega)) (members_le hz) fun t t' e => List.filter_congr e
    simp only [e]
    exact (Rd.app (fun t (js : List ℕ) => (c.layout s prev).map fun v =>
      c.I.interp (js.take (s.f + 1)) ((tab c (o t)).boundPt s i H · v) 0) p fun _ => h.bound hz i H prev).mono (by omega)
end Rds
theorem mine : Mine L := fun _ _ _ c o u w μ₀ μ h hz _ _ x s hs => by
  have e (t) : Game.mine (tab c (o t)) x s = c.wire .none s (c.shapes .none s (Ctx.gateDeal .none x s 1).toList)
      (countedAll .none s (Ctx.gateDeal .none x s 1).toList) (Base.atZero (tab c (o t)) s) := by
    funext w
    cases w <;> simp only [Game.mine, Ctx.wires, Ctx.wire] <;> rfl
  simp only [e]
  generalize Ctx.gateDeal .none x s 1 = D
  cases D with
  | none => exact .of_all fun _ _ => Values.wire_congr fun b d hd => by simp [countedAll] at hd
  | some D =>
    refine (Rd.list (L := counted .none s 1 D) (k := 128) (fun d _ => h.zero hs (hz s hs) d.1 d.2 [])
      ((List.length_filterMap_le _ _).trans (members_le (hz s hs))) fun t t' e => Values.wire_congr fun b d hd v hv => ?_).mono
      (by omega)
    cases b with
    | zero => exact List.map_inj_left.1 (e d hd) v hv
    | succ b => simp [countedAll] at hd
end Gyre.Async.Quantum.Lazy
