import Small.LiftStep
import Small.Clean
import Processor.Clean
/-! The start and the end of a call on the two machines. -/
open MlDsa
namespace Small.Bridge.Lift
open Lang Processor Sim Isa

variable {T : Small.Target} {V : View} {c : Processor.Call} {n : Nat} {J : Small.State → Small.State} {s : Small.State} {σ : Core.State} {ins : List Bytes}
theorem set_of (h : Pair T V) (e : c.T = V.T) (r : c.Ready σ ins) (hn : n + 2 ^ 33 = 2 ^ 64) (st : 2 ≤ c.I.stack) (hk : ∀ h ∈ c.I.hooks, h.2.2 < 30) :
    Set T V c n :=
  ⟨h, e, ⟨fun x m => by have := r.ranges.2.2 x m; omega, by omega⟩, fun k l x m => by
    have := r.ranges.2.1 x m (c.P.code, c.I.bytes.length) List.mem_cons_self
    unfold apart at this; dsimp only at this; omega, ⟨r.stack.1, st⟩, hk⟩
/-- What the two starts say of memory. -/
theorem memory (f : Fits T V) (e : c.T = V.T) (h : Rel V s σ) (w : Within c.rights s.mem.size) (st : c.I.stack ≤ c.top) :
    Small.bytes s.mem c.P.code c.I.bytes.length = Machine.bytes σ.mem c.P.code c.I.bytes.length ∧
    (List.range 3).map (fun k => Small.load s.mem (c.P.io + 8 * k) 8) = (List.range 3).map (fun k => Machine.load σ.mem (c.P.io + 8 * k) 8) ∧
    (c.P.arr.zip c.lens).map (fun r => Small.bytes s.mem r.1 r.2) = (c.P.arr.zip c.lens).map (fun r => Machine.bytes σ.mem r.1 r.2) ∧
    (List.range (c.args.length - c.T.args.length)).map (fun k => Small.load s.mem (c.top + c.over + 8 * k) 8) =
      (List.range (c.args.length - c.T.args.length)).map (fun k => Machine.load σ.mem (c.top + c.over + 8 * k) 8) ∧
    (c.T.link = none → Small.load s.mem c.top 8 = Machine.load σ.mem c.top 8) := by
  refine ⟨bytes_eq h (w (_, _) (by simp [Processor.Call.rights])), List.map_congr_left fun k m => load_eq h ?_,
    List.map_congr_left fun r m => bytes_eq h (w r (by simp [Processor.Call.rights, m])), List.map_congr_left fun k m => load_eq h ?_, fun l => load_eq h ?_⟩
  · have := w (c.P.io, 24) (by simp [Processor.Call.rights]); have := List.mem_range.1 m; omega
  · have := w (c.top + c.over, 8 * (c.args.length - c.T.args.length)) (by simp [Processor.Call.rights]); have := List.mem_range.1 m; omega
  · have := w _ List.mem_cons_self
    simp only [Processor.Call.rights, Processor.Call.over, l, if_true] at this; omega
theorem ready_down (S : Set T V c n) (r : c.Ready σ ins) (hn : n + 2 ^ 33 = 2 ^ 64) :
    (down T V c J).Ready (abs V n σ 0 σ) ins ∧ Inv V c n (abs V n σ 0 σ) σ := by
  have f := S.fits
  have sp : val σ c.T.sp = c.top := congrArg BitVec.toNat (r.regs.2 _ (by simp [Machine.Target.held]))
  have R : Rel V (abs V n σ 0 σ) σ := rel_abs S.within.2 ⟨by have := f.sp; omega, by
    rw [f.sp.1, f.sp.2.2, ← S.target, show (σ.reg c.T.sp).toNat = _ from sp]
    rcases f.link with ⟨-, -, a⟩ | ⟨-, a, l, b, -⟩
    · rw [a, Nat.mod_one]
    · have := r.stack.2.1
      simp only [Processor.Call.over, S.target, b, reduceCtorEq, if_false] at this
      rw [a]; exact this⟩ 0 σ
  have sz : (abs V n σ 0 σ).mem.size = n := by simp [abs]
  obtain ⟨m1, m2, m3, m4, m5⟩ := memory f S.target R (sz.symm ▸ S.within.1) r.stack.1
  have al : T.args.length = c.T.args.length := S.target ▸ args_len f
  refine ⟨⟨⟨r.start, rfl⟩, r.lens, ⟨m1.trans r.image.1, r.image.2⟩, m2.trans r.io, m3.trans r.arrays, ⟨R.size.1, fun x => ?_, ?_, fun x h => ?_⟩, ?_, ?_, ?_,
    r.outside⟩, R, rfl, sz, fun k h => ?_, by omega⟩
  · by_cases k : x < 64
    · rw [R.reg x k]; exact f.small ..
    · rw [State.reg, rd_of_le (by rw [R.size.1]; omega)]; exact Nat.two_pow_pos _
  · show T.args.map _ = c.args.take T.args.length
    rw [al, ← r.regs.1, S.target]
    exact (List.map_congr_left fun x m => R.reg x (by have := f.args.1 x m; omega)).trans (f.args.2 _)
  · by_cases k : x < 64
    · refine (R.reg x k).trans (Eq.trans (f.congr _ _ x k fun l m => r.regs.2 l ?_) (rd_regs _ k).symm)
      rw [S.target, List.append_assoc]
      exact h.elim (fun h => List.mem_append_left _ ((f.held x k l m).1.2 h)) fun h => List.mem_append_right _ ((f.held x k l m).2.2 h)
    · rw [State.reg, rd_of_le (by rw [R.size.1]; omega), rd_of_le (by simp [down, place, regs]; omega)]
  · rw [top_eq f S.target, over_eq f S.target]
    show _ ∧ _ ∧ (List.range (c.args.length - T.args.length)).map _ = c.args.drop T.args.length
    rw [al]; exact ⟨r.stack.1, r.stack.2.1, m4.trans r.stack.2.2⟩
  · rw [top_eq f S.target]
    have b := r.back
    show (if T.pushes then _ else _) = c.P.back
    rcases f.link with ⟨a, k, -⟩ | ⟨a, -, l, k, -, -, w⟩ <;> rw [← S.target] at k <;> rw [k] at b
    · rw [if_pos a, m5 k]; exact b
    · rw [if_neg (by simp [a]), R.reg 30 (by decide), w]; exact b
  · rw [rights_eq f S.target, sz]
    exact ⟨r.ranges.1, r.ranges.2.1, fun x m => ⟨S.within.1 x m, Nat.le_of_eq hn⟩⟩
  · have := congrArg (·.getD k 0) r.image.1
    simpa [Machine.bytes, rd_toArray, h] using this

theorem clean (f : Fits T V) (e : c.T = V.T) (st : 2 ≤ c.I.stack) {ops code} (top : c.top + c.over < 2 ^ 64) :
    lifted V ops code (down T V c J).clean = c.clean := by
  unfold Small.Call.clean Processor.Call.clean
  simp only [top_eq f e, over_eq f e, down_eq]
  generalize hx : List.map _ (List.range 64) = x
  have z : x.length = 64 := by rw [← hx]; simp
  rw [lifted.eq_def, if_pos (by simp; omega), e]
  show seen V 0 0 (x ++ _) ++ (x ++ _).drop 64 = _
  rw [List.drop_left' z]
  refine congrArg (· ++ _) (List.map_congr_left fun l m => ?_)
  have q := f.zero l m
  have hf : l ∈ V.T.held → l ∉ V.marks ∧ idx l ∉ T.free := fun k => by
    have a := (f.back l (List.mem_append_left _ (List.mem_append_left _ k))).2.1
    exact ⟨a, (f.held _ (f.cuts l m a).1 l (by simp [parts, m, a])).1.1 k⟩
  split
  · next k =>
    rw [if_pos k] at q
    rw [q.2.2, if_neg (c := l = V.T.sp) fun y => f.span.2.2 (y ▸ q.1), if_neg (c := l ∈ _ ++ _) fun y => (List.mem_append.1 y).elim (fun y => (hf y).1 k)
      fun y => q.2.1 (by simpa using y)]
  · next k =>
    rw [if_neg k] at q
    obtain ⟨c1, c2⟩ := f.cuts l m k
    obtain ⟨q1, q2, q3, q4⟩ := q
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← hx, List.getElem?_map, List.getElem?_range c1, Option.map_some, Option.getD_some]
    by_cases a : l = V.T.sp
    · rw [if_pos (q2.2 a), if_pos a]
      have := c2 fun _ => .ofNat 64 (c.top + c.over)
      rwa [q2.2 a, f.sp.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt top] at this
    rw [if_neg fun y => a (q2.1 y), if_neg a, if_neg q1]
    by_cases b : idx l ∈ T.free ∧ idx l ≠ 30
    · rw [if_pos b, if_neg fun y => (List.mem_append.1 y).elim (fun y => (hf y).2 b.1) fun y => b.2 (q4.2 (by simpa using y))]
      unfold cut; split <;> rfl
    · rw [if_neg b, rd_regs _ c1, c2, if_pos]
      by_cases d : idx l = 30
      · exact List.mem_append_right _ (by simp [q4.1 d])
      · exact List.mem_append_left _ ((List.mem_append.1 m).resolve_left fun y => b ⟨q3.1 y, d⟩)

/-- From a start of the small machine, a start on the model. -/
theorem ready_up (h : Pair T V) {d : Small.Call} (e : d.T = T) (en : d.entry < 2 ^ 33) (r : d.Ready s ins) (j i) :
    Processor.Call.Ready ⟨V.T, d.I, ⟨d.P.code, d.P.io, d.P.work, d.P.arr, d.P.shell, d.P.back, locs d.P.regs⟩, d.entry, d.work, d.head, d.lens, j, i⟩
      (conc s) ins := by
  have f := h.fits
  generalize hc : Processor.Call.mk .. = c
  have k : V.T.args.map idx = T.args ∧ idx V.T.sp = T.sp ∧ T.sp ∉ T.free ∧ ∀ l ∈ V.T.sp :: V.T.link.toList ++ V.T.args, high l = false ∧ idx l < 32 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have v : ∀ l ∈ V.T.sp :: V.T.link.toList ++ V.T.args, val (conc s) l = s.reg (idx l) := fun l m => by
    have := r.regs.2.1 (idx l)
    rw [if_pos (k.2.2.2 l m).2] at this
    show (BitVec.ofNat 64 (cut l (s.reg (idx l)))).toNat = _
    rw [BitVec.toNat_ofNat, cut, (k.2.2.2 l m).1, if_neg Bool.false_ne_true, Nat.mod_mod, Nat.mod_eq_of_lt this]
  have same : ∀ l ∈ V.T.held ++ V.T.link.toList ++ V.T.args, (conc s).reg l = locs d.P.regs l := fun l m =>
    congrArg (fun x => BitVec.ofNat 64 (cut l x)) (r.regs.2.2.2 _ (e ▸ (f.back l m).2.2.1))
  have ct : c.T = V.T := by rw [← hc]
  have top : c.top = d.top := by
    rw [← hc]
    show (locs d.P.regs V.T.sp).toNat = rd d.P.regs d.T.sp
    rw [← same _ (by simp [Machine.Target.held]), show ((conc s).reg _).toNat = _ from v _ List.mem_cons_self, k.2.1, e]
    exact r.regs.2.2.2 _ (.inl (e ▸ k.2.2.1))
  have over : c.over = d.over := by rw [← over_eq (J := id) f ct, Small.Call.over, Small.Call.over, e]; rfl
  have args : c.args = d.args := by rw [← hc]; rfl
  have al : c.T.args.length = d.T.args.length := by rw [ct, e, args_len f]
  have rights : c.rights = d.rights := by
    unfold Small.Call.rights Processor.Call.rights
    rw [top, over, args, al, ← hc]
  have lt : s.mem.size + 2 ^ 33 ≤ 2 ^ 64 := (r.ranges.2.2 _ List.mem_cons_self).2
  have R : Rel V { s with r := regs V (conc s).reg, flag := none } (conc s) := by
    refine ⟨⟨by simp [regs], by show s.mem.size < _; omega⟩, fun x m => rd_regs _ m, fun a (m : a < s.mem.size) => ?_, nofun, ?_⟩
    · show _ = (BitVec.ofNat 8 (rd s.mem (BitVec.ofNat 64 a).toNat)).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]
    · show rd (regs V _) _ % _ = 0
      rw [rd_regs _ (by have := f.sp; omega), f.sp.1, f.sp.2.2, show ((conc s).reg _).toNat = _ from v _ List.mem_cons_self, k.2.1]
      rcases f.link with ⟨-, -, a⟩ | ⟨p, a, -⟩
      · rw [a, Nat.mod_one]
      · have := r.stack.2.1
        simp only [Small.Call.over, e, p, Small.Call.top, Bool.false_eq_true, if_false, Nat.add_zero] at this
        rw [a, r.regs.2.2.2 _ (.inl (e ▸ k.2.2.1))]; exact this
  have st : c.I.stack ≤ c.top := by rw [top, ← hc]; exact r.stack.1
  obtain ⟨m1, m2, m3, m4, m5⟩ := memory f ct R (fun x m => (r.ranges.2.2 x (rights ▸ m)).1) st
  refine ⟨?_, hc ▸ r.lens, ⟨m1.symm.trans (hc ▸ r.image.1), hc ▸ r.image.2⟩, m2.symm.trans (hc ▸ r.io), m3.symm.trans (hc ▸ r.arrays), ⟨?_, ?_⟩,
    ⟨st, by rw [top, over]; exact r.stack.2.1, m4.symm.trans (by rw [top, over, args, al]; exact r.stack.2.2)⟩, ?_, ?_, hc ▸ r.outside⟩
  · have a := (r.ranges.2.2 (d.P.code, d.I.bytes.length) (by simp [Small.Call.rights])).1
    have b := r.start.1
    rw [← hc]
    show (BitVec.ofNat 64 s.ip).toNat = d.P.code + d.entry
    rw [BitVec.toNat_ofNat]; omega
  · rw [args, al, ← r.regs.2.2.1, e, ← k.1, List.map_map, ct]
    exact List.map_congr_left fun l m => v l (by simp [m])
  · rw [ct, ← hc]; exact same
  · have b := r.back
    rw [e] at b
    refine Eq.trans ?_ (b.trans (by rw [← hc]))
    rcases f.link with ⟨a, l, -⟩ | ⟨a, -, l, q, i30, -⟩
    · rw [if_pos a, ← top, m5 (ct ▸ l), ct, l]; rfl
    · rw [if_neg (by simp [a]), ct, q, ← i30]; exact v l (by simp [q])
  · rw [rights]
    exact ⟨r.ranges.1, r.ranges.2.1, fun x m => by have := r.ranges.2.2 x m; omega⟩

end Small.Bridge.Lift
