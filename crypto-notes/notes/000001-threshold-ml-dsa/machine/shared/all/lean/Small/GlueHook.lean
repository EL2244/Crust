import Small.GlueLeave
import Small.TopRun
/-! A hash function as an oracle. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem hook_runs {c : Call} {O : Oracle} {F : Next} {s0 : State} {ins} (hR : c.Ready s0 ins) (hT : Two c.T) (hi : c.ideal = true)
    {d : Dom} {k : Nat} {i : Info} (hk : c.I.hooks.lookup i.at_ = some (d, k)) (hp : i.at_ < c.I.bytes.length)
    (hr : 24 + 16 * k ≤ i.room ∧ 1 ≤ i.cost) (P) (vs : List Nat) (fp : Nat) (s : Ir.St) (r) (e : hook (c.env O P) d k vs s = some r) :
    Runs c (sure c O) F s0.mem i (fun _ => hookLeak c.P.code i.at_) true vs fp s r.1 r.2.1 none r.2.2 := by
  intro sp ra up m h _
  have lay : Lay c m.mem.size := h.size ▸ hR.lay
  simp only [hook, Call.env, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at e
  obtain ⟨_, e0, parts, e1, e⟩ := e
  split at e0 <;> cases e0
  rename_i e0
  obtain ⟨g1, -, g3, -⟩ := e0
  cases e
  have hv : vs = load m.mem fp 8 :: (List.range (2 * k + 2)).map fun j => load m.mem (fp + 8 + 8 * j) 8 := by
    rw [h.args, g1, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg _ (List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega)
  have hx : ∀ j < 2 * k + 2, vs.getD (j + 1) 0 = load m.mem (fp + 8 + 8 * j) 8 := fun j hj => by
    rw [hv]; simp [hj]
  have ok : c.T.Ok := hT.ok
  have nsp : c.T.sp ∉ c.T.free ++ c.T.own ∧ c.T.fp ∉ c.T.free ++ c.T.own := by rcases hT with e | e <;> rw [e] <;> decide
  have cz := lay.read (inside_code (c := c) (a := c.P.code) (k := c.I.bytes.length) (Nat.le_refl _) (Nat.le_refl _))
  have z := lay.size
  have rm := h.room
  have dp := h.deep
  obtain ⟨t, t0, t1, t2, t3, t4, t5, t6, t7⟩ := leave_ok (free := fun a => decide (fp ≤ a ∧ a < c.P.work + c.work)) lay ok h.regs.1
    h.regs.2.2 nsp.1 ⟨by omega, dp.2.1⟩
    (fun a x y => decide_eq_false fun w => lay.st (by omega) y (inside_right (inside_work (by omega) (by omega)))) h.back (by rw [h.ip]; omega)
  rw [hx _ (by omega), hx _ (by omega)] at g3 ⊢
  have e1' : (List.range k).mapM (fun j => c.read m (load m.mem (fp + 8 + 8 * (2 * j)) 8) (load m.mem (fp + 8 + 8 * (2 * j + 1)) 8)) =
      some parts := mapM_mono (fun j hj b e => by
    have := List.mem_range.1 hj
    rw [hx _ (by omega), hx _ (by omega)] at e
    exact h.bytes e) e1
  have gd : inside [(c.P.work, c.work)] fp (24 + 16 * k) = true ∧
      inside c.rights.write (load m.mem (fp + 8 + 8 * (2 * k)) 8) (load m.mem (fp + 8 + 8 * (2 * k + 1)) 8) = true :=
    ⟨inside_iff.2 ⟨_, List.mem_cons_self, rm.1, by simp only; omega⟩, h.write' g3⟩
  have he := hash_eq (c := c) (O := O) (s := m) d k
  simp only [h.regs.2.1, e1', guard, if_pos gd, t0, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at he
  generalize hy : (stream O d parts.flatten (load m.mem (fp + 8 + 8 * (2 * k + 1)) 8)).toArray = y at he ⊢
  have ys : y.size = load m.mem (fp + 8 + 8 * (2 * k + 1)) 8 := by rw [← hy, List.size_toArray, length_stream]
  generalize load m.mem (fp + 8 + 8 * (2 * k)) 8 = a0 at he g3 ⊢
  generalize load m.mem (fp + 8 + 8 * (2 * k + 1)) 8 = n0 at he g3 ys ⊢
  generalize hM : splice t.mem a0 y = M at he
  generalize hM' : splice s.mem a0 y = M'
  have st := hash_sure hR hi h.ip hp hk he
  refine ⟨1, _, _, hr.2, .inl ((Steps.step st (.refl _)).cast rfl (List.append_nil _)), ?_⟩
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  have same : ∀ a, inside (s.read ++ s.write) a 1 = true → rd t.mem a = rd m.mem a := fun a w => by
    refine t7 a (fun y => lay.st y.1 (by omega) (h.may w)) (decide_eq_false fun y => ?_)
    rw [inside_append, Bool.or_eq_true] at w
    rcases w with w | w
    · exact lay.rw (h.read ▸ w) (inside_work (by omega) (by omega))
    · rcases h.writes w with w | w
      · exact lay.wk (by omega) y.2 w
      · omega
  refine ⟨⟨t1, ⟨⟨t2.1, t2.2⟩, t3, fun r a b _ => t4 r a b⟩, ⟨?_, h.agree.2.1.trans t6.symm, fun a w => ?_⟩, ?_, fun a w x y' _ => ?_⟩,
    fun _ => ⟨(t4 _ nsp.2 ok.regs.1.symm).trans h.regs.2.1, nofun⟩, fun ex κ => ?_⟩
  · show M'.size = M.size
    rw [← hM, ← hM', size_splice, size_splice, t5, h.agree.1]
  · show rd M' a % 256 = rd M a % 256
    rw [← hM, ← hM', rd_splice, rd_splice, t5, h.agree.1]
    split
    · rfl
    · rw [same a w]; exact h.agree.2.2 a w
  · show M.size = _
    rw [← hM, size_splice, t5]
  · show rd M a = _
    rw [← hM, rd_splice, if_neg fun v => by rw [inside_sub g3 v.1 (by omega)] at w; cases w]
    exact t7 a y' (decide_eq_false x)
  · rw [t1, h.ip, h.regs.2.2, ← hv]
    refine Turns.get_leak (k := fun vs => .put ((c.P.code + i.at_) :: ra :: fp :: sp :: vs) (K.get fun _ => κ ())) vs (Turns.put _ ?_)
    exact Turns.get_mark (k := fun _ => κ ()) (fun _ e => nomatch e) (.refl _)

end Small
