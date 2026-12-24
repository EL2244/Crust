import Sponge.Lump
import Sponge.Low
import Small.GlueLeave
/-! Steps against Call.runOn. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- One step of the machine with π at byte k. -/
def Call.nextOn (s : State) : Option (Events × State) :=
  match (c.P.caller.drop 1).idxOf? s.ip with
  | some j => c.out (j + 1) s
  | none => if s.ip = c.P.code + k then c.permute π s else c.step s
def sureOn : Next := fun s n l s' => n = 1 ∧ s.ip ≠ c.P.back ∧ c.nextOn k π s = some (l, s')

variable {c k π} {s0 s s' : State} {ins : List Bytes} {l : Events}
theorem runOn_succ (n : Nat) (s : State) : c.runOn k π (n + 1) s =
    if s.ip = c.P.back then c.last s else match c.nextOn k π s with | some (l, t) => l ++ c.runOn k π n t | none => [.fault] := by
  rw [Call.runOn]; rfl
theorem out_noHash {j : Nat} (e : c.out j s = some (l, s')) : NoHash l := by
  simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, a, -, t, -, ⟨u, v⟩, -, e⟩ := e
  split at e
  · rw [← (both e).1]; intro d p o m; simp at m
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> rw [← (both e).1]
  · intro d p o m; simp at m
  · split <;> (intro d p o m; simp at m)
theorem nextOn_noHash (e : c.nextOn k π s = some (l, s')) : NoHash l := by
  unfold Call.nextOn at e
  split at e
  · exact out_noHash e
  · split at e
    · simp only [Call.permute, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_, -, t, -, e⟩ := e
      rw [← (both e).1]; intro d p o m; simp at m
    · obtain ⟨⟨w, rfl⟩, -⟩ := step_shaped e
      intro d p o m; simp at m
theorem nextOn_out (h : c.Ready s0 ins) {j : Nat} (hj : 1 ≤ j ∧ j ≤ 3) (ip : s.ip = c.P.caller.getD j 0) :
    s.ip ≠ c.P.back ∧ c.nextOn k π s = c.out j s := by
  obtain ⟨a, b⟩ := caller_at h hj
  rw [← ip] at a b
  exact ⟨b, by unfold Call.nextOn; rw [a]; simp only [Nat.sub_add_cancel hj.1]⟩

/-- The hook carries out the permutation. -/
theorem permute_runs (hR : c.Ready s0 ins) (hT : Two c.T) {i : Info} (hk : i.at_ = k) (hp : k < c.I.bytes.length)
    (hr : 16 ≤ i.room ∧ 1 ≤ i.cost) (F : Next) : Permuting π c (sureOn c k π) F s0.mem i := by
  intro E dep io a fp s t b s' hv e sp ra up m h _
  obtain ⟨rfl, rfl, g3, q1, q2, q3⟩ := permFn_run hv e
  have lay : Lay c m.mem.size := h.size ▸ hR.lay
  have hv : io = load m.mem fp 8 ∧ a = load m.mem (fp + 8) 8 := by
    have := h.args
    simpa [List.range_succ] using this
  have io64 : io % 2 ^ 64 = io := Nat.mod_eq_of_lt (hv.1 ▸ load_lt (n := 8))
  have ok : c.T.Ok := hT.ok
  have nsp : c.T.sp ∉ c.T.free ++ c.T.own ∧ c.T.fp ∉ c.T.free ++ c.T.own ∧ 0 ∈ c.T.free ++ c.T.own := by
    rcases hT with e | e <;> rw [e] <;> decide
  have cz := lay.read (inside_code (c := c) (a := c.P.code) (k := c.I.bytes.length) (Nat.le_refl _) (Nat.le_refl _))
  have z := lay.size
  have rm := h.room
  have dp := h.deep
  have ip : m.ip = c.P.code + k := hk ▸ h.ip
  obtain ⟨t, t0, t1, t2, t3, t4, t5, t6, t7⟩ := leave_ok (free := fun a => decide (fp ≤ a ∧ a < c.P.work + c.work)) lay ok h.regs.1
    h.regs.2.2 nsp.1 ⟨by omega, dp.2.1⟩
    (fun a x y => decide_eq_false fun w => lay.st (by omega) y (inside_right (inside_work (by omega) (by omega)))) h.back (by rw [ip]; omega)
  have gd : inside [(c.P.work, c.work)] fp 16 = true ∧ inside c.rights.write a 200 = true :=
    ⟨inside_iff.2 ⟨_, List.mem_cons_self, rm.1, by simp only; omega⟩, h.write' g3⟩
  have x0 : (fun j : Fin 200 => Fin.ofNat 256 (rd m.mem (a + j))) = fun j : Fin 200 => Fin.ofNat 256 (rd s.mem (a + j)) := funext fun j =>
    Fin.ext (h.agree.2.2 _ (inside_right (inside_sub g3 (by omega) (by omega)))).symm
  generalize hy : (Array.ofFn fun i : Fin 200 => (π (fun j => .ofNat 256 (rd s.mem (a + j))) i).val) = y at q3
  have ys : y.size = 200 := by rw [← hy, Array.size_ofFn]
  have he : c.permute π m = some ([.leak [], .leak [m.ip, t.ip, fp, sp, io, a]], { t.set 0 0 with mem := splice t.mem a y }) := by
    simp only [Call.permute, h.regs.2.1, h.regs.2.2, ← hv.1, ← hv.2, guard, if_pos gd, t0, x0, hy, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  generalize hM : splice t.mem a y = M at he
  obtain ⟨c1, c2⟩ := in_code hR ip hp
  have st : sureOn c k π m 1 _ _ := ⟨rfl, c1, by unfold Call.nextOn; rw [c2]; simp only [if_pos ip]; exact he⟩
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
  have rs := fun r => reg_put (m := t) (d := 0) (v := 0) (r := r) t2.1 (by omega)
  have sz : Sized (t.set 0 0) := t2.put (by decide)
  refine ⟨⟨t1, ⟨⟨sz.1, sz.2⟩, ((rs _).trans (if_neg ok.regs.2.2.1)).trans t3, fun r a b _ =>
      ((rs r).trans (if_neg fun (e : r = 0) => a (e ▸ nsp.2.2))).trans (t4 r a b)⟩,
      ⟨?_, q1.trans (h.agree.2.1.trans t6.symm), fun x w => ?_⟩, ?_, fun x w u y' _ => ?_⟩,
    fun _ => ⟨((rs _).trans (if_neg ok.regs.2.2.2.2.2.1)).trans ((t4 _ nsp.2.1 ok.regs.1.symm).trans h.regs.2.1), fun v hv _ => ?_⟩, fun ex κ => ?_⟩
  · show s'.mem.size = M.size
    rw [← hM, size_splice, t5, q2, h.agree.1]
  · show rd s'.mem x % 256 = rd M x % 256
    rw [q3, ← hM, rd_splice, rd_splice, t5, h.agree.1]
    split
    · rfl
    · rw [same x w]; exact h.agree.2.2 x w
  · show M.size = _
    rw [← hM, size_splice, t5]
  · show rd M x = _
    rw [← hM, rd_splice, if_neg fun v => by rw [inside_sub g3 v.1 (by omega)] at w; cases w]
    exact t7 x y' (decide_eq_false u)
  · cases hv; exact (rs 0).trans (if_pos rfl)
  · rw [t1, ip, io64, hk]
    exact fun rest => (Turns.put [] (Turns.put_one [c.P.code + k, ra, fp, sp, io, a] (κ ()))) rest

theorem drives_on (hR : c.Ready s0 ins) (hT : Two c.T) {tbl : Nat → Option Info}
    (hk : ∀ i, tbl kf = some i → i.at_ = k ∧ 16 ≤ i.room ∧ 1 ≤ i.cost ∧ k < c.I.bytes.length) :
    Drives π c k tbl s0.mem (sureOn c k π) (c.runOn k π) id where
  covers s pc l s' ip hp h e := by
    obtain ⟨a, b⟩ := in_code hR ip hp
    have n : pc ≠ k := fun z => by subst z; simp [Call.hooked] at h
    have ip : s.ip = c.P.code + pc := ip
    exact ⟨rfl, a, by unfold Call.nextOn; rw [b]; simp only; rw [if_neg (by omega)]; exact e⟩
  out s j l s' hj ip e _ := ⟨rfl, (nextOn_out (k := k) (π := π) hR hj ip).1, (nextOn_out hR hj ip).2.trans e⟩
  perm F i hi := have ⟨a, b, d, e⟩ := hk i hi; permute_runs hR hT a e ⟨b, d⟩ F
  plain _ _ _ _ h := nextOn_noHash h.2.2
  step s n l s' j t h e := by
    obtain ⟨rfl, a, b⟩ := h
    rw [Nat.add_comm, runOn_succ, if_neg a, b]; exact congrArg _ e
  last s x j ip e := by rw [runOn_succ, if_pos ip, e]; rfl
end Small
