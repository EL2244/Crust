import Small.Bridge.A64Base
import Small.Bridge.KitLanes
/-! AArch64: vectors. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc width el pack vset)

theorem mapM_some {α β : Type} (g : α → β) (l : List α) : l.mapM (fun a => some (g a)) = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]
theorem lane_some {r w} (h : lane r = some w) : Elem w ∧ r = ⟨w, 128 / w⟩ := by
  obtain ⟨e, c⟩ := r
  simp only [lane, size, Option.ite_none_right_eq_some, decide_eq_true_eq, Option.some.injEq] at h
  obtain ⟨⟨a, b, p⟩, rfl⟩ := h
  have : Elem e := by unfold Elem; omega
  refine ⟨this, ?_⟩
  rcases this with rfl | rfl | rfl | rfl <;> congr 1 <;> omega
theorem elem_ok {w} (h : Elem w) : Isa.A64.Arr.ok ⟨w, 128 / w⟩ = true ∧ Isa.A64.Arr.bits ⟨w, 128 / w⟩ = 128 ∧ w ≤ 64 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide
theorem ev_el {nx σ} (v) {w j} (h : Elem w) (hj : j < 128 / w) : (ev nx σ (el v w j)).toNat = wide σ.reg v / 2 ^ (j * w) % 2 ^ w := by
  rw [ev, el_eval, elW_toNat h _ _ hj]
/-- An operation on the lanes of two registers. -/
theorem acts_lanes {op : Alu} {w d n m} {f : Nat → E} (ho : op matches .add | .sub | .mul | .and | .or | .xor | .shl | .shr)
    (hw : Elem w) (hd : Q d) (hn : Q n) (hm : Q m)
    (h : ∀ nx σ, ∀ j < 128 / w, (ev nx σ (f j)).toNat % 2 ^ w = Alu.eval w (ev nx σ (el n w j)).toNat (ev nx σ (el m w j)).toNat op) :
    Acts { sets := vset d 128 (pack w f) } (.vec op w (32 + d) (32 + n) (.reg (32 + m))) := acts_q hd fun R s σ nx t l ip r g => by
  cases g
  refine ⟨?_, rfl⟩
  simp only [ev, pack_eval _ _ _ _ (elem_ok hw).2.2]
  rw [Rel.q r hn, Rel.q r hm, lanes_pack (f := (op.eval w · ·)) (a := wide σ.reg n) (b := wide σ.reg m) hw (fun x y a b => eval_lt ho a (.inr b))
    fun j hj => by rw [← ev_el n hw hj, ← ev_el m hw hj]; exact h nx σ j hj]
/-- An operation on the lanes of one register and a constant. -/
theorem acts_shift {op : Alu} {w d n k} {f : Nat → E} (ho : op = .shl ∨ op = .shr) (hw : Elem w) (hd : Q d) (hn : Q n)
    (h : ∀ nx σ, ∀ j < 128 / w, (ev nx σ (f j)).toNat % 2 ^ w = Alu.eval w (ev nx σ (el n w j)).toNat k op) :
    Acts { sets := vset d 128 (pack w f) } (.vec op w (32 + d) (32 + n) (.imm k)) := acts_q hd fun R s σ nx t l ip r g => by
  cases g
  refine ⟨?_, rfl⟩
  simp only [ev, pack_eval _ _ _ _ (elem_ok hw).2.2]
  rw [Rel.q r hn, lanes_pack (f := fun x _ => op.eval w x k) hw (fun x y a b => by rcases ho with rfl | rfl <;> exact eval_lt rfl a (.inl rfl))
    fun j hj => by rw [← ev_el n hw hj]; exact h nx σ j hj]
/-- The elements as the model lists them. -/
def listed (k : Nat) (f : Nat → E) (j : Nat) : E := (((List.range k)[j]?.map fun j => (f j, ([] : List E))).getD (.c 0, [])).1
theorem listed_eq {k j} (f) (h : j < k) : listed k f j = f j := by simp [listed, h]
theorem el_lt {nx σ} (v) {w j} (h : Elem w) (hj : j < 128 / w) : (ev nx σ (el v w j)).toNat < 2 ^ w :=
  ev_el v h hj ▸ Nat.mod_lt _ (Nat.two_pow_pos _)

theorem vadd {r w d n m} (hr : lane r = some w) (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .add r d n m)) (.vec .add w (32 + d) (32 + n) (.reg (32 + m))) := by
  obtain ⟨hw, rfl⟩ := lane_some hr
  refine (acts_lanes (f := listed (128 / w) fun j => .add (el n w j) (el m w j)) rfl hw hd hn hm fun nx σ j hj => ?_).does ?_
  · rw [listed_eq _ hj]; exact mod_pow_mod _ (elem_ok hw).2.2
  · sem_simp [elem_ok hw, hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.v3el, mapM_some, Isa.A64.vwrite, Isa.A64.saturates]
    rfl
theorem vsub {r w d n m} (hr : lane r = some w) (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .sub r d n m)) (.vec .sub w (32 + d) (32 + n) (.reg (32 + m))) := by
  obtain ⟨hw, rfl⟩ := lane_some hr
  refine (acts_lanes (f := listed (128 / w) fun j => .sub (el n w j) (el m w j)) rfl hw hd hn hm fun nx σ j hj => ?_).does ?_
  · rw [listed_eq _ hj]; exact elem_sub hw _ _ (el_lt m hw hj)
  · sem_simp [elem_ok hw, hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.v3el, mapM_some, Isa.A64.vwrite, Isa.A64.saturates]
    rfl
theorem vmul {d n m} (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .mul ⟨16, 8⟩ d n m)) (.vec .mul 16 (32 + d) (32 + n) (.reg (32 + m))) := by
  refine (acts_lanes (f := listed 8 fun j => .op2 .mul (el n 16 j) (el m 16 j)) rfl (by simp [Elem]) hd hn hm fun nx σ j hj => ?_).does ?_
  · rw [listed_eq _ hj]; exact mod_pow_mod _ (by decide)
  · sem_simp [hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.v3el, mapM_some, Isa.A64.vwrite, Isa.A64.saturates,
      Isa.A64.Arr.ok, Isa.A64.Arr.bits]
    rfl
theorem vand {d n m} (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .and ⟨8, 16⟩ d n m)) (.vec .and 64 (32 + d) (32 + n) (.reg (32 + m))) := by
  refine (acts_lanes (f := fun j => .and (el n 64 j) (el m 64 j)) rfl (by simp [Elem]) hd hn hm fun nx σ j hj => ?_).does ?_
  · exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · sem_simp [hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.Arr.ok, Isa.A64.Arr.bits]
    rfl
theorem veor {d n m} (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .eor ⟨8, 16⟩ d n m)) (.vec .xor 64 (32 + d) (32 + n) (.reg (32 + m))) := by
  refine (acts_lanes (f := fun j => .xor (el n 64 j) (el m 64 j)) rfl (by simp [Elem]) hd hn hm fun nx σ j hj => ?_).does ?_
  · exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · sem_simp [hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.Arr.ok, Isa.A64.Arr.bits]
    rfl
theorem vorr {d n m} (hd : Q d) (hn : Q n) (hm : Q m) :
    Does view (ins (.v3 .orr ⟨8, 16⟩ d n m)) (.vec .or 64 (32 + d) (32 + n) (.reg (32 + m))) := by
  refine (acts_lanes (f := fun j => .or (el n 64 j) (el m 64 j)) rfl (by simp [Elem]) hd hn hm fun nx σ j hj => ?_).does ?_
  · exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · sem_simp [hd.1, hn.1, hm.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.Arr.ok, Isa.A64.Arr.bits]
    rfl
theorem vmov {d n} (hd : Q d) (hn : Q n) :
    Does view (ins (.v3 .orr ⟨8, 16⟩ d n n)) (.get 16 (32 + d) (.reg (32 + n))) := by
  refine (acts_q (f := fun l => .or (Isa.A64.lane n l) (Isa.A64.lane n l)) hd fun R s σ nx t l ip r g => ?_).does ?_
  · cases g
    refine ⟨congrArg (s.set _) ?_, rfl⟩
    show _ = (σ.reg (.v n 0) ||| σ.reg (.v n 0)).toNat + 2 ^ 64 * (σ.reg (.v n 1) ||| σ.reg (.v n 1)).toNat
    have a := (σ.reg (.v n 0)).isLt
    have b := (σ.reg (.v n 1)).isLt
    rw [BitVec.or_self, BitVec.or_self, Rel.q r hn, wide]; omega
  · sem_simp [hd.1, hn.1, Isa.A64.vthree, Isa.A64.isFloat, Isa.A64.Arr.ok, Isa.A64.Arr.bits]
theorem umov {d n} (hd : X d) (hn : Q n) : Does view (ins (.umov 64 d n 0)) (.get 8 d (.reg (32 + n))) := by
  refine (acts_x (e := Isa.A64.lane n 0) (ls := []) hd fun R s σ nx t l ip r _ g => ?_).does ?_
  · cases g
    refine ⟨?_, rfl, .inr rfl, rfl, rfl⟩
    have : (σ.reg (.v n 0)).toNat < 2 ^ 64 := (σ.reg (.v n 0)).isLt
    have z : s.reg (32 + n) % 2 ^ (8 * 8) = (σ.reg (.v n 0)).toNat := by rw [Rel.q r hn, wide]; omega
    exact congrArg (wr s.r d) z
  · sem_simp [Nat.not_le.2 hn.1, hd.ne, wr_x hd, Isa.A64.Arr.ok, Isa.A64.Arr.bits, Isa.A64.el, E.trunc]
theorem vdup {r w d n} (hr : lane r = some w) (hd : Q d) (hn : X n) :
    Does view (ins (.dupGen r d n)) (.dup w (32 + d) n) := by
  obtain ⟨hw, rfl⟩ := lane_some hr
  refine (acts_q (f := pack w fun _ => ((E.reg (xLoc n)).trunc (max 32 w)).trunc w) hd fun R s σ nx t l ip r g => ?_).does ?_
  · cases g
    have := (elem_ok hw).2.2
    refine ⟨?_, rfl⟩
    simp only [ev, pack_eval _ _ _ _ this]
    rw [Rel.x r hn, splat_pack hw fun j _ => ?_]
    rw [eval_trunc _ _ _ _ _ _ this, eval_trunc _ _ _ _ _ _ (by omega), Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rfl
  · sem_simp [elem_ok hw, hd.1, hn.ne, rd_x hn, Isa.A64.vwrite]
theorem vshl {r w d n k} (hr : lane r = some w) (hk : k < r.esize) (hd : Q d) (hn : Q n) :
    Does view (ins (.vshift .shl false r d n k)) (.vec .shl w (32 + d) (32 + n) (.imm k)) := by
  obtain ⟨hw, rfl⟩ := lane_some hr
  have := (elem_ok hw).2.2
  refine (acts_shift (f := fun j => (el n w j).shl k) (.inl rfl) hw hd hn fun nx σ j hj => elem_shl this hk ..).does ?_
  sem_simp [elem_ok hw, hd.1, hn.1, Isa.A64.vshift, Isa.A64.vwrite, show k < w from hk]
theorem vshr {r w d n k} (hr : lane r = some w) (hk : 0 < k ∧ k < r.esize) (hd : Q d) (hn : Q n) :
    Does view (ins (.vshift .ushr false r d n k)) (.vec .shr w (32 + d) (32 + n) (.imm k)) := by
  obtain ⟨hw, rfl⟩ := lane_some hr
  have kw : k < w := hk.2
  refine (acts_shift (f := fun j => (el n w j).shr k) (.inr rfl) hw hd hn fun nx σ j hj => elem_shr (elem_ok hw).2.2 kw _ _ (el_lt n hw hj)).does ?_
  sem_simp [elem_ok hw, hd.1, hn.1, Isa.A64.vshift, Isa.A64.vwrite, Nat.ne_of_gt hk.1, Nat.ne_of_lt kw, Nat.le_of_lt kw]

end Small.A64
