import Small.WalkBase
/-! The loop that writes zeros. -/
namespace Small
open Threshold Threshold.Processor
open Lang
attribute [local irreducible] load store
variable {c : Call} {N : Next} {m0 : Array Nat}

/-- What the loop does from round i on, with j + 1 rounds to go. -/
def Zeros (c : Call) (N : Next) (pc k u n1 n2 n3 n4 a j i : Nat) (m : State) : Prop :=
    ∃ m', Steps N (4 * (j + 1)) m ((List.range' i (j + 1)).flatMap fun x => [.leak [c.P.code + pc, a + k * x],
        .leak [c.P.code + (pc + n1)], .leak [c.P.code + (pc + n1 + n2)], .leak [c.P.code + (pc + n1 + n2 + n3), (decide (x < i + j)).toNat]]) m' ∧
      m'.ip = c.P.code + (pc + n1 + n2 + n3 + n4) ∧ m'.r = wr m.r u (a + k * (i + j + 1)) ∧ m'.done = m.done ∧
      m'.mem.size = m.mem.size ∧ ∀ x, rd m'.mem x = if a + k * i ≤ x ∧ x < a + k * (i + j + 1) then 0 else rd m.mem x
theorem zero_round (hL : Lay c m0.size) (hN : Covers c N) {pc k u v z o s1 s2 n1 n2 n3 n4 : Nat}
    (d1 : Dec c m0 pc (.put k ⟨u, none, s1, 0⟩ z) n1) (d2 : Dec c m0 (pc + n1) (.lea u ⟨u, none, s2, k⟩) n2)
    (d3 : Dec c m0 (pc + n1 + n2) (.cmp u (.reg v)) n3) (d4 : Dec c m0 (pc + n1 + n2 + n3) (.jump (some .lt) o) n4)
    (len : pc + n1 + n2 + n3 + n4 ≤ c.I.bytes.length) (ho : target (pc + n1 + n2 + n3 + n4) o = pc) (hk : 0 < k) (hu : u < 64) (uv : u ≠ v)
    (uz : u ≠ z) (usp : u ≠ c.T.sp) (a j i : Nat) (m : State) (hs : m.r.size = 64) (hm : m.mem.size = m0.size) (hf : Fixed c m0 m)
    (ip : m.ip = c.P.code + pc) (ru : m.reg u = a + k * i) (rv : m.reg v = a + k * (i + j + 1)) (rz : m.reg z = 0)
    (hw : inside c.rights.write (a + k * i) (k * (j + 1)) = true)
    (ih : ∀ {j'}, j = j' + 1 → ∀ m : State, m.r.size = 64 → m.mem.size = m0.size → Fixed c m0 m → m.ip = c.P.code + pc →
      m.reg u = a + k * (i + 1) → m.reg v = a + k * (i + 1 + j' + 1) → m.reg z = 0 →
      inside c.rights.write (a + k * (i + 1)) (k * (j' + 1)) = true → Zeros c N pc k u n1 n2 n3 n4 a j' (i + 1) m) :
    Zeros c N pc k u n1 n2 n3 n4 a j i m := by
  have sz := hL.size
  have wb := hL.write hw
  have cd := hL.read (inside_code (c := c) (Nat.le_refl _) (Nat.le_refl _))
  have e1 : k * (j + 1) = k * j + k := Nat.mul_succ ..
  have e2 : k * (i + j + 1) = k * i + k * j + k := by rw [Nat.mul_succ, Nat.mul_add]
  have e3 : k * (i + 1) = k * i + k := Nat.mul_succ ..
  let p := a + k * i
  let M := store m.mem p 0 k
  let R := wr m.r u (p + k)
  have hM : ∀ y, rd M y = if p ≤ y ∧ y < p + k then 0 else rd m.mem y := fun y => by
    show rd (store m.mem p 0 k) y = _
    rw [rd_store]
    by_cases g : p ≤ y ∧ y < p + k
    · rw [if_pos g, if_pos (by omega), Nat.zero_div]
    · rw [if_neg g, if_neg (by omega)]
  have fx : ∀ (r : Array Nat) f ip, Fixed c m0 ⟨r, f, ip, M, m.done, m.ghost⟩ := fun _ _ _ y hy => by
    show rd M y % 256 = _
    rw [hM, if_neg fun g => hL.rw hy (inside_sub hw (by omega) (by omega)), hf y hy]
  have hR : ∀ r, rd R r = if r = u then p + k else rd m.r r := fun r => by
    show rd (wr m.r u (p + k)) r = _
    rw [rd_wr]; by_cases g : r = u <;> simp [g, hs, hu]
  have ru' : rd m.r u = p := ru
  have rv' : rd R v = a + k * (i + j + 1) := by rw [hR, if_neg uv.symm]; exact rv
  have rz' : rd m.r z = 0 := rz
  have t1 := d1.step hN ip hf (t := ⟨m.r, m.flag, c.P.code + (pc + n1), M, m.done, m.ghost⟩) (w := [p]) (by
    have g : (p + 0 <<< s1 + 0) % 2 ^ 64 = p := by rw [Nat.zero_shiftLeft]; omega
    simp only [Mop.run, Adr.at, State.reg, Option.elim, ru', rz', g]
    rw [if_pos (inside_sub hw (Nat.le_refl _) (by omega))]) (.inl rfl)
  have t2 := d2.step hN rfl (fx m.r m.flag _) (t := ⟨R, m.flag, c.P.code + (pc + n1 + n2), M, m.done, m.ghost⟩) (w := []) (by
    have g : (p + 0 <<< s2 + k) % 2 ^ 64 = p + k := by rw [Nat.zero_shiftLeft]; omega
    simp only [Mop.run, Adr.at, State.reg, State.set, Option.elim, ru', g]; rfl) (.inl (by show rd m.r _ = rd R _; rw [hR, if_neg usp.symm]))
  have t3 := d3.step hN rfl (fx R m.flag _) (t := ⟨R, some (p + k, a + k * (i + j + 1)), c.P.code + (pc + n1 + n2 + n3), M, m.done, m.ghost⟩)
    (w := []) (by
      have g : (a + k * (i + j + 1)) % 2 ^ (8 * 8) = a + k * (i + j + 1) := by omega
      simp only [Mop.run, Src.val, State.reg, rv', g, hR u, if_true]; rfl) (.inl rfl)
  have t123 := t1.trans (t2.trans t3)
  cases j with
  | zero =>
    have t4 := d4.step hN rfl (fx R (some (p + k, a + k * (i + 0 + 1))) (c.P.code + (pc + n1 + n2 + n3)))
      (t := ⟨R, some (p + k, a + k * (i + 0 + 1)), c.P.code + (pc + n1 + n2 + n3 + n4), M, m.done, m.ghost⟩)
      (w := [0]) (by
        have g : Cond.lt.holds (p + k) (a + k * (i + 0 + 1)) = false := decide_eq_false (by omega)
        simp only [Mop.run, Option.bind_eq_bind, Option.bind_some, g]; rfl) (.inl rfl)
    refine ⟨_, (t123.trans t4).cast rfl (by simp [p]), rfl, congrArg (wr m.r u) (by omega), rfl, size_store, fun y => ?_⟩
    show rd M y = _
    rw [hM, show p + k = a + k * (i + 0 + 1) by omega]
  | succ j =>
    have t4 := d4.step hN rfl (fx R (some (p + k, a + k * (i + (j + 1) + 1))) (c.P.code + (pc + n1 + n2 + n3)))
      (t := ⟨R, some (p + k, a + k * (i + (j + 1) + 1)), c.P.code + pc, M, m.done, m.ghost⟩)
      (w := [1]) (by
        have g : Cond.lt.holds (p + k) (a + k * (i + (j + 1) + 1)) = true := decide_eq_true (by rw [Nat.mul_succ k j] at e2; omega)
        have g' : (c.P.code + (pc + n1 + n2 + n3 + n4) + o) % 2 ^ 64 = c.P.code + pc := by unfold target at ho; omega
        simp only [Mop.run, Option.bind_eq_bind, Option.bind_some, g, g']; rfl) (.inl rfl)
    have e4 : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
    have e5 : k * (j + 1) = k * j + k := Nat.mul_succ ..
    obtain ⟨m', a1, a2, a3, a4, a5, a6⟩ := ih rfl ⟨R, some (p + k, a + k * (i + (j + 1) + 1)), c.P.code + pc, M, m.done, m.ghost⟩
      (by show (wr _ _ _).size = 64; rw [size_wr, hs]) (size_store.trans hm) (fx _ _ _) rfl
      (by show rd R u = _; rw [hR, if_pos rfl]; omega) (by rw [e4]; exact rv') (by show rd R z = _; rw [hR, if_neg uz.symm, rz'])
      (inside_sub hw (by omega) (by omega))
    refine ⟨m', ((t123.trans t4).trans a1).cast (by omega) ?_, a2, ?_, a4, a5.trans size_store, fun y => ?_⟩
    · rw [List.range'_succ (n := j + 1), List.flatMap_cons, show i + 1 + j = i + (j + 1) by omega]
      simp [p]
    · rw [a3, e4]; show wr (wr m.r u _) u _ = _
      simp [wr, Array.setIfInBounds_setIfInBounds]
    · rw [a6, e4]
      show (if _ then 0 else rd M y) = _
      rw [hM]
      (repeat' split) <;> first | rfl | omega
/-- The loop that writes j + 1 times k zero bytes from a + k i on. -/
theorem zero_loop (hL : Lay c m0.size) (hN : Covers c N) {pc k u v z o s1 s2 n1 n2 n3 n4 : Nat} {l : List (Mop × Nat)}
    (hc : Chain c m0 pc ((.put k ⟨u, none, s1, 0⟩ z, n1) :: (.lea u ⟨u, none, s2, k⟩, n2) :: (.cmp u (.reg v), n3) ::
      (.jump (some .lt) o, n4) :: l))
    (ho : target (pc + n1 + n2 + n3 + n4) o = pc) (hk : 0 < k) (hu : u < 64) (uv : u ≠ v) (uz : u ≠ z) (usp : u ≠ c.T.sp) (a j i : Nat) (m : State)
    (hs : m.r.size = 64) (hm : m.mem.size = m0.size) (hf : Fixed c m0 m) (ip : m.ip = c.P.code + pc) (ru : m.reg u = a + k * i)
    (rv : m.reg v = a + k * (i + j + 1)) (rz : m.reg z = 0) (hw : inside c.rights.write (a + k * i) (k * (j + 1)) = true) :
    ∃ m', Steps N (4 * (j + 1)) m ((List.range' i (j + 1)).flatMap fun x => [.leak [c.P.code + pc, a + k * x],
        .leak [c.P.code + (pc + n1)], .leak [c.P.code + (pc + n1 + n2)], .leak [c.P.code + (pc + n1 + n2 + n3), (decide (x < i + j)).toNat]]) m' ∧
      m'.ip = c.P.code + (pc + n1 + n2 + n3 + n4) ∧ m'.r = wr m.r u (a + k * (i + j + 1)) ∧ m'.done = m.done ∧
      m'.mem.size = m.mem.size ∧ ∀ x, rd m'.mem x = if a + k * i ≤ x ∧ x < a + k * (i + j + 1) then 0 else rd m.mem x := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := hc
  have len := d5.le
  induction j generalizing i m with
  | zero => exact zero_round hL hN d1 d2 d3 d4 len ho hk hu uv uz usp a 0 i m hs hm hf ip ru rv rz hw nofun
  | succ j ih =>
    refine zero_round hL hN d1 d2 d3 d4 len ho hk hu uv uz usp a (j + 1) i m hs hm hf ip ru rv rz hw fun e => ?_
    cases e
    exact fun m a b c d e f g h => ih _ m a b c d e f g h

end Small
