import Small.WalkCtl
/-! Branches. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {y : World}

/-- A comparison and a conditional jump. -/
theorem cmp_jump (ok : x.Ok) {E : Num} {s : Ir.St} {m : State} {pc u n n' off t : Nat} {v : Src} {c k k' : Cond} {a b : Opd}
    {l : List (Mop × Nat)} (hc : Chain x.c x.m0 pc ((.cmp u v, n) :: (.jump (some k') off, n') :: l)) (h : At x E pc s m)
    (e : E.isCmp x.F u v c a b = some k) (ha : a.val s < 2 ^ 64) (hb : b.val s < 2 ^ 64) (taken : Bool)
    (hk : ∀ p q, k'.holds p q = (k.holds p q == (c.holds (a.val s) (b.val s) == taken))) (ht : target (pc + n + n') off = t)
    (hl : t ≤ x.c.I.bytes.length) :
    ∃ m', Steps x.N 2 m ([(x.c.P.code + pc) :: (E.offs x.F v).map (x.fp + ·), [x.c.P.code + (pc + n), taken.toNat]].map .leak) m' ∧
      At x E (if taken then t else pc + n + n') s m' := by
  obtain ⟨val, y⟩ := h.1.2
  obtain ⟨m1, z, t1, b1, f1, ip1, -, hz⟩ := cmp_step ok hc.1 h y e ha hb
  have g : k'.holds z.1 z.2 = taken := by rw [hk, hz]; cases c.holds (a.val s) (b.val s) <;> cases taken <;> rfl
  have b2 := b1.ip (x.c.P.code + if taken then t else pc + n + n') m1.flag
  have t2 := hc.2.1.go ok b1.1 ip1 (w := [taken.toNat]) (by
    have j := jump_to ok ht hl
    simp only [Mop.run, f1, Option.bind_eq_bind, Option.bind_some, g]
    cases taken
    · rfl
    · simp only [if_true, j]; rfl) b2.1
  exact ⟨_, t1.trans t2, b2, rfl⟩
theorem ite_turns {pc n : Nat} {o : List Nat} {f g : Frag} {v : Bool} {w : Site} {k : Unit → Tr} {t u : Events} {T : Tr}
    (h : Turns ((if v then f else g) w k) t u T) : Turns (iteFrag pc n o f g w k) (.leak [bit v] :: t)
      ([(w.base + pc) :: o.map (w.fp + ·), [w.base + (pc + n), (!v).toNat]].map .leak ++ u) T := by
  cases v <;> exact fun rest => (Turns.put _ (.put _ h)) rest
theorem walks_ite (ok : x.Ok) (c : Cond) (a b : Opd) {p q : Code} (hp : Walked x y p) (hq : Walked x y q) : Walked x y (.ite c a b p q) := by
  intro p0 q0 f k E s s' m t z hc hE h e r
  simp only [World.exec, Ir.exec] at r
  split at r
  case isFalse => cases r
  rename_i g
  replace r := Option.map_eq_some_iff.1 r
  obtain ⟨⟨t1, z1, s1⟩, r, r'⟩ := r
  cases r'
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g' c' hc hE h e => ?_
  obtain ⟨u, v, n, off, n', l, c1, q1, f1, k1, q2, f2, k2, els, L, f3, stop, r1, g1, d1, r2, g2, d2, a0, a1, a2, a3, a4, a5, a6, a7, a8,
    a9, rfl, rfl⟩ := iteStep_eq e
  rw [a0] at hc
  have c2 := walk_chain p (p := ⟨_, _, _, _⟩) hc.2.2 a2
  have c3 := tail_chain c2 a3
  have c4 := skip_chain c3 a4
  have c5 := walk_chain q (p := ⟨_, _, _, _⟩) c4 a6
  have c6 := tail_chain c5 a7
  obtain ⟨j1, -, j3⟩ := join_eq a9
  obtain ⟨m2, t2, h2⟩ := cmp_jump ok hc h a1 g.1 g.2 (!c.holds (a.val s) (b.val s))
    (fun p q => by rw [Cond.holds_neg]; cases c1.holds p q <;> cases c.holds (a.val s) (b.val s) <;> rfl) a5 c4.le
  have fin : ∀ {f c0}, Sim x m2 c0 t1 f z s' q0 →
      f = (if c.holds (a.val s) (b.val s) then f1.seq (f2.seq f3) else g1.seq g2) →
      Sim x m1 (2 + c0) (.leak [bit (c.holds (a.val s) (b.val s))] :: t1) (iteFrag p1.pc n (E1.offs x.F v) (f1.seq (f2.seq f3)) (g1.seq g2))
        z s' q0 := fun ⟨n1, u1, m3, w1, w2, w3, w4⟩ e2 =>
    ⟨2 + n1, _, m3, by omega, t2.ends w2, fun ex k => ite_turns (e2 ▸ w3 ex k), w4⟩
  cases hb : c.holds (a.val s) (b.val s) <;> simp only [hb, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at r h2
  · have w := hq (p := ⟨_, _, _, _⟩) c4 rfl h2 a6 r
    refine (fin (f := g1.seq g2) (c0 := d1 + d2) ?_ (by rw [hb]; rfl)).mono (by omega) |>.cast_t (by rw [hb])
    cases z
    · exact (w.seq fun E2 m3 b1 b2 => (tail_sim ok c5 b1 b2 a7).then fun E3 m4 e3 i3 =>
        (j3 (.inr e3) i3.1).imp fun _ k => ⟨k.1, k.2, j1 ▸ i3.2⟩).cast_t (List.append_nil _)
    · exact w.left
  · have w := hp (p := ⟨_, _, _, _⟩) hc.2.2 hE h2 a2 r
    refine (fin (f := f1.seq (f2.seq f3)) (c0 := k1 + (k2 + 1)) ?_ (by rw [hb]; rfl)).mono (by omega) |>.cast_t (by rw [hb])
    cases z
    · refine (w.seq fun E2 m3 b1 b2 => (tail_sim ok c2 b1 b2 a3).seq fun E3 m4 e3 i3 => ?_).cast_t (List.append_nil _)
      obtain ⟨E4, e4, i4⟩ := j3 (.inl e3) i3.1
      have st : r2.pc = stop := a8.resolve_left (by rw [e3]; exact nofun)
      rcases skipStep_eq a4 with ⟨o, n2, d1, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · rw [d1] at c3
        have i5 := i4.ip (x.c.P.code + q0.pc) m4.flag
        refine ⟨1, _, _, Nat.le_refl _, .inl (c3.1.go ok i4.1 i3.2 (w := []) ?_ i5.1), fun _ _ => .put_one _ _, E4, e4, i5, rfl⟩
        simp only [Mop.run, jump_to ok st.symm c6.le, j1]
      · exact (Sim.nil e4 ⟨i4, by rw [j1, st]; exact i3.2⟩).mono (by decide)
    · exact w.left

end Small
