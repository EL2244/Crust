import Small.WalkIte
/-! Loops. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {y : World}

theorem walks_loop (ok : x.Ok) (i : Nat) (hi : Opd) (step : Nat) {body : Code} (hb : Walked x y body) : Walked x y (.loop i hi step body) := by
  intro p0 q0 f k E s s' m t z hc hE h e r
  simp only [World.exec, Ir.exec] at r
  split at r
  case isFalse => cases r
  rename_i g
  generalize (hi.val s - s.var i + step - 1) / step = n at r g
  replace r := Option.map_eq_some_iff.1 r
  obtain ⟨⟨t1, z1, s1⟩, r, r'⟩ := r
  cases r'
  rw [walk, live_eq hE] at e
  refine pre_sim ok hc h e fun _ E1 p1 m1 g' c' hc hE h e => ?_
  obtain ⟨cl, mm, H, q1, f1, c1, q2, f2, c2, E2, u, v, n1, c, off, n', l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl, rfl, rfl⟩ :=
    loopStep_eq e
  have c2' := walk_chain body (p := ⟨_, _, _, _⟩) (by exact hc) a4
  have c3 := tail_chain c2' a5
  rw [a7] at c3
  have key : ∀ r j s m t z s', j + r = n → At x (cl.num mm) p1.pc s m →
      rounds (fun s => (y.exec x body s).andThen fun s => if s.var i < 2 ^ 64 ∧ hi.val s < 2 ^ 64 then some ([], false, s) else none)
        (fun s => s.var i < hi.val s) r s = some (t, z, s') →
      Sim x m (r * (c1 + c2 + 2)) t (fun t => K.rep (fun j => roundFrag (f1.seq f2) q2.pc n1 (E2.offs x.F v) (j + 1 < n) t) r j) z s'
        ⟨some E2, q2.pc + n1 + n', l, q2.H⟩ := fun r => by
    induction r with
    | zero => exact fun _ _ _ _ _ _ _ _ e => nomatch e
    | succ r ih =>
      intro j s m t z s' hj h e
      rw [Nat.succ_mul, Nat.add_comm]
      show Sim x m _ t ((roundFrag (f1.seq f2) q2.pc n1 (E2.offs x.F v) (j + 1 < n)).seq
        fun t => K.rep (fun j => roundFrag (f1.seq f2) q2.pc n1 (E2.offs x.F v) (j + 1 < n) t) r (j + 1)) z s' _
      replace e := andThen_eq e
      rcases e with ⟨rfl, e0⟩ | ⟨t2, s2, t3, e, e', rfl⟩
      · rcases andThen_eq e0 with ⟨-, e⟩ | ⟨_, _, _, -, e, -⟩
        · exact (hb (p := ⟨some (cl.num mm), p1.pc, p1.L, H⟩) hc rfl h a4 e).left (p' := q2) |>.left (p' := q2) |>.left
        · split at e <;> cases e
      · replace e := andThen_eq e
        rcases e with ⟨e, -⟩ | ⟨t4, s3, t5, e, e'', rfl⟩
        · cases e
        split at e'' <;> cases e''
        rename_i w
        dsimp only at e'
        have more : decide (j + 1 < n) = decide (s2.var i < hi.val s2) := by
          split at e'
          · rename_i d
            cases r with
            | zero => cases e'
            | succ r => rw [d, decide_eq_true (by omega)]
          · rename_i d
            split at e' <;> cases e'
            rw [Bool.not_eq_true] at d
            rw [d, decide_eq_false (by omega)]
        let mid : Pos := if decide (j + 1 < n) then ⟨some (cl.num mm), p1.pc, [], 0⟩ else ⟨some E2, q2.pc + n1 + n', l, q2.H⟩
        have one : Sim x m (c1 + c2 + 2) (t4 ++ []) (roundFrag (f1.seq f2) q2.pc n1 (E2.offs x.F v) (j + 1 < n)) false s2 mid := by
          refine (((hb (p := ⟨some (cl.num mm), p1.pc, p1.L, H⟩) hc rfl h a4 e).seq fun E3 m3 b1 b2 => tail_sim ok c2' b1 b2 a5).seq
            fun E3 m3 b1 b2 => ?_).cast_t (List.append_nil _)
          cases a6.symm.trans b1
          obtain ⟨m4, t4, h4⟩ := cmp_jump ok c3 b2 a8 w.1 w.2 (decide (j + 1 < n))
            (fun p q => by
              have t : (Cond.lt.holds ((Opd.var i).val s2) (hi.val s2) == decide (j + 1 < n)) = true := by rw [more]; exact beq_self_eq_true _
              rw [t]; cases c.holds p q <;> rfl) a9 hc.le
          refine ⟨2, _, m4, Nat.le_refl _, .inl t4, fun _ _ => .put _ (.put_one _ _), ?_⟩
          show ∃ E, mid.E = some E ∧ At x E mid.pc s2 m4
          cases d : decide (j + 1 < n) <;> simp only [mid, d] at h4 ⊢
          · exact ⟨_, rfl, h4⟩
          · exact ⟨_, rfl, h4.1.fit a1 a2 a10, h4.2⟩
        refine one.seq fun E3 m3 b1 b2 => ?_
        split at e'
        · rename_i d
          simp only [mid, more.trans d, if_true] at b1 b2
          cases b1; exact ih (j + 1) _ _ _ _ _ (by omega) b2 e'
        · rename_i d
          simp only [mid, more.trans (Bool.eq_false_iff.2 d), Bool.false_eq_true, if_false] at b1 b2
          split at e' <;> cases e'
          subst_vars
          exact (Sim.nil b1 b2).mono (Nat.zero_le _)
  obtain ⟨n2, u2, m2, w1, w2, w3, w4⟩ := key n 0 s m1 t1 z s' (Nat.zero_add _) ⟨h.1.fit a1 a2 a3, h.2⟩ r
  exact ⟨n2, u2, m2, Nat.le_trans w1 (Nat.mul_le_mul_right _ (Nat.le_of_lt g)), w2, fun ex k => Turns.get_leak
    (k := fun w => K.rep (fun j => roundFrag (f1.seq f2) q2.pc n1 (E2.offs x.F v) (j + 1 < w.headD 0) (x.site ex)) (w.headD 0) 0 k) _ (w3 ex k), w4⟩

end Small
