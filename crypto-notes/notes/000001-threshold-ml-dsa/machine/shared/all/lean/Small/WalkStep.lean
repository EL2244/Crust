import Small.WalkFree
import Small.WalkCls
/-! What the steps of the check have tested, and that they keep to the decoded operations. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {F : Fr} {tbl : Nat → Option Info} {me : Info} {E : Num} {p q : Pos} {f : Frag} {k : Nat} {z : Bool}

theorem carry_eq {i : Ins} (e : carry F i E p = some (q, f, k)) : (q = p ∧ f = .nil ∧ k = 0) ∨
    ∃ n d r u v j l, i = .get n d r ∧ p.L = (.get 8 u (.reg v), j) :: l ∧ n ≤ 8 ∧ F.okd u false = true ∧ E.isReg F v (.var d) = true ∧
      q = ⟨some (E.setB u (E.reg F v)), p.pc + j, l, p.H⟩ ∧ f = Frag.step p.pc [] ∧ k = 1 := by
  unfold carry at e
  split at e
  · split at e
    · rename_i g
      simp only [now_eq, force_eq] at e
      cases e; exact .inr ⟨_, _, _, _, _, _, _, rfl, ‹_›, g.1, g.2.2.1, g.2.2.2, rfl, rfl, rfl⟩
    · cases e; exact .inl ⟨rfl, rfl, rfl⟩
  · cases e; exact .inl ⟨rfl, rfl, rfl⟩
theorem insStep_eq {i : Ins} (e : insStep F i z E p = some (q, f, k)) :
    (∃ E' os g c, E.real F i (p.L.map (·.1)) = some (E', os) ∧ E'.n < 2 ^ 64 ∧
      carry F i E' ⟨some E', (adv p.pc os.length p.L).1, (adv p.pc os.length p.L).2, p.H⟩ = some (q, g, c) ∧
      f = (Frag.steps i.loud p.pc p.L os).seq g ∧ k = os.length + c) ∨
    ∃ d, i.dst = some d ∧ q = ⟨some (E.setA d (E.fold i)), p.pc, p.L, p.H⟩ ∧
      f = (if i.loud then fun _ => do let _ ← K.get else Frag.nil) ∧ k = 0 := by
  unfold insStep at e
  split at e <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq, now_eq] at e
  · obtain ⟨⟨E', os⟩, a, _, b, ⟨r, g, c⟩, d, e⟩ := e
    cases e; exact .inl ⟨E', os, g, c, a, b, d, rfl, rfl⟩
  · obtain ⟨d, a, c⟩ := e
    cases c; exact .inr ⟨d, a, rfl, rfl, rfl⟩
theorem skipStep_eq {els stop : Nat} {L : List (Mop × Nat)} (e : skipStep z q = some (els, L, f, stop)) :
    (∃ o n, q.L = (.jump none o, n) :: L ∧ els = q.pc + n ∧ f = Frag.step q.pc [] ∧ stop = target els o) ∨
    (els = q.pc ∧ L = q.L ∧ f = .nil ∧ stop = q.pc) := by
  unfold skipStep at e
  split at e
  · split at e <;> cases e
    exact .inl ⟨_, _, ‹_›, rfl, rfl, rfl⟩
  · cases e; exact .inr ⟨rfl, rfl, rfl, rfl⟩
theorem join_eq {E0 : Option Num} {r : Pos} (e : join E0 r = some q) : q.pc = r.pc ∧ q.L = r.L ∧
    ∀ {x s m E1}, E0 = some E1 ∨ r.E = some E1 → Inv x E1 s m → ∃ E', q.E = some E' ∧ Inv x E' s m := by
  unfold join at e
  split at e
  · rename_i E1 E2 h
    dsimp only at e
    rw [now_eq] at e
    split at e <;> cases e
    rename_i g
    refine ⟨rfl, rfl, fun a b => ⟨_, rfl, b.fit (classes_ok r E1).1 (classes_ok r E1).2 ?_⟩⟩
    rcases a with a | a
    · cases a; exact g.1
    · cases h.symm.trans a; exact g.2
  · rename_i E0 _ _ h
    cases e
    refine ⟨rfl, rfl, fun a b => ⟨_, ?_, b⟩⟩
    rcases a with rfl | a
    · rfl
    · cases E0 with
      | none => exact a
      | some E1 => exact (h _ _ rfl a).elim
theorem iteStep_eq {c : Cond} {a b : Opd} {x y : Pos → Step} (e : iteStep F c a b x y z E p = some (q, f, k)) :
    ∃ u s n off n' l c' q1 f1 c1 q2 f2 c2 els L f3 stop r1 g1 d1 r2 g2 d2,
      p.L = (.cmp u s, n) :: (.jump (some c'.neg) off, n') :: l ∧ E.isCmp F u s c a b = some c' ∧
      x ⟨p.E, p.pc + n + n', l, p.H⟩ = some (q1, f1, c1) ∧ q1.tail F = some (q2, f2, c2) ∧ skipStep z q2 = some (els, L, f3, stop) ∧
      target (p.pc + n + n') off = els ∧ y ⟨some E, els, L, q2.H⟩ = some (r1, g1, d1) ∧ r1.tail F = some (r2, g2, d2) ∧
      (q2.E.isNone = true ∨ r2.pc = stop) ∧ join q2.E r2 = some q ∧
      f = iteFrag p.pc n (E.offs F s) (f1.seq (f2.seq f3)) (g1.seq g2) ∧ k = 3 + c1 + c2 + d1 + d2 := by
  unfold iteStep at e
  split at e
  · rename_i h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨c', a1, rfl⟩, ⟨q1, f1, c1⟩, a2, ⟨q2, f2, c2⟩, a3, ⟨els, L, f3, stop⟩, a4, _, a5, ⟨r1, g1, d1⟩, a6, ⟨r2, g2, d2⟩, a7, _, a8,
      r, a9, a10⟩ := e
    cases a10
    exact ⟨_, _, _, _, _, _, c', q1, f1, c1, q2, f2, c2, els, L, f3, stop, r1, g1, d1, r2, g2, d2, h, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, rfl⟩
  · cases e
theorem loopStep_eq {i : Nat} {hi : Opd} {body : Pos → Step} (e : loopStep F i hi body z E p = some (q, f, k)) :
    ∃ (cl : Cls) (m H : Nat), ∃ q1 f1 c1 q2 f2 c2 E1 u s n c off n' l, cl.Ok m ∧ m < 2 ^ 64 ∧ cl.fit E = true ∧
      body ⟨some (cl.num m), p.pc, p.L, H⟩ = some (q1, f1, c1) ∧ q1.tail F = some (q2, f2, c2) ∧ q2.E = some E1 ∧
      q2.L = (.cmp u s, n) :: (.jump (some c) off, n') :: l ∧ E1.isCmp F u s .lt (.var i) hi = some c ∧
      target (q2.pc + n + n') off = p.pc ∧ cl.fit E1 = true ∧ q = ⟨some E1, q2.pc + n + n', l, q2.H⟩ ∧
      f = loopFrag (roundFrag (f1.seq f2) q2.pc n (E1.offs F s)) ∧ k = 2 ^ 64 * (c1 + c2 + 2) := by
  unfold loopStep at e
  dsimp only at e
  split at e
  · rename_i g
    simp only [now_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨q1, f1, c1⟩, a1, ⟨q2, f2, c2⟩, a2, E1, a3, e⟩ := e
    split at e
    · rename_i h
      simp only [Option.bind_eq_some_iff, guard_eq] at e
      obtain ⟨_, a4, a5⟩ := e
      cases a5
      exact ⟨_, _, _, q1, f1, c1, q2, f2, c2, E1, _, _, _, _, _, _, _, (classes_ok p E).1, (classes_ok p E).2, g, a1, a2, a3, h, a4.1,
        a4.2.1, a4.2.2, by rw [← a3], rfl, rfl⟩
    · cases e
  · cases e
theorem callStep_eq {g : Nat} {args : List Opd} {dst : Option Nat} (e : callStep F tbl me g args dst z E p = some (q, f, k)) :
    ∃ i k1 off n l k2, tbl g = some i ∧ (args.length ≤ 32 ∧ (dst.isSome = true → i.res = true) ∧
      args.zipIdx.all (fun (o, j) => same (fget E.B (64 + j)) (E.opd o)) = true ∧ E.n < 2 ^ 64 ∧
      F.frame + i.room ≤ me.room ∧ over F.T + i.deep + (16 - 2 * over F.T) ≤ me.deep) ∧ shifts F F.frame p.L = some k1 ∧
      (adv p.pc k1 p.L).2 = (.call (if F.T.pushes then some F.T.sp else none) (.imm off), n) :: l ∧
      shifts F (2 ^ 64 - F.frame) l = some k2 ∧ target ((adv p.pc k1 p.L).1 + n) off = i.at_ ∧ i.at_ < 2 ^ 32 ∧
      q = ⟨some (E.after dst), (adv ((adv p.pc k1 p.L).1 + n) k2 l).1,
        (adv ((adv p.pc k1 p.L).1 + n) k2 l).2, p.H⟩ ∧
      f = (plain p.pc k1 p.L).seq ((callFrag F g (adv p.pc k1 p.L).1 n).seq (plain ((adv p.pc k1 p.L).1 + n) k2 l)) ∧ k = i.cost + 5 := by
  unfold callStep at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq] at e
  obtain ⟨i, a1, _, a2, k1, a3, e⟩ := e
  split at e
  · rename_i h
    simp only [Option.bind_eq_some_iff, guard_eq, now_eq] at e
    obtain ⟨k2, a4, _, ⟨rfl, a5⟩, a6⟩ := e
    cases a6
    exact ⟨i, k1, _, _, _, k2, a1, a2, a3, h, a4, a5.1, a5.2, rfl, rfl, rfl⟩
  · cases e
theorem live_eq {rest : Bool → Num → Pos → Step} (hE : p.E = some E) : p.live F rest = p.pre F E rest := by unfold Pos.live; rw [hE]

variable {c : Call} {m0 : Array Nat}
theorem leave_chain (hc : Chain c m0 p.pc p.L) (e : leave F p = some (q, f)) : Chain c m0 q.pc q.L := by
  unfold leave at e
  split at e
  · rename_i h; split at e <;> cases e; rw [h] at hc; exact hc.2
  · rename_i h; split at e <;> cases e; rw [h] at hc; exact hc.2.2
  · cases e
theorem live_chain {rest : Bool → Num → Pos → Step} (hc : Chain c m0 p.pc p.L) (e : p.live F rest = some (q, f, k))
    (h : ∀ b E1 p1 g' k', Chain c m0 p1.pc p1.L → rest b E1 p1 = some (q, g', k') → Chain c m0 q.pc q.L) : Chain c m0 q.pc q.L := by
  unfold Pos.live at e
  split at e
  · cases e; exact hc
  · exact pre_chain hc e h
theorem skip_chain {els stop : Nat} {L : List (Mop × Nat)} (hc : Chain c m0 q.pc q.L) (e : skipStep z q = some (els, L, f, stop)) :
    Chain c m0 els L := by
  rcases skipStep_eq e with ⟨o, n, a, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · rw [a] at hc; exact hc.2
  · exact hc
theorem walk_chain (w : Code) : ∀ {p q : Pos} {f : Frag} {n : Nat}, Chain c m0 p.pc p.L → walk F tbl me w p = some (q, f, n) →
    Chain c m0 q.pc q.L := by
  induction w with
  | skip => intro p q f n hc e; cases e; exact hc
  | seq a b ha hb =>
    intro p q f n hc e
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨p1, f1, c1⟩, e1, ⟨p2, f2, c2⟩, e2, e3⟩ := e
    cases e3; exact hb (ha hc e1) e2
  | ins i =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    rcases insStep_eq e with ⟨_, os, _, _, -, -, a, -⟩ | ⟨_, -, rfl, -⟩
    · rcases carry_eq a with ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, -, b, -, -, -, rfl, -⟩
      · exact hc.adv
      · have c := hc.adv (k := os.length)
        dsimp only at b
        rw [b] at c; exact c.2
    · exact hc
  | ite k a b u v hu hv =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a1, -, a2, a3, a4, -, a6, a7, -, a9, -⟩ := iteStep_eq e
    rw [a1] at hc
    obtain ⟨b1, b2, -⟩ := join_eq a9
    rw [b1, b2]
    exact tail_chain (hv (skip_chain (tail_chain (hu (p := ⟨_, _, _, _⟩) hc.2.2 a2) a3) a4) (p := ⟨_, _, _, _⟩) a6) a7
  | loop i hi st body hb =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, a1, a2, -, a4, -, -, -, rfl, -⟩ := loopStep_eq e
    have := tail_chain (hb (p := ⟨_, _, _, _⟩) (by exact hc) a1) a2
    rw [a4] at this; exact this.2.2
  | zero off len =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    unfold zeroStep at e
    split at e
    · rename_i h; split at e <;> cases e; rw [h] at hc; exact hc.2.2.2.2
    · cases e
  | call g args dst =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    obtain ⟨_, k1, _, _, _, _, -, -, -, a4, -, -, -, rfl, -⟩ := callStep_eq e
    have := hc.adv (k := k1)
    rw [a4] at this; exact this.2.adv
  | exit =>
    refine fun hc e => live_chain hc e fun _ _ _ _ _ hc e => ?_
    simp only [exitStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨_, _⟩, a, b⟩ := e
    cases b; exact leave_chain hc a

end Small
