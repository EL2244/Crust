import Model.AW.OnDef
/-! The relation gives what the move needs. -/
namespace E2E.AW.Dl
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab fun3e phNo HBat.v HBat.z HBat.bit Tp.picked firstChalIx zOpen
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {u0 : Us N} {r : StS} {s : SL} {z : S3}

/-- A phase of the dealer, with its place and its twins. -/
theorem Ps.get (h : Ps O E k r s z) {b B m d V a} (c : Rdy r s b B m d V a) {p : Ph} (hp : p ∈ s.phs) (hb : p.b = b) :
    ∃ (u : Nat) (φ : PhH) (t : P3) (sh : Nat → Fq), s.phs[u]? = some p ∧ z.1.phs[u]? = some t ∧ PhRel O E k sh B V φ p t ∧ Shape p.I := by
  obtain ⟨l, -, e2, e3, e4⟩ := h.phs
  obtain ⟨u, hu⟩ := List.getElem?_of_mem hp
  have q := hu
  rw [e2, List.getElem?_map, Option.map_eq_some_iff] at q
  obtain ⟨x, q, rfl⟩ := q
  obtain ⟨B', m', d', V', sh, a1, a2, -, a3⟩ := e4 x (List.mem_of_getElem? q)
  rw [← a3.b.1, hb] at a1 a2
  cases c.bat.symm.trans a1; cases c.l.symm.trans a2
  have t : z.1.phs[u]? = some x.2.2 := by rw [e3, List.getElem?_map, q]; rfl
  exact ⟨u, x.1, _, sh, hu, t, a3, by rw [a3.I.1, ← a3.I.2]; exact h.codes.shape _ (List.mem_of_getElem? t)⟩
theorem chalIx_of {b V g} (m : g ∈ s.chalIxs b V) : ∃ p ∈ s.phs, p.b = b ∧ ∃ cs v js y, ∃ (j : Nat) (x : Nat × Nat × Sig.NP Int), p.y = some (cs, v, js, y) ∧
    (V.rows p.I cs)[j]? = some x ∧ g = (x.1, x.2.1, v.getD j 0, if js = some j then some y else none) := by
  obtain ⟨p, a, c⟩ := List.mem_flatMap.1 m
  obtain ⟨a1, a2⟩ := List.mem_filter.1 a
  split at c
  · next cs v js y e =>
    obtain ⟨x, c1, rfl⟩ := List.mem_map.1 c
    exact ⟨p, a1, _root_.of_decide_eq_true a2, cs, v, js, y, x.2, x.1, e, List.mem_zipIdx_iff_getElem?.1 c1, rfl⟩
  · cases c
theorem PhRel.tested {sh B V φ p t} (h : PhRel O E k sh B V φ p t) {cs v js y} (e : p.y = some (cs, v, js, y)) :
    phNo p.I < V.vt.length / 3 ∧ cs.length = 2 * (nonces p.I).length ∧ t.rows = some (rowsT k B V p.I cs) ∧ v = (rowsT k B V p.I cs).map (·.1) ∧
      js = firstChalIx ((rowsT k B V p.I cs).map (·.2.1)) ∧ y = zOpen (rowsT k B V p.I cs) := by
  rw [h.y, Option.map_eq_some_iff] at e
  obtain ⟨c, e1, e2⟩ := e
  cases e2
  have := h.no
  rw [h.I.1, h.rows, (h.cs _ e1).1]
  exact ⟨by omega, (h.cs _ e1).2, rfl, rfl, rfl, rfl⟩
theorem tidy (h : Ps O E k r s z) {b B m d V a} (c : Rdy r s b B m d V a) :
    Tidy s b { V with a := a } ∧ ∀ g ∈ s.chalIxs b { V with a := a }, V.live (g.2.1 / 2) = true := by
  have row : ∀ g ∈ s.chalIxs b { V with a := a }, g.2.1 < 160 ∧ V.live (g.2.1 / 2) = true := fun g hg => by
    obtain ⟨p, p1, p2, cs, v, js, y, j, x, e, q, rfl⟩ := chalIx_of hg
    obtain ⟨u, φ, t, sh, -, -, a3, a4⟩ := h.get c p1 p2
    exact (row_ok c.ok (a3.tested e).1 (Tp.nonces_le a4) (a3.tested e).2.1 x (List.mem_of_getElem? q)).2
  refine ⟨⟨fun g hg => (row g hg).1, fun g hg g' hg' e => ?_, fun g hg g' hg' e o o' => ?_, fun p p1 p' p1' p2 p2' e => ?_⟩, fun g hg => (row g hg).2⟩
  · obtain ⟨p, p1, p2, cs, v, js, y, j, x, f, q, rfl⟩ := chalIx_of hg
    obtain ⟨p', p1', p2', cs', v', js', y', j', x', f', q', rfl⟩ := chalIx_of hg'
    obtain ⟨u, φ, t, sh, a1, a2, a3, a4⟩ := h.get c p1 p2
    obtain ⟨u', φ', t', sh', b1, b2, b3, b4⟩ := h.get c p1' p2'
    obtain ⟨w, rfl⟩ := side_one (V := V) c.ok (a3.tested f).1 (Tp.nonces_le a4) (a3.tested f).2.1 (b3.tested f').1 (Tp.nonces_le b4) (b3.tested f').2.1 q q' e
    obtain rfl := h.codes.apart u u' t t' a2 b2 (by rw [a3.b.2, b3.b.2, ← a3.b.1, ← b3.b.1, p2, p2']) (p.I.getLastD 0)
      (by rw [a3.I.2, ← a3.I.1]; exact Bk.shape_last a4) (by rw [b3.I.2, ← b3.I.1, Bk.last_eq a4 b4 w]; exact Bk.shape_last b4)
    cases a1.symm.trans b1; cases f.symm.trans f'; cases q.symm.trans q'; rfl
  · obtain ⟨p, p1, p2, cs, v, js, y, j, x, f, q, rfl⟩ := chalIx_of hg
    obtain ⟨p', p1', p2', cs', v', js', y', j', x', f', q', rfl⟩ := chalIx_of hg'
    obtain ⟨u, φ, t, sh, a1, a2, a3, a4⟩ := h.get c p1 p2
    obtain ⟨u', φ', t', sh', b1, b2, b3, b4⟩ := h.get c p1' p2'
    have w1 : js = some j := Classical.byContradiction fun w => by rw [if_neg w] at o; cases o
    have w2 : js' = some j' := Classical.byContradiction fun w => by rw [if_neg w] at o'; cases o'
    obtain ⟨s1, s2, s3, -, s4, -⟩ := a3.tested f
    obtain ⟨t1, t2, t3, -, t4, -⟩ := b3.tested f'
    have n1 := (row_at (V := V) s1 (Tp.nonces_le a4) s2 q).2.1
    have n2 := (row_at (V := V) t1 (Tp.nonces_le b4) t2 q').2.1
    simp only [nonces, List.getElem?_map, Option.map_eq_some_iff] at n1 n2
    obtain ⟨c1, n1, m1⟩ := n1
    obtain ⟨c2, n2, m2⟩ := n2
    rw [a3.I.1, ← a3.I.2] at n1; rw [b3.I.1, ← b3.I.2] at n2
    have eb : t.b = t'.b := by rw [a3.b.2, b3.b.2, ← a3.b.1, ← b3.b.1, p2, p2']
    have e' : c1 % 32 = c2 % 32 := m1.trans (Eq.trans e m2.symm)
    obtain rfl : u = u' := (Nat.le_total c1 c2).elim
      (one_zed h.codes a2 b2 eb s3 (s4.symm.trans w1) n1 (List.mem_of_getElem? n2) e')
      fun w => (one_zed h.codes b2 a2 eb.symm t3 (t4.symm.trans w2) n2 (List.mem_of_getElem? n1) e'.symm w).symm
    cases a1.symm.trans b1; cases f.symm.trans f'; cases w1.symm.trans w2; cases q.symm.trans q'; rfl
  · obtain ⟨u, φ, t, sh, -, -, a3, -⟩ := h.get c p1 p2
    obtain ⟨u', φ', t', sh', -, -, b3, -⟩ := h.get c p1' p2'
    rw [a3.ψ, b3.ψ, ← a3.I.1, ← b3.I.1, e]
theorem Sh.rdy' {u : Us N} (h : Sh E k u0 r s u) {b y} (e : s.rd b = some y) : ∃ B m d V a, Rdy r s b B m d V a ∧ y = (m, d, { V with a := a }) := by
  rcases h.rd b with c | ⟨B, m, d, V, a, c⟩
  · rw [c.2] at e; cases e
  · exact ⟨B, m, d, V, a, c, Option.some.inj (e.symm.trans c.s)⟩
theorem vals_of (O E k) (u0 : Us N) : StVals O E k u0 := fun r s x h => by
  refine ⟨⟨h.sh.pass, fun e => ⟨(h.sh.t e).2, h.sh.sd (h.sh.t e).1⟩, fun V e => (h.sh.d2 V e).2.2, by rw [h.sh.bats, List.length_map], fun b B e => ?_⟩,
    fun b y e => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := h.sh.bat B (List.mem_of_getElem? e)
    refine ⟨a1, a2, a3, by rw [h.sh.bats, List.getElem?_map, e]; rfl, fun y q => ?_⟩
    obtain ⟨B', m, d, V, a, c, rfl⟩ := h.sh.rdy' q
    cases c.bat.symm.trans e
    refine ⟨(tidy h.ps c).1, c.ok.ins.1, fun p p1 p2 => ?_⟩
    obtain ⟨u, φ, t, sh, -, -, b3, b4⟩ := h.ps.get c p1 p2
    refine ⟨by have := b3.no; rw [b3.I.1]; omega, by rw [b3.ψ, b3.I.1], fun cs v js y f => ?_⟩
    obtain ⟨s1, s2, -, s3⟩ := b3.tested f
    exact ⟨row_ok (V := V) c.ok s1 (Tp.nonces_le b4) s2, s3⟩
  · obtain ⟨B', m, d, V, a, c, rfl⟩ := h.sh.rdy' e
    exact (tidy h.ps c).2
theorem Sh.fam0 {u : Us N} (h : Sh E k u0 r s u) {m G} (e : s.fam (false, m) = some G) : ∃ F a, r.shs[m]? = some F ∧ G = { F with a := a } := by
  have l : m < r.shs.length := h.len.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨-, -, -, -, -, a, q⟩ := h.shs m _ (List.getElem?_eq_getElem l)
  exact ⟨_, a, List.getElem?_eq_getElem l, Option.some.inj (e.symm.trans q)⟩
theorem Sh.fam1 {u : Us N} (h : Sh E k u0 r s u) {b G} (e : s.fam (true, b) = some G) :
    ∃ B m d V a, Rdy r s b B m d V a ∧ G = famB B.f m { V with a := a } := by
  have q := e
  simp only [SL.fam, Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
  obtain ⟨_, -, y, q, -⟩ := q
  obtain ⟨B, m, d, V, a, c, -⟩ := h.rdy' q
  exact ⟨B, m, d, V, a, c, Option.some.inj (e.symm.trans (c.fam h))⟩
theorem Rel.fine {x : RS N} (h : Rel O E k u0 r s x) : Fine N E k r s (hidOf k r) := by
  obtain ⟨v, lv⟩ := vals_of O E k u0 r s x h
  refine ⟨rfl, fun y G e => ?_, fits v⟩
  obtain ⟨_ | _, b⟩ := y
  · obtain ⟨F, a, q, rfl⟩ := h.sh.fam0 e
    obtain ⟨-, a1, a2, a3, a4, -⟩ := h.sh.shs b F q
    have := (List.getElem?_eq_some_iff.1 q).1; have := h.sh.len
    refine ⟨by dsimp only; omega, a1, by dsimp only; rw [h.sh.C, a3]; exact a2, ⟨_, (congrArg (fun m => s.fam (false, m)) a3).trans e, rfl, rfl⟩, ?_⟩
    simp only [a4, SL.hid, SL.fake, hidOf]
    by_cases c : b = 0
    · simp only [c, if_true, decide_true]; exact (inside_K _).1
    · simp only [c, if_false, decide_false]; exact (inside_K (s := s) fun _ => 0).2
  · obtain ⟨B, m, d, V, a, c, rfl⟩ := h.sh.fam1 e
    obtain ⟨F, f1, f2⟩ := c.sh.2
    have := (List.getElem?_eq_some_iff.1 c.bat).1; have := h.sh.len
    refine ⟨by dsimp only; omega, f2 ▸ (h.sh.shs m F f1).2.1, h.sh.C ▸ c.sh.1, c.fam0 h.sh, ?_⟩
    simp only [SL.hid, SL.fake, hidOf, c.bat, c.s, c.sbat h.sh]
    obtain ⟨-, K, -, -, w⟩ := v.bat b B c.bat
    obtain ⟨t, -, w⟩ := w _ c.s
    have g : s.chalIxs b { V with a := a } = s.chalIxs b V := by simp only [SL.chalIxs, Views.rows]
    have l := lv b _ c.s
    obtain ⟨t1, t2, t3, t4⟩ := t
    dsimp only at l t1 t2 t3
    rw [g] at l t1 t2 t3
    rw [show fakeB E s b (PB.wsOf E k B) { V with a := a } = fakeB E s b (PB.wsOf E k B) V by simp only [fakeB, g]]
    exact inside_B (V := V) K c.ok ⟨t1, t2, t3, t4⟩ l fun p p1 p2 => ⟨(w p p1 p2).1, by rw [(w p p1 p2).2.1, tab_len]⟩

end E2E.AW.Dl
