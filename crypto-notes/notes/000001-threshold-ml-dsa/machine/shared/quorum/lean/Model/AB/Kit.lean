import Model.AB.HistR
/-! Programs over funZ, and the shape of a step. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {α β : Type}
noncomputable def exF (E : Env) (k : FKey) (n : Nat) (P : FS' β) (z : ZF N) (τ : Tb) (F : β → ZF N → Tb → Rat) : Rat :=
  ex (P.via (funZ E k n) z) τ fun r τ' => F r.1 r.2 τ'
theorem exF_ret (x : β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) : exF E k n (.ret x) z τ F = F x z τ := PB.ex_ret ..
theorem exF_coin (d : Dist α) (c : α → FS' β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) :
    exF E k n (.coin d c) z τ F = d.E fun x => exF E k n (c x) z τ F := PB.ex_coin ..
theorem exF_fail (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) : exF E k n Prog.fail z τ F = 0 := by
  unfold Prog.fail; rw [exF_coin]; simp
theorem exF_ask (q : QS Job) (c : AS → FS' β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) :
    exF E k n (.ask q c) z τ F = ex (funZ E k n z q) τ fun r τ' => exF E k n (c r.1) r.2 τ' F := PB.ex_bind ..
theorem exF_bind (P : FS' α) (c : α → FS' β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) :
    exF E k n (P.bind c) z τ F = exF E k n P z τ fun x z' τ' => exF E k n (c x) z' τ' F := PB.ex_via_bind ..
theorem exF_map (P : FS' α) (c : α → β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) :
    exF E k n (P.map c) z τ F = exF E k n P z τ fun x z' τ' => F (c x) z' τ' := by
  unfold Prog.map; rw [exF_bind]; exact congrArg _ (funext fun x => funext fun _ => funext fun _ => exF_ret ..)
theorem exF_liftS (T : PH β) (z : ZF N) (τ) (F : β → ZF N → Tb → Rat) : exF E k n (liftS T) z τ F = ex T τ fun x τ' => F x z τ' := by
  induction T generalizing τ with
  | ret x => rw [PB.ex_ret]; exact exF_ret ..
  | ask x c ih =>
    unfold liftS; rw [exF_ask, PB.ex_ask]
    show ex (.ask x fun y => .ret (AS.a (.y y), z)) τ _ = _
    rw [PB.ex_ask]; exact E_congr _ fun r => by rw [PB.ex_ret]; exact ih _ _
  | coin d c ih => unfold liftS; rw [exF_coin, PB.ex_coin]; exact E_congr _ fun b => ih _ _
theorem exF_nonneg (P : FS' β) (z : ZF N) (τ) {F : β → ZF N → Tb → Rat} (h : ∀ x z τ, 0 ≤ F x z τ) : 0 ≤ exF E k n P z τ F :=
  PB.ex_nonneg _ _ fun _ _ => h _ _ _

/-- All that is fixed in a step. -/
structure Cx where
  X : Explain
  G : End
  E : Env
  nC : Nat
  cap : Caps
  k : FKey
  j : Nat
  short : Short k.s
abbrev Cx.Z (c : Cx) := ZF c.cap.run
noncomputable abbrev Cx.left (c : Cx) := guarded c.G c.E c.nC c.cap (core1 c.X c.G c.E (some c.k) c.j)
noncomputable abbrev Cx.right (c : Cx) := coreF c.X c.E c.cap c.k c.j
/-- The state before a step, and the continuations. -/
structure At (c : Cx) (h : VHA) (s : S1) (σ : SE) (z : c.Z) (τ : Tb) : Prop where
  base : Base c.G c.E c.nC c.cap h s
  r : LinkR c.E c.k c.j (flat h) s σ z
  f : LinkF c.j (flat h) s σ z τ
theorem At.hs {c h s σ z τ} (A : At c h s σ z τ) : Hs c.E c.cap (flat h) := A.base.legal.hs
/-- The continuations of a step, for any end that needs a last call. -/
structure Cx.Cont (c : Cx) (f : VAA × (VHA × S1) → Tb → Rat) (f' : VAA × (SE × c.Z) → Tb → Rat) : Prop where
  le : ∀ a t t' τ, Link c.E c.k c.j t t' τ → f (a, t) τ ≤ f' (a, t') τ
  nn : ∀ r τ, 0 ≤ f' r τ
  stable : ∀ r, PB.Stable (f r)
  over : ∀ a t τ, (∀ x ∈ flat t.1, ¬ x.1.final) → c.cap.blk < (flat t.1).blocks → f (a, t) τ ≤ 0
abbrev Cx.Ends (c : Cx) := AB.Cont c.left c.right (won c.j) (winF c.G c.E c.k) (Link c.E c.k c.j)
def StepP (c : Cx) (P : (VAA × (VHA × S1) → Tb → Rat) → (VAA × (SE × c.Z) → Tb → Rat) → Prop) (q : VQ) : Prop :=
  ∀ h s σ z τ M f f', At c h s σ z τ → LegalN c.G c.E (flat h) c.cap q → Extra c.nC c.cap (flat h) M q →
  P f f' → ex (coreQ c.G c.E (some c.k) c.j s q) τ (fun r τ' => f (.a r.1, ((.q q M, .a r.1) :: h, r.2)) τ') ≤
    exF c.E c.k c.cap.blk (simQ c.E c.j σ q) z τ fun r z' τ' => f' (.a r.1, (r.2, z')) τ'
abbrev StepQ (c : Cx) := StepP c c.Cont
/-- The corruptions on sharings answer for sure, and the moves and disks agree. -/
def StepCorruption (c : Cx) : Prop := ∀ h s σ z τ pl ps, At c h s σ z τ → LegalCorruption c.cap (flat h) (sizesOf h) pl ps →
  ∃ σ' z', (∀ F, exF c.E c.k c.cap.blk (SE.asks pl σ) z τ F = F σ' z' τ) ∧
    (moves c.X σ'.seen pl σ'.c.runs).1 = (moves c.X trueT pl s.runs).1 ∧
    (∀ p ∈ ps, (match σ'.own p with | some o => σ'.disk o.1 o.2 | none => σ'.c.v.disk p) = s.v.disk p) ∧
    ∀ a, Link c.E c.k c.j ((.corruption pl ps, a) :: h, { s with runs := (moves c.X trueT pl s.runs).2 })
      ({ σ' with c := { σ'.c with runs := (moves c.X σ'.seen pl σ'.c.runs).2 } }, z') τ
theorem stuck_right (c : Cx) {σ : SE} (z : c.Z) (h : σ.out.isSome) : Stuck c.right (σ, z) := fun q => by
  show coreF _ _ _ _ _ _ _ = _
  unfold coreF simE; rw [if_pos h]
  exact congrArg (Prog.coin _) (funext fun e : Empty => e.elim)
theorem stuck_left (c : Cx) {h : VHA} (s : S1) (x : ¬ Gen (flat h) c.cap) : Stuck c.left (h, s) := fun q =>
  if_neg fun l => x (match q, l with | .q .., l => LegalN.gen l.1 | .corruption .., l => l.gen)
/-- LinkF under a step that forms nothing and leaves the phases alone. -/
theorem LinkF.frame {j g g' s s' σ σ' τ τ'} {z z' : ZF N} (L : LinkF j g s σ z τ) (ext : PB.Rf.Ext τ τ')
    (form : ∀ n i w v, g'.Formed n i w v ↔ g.Formed n i w v) (live : ∀ x ∈ g', ¬ x.1.final)
    (tbl : ∀ x y, (.hash x, .y y) ∈ g' → (.hash x, .y y) ∈ g ∨ look τ' x = some y)
    (e : σ'.out = σ.out ∧ σ'.e = σ.e ∧ σ'.tied = σ.tied ∧ (σ.e = none ∨ σ'.vq = σ.vq))
    (p : z'.1.tie = z.1.tie ∧ z'.1.h.phs = z.1.h.phs ∧ z'.1.h.ret = z.1.h.ret ∧ z'.1.h.msgs = z.1.h.msgs)
    (kr : if s'.nk ≤ j then z'.1.h.kr = {} else ∃ w, z'.1.h.kr = ⟨some w, σ.e, σ.tied⟩)
    (lin : (∀ n ∈ σ.lin, n ∈ σ'.lin) ∧ ∀ n ∈ σ'.lin, n ∈ σ.lin ∨ ∀ i w v, ¬ g.Formed n i w v)
    (blk : (∀ n b, σ.blk n = some b → σ'.blk n = some b) ∧ ∀ n b, σ'.blk n = some b → σ.blk n = some b ∨ ∀ i w v, ¬ g.Formed n i w v) :
    LinkF j g' s' σ' z' τ' := by
  obtain ⟨e1, e2, e3, e4⟩ := e; obtain ⟨p1, p2, p3, p4⟩ := p
  have old : ∀ {n i w v}, n ∈ σ'.lin → g'.Formed n i w v → n ∈ σ.lin ∧ g.Formed n i w v := fun m f =>
    ⟨(lin.2 _ m).resolve_right fun q => q _ _ _ ((form ..).1 f), (form ..).1 f⟩
  refine ⟨e1.trans L.out, live, fun x y m => (tbl x y m).elim (fun q => ext _ _ (L.tbl x y q)) id, by rw [e2, e3]; exact kr,
    fun q n m i ρ d v f => L.ten (e2 ▸ q) n (old m f).1 i ρ d v (old m f).2, fun x q => ?_, ?_, fun φ m => ?_, by rw [p2]; exact L.one,
    fun n b q i w v f => ?_, by rw [p4, p2]; exact L.msgs⟩
  · rw [e2] at q
    obtain ⟨n, m, i, ρ, d, v, f, w⟩ := L.tes x q
    exact ⟨n, lin.1 n m, i, ρ, d, v, (form ..).2 f, by rw [e4.resolve_left (by rw [q]; nofun)]; exact w⟩
  · have t := L.tie
    rw [e3, p1]; split
    · rw [if_pos ‹_›] at t
      obtain ⟨n, m, i, V, v, f, w⟩ := t
      exact ⟨n, lin.1 n m, i, V, v, (form ..).2 f, w⟩
    · rw [if_neg ‹_›] at t
      exact fun n m i V v f => t n (old m f).1 i V v (old m f).2
  · obtain ⟨n, q, a⟩ := L.phs φ (p2 ▸ m)
    exact ⟨n, blk.1 n _ q, by unfold PhAt at a ⊢; simp only [form]; exact a⟩
  · exact PB.Rr.covers_congr p2 p3 (L.cov n b ((blk.2 n b q).resolve_right fun c => c _ _ _ ((form ..).1 f)) i w v ((form ..).1 f))
/-- LinkR under a call that moves no run and writes no disk. -/
theorem LinkR.frame {cap j g s σ q a e t} {z : ZF N} {y : StS} (L : LinkR E k j g s σ z) (H : Hs E cap g)
    (hq : (∃ x, q = .hash x) ∨ (∃ n i w, q = .form n i w) ∨ ∃ n i I x, q = .encResp n i I x) (he : σ.e = none ∨ e = σ.e)
    (hy : y.shs = z.1.shs ∧ y.C = z.1.C ∧ y.rd = z.1.rd ∧ y.h.bats = z.1.h.bats ∧ y.h.kr.w = z.1.h.kr.w) :
    LinkR E k j ((q, a) :: g) s { σ with e := e, tied := t } (y, z.2) := by
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  have tr : y.tru k z.2.1 = z.1.tru k z.2.1 := by funext m c; unfold StS.tru AW.hidS; rw [y1, y5]
  have t1 : tru k (y, z.2) = tru k z := tr
  have t2 : sto k (y, z.2) = sto k z := by funext x c; unfold sto; rw [t1]
  have t3 : y.full k z.2.1 = z.1.full k z.2.1 := by funext f b m d V; unfold StS.full; rw [tr]
  have nj : ∀ n i l k s, q ≠ .join n i l k s := by rintro _ _ _ _ _ rfl; rcases hq with ⟨_, c⟩ | ⟨_, _, _, c⟩ | ⟨_, _, _, _, c⟩ <;> cases c
  have ns : ∀ n i p k d, q ≠ .store n i p k d := by rintro _ _ _ _ _ rfl; rcases hq with ⟨_, c⟩ | ⟨_, _, _, c⟩ | ⟨_, _, _, _, c⟩ <;> cases c
  have fs : VH.firsts ((q, a) :: g) .keygen = g.firsts .keygen := H.firsts_same fun n c => by
    rcases hq with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases c
  have st : ∀ m i p k' d, VH.Stored ((q, a) :: g) m i p k' d ↔ g.Stored m i p k' d := fun _ _ _ _ _ =>
    PB.stored_cons.trans ⟨fun c => c.resolve_left (ns _ _ _ _ _), .inr⟩
  have ee : ∀ x, σ.e = some x → e = some x := fun x c => (he.resolve_left (by rw [c]; nofun)).trans c
  refine ⟨L.blind, L.off, L.disk, fun n => (L.lin n).trans ?_, fun p o => by simp only [st]; exact L.own p o,
    fun n m m' k' d c => L.par n m m' k' d (H.parent_cons nj (fun _ _ _ _ _ w => absurd w (ns _ _ _ _ _)) c), fun n m c => ?_, fun n b c => ?_,
    fun n m r c => ?_, fun n m r i p k' d c1 c2 c3 => ?_, L.sd, by rw [y1, y4]; exact L.len, by rw [y3]; exact L.rd,
    by rw [y4]; exact Nat.le_trans L.bsum (H.blocks_le _)⟩
  · rw [fs]
    exact ⟨fun ⟨n0, c, r⟩ => ⟨n0, c, (Le.cons g _).root r⟩, fun ⟨n0, c, r⟩ => ⟨n0, c,
      H.root_cons nj (fun _ _ _ _ _ w => absurd w (ns _ _ _ _ _)) (H.firsts_lt (List.mem_of_getElem? c)) r⟩⟩
  · obtain ⟨c1, ⟨r, c2, u⟩, c3⟩ := L.ix n m c
    exact ⟨c1, ⟨r, c2, u.kind, u.cs, by rw [y1]; exact u.fam, by rw [t1]; exact u.O, by rw [y2]; exact u.C, by rw [t1]; exact u.sh,
      by rw [t1, y5]; exact u.key⟩, c3⟩
  · obtain ⟨c1, ⟨r, c0, B, V, c2, u⟩, c3⟩ := L.blk n b c
    exact ⟨c1, ⟨r, c0, B, V, c2, u.kind, u.cs, by rw [y4]; exact u.bat, by rw [y3, t3]; exact u.rd, u.dim, u.pub, u.out, u.fit⟩, c3⟩
  · obtain ⟨c1, c2, c3⟩ := L.has n m r c
    exact ⟨c1, c2, fun w => let ⟨x, d1, d2, d3⟩ := c3 w; ⟨x, ee x d1, d2, by rw [t2]; exact d3⟩⟩
  · obtain ⟨x, d1, d2, d3, d4⟩ := L.key n m r i p k' d c1 c2 ((st ..).1 c3)
    exact ⟨x, ee x d1, d2, d3, by rw [t2]; exact d4⟩

end E2E.AB
