import RecursiveVerifier.HashingPrograms
/-! A run needs only its calls on the slice; the head of a segment; the table of segments; the step for the tagged layout. -/
set_option linter.deprecated false
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell w8 part)
namespace Lay
variable {N : Lay} {B B' : In × Out → Prop} {x : N.X} {α : Type} (h : ∀ z y, N.Sl z.ct → B (z, y) → B' (z, y))
theorem Lk.sl {i s z} (k : N.Lk x i s z) : N.Sl z.ct := k.2.1 ▸ (N.ok _ _ k.1).1
theorem Seg.lk {i s o z y} (g : N.Seg B x i s o z y) : ∃ i s, N.Lk x i s z := by induction g with | last k => exact ⟨_, _, k⟩ | more _ _ _ _ ih => exact ih
include h
theorem Pa.sl {w r d} (t : N.Pa B r w d) : N.Pa B' r w d := by
  induction t with
  | first i m => exact .first i (h _ _ i.2.1 m)
  | next i n m _ ih => exact .next i n (h _ _ i.2.1 m) ih
theorem Seg.sl {i s o z y} (g : N.Seg B x i s o z y) : N.Seg B' x i s o z y := by
  induction g with
  | last k e m => exact .last k e (h _ _ k.sl m)
  | more k e m _ ih => exact .more k e (h _ _ k.sl m) ih
theorem Ex.sl (hx : ∀ i s z, N.Lk x i s z → ∀ j < 256, N.Sl (xt z j).ct) {p : IOP (List K) Cell (List K) α} {i s o b r f a} (e : N.Ex B x p i s o b r f a) : N.Ex B' x p i s o b r f a := by
  induction e with
  | ret => exact .ret
  | send _ ih => exact .send ih
  | commit _ ih => exact .commit ih
  | coin o' g _ ih => exact .coin o' (g.sl h) fun c u => ih c ⟨u.1, fun j l y m => have ⟨_, _, k⟩ := g.lk; u.2 j l y (h _ _ (hx _ _ _ k j l) m)⟩
  | read m o _ ih => exact .read m (have ⟨b, c, d, w, t, e⟩ := o; ⟨b, c, d, w, t.sl h, e⟩) ih
end Lay
variable {Y : Type} {sh : Y → Sh} {ok : ∀ x, (sh x).ok} {dm : ∀ x y, (sh x).dm = (sh y).dm → x = y} {r : ℕ} {hr : r < 256} {key : D} {B B' : In × Out → Prop} {x : Y} {α : Type}
local notation "N" => builtIop sh ok dm hr key
theorem sl_xt {z : In} (a : Sl r z.ct) (b : z.ct.c.toNat % 256 = 0) {j} (l : j < 256) : Sl r (xt z j).ct := by
  have := z.ct.c.isLt
  have c : (xt z j).ct.c.toNat = z.ct.c.toNat + j := sc_c _ (by omega)
  obtain ⟨w, a1, a2, a3⟩ := a
  simp only [un] at a2 a3
  exact ⟨w, by omega, by simp only [un]; omega, by simp only [un]; omega⟩
/-- acceptance reads only calls of X_r -/
theorem acc_sl (h : ∀ z y, Sl r z.ct → B (z, y) → B' (z, y)) {p : IOP (List K) Cell (List K) α} {a} (e : (N).Acc B x p a) : (N).Acc B' x p a :=
  e.imp fun _ e => e.sl h fun _ _ _ k _ l => sl_xt k.sl (k.2.1 ▸ ((N).ok _ _ k.1).2.2.1) l
/-- slices of two ranks are disjoint -/
theorem sl_inj {r r' t} (a : Sl r t) (b : Sl r' t) : r = r' := by have := a.2.1; have := b.2.1; omega
/-- the first call of a segment holds its first four words in m1 -/
theorem ab_head {d kt a L v m o z y} (k : a.1.bk = 0) (n : a.1.ln = 64) (h : (ab r d kt (a :: L) v m).Runs B (some (o, z, y))) : ∃ u o', o = u :: o' ∧ u.ct = ct r d a.1 ∧ u.m1 = .of (m.getD · 0) 0 := by
  have e : (tz r d kt a.1 v (m.take (nwd a.1))).ct = ct r d a.1 ∧ (tz r d kt a.1 v (m.take (nwd a.1))).m1 = .of (m.getD · 0) 0 := by
    simp [tz, nwd, k, n, D.of]
  cases h with | ask c h' =>
  split_ifs at h'
  · cases h'; exact ⟨_, _, rfl, e⟩
  · obtain ⟨q, _, g⟩ := OP.runs_bind.1 h'
    obtain _ | ⟨o', z', y'⟩ := q <;> cases g
    exact ⟨_, _, rfl, e⟩
/-- first call of each segment -/
def offs : List (Tg × Bool × Bool) → ℕ → ℕ → List ℕ | _, _, 0 => [] | L, i, n + 1 => i :: offs (L.drop (cnt L)) (i + cnt L) n
/-- a closed test: the call list gives back the segments -/
def Sh.okClosed (s : Sh) : Prop := (offs s.cs 0 s.sg.length).map (fun i => (len (s.cs.drop i), (s.cs.getD (i + cnt (s.cs.drop i) - 1) default).2.2)) = s.sg
instance (s : Sh) : Decidable s.okClosed := by unfold Sh.okClosed; infer_instance
theorem sh_okClosed : shZ.okClosed ∧ shS.okClosed := by decide +kernel
/-- One step at rank r, any shapes, any round-by-round safe verifiers -/
theorem step {p : Y → IOP (List K) Cell (List K) α} {Φ} (s : ∀ x, (p x).Safe (1 / 2 ^ 132) (Φ x) []) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun (xo r)).ideal.Rare (¬ (N).Know p Φ ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) := @Lay.rare _ N _ _ _ s (by norm_num) _ q
#print axioms acc_sl
#print axioms ab_head
#print axioms sh_okClosed
#print axioms step
end RecursiveVerifier.Tag
