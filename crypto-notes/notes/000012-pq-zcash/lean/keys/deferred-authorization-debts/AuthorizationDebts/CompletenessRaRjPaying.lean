import AuthorizationDebts.CompletenessRlAndPaying
/-! Completeness: ra and rj; a whole bundle; the statement. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {z : Sz}
local notation "DV" => Dv o P Hs d alg X (fits z)
local notation "DER" => Der o P Hs d alg X z
variable {a b x t u v e k r : W} {an : U × W × W × W} (hP : ∀ c, P.off c = false)
variable (o X) in
/-- k is the word of a row that satisfies R -/
def Pd (k : W) : Prop := ∃ s kd, k = o.H 1051 [s, kd] ∧ X.rr s kd
theorem Pd.ra (h : Pd o X k) : DV 2 (ls o (zero o) k) := by
  obtain ⟨s, kd, rfl, h⟩ := h
  have := Dv.leaf (o := o) (P := P) (Hs := Hs) (d := d) (alg := alg) (X := X) (Q := fits z) (.a (((s, kd), true) :: replicate z.nr ((s, kd), false))) (by simp [St.ok, ck, h]) rfl (by simp [fits])
  have e : ∀ n (x y : W), (chain o x (replicate n (y, false))).1 = x := fun n x y => by induction n <;> simp_all [replicate, chain]
  simp only [St.root, St.kind, raL, map_cons, map_replicate, chain, e] at this; exact this
def idle (a : W) : Ms W := ⟨false, false, false, false, false, false, a, a, a, a, a, a⟩
def _root_.LedgerRules.RecursiveRows.WideDebts.Pw.pad (w : Pw W) (z : Sz) : Pw W := { w with m := replicate (z.nd + 2 - w.m.length) (idle w.c) ++ w.m, q := replicate (z.nw + 1 - w.q.length) (idle w.c) ++ w.q }
theorem pad_eq (w : Pw W) (k0) : (w.pad z).ok o P r k0 = w.ok o P r k0 ∧ (w.pad z).t o P r = w.t o P r := by
  have m := fun s l n => run_pad (f := mach o P) (y := idle w.c) (s := s) (by simp [mach, idle, ck, Ms.see]) l n
  have q := fun s l n => run_pad (f := pace o P) (y := idle w.c) (s := s) (by simp [pace, idle, ck, Ms.see]) l n
  simp only [Pw.ok, Pw.t, Pw.uv, Pw.N, Pw.dd, Pw.M, Pw.pad, m, q]; exact ⟨rfl, rfl⟩
/-- rj, jn with fewer steps than the circuit has -/
theorem rj_ex (w : Pw W) {k0} (h : DV 0 k0) (c : DV 2 r) (ok : w.ok o P r k0) (m : w.m.length ≤ z.nd + 2) (q : w.q.length ≤ z.nw + 1) (n : (w.jn || w.e4 || w.q.any (·.b3)) = false := by rfl) : DER w.k.x (w.t o P r) :=
  (pad_eq (z := z) w k0).2 ▸ Dv.step h c (.p k0 (some r) (w.pad z)) (fun K i j => by simp [St.ok, ck, i, j, pad_eq, ok]; simp_all [Pw.pad, idle, or_imp]) rfl ⟨by simp [Pw.pad]; omega, by simp [Pw.pad]; omega⟩
theorem jn_ex (w : Pw W) {k0} (h : DV 0 k0) (c : w.s2.ok o true 5 w.k.u) (ok : w.ok o P w.s2.v k0) (m : w.m.length ≤ z.nd + 2) (q : w.q.length ≤ z.nw + 1) (n : w.jn = true := by rfl) : DER w.k.x (w.t o P w.s2.v) :=
  (pad_eq (z := z) w k0).2 ▸ Dv.step h h (.p k0 none (w.pad z)) (fun K i _ => by
    simp only [St.ok, Bool.and_eq_true, contains_iff_mem]; exact ⟨⟨⟨i, c⟩, (pad_eq w k0).1.trans ok⟩, beq_iff_eq.2 n, by simp [ck, Pw.pad, n]⟩) rfl ⟨by simp [Pw.pad]; omega, by simp [Pw.pad]; omega⟩
variable (o) in
/-- y, or y with v kept on its right -/
def kp (y : W) : Option W → W | none => y | some v => sn o y v
theorem kp_kd (y a : W) (c : Option W) : ∃ q : Kd W, q.ok o P (it o (kp o y c) a) ∧ q.x = a ∧ q.s0.v = y ∧ q.s1.v = c.getD y := by
  cases c
  · obtain ⟨q, h⟩ := kd_ex (o := o) (P := P) (t := y) .refl .refl a; exact ⟨q, h.1, h.2.1, h.2.2.2⟩
  · obtain ⟨q, h⟩ := kd_ex (o := o) (P := P) (u := y) .l .r a; exact ⟨q, h.1, h.2.1, h.2.2.2⟩
variable {c : Option W}
theorem mach_ex {m out} (e0 e1 : Bool) (h : DER a (kp o (bw o x e) c)) (p : DV 2 r) (l : m.length ≤ 2) : let s := run (mach o P) m (e, zero o, r); let f := if e0 then s.1.1 else sn o s.1.2.1 s.1.1
    s.2.1 ∧ (e0 → s.1.2.1 = zero o) ∧ (e1 → f = zero o) ∧ out = rebw o (!e1) x f → DER a (kp o out c) := by
  intro s f ⟨h1, h2, h3, h4⟩
  obtain ⟨q, q1, rfl, q2, q3⟩ := kp_kd (o := o) (P := P) (bw o x e) a c
  have := rj_ex ⟨q, q.s0, ⟨true, x, e⟩, m, [], out, x, e0, e1, false, true, false, false, c.isSome, false⟩ h p (by
    simp only [Pw.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨q1, by simp [Ob.ok, ck, q2]⟩, h1⟩, ?_⟩, ?_⟩, by simp [ck]⟩, rfl⟩, Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 h4))⟩ <;> refine Bool.or_eq_true_iff.2 (.inr ?_)
    · cases e0; rfl; exact beq_iff_eq.2 (h2 rfl)
    · cases e1; rfl; exact beq_iff_eq.2 (h3 rfl)) (by simp; omega) (by simp)
  simp only [Pw.t, Pw.uv, q3] at this; cases c <;> exact this
include hP
/-- one debt: ra, rj give the bare word -/
theorem Der.pay (h : DER a (kp o (bw o x k) c)) (p : Pd o X k) : DER a (kp o x c) :=
  mach_ex (m := [⟨false, true, false, false, true, true, k, k, zero o, k, k, k⟩]) true true h p.ra (by simp) (by simp [run, mach, ck, Ms.see, rebw])
theorem Der.payR (h : DER a (kp o (bw o x (RecursiveRows.sn o u k)) c)) (p : Pd o X k) : DER a (kp o (bw o x u) c) :=
  mach_ex (m := [⟨true, true, false, false, true, true, u, k, zero o, k, k, k⟩]) true false h p.ra (by simp) (by simp [run, mach, ck, Ms.see, rebw, sw_on hP])
theorem Der.swap (h : DER a (kp o (bw o x (RecursiveRows.sn o u v)) c)) (p : Pd o X k) : DER a (kp o (bw o x (RecursiveRows.sn o v u)) c) :=
  mach_ex (m := [⟨true, false, false, true, false, false, u, v, k, k, k, k⟩]) false false h p.ra (by simp) (by simp [run, mach, ck, Ms.see, rebw, sw_on hP])
theorem Der.rot (h : DER a (kp o (bw o x (RecursiveRows.sn o (RecursiveRows.sn o u v) t)) c)) (p : Pd o X k) : DER a (kp o (bw o x (RecursiveRows.sn o u (RecursiveRows.sn o t v))) c) :=
  (mach_ex (out := bw o x (RecursiveRows.sn o (RecursiveRows.sn o t v) u)) (m := [⟨true, false, false, true, false, false, RecursiveRows.sn o u v, t, k, k, k, k⟩, ⟨true, false, false, false, false, false, u, v, k, k, k, k⟩]) false false h p.ra (by simp)
    (by simp [run, mach, ck, Ms.see, rebw, sw_on hP])).swap hP p
omit hP
inductive Dt (W : Type) | f (k : W) | n (a b : Dt W)
def Dt.w (o : Ops W) : Dt W → W | f k => k | n a b => sn o (a.w o) (b.w o)
def Dt.hd : Dt W → W | f k => k | n a _ => a.hd
def Dt.tl : Dt W → List W | f _ => [] | n a b => a.tl ++ b.hd :: b.tl
def Dt.lv (a : Dt W) := a.hd :: a.tl
include hP
/-- the first debt of the left part is paid -/
theorem pay_hd : ∀ p h : Dt W, DER a (kp o (bw o x ((p.n h).w o)) c) → Pd o X p.hd → ∃ y : Dt W, y.lv ~ p.tl ++ h.lv ∧ DER a (kp o (bw o x (y.w o)) c)
  | .f _, h, m, s => ⟨h, .refl _, (m.swap hP s).payR hP s⟩
  | .n p q, h, m, s => let ⟨y, i, j⟩ := pay_hd p (h.n q) (m.rot hP s) s
    ⟨y, i.trans (by rw [Dt.tl, append_assoc]; exact Perm.append_left _ (perm_append_comm (l₁ := h.lv) (l₂ := q.lv))), j⟩
/-- ANY debt tree: all rows but one (the rider, any place) are paid -/
theorem Der.rider : ∀ (n) (y : Dt W) {l}, l.length = n → y.lv ~ k :: l → (∀ i ∈ l, Pd o X i) → DER a (kp o (bw o x (y.w o)) c) → DER a (kp o (bw o x k) c)
  | _, .f _, _, _, p, _, h => by cases (cons.inj (singleton_perm.1 p)).1; exact h
  | 0, .n _ _, [], _, p, _, _ => by simpa [Dt.lv, Dt.tl] using p.length_eq
  | n + 1, .n p q, l, e, m, s, h => by
    have go : ∀ p q : Dt W, (p.n q).lv ~ k :: l → p.hd ∈ l → DER a (kp o (bw o x ((p.n q).w o)) c) → DER a (kp o (bw o x k) c) := fun p q m i h => by
      obtain ⟨y, j, h⟩ := pay_hd hP p q h (s _ i)
      exact rider n y (l := l.erase p.hd) (by rw [length_erase_of_mem i]; omega) (j.trans ((m.trans (((perm_cons_erase i).cons k).trans (.swap ..))).cons_inv)) (fun _ u => s _ (mem_of_mem_erase u)) h
    by_cases i : p.hd ∈ l
    · exact go p q m i h
    · obtain rfl : p.hd = k := (mem_cons.1 (m.subset (.head _))).resolve_right i
      have j : q.hd ∈ l := m.cons_inv.subset (mem_append_right _ (.head _))
      exact go q p ((perm_append_comm (l₁ := q.lv) (l₂ := p.lv)).trans m) j (h.swap hP (s _ j))
theorem Der.settle (y : Dt W) (s : ∀ i ∈ y.lv, Pd o X i) (h : DER a (kp o (bw o x (y.w o)) c)) : DER a (kp o x c) :=
  (Der.rider hP _ y rfl (.refl _) (fun i m => s i (.tail _ m)) h).pay hP (s _ (.head _))
/-- jn: the row word lies in a chain beside the debt -/
theorem Der.jn (h : DER a (RecursiveRows.sn o (bw o x k) (ls o u k))) : DER a x := by
  obtain ⟨q, q1, rfl, q4, q2, q3⟩ := kd_ex (o := o) (P := P) (u := bw o x k) (v := ls o u k) .l .r a
  exact jn_ex ⟨q, q.s1, ⟨true, x, k⟩, [⟨false, true, false, false, true, true, k, k, u, k, k, k⟩], [], x, x, true, true, false, true, false, false, false, true⟩ h (Bool.and_eq_true_iff.1 q1).2
    (by simp [Pw.ok, q1, q2, q3, Ob.ok, Ob.val, ck, Pw.M, Pw.N, Pw.dd, run, mach, Ms.see, rebw]) (by simp) (by simp)
omit hP
/-- the walk, from the end of the list, one word a step; pairs (word, word left) -/
theorem spill {out} : ∀ (q : List (W × W)) {a k}, Pd o X k → (∀ i ∈ q, i.1 = i.2 ∨ ∃ k, Pd o X k ∧ i.1 = bw o i.2 k) → DER a (sn o (lr o (q.map (·.1))) (wk o (lr o (q.map (·.2))) out)) → DER a out
  | [], a, k, p, _, h => by
    obtain ⟨q, q1, rfl, -, q2, q3⟩ := kd_ex (o := o) (P := P) (u := zero o) (v := wk o (zero o) out) .l .r a
    exact rj_ex ⟨q, q.s1, ⟨false, k, k⟩, [], [], out, zero o, true, false, true, false, false, false, false, false⟩ h p.ra (by simp [Pw.ok, lr, q1, q3, Ob.ok, ck, Pw.M, Pw.N, run]) (by simp) (by simp)
  | (y, y') :: l, a, k, p, s, h => by
    obtain ⟨q, q1, rfl, -, q2, q3⟩ := kd_ex (o := o) (P := P) (u := ls o (lr o (l.map (·.1))) y) (v := wk o (ls o (lr o (l.map (·.2))) y') out) .l .r a
    obtain ⟨b, k, p, e⟩ : ∃ b k, Pd o X k ∧ y = rebw o b y' k := (s _ (.head _)).elim (⟨false, k, p, ·⟩) fun ⟨k, p, e⟩ => ⟨true, k, p, e⟩
    exact spill l p (fun i m => s i (.tail _ m)) (rj_ex ⟨q, q.s1, ⟨false, k, k⟩, [], [⟨true, b, true, false, b, b, lr o (l.map (·.1)), y, zero o, k, y', lr o (l.map (·.2))⟩], out, ls o (lr o (l.map (·.2))) y',
      true, false, true, false, false, true, false, false⟩ h p.ra (by
        have q1 : q.ok o P (it o (sn o (lr o (((y, y') :: l).map (·.1))) (wk o (lr o (((y, y') :: l).map (·.2))) out)) q.x) := q1
        simp only [Pw.ok, q1]; cases b <;> simp [q2, q3, e, Ob.ok, Ob.val, ck, Pw.M, Pw.N, run, pace, Ms.see, rebw]) (by simp) (by simp) rfl :)
/-- a list of ANY length: any of its words are paid -/
theorem Der.strip (p : Pd o X k) {q : List (W × W)} (s : ∀ i ∈ q, i.1 = i.2 ∨ ∃ k, Pd o X k ∧ i.1 = bw o i.2 k) (h : DER a (list o (q.map (·.1))).1) : DER a (list o (q.map (·.2))).1 := by
  rw [list_lr, ← map_reverse] at h ⊢
  refine spill q.reverse p (fun i m => s i (mem_reverse.1 m)) ?_
  generalize lr o (q.reverse.map (·.1)) = t, lr o (q.reverse.map (·.2)) = u at h ⊢
  obtain ⟨q, q1, rfl, -, rfl, q3⟩ := kd_ex (o := o) (P := P) (t := t) .refl .refl a
  exact rj_ex ⟨q, q.s1, ⟨false, k, k⟩, [], [], u, u, true, false, false, false, false, true, false, false⟩ h p.ra (by simp [Pw.ok, q1, Ob.ok, ck, Pw.M, Pw.N, run]) (by simp) (by simp)
end LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
#print axioms LedgerRules.RecursiveRows.WideDebts.DebtCompleteness.Der.rider
#print axioms LedgerRules.RecursiveRows.WideDebts.DebtCompleteness.Der.strip
