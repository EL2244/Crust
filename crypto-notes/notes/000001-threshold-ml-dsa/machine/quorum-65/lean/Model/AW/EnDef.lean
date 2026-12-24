import Model.AW.Stmt
import Model.AW.Off
import Model.AW.Data
/-! The relation of step En. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab
abbrev Tb := Table Bytes Y
noncomputable abbrev lz : Step Tb Bytes Y := lazy (univ Y)

/-- On the table τ the program can end with a. -/
def Ran {α : Type} (τ : Tb) (a : α) : Prog Bytes Y α → Prop
  | .ret b => b = a
  | .ask x k => ∃ y, look τ x = some y ∧ Ran τ a (k y)
  | .coin _ k => ∃ b, Ran τ a (k b)
def Ext (τ ρ : Tb) : Prop := ∀ x y, look τ x = some y → look ρ x = some y
/-- A batch that is ready, with the views W on which work runs. -/
structure Cx where
  B : HBat
  m : Nat
  d : Vec
  V : Views
  W : Views
def Cx.bat (c : Cx) : Bat := ⟨pubB c.B.f c.B.H fun _ => 0, c.m, c.d, c.V⟩
def onT (B : HBat) (t : Ix → FP) : HBat := { B with lt := t }
variable {N : Nat} (E : Env) (k : FKey) (n : Nat) (u : Us N) (lt : Lt N)
/-- The state of funS for the state r of funL. -/
def lift (r : StS) : StS := { r with h := { r.h with bats := r.h.bats.mapIdx fun b B => onT B (ltAt lt b) } }
def cx (r : StS) (b : Nat) : Option Cx :=
  (r.h.bats[b]?).bind fun B => (r.rd b).map fun x => ⟨B, x.1, x.2.1, x.2.2, r.full k u B.f b x.1 x.2.1 x.2.2⟩
noncomputable def Cx.data (c : Cx) (I : List Nat) (cs : Ch) : Data :=
  dataOf (c.W.out k c.B) (c.W.key k) I cs (c.W.opens k c.B I cs) (chalIxOf k c.B c.W I cs)
noncomputable def Cx.pick (c : Cx) (sh : Nat → Fq) (M : Bytes) (I : List Nat) : Prog Bytes Y (List (Option (Sig.NP Int × Sig.NP Int))) :=
  (muProg (k.key E sh) M).bind fun μ => pickSeed E (E.xa k.rho) μ (tab 10 fun e => (c.B.d.ex (8192 * phNo I + e) : FP))
    (((nonces I).map fun a m => c.B.w E k a m + c.V.kn a m).zipIdx)
/-- The true text of a string. -/
noncomputable def Cx.txt (c : Cx) (y : Data) (σ : Str) : Bytes :=
  textOf σ.2.2.2 (zShare (c.W.out k c.B σ.2.2.1) (c.W.key k σ.2.2.1) ((nonces σ.2.1).getD (σ.2.2.2 / 2) 0) (y.cs.getD σ.2.2.2 0))
    (partAt (c.V.partySlot c.B σ.2.2.1) (prv c.V c.B.H (ltAt lt σ.1) σ.2.2.1) (phNo σ.2.1) (σ.2.2.2 - 5)
      (bOf (y.L.map (bShare (c.W.out k c.B σ.2.2.1))) (σ.2.2.2 - 5)))
/-- The true values of H at the points of a closed string. -/
noncomputable def pairs (s : SE) (r : StS) (e : Str × List Y) : Tb :=
  match cx k u r e.1.1, look s.dat (e.1.1, e.1.2.1) with
  | some c, some y => (usePts e.1.2.2.2 (s.key lt e.1)).zip (under' (c.txt k lt y e.1) e.2)
  | _, _ => []
structure Rel (τ : Tb) (s : SE) (r : StS) (ρ : Tb) : Prop where
  off : ∀ x, ¬ Lk x → look τ x = look ρ x
  on : On τ (s.shut.flatMap (pairs k u lt s r)) s.tb
  bats : s.bats = r.h.bats.map fun B => pubB B.f B.H fun _ => 0
  rd : ∀ b, s.rd b = (cx k u r b).map (·.bat)
  ok : ∀ b x, r.rd b = some x → x.1 < r.shs.length ∧ ∃ B, r.h.bats[b]? = some B ∧ x.2.2.Ok B
  w : r.shs ≠ [] → r.h.kr.w.isSome
  C : s.C = r.C ∧ s.ns = r.shs.length
  shape : ∀ φ ∈ r.h.phs, Shape φ.I
  new : ∀ b I, (r.h.at b I).bind (·.1.y) = none → look s.dat (b, I) = none
  dat : ∀ b I φ v cs, r.h.at b I = some (φ, v) → φ.y = some cs → ∃ c sh o, cx k u r b = some c ∧ look s.dat (b, I) = some (c.data k I cs) ∧
    r.h.kr.e = some sh ∧ Ran ρ o (c.pick E k sh φ.M I) ∧ (o.mapM id).map flatP = some cs
  shut : ∀ e ∈ s.shut, e.1.2.2.2 < 8 ∧ ∃ c y, cx k u r e.1.1 = some c ∧ look s.dat (e.1.1, e.1.2.1) = some y ∧
    (∀ x ∈ y.L, x.1 < 200) ∧ e.2.length = ((c.txt k lt y e.1).length + 63) / 64
  f1 : ∀ B ∈ r.h.bats, 1 ≤ B.f
/-- The value on the right: g, or 1 at a hit. -/
noncomputable def rv {α : Type} (T : EP N α) (z : StS × Tb) (g : α × StS × Tb → Rat) : Rat := upto lt g (T.via (below E k n u) z)
structure Cont (f : (AS × StS) × Tb → Rat) (g : (AS × SE) × StS × Tb → Rat) : Prop where
  one : ∀ x, f x ≤ 1
  nn : ∀ x, 0 ≤ g x
  le : ∀ a τ s r ρ, Rel E k u lt τ s r ρ → f ((a, lift lt r), τ) ≤ g ((a, s), r, ρ)
def StepAt (q : QS Job) : Prop := ∀ τ s r ρ, Rel E k u lt τ s r ρ → ∀ f g, Cont E k u lt f g →
  ((funS E k n u lt (lift lt r) q).run lz τ).E f ≤ rv E k n u lt (eta s q) (r, ρ) g
/-- A job after the test, once all guards have passed. -/
def LateAt (w : Job) : Prop := ∀ τ s r ρ, Rel E k u lt τ s r ρ → ∀ f g, Cont E k u lt f g → ∀ b c sh i cs, cx k u r b = some c →
  r.h.kr.e = some sh → i ∈ c.B.H → i ∉ r.C c.m → (r.h.at b w.codes).bind (·.1.y) = some cs → Shape w.codes → w.Late →
  look s.dat (b, w.codes) = some (c.data k w.codes cs) →
  ((work E k sh (lift lt r).h b (onT c.B (ltAt lt b)) c.W i w).run lz τ).E (fun x => f ((.a x.1.1, { lift lt r with h := x.1.2 }), x.2)) ≤
    rv E k n u lt (late s c.bat b (c.data k w.codes cs) i w) (r, ρ) g

variable {E k n u lt} {α β : Type} {z : StS × Tb} {g : α × StS × Tb → Rat}
theorem rv_ret (a : α) : rv E k n u lt (.ret a) z g = g (a, z) := rfl
theorem rv_coin (d : Dist β) (f : β → EP N α) : rv E k n u lt (.coin d f) z g = d.E fun b => rv E k n u lt (f b) z g := rfl
theorem rv_down (q) (f : AS → EP N α) : rv E k n u lt (down q f) z g =
    ((funL E k n u z.1 q).run lz z.2).E fun x => rv E k n u lt (f x.1.1) (x.1.2, x.2) g := rfl
theorem rv_spy (h : Lt N → Prop) (m o) (f : Ob2 → EP N α) : rv E k n u lt (spy h m o f) z g = if h lt then 1 else rv E k n u lt (f (o lt)) z g := by
  simp only [rv, spy, via, below, Prog.bind, upto, decide_eq_true_eq]
theorem rv_read (o) (f : List FP → EP N α) : rv E k n u lt (read o f) z g = rv E k n u lt (f (o lt)) z g := by
  rw [read, rv_spy, if_neg id]
theorem rv_bind (T : EP N β) (f : β → EP N α) : rv E k n u lt (T.bind f) z g = rv E k n u lt T z fun x => rv E k n u lt (f x.1) x.2 g := by
  unfold rv
  induction T generalizing z with
  | ret a => rfl
  | ask q c ih => simp only [Prog.bind, via, upto_bind, ih]
  | coin d c ih => simp only [Prog.bind, via, upto, ih]
theorem rv_map (T : EP N β) (f : β → α) : rv E k n u lt (T.map f) z g = rv E k n u lt T z fun x => g (f x.1, x.2) := rv_bind T _
theorem rv_nonneg (h : ∀ x, 0 ≤ g x) (T : EP N α) : 0 ≤ rv E k n u lt T z g := by
  unfold rv
  generalize T.via _ z = P
  induction P with
  | ret a => exact h a
  | ask q c ih => unfold upto; split; decide; exact ih _
  | coin d c ih => exact E_nonneg _ ih
theorem cx_some {r : StS} {b c} : cx k u r b = some c ↔ r.h.bats[b]? = some c.B ∧ r.rd b = some (c.m, c.d, c.V) ∧
    c.W = r.full k u c.B.f b c.m c.d c.V := by
  simp only [cx, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, a, _, b, e⟩ => by subst e; exact ⟨a, b, rfl⟩, fun ⟨a, b, e⟩ => ⟨_, a, _, b, by rw [← e]⟩⟩
theorem Rel.vok {τ s r ρ} (h : Rel E k u lt τ s r ρ) {b c} (e : cx k u r b = some c) : c.V.Ok c.B ∧ c.W.Ok c.B ∧ s.rd b = some c.bat := by
  obtain ⟨a, p, q⟩ := cx_some.1 e
  obtain ⟨-, B, x, y⟩ := h.ok b _ p
  obtain rfl := Option.some.inj (a.symm.trans x)
  exact ⟨y, q ▸ full_ok y .., by rw [h.rd, e]; rfl⟩
/-- Below pv the outputs read no late value, and from pv on they are those of prv. -/
theorem out_lo (V : Views) (B : HBat) (t i) : (∀ m, m < pv → (V.out k (onT B t) i).p m = (V.out k B i).p m) ∧ (V.out k (onT B t) i).q = (V.out k B i).q :=
  ⟨fun _ h => (Fm.out_low k _ V i h).trans (Fm.out_low k B V i h).symm, by simp only [Views.out, Sec.add, onT]⟩
theorem out_hi {r : StS} {b c} (e : cx k u r b = some c) (ok : c.V.Ok c.B) (t i) {m : Nat} (h : pv ≤ m) :
    (c.W.out k (onT c.B t) i).p m = (prv c.V c.B.H t i).p m := by
  have x : xb ≤ m ∧ ¬ m < 2816 := by unfold xb; unfold pv at h; omega
  have z : (mskB c.V).1 m = false := by simp only [mskB]; rw [if_pos x.1, ok.ins.2 m h, _root_.decide_eq_false x.2]; rfl
  have y : (Fm.hidV k (onT c.B t) (r.full k u c.B.f b c.m c.d c.V)).p m = 0 := by
    simp only [Fm.hidV, PB.hidB, newB]
    rw [if_neg x.2, if_neg x.2, if_pos x.1, if_neg fun q => by have q : c.V.ins m = true := q; rw [ok.ins.2 m h] at q; cases q]
  rw [(cx_some.1 e).2.2, Fm.out_eq, y, Fm.drop0]
  simp only [StS.full, Fam.vis, famB, Sec.add, zeroAt, z, prv]
  exact congrArg (· + _) (Fm.add0 _)
theorem pairs_hit {s r e x} (h : x ∈ (pairs k u lt s r e).map (·.1)) : Hit s lt x e.1 := by
  unfold pairs at h; split at h
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 h; exact (List.of_mem_zip m).1
  · cases h
theorem not_shut {s : SE} {r x} (h : ¬ ∃ e ∈ s.shut, Hit s lt x e.1) : x ∉ (s.shut.flatMap (pairs k u lt s r)).map (·.1) := fun m => by
  rw [List.map_flatMap] at m
  obtain ⟨e, a, b⟩ := List.mem_flatMap.1 m
  exact h ⟨e, a, pairs_hit b⟩
theorem own_le {τ s r ρ} (h : Rel E k u lt τ s r ρ) {x} (l : Lk x) (F : Y × Tb → Rat) (G : (Y × SE) × StS × Tb → Rat) (one : ∀ a, F a ≤ 1)
    (e : ∀ y τ' tb, Rel E k u lt τ' { s with tb := tb } r ρ → F (y, τ') ≤ G ((y, { s with tb := tb }), r, ρ)) :
    (lz τ x).E F ≤ rv E k n u lt (own s x) (r, ρ) G := by
  rw [own, rv_spy]; split
  · exact E_le_const _ (by decide) fun a _ => one a
  · next c =>
    rw [rv_coin]
    exact h.on.ask l (not_shut c) _ _ fun y τ' tb a b => e y τ' tb
      ⟨fun z q => (b z q).trans (h.off z q), a, h.bats, h.rd, h.ok, h.w, h.C, h.shape, h.new, h.dat, h.shut, h.f1⟩

end E2E.AW.En
