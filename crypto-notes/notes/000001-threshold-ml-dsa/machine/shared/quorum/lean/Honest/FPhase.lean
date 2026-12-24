import Honest.FPh1
import Honest.FPh2
import Honest.FChalIx
/-! An honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- The states y1, y0, y2, y3 between the calls. -/
theorem drive_steps {σ : Type} (o : Ops) (R : Par) (rs : RS) (q : Req) (act : σ → Entry → Bytes → Bytes → σ × Bytes) (x : Place → σ) :
    ∃ y1 y0 y2 y3 : Place → σ, let s := drive o R rs q act x
      (∀ i, (y1 i, s.1.m1 i) = if i ∈ q.X1 then act (x i) (if i ∈ inMask q.ms 16 then .begin else .assist) (q.ms ++ q.I.flatMap (le 2)) q.M else (x i, [])) ∧
      (∀ i, (y0 i, s.1.m0 i) = if i ∈ q.X2 ∧ ¬ q.Whole R then act (y1 i) .phase (unsealIn R q s.1.m1 i) [] else (y1 i, [])) ∧
      (∀ i, (y2 i, s.1.m2 i) = if i ∈ q.X2 then act (y0 i) .phase (reply1 o R rs q s.1.m1 s.1.m0 i) [] else (y0 i, [])) ∧
      (∀ i, (y3 i, s.1.m3 i) = if i ∈ q.X3 then act (y2 i) .phase (reply2 R q s.1.m2 i) [] else (y2 i, [])) ∧
      ∀ i, (s.2 i, s.1.m4 i) = if i ∈ q.X3 then act (y3 i) .free (freeIn o R q s.1.m3 i) [] else (y3 i, []) := by
  let on := fun (c : Prop) (y : σ) (e : Entry) (inp msg : Bytes) => if c then act y e inp msg else (y, [])
  have cv : ∀ (c : Prop) [Decidable c] y e inp msg, ((on c y e inp msg).1, (on c y e inp msg).2) = if c then act y e inp msg else (y, []) :=
    fun c _ y e inp msg => by
      by_cases z : c
      · simp only [on, if_pos z]
      · simp only [on, if_neg z]
  let r1 := fun i => on (i ∈ q.X1) (x i) (if i ∈ inMask q.ms 16 then .begin else .assist) (q.ms ++ q.I.flatMap (le 2)) q.M
  let r0 := fun i => on (i ∈ q.X2 ∧ ¬ q.Whole R) (r1 i).1 .phase (unsealIn R q (fun j => (r1 j).2) i) []
  let r2 := fun i => on (i ∈ q.X2) (r0 i).1 .phase (reply1 o R rs q (fun j => (r1 j).2) (fun j => (r0 j).2) i) []
  let r3 := fun i => on (i ∈ q.X3) (r2 i).1 .phase (reply2 R q (fun j => (r2 j).2) i) []
  exact ⟨fun i => (r1 i).1, fun i => (r0 i).1, fun i => (r2 i).1, fun i => (r3 i).1, fun i => cv .., fun i => cv .., fun i => cv .., fun i => cv ..,
    fun i => cv ..⟩

theorem out_nil : outOf (.msg {} [] []) = [] := by
  have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have b : body Vec.nil = [] := rfl
  show body .nil ++ body .nil ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] ++ [] = _
  rw [z]; simp only [b, List.append_nil]

attribute [local irreducible] drive call in
theorem phase_ok : Phase := by
  intro o U hd k x d a rs wh P q h hq
  obtain ⟨y1, y0, y2, y3, D⟩ := drive_steps o (U.par hd) rs q (fun Q e inp msg => ((call o U Q e inp msg).2.1, outOf (call o U Q e inp msg).1)) P
  unfold phase
  generalize drive o (U.par hd) rs q _ P = s at D ⊢
  obtain ⟨m, P'⟩ := s
  obtain ⟨d1, d0, d2, d3, d4⟩ := D
  dsimp only at d1 d0 d2 d3 d4 ⊢
  obtain ⟨-, -, -, s32, s21, -⟩ := hq.form
  have a1 : ∀ i ∈ q.X1, y1 i = stAt o U rs q (P i) (ph0 o k rs q) ∧ m.m1 i = outOf (ans1 o U rs q (P i)) := fun i hi => by
    have e := d1 i
    rw [if_pos hi, ph_begin h hq hi] at e
    exact Prod.mk.inj e
  have m1 := fun i hi => (a1 i hi).2
  have a0 : ∀ i ∈ q.X1, y0 i = stAt o U rs q (P i) (ph0 o k rs q) ∧ (i ∈ q.X2 ∧ ¬ q.Whole (U.par hd) → (m.m0 i).drop 16 = sk1 o U rs q (P i)) := fun i hi => by
    have e := d0 i
    by_cases c : i ∈ q.X2 ∧ ¬ q.Whole (U.par hd)
    · rw [if_pos c, (a1 i hi).1] at e
      have u := ph_unseal h hq m1 hi
      exact ⟨(Prod.mk.inj e).1.trans u.1, fun _ => by rw [(Prod.mk.inj e).2]; exact u.2⟩
    · rw [if_neg c] at e
      exact ⟨(Prod.mk.inj e).1.trans (a1 i hi).1, fun z => absurd z c⟩
  have n2 : ∀ i, i ∉ q.X2 → y2 i = y0 i ∧ m.m2 i = [] := fun i hi => by have e := d2 i; rw [if_neg hi] at e; exact Prod.mk.inj e
  have n3 : ∀ i, i ∉ q.X3 → P' i = y2 i := fun i hi => by
    have e := d3 i; have e' := d4 i
    rw [if_neg hi] at e e'
    exact (Prod.mk.inj e').1.trans (Prod.mk.inj e).1
  have n1 : ∀ i, i ∉ q.X1 → P' i = P i := fun i hi => by
    have e := d1 i; have e' := d0 i
    rw [if_neg hi] at e
    rw [if_neg fun z => hi (s21 z.1)] at e'
    rw [n3 i fun z => hi (s21 (s32 z)), (n2 i fun z => hi (s21 z)).1, (Prod.mk.inj e').1, (Prod.mk.inj e).1]
  have fin : ∀ sel : Option Nat, (∀ i ∈ q.X1, ∃ φ : RPhase, φ.I = q.I ∧ ((sel = none ∨ i ∉ q.X3) ∧ P' i = stAt o U rs q (P i) φ ∨
      ∃ g, sel = some g ∧ i ∈ q.X3 ∧ P' i = { stAt o U rs q (P i) φ with
        unused := returns ((P i).phases.flatMap (·.I) ++ q.I) ((P i).unused.filter (· ∉ q.I)) q.I g })) →
      Ready o U hd k x d a rs wh P' ∧ Spends q sel P P' := fun sel e => by
    refine ⟨h.next hq fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ q.X1
      · rw [if_neg fun z => z hi]
        obtain ⟨φ, e1, ⟨-, e2⟩ | ⟨g, -, -, e2⟩⟩ := e i hi
        · exact ⟨φ, _, e1, e2, .inl rfl⟩
        · exact ⟨φ, _, e1, e2, .inr ⟨g, rfl⟩⟩
      · rw [if_pos hi]; exact n1 i hi
    · dsimp only
      by_cases hi : i ∈ q.X1
      · rw [if_neg fun z => z hi]
        obtain ⟨φ, -, ⟨c, e2⟩ | ⟨g, rfl, c, e2⟩⟩ := e i hi
        · rw [e2]
          cases sel with
          | none => rfl
          | some g => exact (if_neg (c.resolve_left nofun)).symm
        · rw [e2]; exact (if_pos c).symm
      · rw [if_pos hi]; exact n1 i hi
  obtain ⟨eψ, f1⟩ := ph_first h hq m1 fun c i hi => (a0 i (s21 hi)).2 ⟨hi, c⟩
  have eψ : psiOf o (U.par hd) rs q m = tab 10 fun e => (d.ex (8192 * phNo q.I + e) : FP) := eψ
  rw [← eψ] at f1
  unfold Ends
  dsimp only at f1 ⊢
  revert f1
  cases e : evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par hd) rs.cs wh (evalH o.H (muProg k q.M)) (psiOf o (U.par hd) rs q m) q.I) with
  | none =>
    intro f1
    have a2 : ∀ i ∈ q.X1, y2 i = stAt o U rs q (P i) (ph0 o k rs q) ∧ m.m2 i = [] := fun i hi => by
      by_cases c : i ∈ q.X2
      · have e := d2 i
        rw [if_pos c, (a0 i hi).1, f1 i c] at e
        exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2.trans out_nil⟩
      · exact ⟨(n2 i c).1.trans (a0 i hi).1, (n2 i c).2⟩
    have r := fin none fun i hi => by
      by_cases c : i ∈ q.X3
      · obtain ⟨u1, φ, u2, u3⟩ := ph_idle h hq hi m.m2 m.m3
        have e := d3 i; have e' := d4 i
        rw [if_pos c, (a2 i hi).1] at e
        rw [if_pos c, (Prod.mk.inj e).1.trans u1] at e'
        exact ⟨φ, u2, .inl ⟨.inl rfl, (Prod.mk.inj e').1.trans u3⟩⟩
      · exact ⟨_, rfl, .inl ⟨.inl rfl, (n3 i c).trans (a2 i hi).1⟩⟩
    refine ⟨r.1, eψ, fun i => ?_, r.2⟩
    by_cases c : i ∈ q.X2
    · exact (a2 i (s21 c)).2
    · exact (n2 i c).2
  | some L =>
    intro ⟨th, f1⟩
    obtain ⟨hL, pk⟩ := picks_facts o k q.M (U.par hd) rs wh _ q.I e
    have a2 : ∀ i ∈ q.X2, y2 i = stAt o U rs q (P i) (ph2 o (U.par hd) k rs q L th (P i)) ∧ m.m2 i = outOf (ans2 o U (U.par hd) rs q L th (P i)) :=
      fun i hi => by
        have e := d2 i
        rw [if_pos hi, (a0 i (s21 hi)).1, f1 i hi] at e
        exact Prod.mk.inj e
    have a3 : ∀ i ∈ q.X3, y3 i = stAt o U rs q (P i) (ph3 o (U.par hd) k rs q L th (P i)) ∧ m.m3 i = outOf (ans3 o (U.par hd) x d rs q L (P i)) :=
      fun i hi => by
        have e := d3 i
        rw [if_pos hi, (a2 i (s32 hi)).1, ph_second h hq hL (fun j hj => (a2 j hj).2) (s32 hi)] at e
        exact Prod.mk.inj e
    have m3 := fun i hi => (a3 i hi).2
    obtain ⟨gs, ks⟩ := chalIx_sel h hq hL m3
    have er : withKits q.I ((U.par hd).kits rs.cs q.I) L = rows (U.par hd) rs q.I L := rfl
    have a4 : ∀ g, selected x d (rows (U.par hd) rs q.I L) = some g → ∀ i ∈ q.X3,
        P' i = { stAt o U rs q (P i) { ph3 o (U.par hd) k rs q L th (P i) with over := true } with
          unused := returns ((P i).phases.flatMap (·.I) ++ q.I) ((P i).unused.filter (· ∉ q.I)) q.I g } ∧
        (q.bit = true → m.m4 i = shutOf o q (P i) (.encResp g (L.getD g 0))) := fun g es i hi => by
      have fi : freeIn o (U.par hd) q m.m3 i = phNo q.I :: g :: q.bit.toNat :: encP (keyOf (P i).out (phNo q.I) g) := by
        unfold freeIn; rw [gs.trans es]; dsimp only; rw [(ks g es).2 i hi]
      have e := d4 i
      rw [if_pos hi, (a3 i hi).1, fi] at e
      have u := (ph_free (L := L) (th := th) h hq (s21 (s32 hi))).2 g (by have := (ks g es).1; omega)
      exact ⟨(Prod.mk.inj e).1.trans u.1, fun b => (Prod.mk.inj e).2.trans (u.2 b)⟩
    have r := fin (selected x d (rows (U.par hd) rs q.I L)) fun i hi => by
      by_cases c : i ∈ q.X3
      · cases es : selected x d (rows (U.par hd) rs q.I L) with
        | none =>
          have fi : freeIn o (U.par hd) q m.m3 i = phNo q.I :: 6 :: 0 :: encP (List.replicate 10 0) := by unfold freeIn; rw [gs.trans es]
          have e := d4 i
          rw [if_pos c, (a3 i c).1, fi] at e
          exact ⟨_, rfl, .inl ⟨.inl rfl, (Prod.mk.inj e).1.trans (ph_free (L := L) (th := th) h hq hi).1⟩⟩
        | some g => exact ⟨_, rfl, .inr ⟨g, rfl, c, (a4 g es i c).1⟩⟩
      · by_cases c' : i ∈ q.X2
        · exact ⟨_, rfl, .inl ⟨.inr c, (n3 i c).trans (a2 i c').1⟩⟩
        · exact ⟨_, rfl, .inl ⟨.inr c, (n3 i c).trans ((n2 i c').1.trans (a0 i hi).1)⟩⟩
    dsimp only
    rw [er]
    refine ⟨r.1, eψ, gs, r.2, fun g es => ?_⟩
    have n1 := (ks g es).1
    have rv := fun n hn => resp_val h hq hL m3 es (fun b i hi => (a4 g es i hi).2 b) (n := n) hn
    have e32 : (nonces q.I).getD (g / 2) 0 < 32 := PB.Alg.getD_lt (fun y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by omega)) (by omega) _
    refine ⟨(ks g es).2, (pk g n1).1, (pk g n1).2, rv, fun i hi => ?_, trivial⟩
    rw [h.key.2.2.1]
    exact resp_eq _ x _ _ _ _ _ rv (fun m hm => h.commit _ m e32 hm) hi
end
end Threshold.Moulin.Hon
