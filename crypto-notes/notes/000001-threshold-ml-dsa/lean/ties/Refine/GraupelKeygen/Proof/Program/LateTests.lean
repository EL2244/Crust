import Refine.GraupelKeygen.Proof.Program.Rows
import Refine.GraupelKeygen.Proof.Program.Gadgets
import Refine.GraupelKeygen.Proof.Program.Points
/-! # The two tests: their values and their masks -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {h c c' d n k : ℕ} {u : program.Wires} {X : ℕ → Val}
  {kt : graupel_keygen.program.Tests}

theorem go (l : Later R p p') (s : St R p' (ls ++ ms) h c') (hc : c' ≤ c + d) : Go R p p' ls ms h c d := ⟨l, s.weaken hc⟩
theorem go0 (l : Later R p p') (s : St R p' ls h c') (hc : c' ≤ c + d) : Go R p p' ls [] h c d :=
  ⟨l, by rw [List.append_nil]; exact s.weaken hc⟩
theorem snoc {α : Type} [Inhabited α] {l : List α} {w : α} {P : ℕ → α → Prop} (hl : l.length = k) (old : ∀ i < k, P i l[i]!)
    (new : P k w) : ∀ i < k + 1, P i (l ++ [w])[i]! := fun i hi => by
  by_cases e : i = k
  · subst e; rwa [show (l ++ [w])[i]! = w by rw [← hl]; simp]
  · rw [prefix_get (List.prefix_append l [w]) (by omega)]; exact old i (by omega)
theorem all_rdy (w : p.waiting.val = []) (ws : program.Wires) : Rdys p ws := fun _ _ => rdy_of_none w _
/-- The list holds n wires, which denote X and do not wait. -/
def Wired (R : Prog.Run) (p : program.Program) (l : List U32) (n : ℕ) (X : ℕ → Val) : Prop :=
  l.length = n ∧ ∀ i < n, Is R p l[i]! (X i) ∧ Rdy p l[i]!.val
theorem Wired.mono {l} (a : Wired R p l n X) (e : Later R p p') : Wired R p' l n X :=
  ⟨a.1, fun i hi => ⟨(a.2 i hi).1.mono e, e.rdy _ (a.2 i hi).1.1 (a.2 i hi).2⟩⟩
/-- The same for terms with the factors x. -/
def Terms (R : Prog.Run) (p : program.Program) (l : List program.Term) (n : ℕ) (x : ℕ → Fp) (X : ℕ → Val) : Prop :=
  l.length = n ∧ ∀ i < n, Word l[i]!.factor (x i) ∧ Is R p l[i]!.wire (X i) ∧ Rdy p l[i]!.wire.val
theorem two_first : ∀ (b : Fin 6 → Bool) (f s : Fin 7), (∀ i : Fin 6, i.val = f.val → b i) → (∀ i : Fin 6, i.val < f.val → ¬ b i) →
    (∀ i : Fin 6, i.val = s.val → f < s ∧ b i) → (∀ i : Fin 6, f.val < i.val → i.val < s.val → ¬ b i) →
    if s = 6 then ((List.range 6).filter fun c => b (.ofNat 6 c)).length < 2 else
      2 ≤ ((List.range 6).filter fun c => b (.ofNat 6 c)).length ∧ ((List.range 6).filter fun c => b (.ofNat 6 c)).getD 0 0 = f.val ∧
      ((List.range 6).filter fun c => b (.ofNat 6 c)).getD 1 0 = s.val := by
  decide +kernel
theorem goods_eq (V) : goods V = (List.range 6).filter fun c => (fun x : Fin 6 => decide (told V .good x.val = 1)) (.ofNat 6 c) :=
  List.filter_congr fun c hc => by simp [Nat.mod_eq_of_lt (List.mem_range.1 hc)]

variable [graupel_keygen.Ext]
theorem six : graupel_keygen.program.CANDIDATES.val = 6 := by unfold graupel_keygen.program.CANDIDATES; rfl
theorem cand_bits : graupel_keygen.program.CANDIDATE_BITS.val = 44 := by unfold graupel_keygen.program.CANDIDATE_BITS; rfl
theorem main_val : graupel_keygen.draws.places.MAIN.val = 61440 := by unfold graupel_keygen.draws.places.MAIN; rfl
theorem gamma_val : graupel_keygen.draws.places.GAMMA.val = 128 := by unfold graupel_keygen.draws.places.GAMMA; rfl
theorem v_at (g : Formed R p) (a : Has R p u n X) (rdy : Rdys p u) {i : Usize} (hi : i.val < n) :
    p.at u i ⦃ w => Is R p w (X i) ∧ Rdy p w.val ⦄ :=
  spec_mono (at_spec g a.valid (a.len ▸ hi)) fun w ⟨e, lt⟩ => ⟨⟨lt, e ▸ a.den i hi⟩, e ▸ rdy i (a.len ▸ hi)⟩
variable (s : St R p ls h c)
include s
theorem v_list {l : Slice U32} (w : Wired R p l.val n X) (hc : c + (n + 1) < 2 ^ 31) :
    p.list l ⦃ y => Go R p y.2 ls [] h c (n + 1) ∧ Has R y.2 y.1 n X ∧ Rdys y.2 y.1 ⦄ :=
  spec_mono (list_at s.good w.1 (a := fun i => l.val[i]!.val) (fun _ _ => rfl) (fun i hi => (w.2 i hi).1.1) (s.room hc))
    fun y ⟨q, b⟩ => ⟨s.quiet q.quiet, b.has fun i hi => ((w.2 i hi).1.mono q.later).2, fun i hi => by
      rw [b.len] at hi; rw [b.wire i hi]; exact q.later.rdy _ (w.2 i hi).1.1 (w.2 i hi).2⟩
theorem v_sum {l : Slice program.Term} {x} (w : Terms R p l.val n x X) (hc : c + (n + 2) < 2 ^ 31) :
    p.sum l ⦃ y => Go R p y.2 ls [] h c (n + 2) ∧ Is R y.2 y.1 (∑ i ∈ range n, x i • X i) ∧ Rdy y.2 y.1.val ⦄ :=
  spec_mono (sum_spec s.good w.1 (fun i hi => ⟨(w.2 i hi).1, (w.2 i hi).2.1⟩) (s.room hc))
    fun y ⟨q, b, _, r⟩ => ⟨s.quiet q, b, r fun i hi => (w.2 i hi).2.2⟩

theorem tested_spec {y : graupel_keygen.program.Secrets} (w : p.waiting.val = []) (ha : Has R p y.a 128 (gram R.vals))
    (hs : Has R p y.a_squares 127 (square R.vals .squares)) (hn : Has R p y.norm_squares 61440 (square R.vals .norm))
    (hc : c + 2 ^ 17 < 2 ^ 31) :
    y.tested p ⦃ z => Go R p z.2 ls [] h c (2 ^ 17) ∧ Has R z.2 z.1 2 (tested R.vals) ∧ Rdys z.2 z.1 ⦄ := by
  unfold graupel_keygen.program.Secrets.tested graupel_keygen.program.Secrets.tested_loop0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec program.Term) => Terms R p v.val k (fun _ => 1) (square R.vals .norm))
    (fun z => z.1 = y ∧ Terms R p z.2.val 61440 (fun _ => 1) (square R.vals .norm)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' v hi e hv
    rw [main_val] at hi
    simp only [graupel_keygen.program.Secrets.tested_loop0.body, e, bind_tc_ok]
    refine spec_bind (v_at s.good.toFormed hn (all_rdy w _) hi) fun x hx => ?_
    simp only [program.Wire.times, bind_tc_ok]
    have lv := hv.1
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl, by simp [ev, lv],
      ev ▸ snoc (P := fun i (t : program.Term) => Word t.factor (1 : Fp) ∧ Is R p t.wire (square R.vals .norm i) ∧ Rdy p t.wire.val)
        lv hv.2 ⟨fp_one, hx⟩⟩
  · rintro it it' v e hv
    simp only [graupel_keygen.program.Secrets.tested_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, main_val ▸ hv⟩
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  refine spec_bind (v_sum s (l := v.deref) (by simpa using hv) (by omega)) ?_
  rintro ⟨nm, p1⟩ ⟨g1, h1, r1⟩
  have rd {u n X} (a : Has R p u n X) : Rdys p1 u := (all_rdy w u).mono a.valid g1.later
  refine spec_bind (v_at g1.st0.good.toFormed (ha.mono g1.later) (rd ha) (i := 0#usize) (by simp)) fun x hx => ?_
  refine spec_bind (fp_from_i64 _) fun f hf => ?_
  have hf : Word f (171500 : Fp) := by unfold graupel_keygen.program.FIRST_WEIGHT at hf; simpa using hf
  simp only [program.Wire.times, bind_tc_ok]
  step as ⟨sl, hsl⟩
  refine spec_bind (Usize.sub_spec (by simp [gamma_val])) fun e he => ?_
  have he : e.val = 127 := by have := he.1; simp [gamma_val] at this; omega
  let xs (j : ℕ) : Fp := if j = 0 then 171500 else 1
  let Xs (j : ℕ) : Val := if j = 0 then gram R.vals 0 else square R.vals .squares (j - 1)
  unfold graupel_keygen.program.Secrets.tested_loop1
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec program.Term) => Terms R p1 v.val (k + 1) xs Xs)
    (fun z => Terms R p1 z.val 128 xs Xs) _ _ _ (by simp) ⟨by rw [hsl]; rfl, fun j hj => ?_⟩ ?_ ?_) ?_
  · obtain rfl : j = 0 := by simpa using hj
    simpa [hsl, xs, Xs] using ⟨hf, hx⟩
  · rintro i it it' v hi e hv
    rw [he] at hi
    simp only [graupel_keygen.program.Secrets.tested_loop1.body, e, bind_tc_ok]
    refine spec_bind (v_at g1.st0.good.toFormed (hs.mono g1.later) (rd hs) hi) fun x hx => ?_
    simp only [program.Wire.times, bind_tc_ok]
    have lv := hv.1
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' ev => spec.ret ⟨_, rfl, by simp [ev, lv],
      ev ▸ snoc (P := fun i (t : program.Term) => Word t.factor (xs i) ∧ Is R p1 t.wire (Xs i) ∧ Rdy p1 t.wire.val)
        lv hv.2 ⟨fp_one, hx⟩⟩
  · rintro it it' v e hv
    simp only [graupel_keygen.program.Secrets.tested_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rw [he] at hv; exact hv⟩
  intro v2 hv2
  refine spec_bind (v_sum g1.st0 (l := v2.deref) (by simpa using hv2) (by omega)) ?_
  rintro ⟨ky, p2⟩ ⟨g2, h2, r2⟩
  step as ⟨s2, hs2⟩
  refine spec_mono (v_list g2.st0 (n := 2) (X := tested R.vals) ⟨by simp [hs2], fun j hj => ?_⟩ (by omega))
    fun z ⟨g3, m, r⟩ => ⟨go0 ((g1.later.trans g2.later).trans g3.later) g3.st0 (by omega), m, r⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have e0 : s2.val[0]! = nm := by simp [hs2]
    rw [e0, tested, if_pos rfl]
    simp only [one_smul] at h1
    exact ⟨h1.mono g2.later, g2.later.rdy _ h1.1 r1⟩
  · have e1 : s2.val[1]! = ky := by simp [hs2]
    rw [e1, tested, if_neg one_ne_zero]
    rw [show 128 = 127 + 1 from rfl, sum_range_succ', add_comm] at h2
    simp only [xs, Xs, Nat.add_one_ne_zero, if_false, if_true, one_smul, Nat.add_sub_cancel] at h2
    exact ⟨h2, r2⟩
end Refine.GraupelKeygen.Program.Late
