import Model.AM.PDefs
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open E2E.PP
attribute [local irreducible] Par.task Task.M1 Task.M2 Task.M Real.at'

variable {R : Par} {c0 : List Common}
theorem xAt_eq (R : Par) (v : Nat) {m : Nat} (hm : m < 2816) :
    R.xAt (2816 * v + m) = R.task.un (R.task.crd v m).1 (R.task.crd v m).2 := by
  rw [Par.xAt, show (2816 * v + m) / 2816 = v by omega, show (2816 * v + m) % 2816 = m by omega]
theorem aud_lt {u : Nat} (hu : u ∈ (R.pDraw c0).1) : u < R.task.Kc := by
  unfold Par.pDraw at hu
  split at hu
  · split at hu
    · rename_i hd; exact hd.2.2.1 u hu
    · cases hu
  · cases hu
inductive Src (R : Par) (c0 : List Common) (y n : Nat) : Prop
  | s (h : y < 2816) (e : n = oS R.task + y)
  | x (a m : Nat) (ey : y = 2816 + 3710 * a + m) (c : a < R.K) (h : m < 2816) (e : n = R.xAt (2816 * R.live c0 a + m))
  | u (a m : Nat) (ey : y = 2816 + 3710 * a + m) (c : a < R.K) (h : 2816 ≤ m) (h' : m < 3464)
      (e : n = oU R.task + (648 * a + (m - 2816)))
  | k (a m t : Nat) (ey : y = 2816 + 3710 * a + m) (c : R.candP c0 a = some t) (h : 3464 ≤ m) (h' : m < 3710)
      (e : n = R.task.un (R.task.n11 (2 * R.task.G + 123 * t + (m - 3464))) (a % R.kap))
  | v (c : R.inX y) (e : n = oX R.task + R.xNo y)
theorem src_cases {y n : Nat} (e : srcP R c0 y = some n) : Src R c0 y n := by
  unfold srcP at e
  simp only [] at e
  have l := Nat.mod_lt (y - 2816) (show 0 < 3710 by omega)
  split at e
  · exact .s ‹_› (Option.some.inj e).symm
  split at e
  · split at e
    · exact .v ‹_› (Option.some.inj e).symm
    · cases e
  split at e
  · split at e
    · cases e
    · split at e
      · exact .x _ _ (by omega) (by omega) ‹_› (Option.some.inj e).symm
      · exact .u _ _ (by omega) (by omega) (by omega) ‹_› (Option.some.inj e).symm
  · obtain ⟨t, c, e⟩ := Option.map_eq_some_iff.1 e
    exact .k _ _ t (by omega) c (by omega) l e.symm
theorem cand_val {a t : Nat} (c : R.candP c0 a = some t) : a < 80 ∧ t = 2 * (a / R.kap) := by
  unfold Par.candP Par.T nKit at c
  simp only [] at c
  split at c
  · rename_i z; exact ⟨z.1, (Option.some.inj c).symm⟩
  · cases c

variable (h : R.Ok) (k : R.pk)
include h k
theorem kept_facts {a t m : Nat} (c : R.candP c0 a = some t) (h1 : 3464 ≤ m) (h2 : m < 3710) :
    a % R.kap < R.task.κ ∧ 11 * R.task.c * R.task.Kc ≤ R.task.n11 (2 * R.task.G + 123 * t + (m - 3464)) ∧
      R.task.un (R.task.n11 (2 * R.task.G + 123 * t + (m - 3464))) (a % R.kap) < oS R.task := by
  have κ := (task_eq h k).2.2.1
  have a2 := candP_some h k c
  have g : a % R.kap < R.task.κ := κ ▸ Nat.mod_lt _ R.task.κ_pos
  exact ⟨g, by unfold Task.n11; omega, R.task.un_lt (Layout.n11_lt' (by omega) (by omega)) g⟩
theorem x_ne_k {v m a t m' : Nat} (hv : v < R.task.Kc) (hm : m < 2816) (c : R.candP c0 a = some t) (h1 : 3464 ≤ m') (h2 : m' < 3710) :
    R.xAt (2816 * v + m) ≠ R.task.un (R.task.n11 (2 * R.task.G + 123 * t + (m' - 3464))) (a % R.kap) := fun e => by
  have f := kept_facts h k c h1 h2
  rw [xAt_eq R v hm] at e
  have := (R.task.un_inj (R.task.crd_slot_lt v m) f.1 e).2
  have := R.task.crd_lt hv hm
  omega
theorem x_lt {a m : Nat} (c : a < R.K) (hm : m < 2816) : R.xAt (2816 * R.live c0 a + m) < oS R.task :=
  B.xAt_lt R (by have := (live_ok R c0).1.lt a ((K_eq h k).1 ▸ c); omega)
theorem v_lt {y : Nat} (c : R.inX y) : oX R.task + R.xNo y < oE R.task := by
  have := PE.xNo_lt c
  rw [← (K_eq h k).1, ← (task_eq h k).2.2.2.2] at this
  have eE : oE R.task = oX R.task + nExt R.task.K R.task.w := rfl
  omega
theorem Src.lt {y n : Nat} (s : Src R c0 y n) : n < oE R.task ∧ y < pv := by
  have o := Layout.oS_lt (T := R.task)
  have K := (K_eq h k).1
  have K' := (h.K_ok k.1).1
  have eU : oU R.task = oS R.task + 2816 := rfl
  have eE : oE R.task = oU R.task + 648 * R.task.K + nExt R.task.K R.task.w := rfl
  unfold pv
  cases s with
  | s a e => omega
  | x a m ey c hm e => have := x_lt (c0 := c0) h k c hm; omega
  | u a m ey c h1 h2 e => omega
  | k a m t ey c h1 h2 e => have a1 := (cand_val c).1; have := (kept_facts h k c h1 h2).2.2; omega
  | v c e => have := v_lt h k c; have := PE.inX_lt c; unfold xb at this; omega
theorem Src.inj {y y' n : Nat} (s : Src R c0 y n) (s' : Src R c0 y' n) : y = y' := by
  have o := Layout.oS_lt (T := R.task)
  have K := (K_eq h k).1
  have eU : oU R.task = oS R.task + 2816 := rfl
  have eX : oX R.task = oU R.task + 648 * R.task.K := rfl
  have lv := (live_ok R c0).1
  have xl := fun {a m} => x_lt (c0 := c0) (a := a) (m := m) h k
  cases s with
  | s a e => cases s' with
    | s a' e' => omega
    | x a' m' ey' c' hm' e' => have := xl c' hm'; omega
    | u a' m' ey' c' h1' h2' e' => omega
    | k a' m' t' ey' c' h1' h2' e' => have := (kept_facts h k c' h1' h2').2.2; omega
    | v c' e' => omega
  | x a m ey c hm e => cases s' with
    | s a' e' => have := xl c hm; omega
    | x a' m' ey' c' hm' e' =>
      have z := e.symm.trans e'
      rw [xAt_eq R _ hm, xAt_eq R _ hm'] at z
      have w := R.task.xhat_inj hm hm' z
      have := lv.inj _ _ (K ▸ c) (K ▸ c') w.1
      omega
    | u a' m' ey' c' h1' h2' e' => have := xl c hm; omega
    | k a' m' t' ey' c' h1' h2' e' => exact absurd (e.symm.trans e') (x_ne_k h k (lv.lt _ (K ▸ c)) hm c' h1' h2')
    | v c' e' => have := xl c hm; omega
  | u a m ey c h1 h2 e => cases s' with
    | s a' e' => omega
    | x a' m' ey' c' hm' e' => have := xl c' hm'; omega
    | u a' m' ey' c' h1' h2' e' => omega
    | k a' m' t' ey' c' h1' h2' e' => have := (kept_facts h k c' h1' h2').2.2; omega
    | v c' e' => omega
  | k a m t ey c h1 h2 e => cases s' with
    | s a' e' => have := (kept_facts h k c h1 h2).2.2; omega
    | x a' m' ey' c' hm' e' => exact absurd (e'.symm.trans e) (x_ne_k h k (lv.lt _ (K ▸ c')) hm' c h1 h2)
    | u a' m' ey' c' h1' h2' e' => have := (kept_facts h k c h1 h2).2.2; omega
    | k a' m' t' ey' c' h1' h2' e' =>
      have w := R.task.un_inj (kept_facts h k c h1 h2).1 (kept_facts h k c' h1' h2').1 (e.symm.trans e')
      have w2 := w.2
      unfold Task.n11 at w2
      have d := (cand_val c).2
      have d' := (cand_val c').2
      have q := Nat.div_add_mod a R.kap
      have q' := Nat.div_add_mod a' R.kap
      have tt : a / R.kap = a' / R.kap := by omega
      rw [tt, w.1] at q
      omega
    | v c' e' => have := (kept_facts h k c h1 h2).2.2; omega
  | v c e => cases s' with
    | s a' e' => omega
    | x a' m' ey' c' hm' e' => have := xl c' hm'; omega
    | u a' m' ey' c' h1' h2' e' => omega
    | k a' m' t' ey' c' h1' h2' e' => have := (kept_facts h k c' h1' h2').2.2; omega
    | v c' e' => exact PE.xNo_inj c c' (by omega)

variable (Δ : Sec)
theorem lowW_src {y n : Nat} (e : srcP R c0 y = some n) : lowW R c0 Δ n = Δ.p y := by
  unfold lowW
  rw [lsum_single List.nodup_range (List.mem_range.2 ((src_cases e).lt h k).2)
    fun z _ hz => if_neg fun e' => hz ((src_cases e').inj h k (src_cases e)), if_pos e]
theorem lowW_high {n : Nat} (hn : oE R.task ≤ n) : lowW R c0 Δ n = 0 :=
  lsum_eq_zero fun _ _ => if_neg fun e => by have := ((src_cases e).lt h k).1; omega
theorem lowW_aud {u m : Nat} (hu : u ∈ (R.pDraw c0).1) (hm : m < 2816) : lowW R c0 Δ (R.xAt (2816 * u + m)) = 0 :=
  lsum_eq_zero fun _ _ => if_neg fun e => by
    have l := aud_lt hu
    have xl := B.xAt_lt R (n := 2816 * u + m) (by omega)
    have eU : oU R.task = oS R.task + 2816 := rfl
    have eX : oX R.task = oU R.task + 648 * R.task.K := rfl
    cases src_cases e with
    | s a e => omega
    | x a m' ey c hm' e =>
      rw [xAt_eq R _ hm, xAt_eq R _ hm'] at e
      exact (live_ok R c0).2 a ((K_eq h k).1 ▸ c) ((R.task.xhat_inj hm hm' e).1 ▸ hu)
    | u a m' ey c h1 h2 e => omega
    | k a m' t ey c h1 h2 e => exact x_ne_k h k l hm c h1 h2 e
    | v c e => omega
omit h k in
theorem lowQ_live {a m : Nat} (ha : a < R.task.K) (hm : m < 2816) : lowQ R c0 Δ (2816 * R.live c0 a + m) = Δ.q (2816 * a + m) := by
  unfold lowQ
  rw [show (2816 * R.live c0 a + m) / 2816 = R.live c0 a by omega, show (2816 * R.live c0 a + m) % 2816 = m by omega]
  cases e : (List.range R.task.K).find? (R.live c0 · = R.live c0 a) with
  | none => exact absurd (List.find?_eq_none.1 e a (List.mem_range.2 ha)) (by simp)
  | some j => rw [(live_ok R c0).1.inj j a (List.mem_range.1 (List.mem_of_find?_eq_some e)) ha (by simpa using List.find?_some e)]
omit h k in
theorem lowQ_off {n : Nat} (hn : ∀ a, a < R.task.K → R.live c0 a ≠ n / 2816) : lowQ R c0 Δ n = 0 := by
  unfold lowQ
  cases e : (List.range R.task.K).find? (R.live c0 · = n / 2816) with
  | none => rfl
  | some j => exact absurd (by simpa using List.find?_some e) (hn j (List.mem_range.1 (List.mem_of_find?_eq_some e)))

set_option maxRecDepth 4096 in
theorem out_line (S : Supp R c0 Δ) {b : Nat → FP} {c : Nat → Fq} (hb : ∀ n, n < oE R.task → b n = lowW R c0 Δ n)
    (hr : ∀ n, RetW R n → b n = 0) (hc : ∀ n, n < 2816 * R.task.Kc → c n = lowQ R c0 Δ n) (v : Nat → FP) (u : Nat → Fq) (s : FP) (s' : Fq) :
    R.outP c0 (fun n => v n + b n * s) (fun n => u n + c n * s') = (R.outP c0 v u).add ⟨fun n => Δ.p n * s, fun n => Δ.q n * s'⟩ := by
  unfold Supp at S
  rw [if_neg (by rw [k.1]; decide), cand_eq k] at S
  have K' := (h.K_ok k.1).1
  have at' : ∀ {y n}, srcP R c0 y = some n → b n = Δ.p y := fun e => (hb _ ((src_cases e).lt h k).1).trans (lowW_src h k Δ e)
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_)
  · show (R.outP c0 _ _).p n = (R.outP c0 v u).p n + Δ.p n * s
    by_cases c1 : n < 2816
    · have := at' (y := n) (n := oS R.task + n) (by simp only [srcP, c1, if_true])
      simp only [Par.outP, c1, if_true, this]
    have S1 := S.1 n (by omega)
    by_cases cx : xb ≤ n
    · by_cases cy : R.inX n
      · have z := at' (y := n) (n := oX R.task + R.xNo n) (by simp only [srcP, c1, cx, cy, if_true, if_false])
        simp only [Par.outP, c1, cx, cy, if_true, if_false, z]
      · rw [if_pos cx] at S1
        simp only [Par.outP, c1, cx, cy, if_true, if_false, S1 cy, Bool.false_eq_true]; grind
    rw [if_neg cx] at S1
    by_cases c3 : (n - 2816) % 3710 < 3464
    · rw [if_pos c3] at S1
      by_cases a1 : (n - 2816) / 3710 < R.K
      · by_cases c2 : (n - 2816) % 3710 < 2816
        · have z := at' (y := n) (n := R.xAt (2816 * R.live c0 ((n - 2816) / 3710) + (n - 2816) % 3710))
            (by simp only [srcP, c1, cx, c3, a1, c2, _root_.not_true, if_true, if_false])
          have r := hr _ (B.retAt_ret h k a1 c2)
          have en : n = base ((n - 2816) / 3710) + (n - 2816) % 3710 := by unfold base; omega
          have o := fun b u => B.outP_x (R := R) (c0 := c0) b u a1 (by omega) c2
          rw [← en] at o
          rw [o, o, z, r]; grind
        · have z := at' (y := n) (n := oU R.task + (648 * ((n - 2816) / 3710) + ((n - 2816) % 3710 - 2816)))
            (by simp only [srcP, c1, cx, c3, a1, c2, _root_.not_true, if_true, if_false])
          simp only [Par.outP, c1, cx, c3, a1, c2, _root_.not_true, if_true, if_false, z]; grind
      · simp only [Par.outP, c1, cx, c3, a1, not_false_eq_true, if_true, if_false, S1 a1]; grind
    rw [if_neg c3] at S1
    cases e : R.candP c0 ((n - 2816) / 3710) with
    | none => simp only [Par.outP, c1, cx, c3, e, if_false, S1 e]; grind
    | some t =>
      have z := at' (y := n) (n := R.task.un (R.task.n11 (2 * R.task.G + 123 * t + ((n - 2816) % 3710 - 3464))) ((n - 2816) / 3710 % R.kap))
        (by simp only [srcP, c1, cx, e, c3, if_false, Option.map_some])
      have g : ¬ 2 * R.task.G + 123 * t + ((n - 2816) % 3710 - 3464) < 2 * R.task.G := by omega
      simp only [Par.outP, c1, cx, e, c3, if_false, Layout.tdA, g, Packed.Aff.fn, lsum_cons, lsum_nil, z]; grind
  · show (R.outP c0 _ _).q n = (R.outP c0 v u).q n + Δ.q n * s'
    rw [B.outP_q, B.outP_q]
    by_cases e : n / 2816 < R.K
    · have a1 : n / 2816 < R.task.K := (K_eq h k).1 ▸ e
      have l := (live_ok R c0).1.lt _ a1
      have m := Nat.mod_lt n (show 0 < 2816 by omega)
      simp only [e, if_true]
      rw [hc _ (by omega), lowQ_live Δ a1 m, Nat.div_add_mod]
    · simp only [e, if_false, S.2 n e]; grind

end E2E.AD.MP
