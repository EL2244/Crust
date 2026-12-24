import NistP.Arith.Inv
import NistP.Arith.DoubleTheory
/-! # Soundness of the commands on doubles -/
namespace NistP.Arith
open Isa

variable {cx : Ctx} {w : World cx} {s : St}

theorem virt_node (w : World cx) {n : Nat} (k : Nat) (hn : n < vbase) : w.σ (vnode k n) = f2i k (w.σ n) := by
  have e1 : vnode k n / vbase - 1 = k := by unfold vnode vbase at *; omega
  have e2 : vnode k n % vbase = n := by unfold vnode vbase at *; omega
  rw [w.virt _ (by unfold vnode vbase; omega), e1, e2]

theorem small_of_within {r : Rng} {x : Int} {k : Nat} (h : r.within (1 - pow2 k) (pow2 k - 1) = true) (t : r.Has x) :
    x.natAbs < 2 ^ k := by
  have := Rng.within_has h t
  have e : pow2 k = ((2 ^ k : Nat) : Int) := rfl
  omega

theorem rep_view (w : World cx) {n k : Nat} {X : Int} (hn : n < vbase) (h : IsF k (w.σ n) X) (hx : X.natAbs < 2 ^ 62) :
    Rep (w.σ (vnode k n)) X := by
  rw [virt_node w k hn, h.f2i hx]; exact Rep.ofInt X

theorem Inv.viewN (I : Inv w s) {n k : Nat} {f : Fact} (hn : n < vbase) (h : s.viewN n k = some f) :
    f.True w.ρ ∧ IsF k (w.σ n) (f.p.eval w.ρ) := by
  simp only [St.viewN, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, h⟩ := h
  split at h
  · rename_i hc
    cases h
    have t := I.ofAtom hg
    refine ⟨t.1, isF_of_f2i ?_ (small_of_within hc t.1)⟩
    have := t.2.eq_ofInt
    rwa [evalN, virt_node w k hn] at this
  · cases h

theorem Inv.viewF (I : Inv w s) {a : Atom} {k : Nat} {f : Fact} (h : s.viewF a k = some f) :
    f.True w.ρ ∧ IsF k (a.eval w.σ) (f.p.eval w.ρ) := by
  cases a with
  | c v =>
    simp only [St.viewF] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨constFact_true _ _, hc.1, ?_⟩
      rw [constFact_eval, ← pow2_eq]
      exact (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hc.2)).symm
    · cases h
  | n n =>
    simp only [St.viewF] at h
    split at h
    · rename_i hn
      split at h
      · rename_i g i hg
        split at h
        · rename_i e
          obtain ⟨f', h1, h2⟩ := I.wide n g i hg
          rw [h] at h1; cases h1
          exact ⟨(I.facts _ _ h).2, e ▸ h2⟩
        · exact I.viewN hn h
      · exact I.viewN hn h
    · cases h

theorem Inv.fmaPoly (I : Inv w s) {np nc : Bool} {a b c : Atom} {ka kb kc m : Nat} {p : Poly}
    (h : s.fmaPoly np nc a b c ka kb kc m = some p) :
    F64.expo (a.eval w.σ) ≠ 2047 ∧ F64.expo (b.eval w.σ) ≠ 2047 ∧ F64.expo (c.eval w.σ) ≠ 2047 ∧
      fmaVal np nc (a.eval w.σ) (b.eval w.σ) (c.eval w.σ) = p.eval w.ρ * 2 ^ m := by
  unfold St.fmaPoly at h
  split at h
  · rename_i x y z hx hy hz
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, a1, a2⟩ := I.viewF hx
      obtain ⟨-, b1, b2⟩ := I.viewF hy
      obtain ⟨-, c1, c2⟩ := I.viewF hz
      refine ⟨a1, b1, c1, ?_⟩
      have e1 : (2 : Int) ^ ka * 2 ^ kb = 2 ^ (ka + kb - m) * 2 ^ m := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel hc.1]
      have e2 : (2 : Int) ^ kc * 2 ^ 1074 = 2 ^ (kc + 1074 - m) * 2 ^ m := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel hc.2]
      rw [Poly.eval_addMul, Poly.eval_scale, Poly.eval_mul w.one, fmaVal, a2, b2, c2, pow2_eq, pow2_eq]
      generalize (2 : Int) ^ 1074 = t at *
      cases np <;> cases nc <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linear_combination (x.p.eval w.ρ * y.p.eval w.ρ) * e1 + z.p.eval w.ρ * e2
      · linear_combination (x.p.eval w.ρ * y.p.eval w.ρ) * e1 - z.p.eval w.ρ * e2
      · linear_combination -(x.p.eval w.ρ * y.p.eval w.ρ) * e1 + z.p.eval w.ρ * e2
      · linear_combination -(x.p.eval w.ρ * y.p.eval w.ρ) * e1 - z.p.eval w.ρ * e2
    · cases h
  · cases h

theorem Inv.nextAt (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) (hp : Plain st)
    {n i : Nat} {f : Fact} (hf : s.facts.get i = some f) (h : Rep (w.σ n) (f.p.eval w.ρ)) :
    Inv w { s with rep := s.rep.set i n, cur := s.cur + 1, body := rest } := by
  have := (I.bind hf h).advance (st := st) (rest := rest) hb (hp.2 _ _)
  rw [hp.1] at this
  exact this

theorem Inv.nextF (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) (hp : Plain st)
    {k i : Nat} {f : Fact} (hf : s.facts.get i = some f) (h : Rep (w.σ (vnode k s.cur)) (f.p.eval w.ρ)) :
    Inv w (s.nextF rest k i) := I.nextAt hb hp hf h

theorem zero_of_allDvd {ρ : Nat → Int} {p : Poly} (h : p.allDvd 0 = true) : p.eval ρ = 0 :=
  zero_dvd_iff.1 (Poly.dvd_of_allDvd h)

theorem Inv.fexact (I : Inv w s) {ka kb kc kr m l : Nat} {s' : St} (h : s.fexact ka kb kc kr m l = some s') : Inv w s' := by
  unfold St.fexact at h
  split at h
  · rename_i np nc a b c rest f hb hf
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
      obtain ⟨a1, b1, d1, e⟩ := I.fmaPoly hp
      have z := zero_of_allDvd (ρ := w.ρ) c5
      rw [Poly.eval_addMul, pow2_eq] at z
      have sm : (f.p.eval w.ρ).natAbs ≤ 2 ^ 53 := by
        have := Rng.within_has c4 (I.facts _ _ hf).2
        rw [pow2_eq] at this; omega
      have e2 : (2 : Int) ^ (kr + 1074) = 2 ^ (kr + 1074 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel c1]
      have r := fma_exact_le a1 b1 d1 (k := kr) (X := f.p.eval w.ρ) (by rw [e, e2]; linear_combination (2 ^ m) * z) sm c2
      refine I.nextF hb (plain_op ..) hf (rep_view w c3 ?_ (by omega))
      rw [show w.σ s.cur = _ from I.head hb]; exact r
    · cases h
  · cases h

theorem near_has {r : Rng} {x q : Int} {j : Nat} {t : Int} (h : r.Has x) (h1 : 2 * (x - 2 ^ j * q) ≤ t) (h2 : -t ≤ 2 * (x - 2 ^ j * q)) :
    (r.near j (t / 2)).Has q ∧ Rng.Has ⟨-(t / 2), t / 2⟩ (x - 2 ^ j * q) := by
  have k : Rng.Has ⟨-(t / 2), t / 2⟩ (x - 2 ^ j * q) := by constructor <;> simp only <;> omega
  have k' : Rng.Has ⟨-(t / 2), t / 2⟩ (-(x - 2 ^ j * q)) := by constructor <;> simp only <;> omega
  refine ⟨Rng.has_exactDiv (pow2_pos j) ?_, k⟩
  have := Rng.has_add h k'
  rwa [show x + -(x - 2 ^ j * q) = pow2 j * q by rw [pow2_eq]; ring] at this

theorem Inv.fround (I : Inv w s) (hA : s.nA < monoBase) {ka kb kc kr u m i : Nat} {r : St × Def}
    (h : s.fround ka kb kc kr u m i = some r) (hd : w.ρ s.nA = r.2.eval w.σ w.ρ) : Inv w r.1 := by
  unfold St.fround at h
  split at h
  · rename_i np nc a b c rest f hb hf
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, -⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
      obtain ⟨a1, b1, d1, e⟩ := I.fmaPoly hp
      have z := zero_of_allDvd (ρ := w.ρ) c4
      rw [Poly.eval_sub, sub_eq_zero] at z
      rw [z] at e
      have t := (I.facts _ _ hf).2
      generalize hj : kr + 1074 - m = j at *
      have ej : kr + 1074 = j + m := by omega
      have bnd : 2 ^ (52 + j) ≤ (f.p.eval w.ρ).natAbs ∧ (f.p.eval w.ρ).natAbs < 2 ^ (53 + u + j) := by
        have e1 : pow2 (52 + j) = ((2 ^ (52 + j) : Nat) : Int) := rfl
        have e2 : pow2 (53 + u + j) = ((2 ^ (53 + u + j) : Nat) : Int) := rfl
        rcases c5 with c5 | c5 <;> have := Rng.within_has c5 t <;> rw [e1, e2] at this <;>
          generalize 2 ^ (52 + j) = A at * <;> generalize 2 ^ (53 + u + j) = B at * <;> omega
      have ab : (fmaVal np nc (a.eval w.σ) (b.eval w.σ) (c.eval w.σ)).natAbs = (f.p.eval w.ρ).natAbs * 2 ^ m := by
        rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
      obtain ⟨R, r1, r2, r3⟩ := fma_round a1 b1 d1 (k := kr) (u := u)
        (by rw [ab, show 52 + kr + 1074 = 52 + j + m by omega, pow_add 2 (52 + j)]; exact Nat.mul_le_mul_right _ bnd.1)
        (by rw [ab, show 53 + u + kr + 1074 = 53 + u + j + m by omega, pow_add 2 (53 + u + j)]
            exact Nat.mul_lt_mul_of_pos_right bnd.2 (by positivity)) c2
      rw [e, ej, show u + kr + 1074 = j + u + m by omega, pow_add 2 j m, pow_add 2 (j + u) m] at r2 r3
      have pm : (0 : Int) < 2 ^ m := by positivity
      obtain ⟨n1, n2⟩ := near_has (q := R) (j := j) (t := pow2 (j + u)) t
        (by rw [pow2_eq]; exact le_of_mul_le_mul_right (by linarith) pm)
        (by rw [pow2_eq]; exact le_of_mul_le_mul_right (by linarith) pm)
      have rp : Rep (w.σ (vnode kr s.cur)) R := by
        refine rep_view w c3 ?_ (small_of_within c6 n1)
        rw [show w.σ s.cur = _ from I.head hb]; exact r1
      have w6 := Rng.within_has c6 n1
      have eR : w.ρ s.nA = R := by
        rw [hd]
        refine (rp.dec_eq n1.1 ?_).symm
        simp only [Rng.within_eq, Rng.withinC, Bool.and_eq_true, decide_eq_true_eq] at c6
        have : pow2 62 = 4611686018427387904 := by decide
        rw [pow2_64]; omega
      have ev := Poly.eval_var w.one hA
      have J1 := Inv.push (s := s.newAtom _) (f := ⟨.var s.nA, _⟩) (I.setAtom (eR ▸ n1)) (by simpa only [Fact.True, ev, eR] using n1)
      have J2 := J1.push (f := ⟨f.p.addMul (-pow2 j) (.var s.nA), ⟨-(pow2 (j + u) / 2), pow2 (j + u) / 2⟩⟩)
        (by simp only [Fact.True, Poly.eval_addMul, ev, eR, pow2_eq j]; simpa [sub_eq_add_neg] using n2)
      refine J2.nextF hb (plain_op ..) (f := ⟨.var s.nA, f.r.near j (pow2 (j + u) / 2)⟩) ?_ (by simp only [ev, eR]; exact rp)
      simp [St.push, St.newAtom, Trie.get_set]
    · cases h
  · cases h

theorem Inv.fnear (I : Inv w s) {ka kb kc kr m t i h p a b l : Nat} {s' : St}
    (e : s.fnear ka kb kc kr m t i h p a b l = some s') : Inv w s' := by
  unfold St.fnear at e
  split at e
  · rename_i np nc x y z rest f fh fp fa fb fr fo hb hf hh hp ha hb' hr ho
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨v, hv, e⟩ := e
    split at e
    · rename_i hc
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
      have r11 := Rng.within_has c11 (I.facts _ _ ho).2
      obtain ⟨a1, b1, d1, ev⟩ := I.fmaPoly hv
      generalize hj : kr + 1073 - m - t = j at *
      have z4 := zero_of_allDvd (ρ := w.ρ) c4
      have z6 := zero_of_allDvd (ρ := w.ρ) c6
      have z8 := zero_of_allDvd (ρ := w.ρ) c8
      have z10 := zero_of_allDvd (ρ := w.ρ) c10
      have r7 := Rng.within_has c7 (I.facts _ _ ha).2
      have r9 := Rng.within_has c9 (I.facts _ _ hb').2
      simp only [Poly.eval_sub, Poly.eval_add, Poly.eval_addMul, pow2_eq] at z4 z6 z8 z10 r7 r9
      simp only [Poly.eval_const] at z6 z8
      have tf := (I.facts _ _ hf).2
      have bnd : 2 ^ (53 + j) ≤ (f.p.eval w.ρ).natAbs ∧ (f.p.eval w.ρ).natAbs < 2 ^ (54 + j) := by
        have e1 : pow2 (53 + j) = ((2 ^ (53 + j) : Nat) : Int) := rfl
        have e2 : pow2 (54 + j) = ((2 ^ (54 + j) : Nat) : Int) := rfl
        rcases c5 with c5 | c5 <;> have := Rng.within_has c5 tf <;> rw [e1, e2] at this <;>
          generalize 2 ^ (53 + j) = A at * <;> generalize 2 ^ (54 + j) = B at * <;> omega
      have q : rneI (f.p.eval w.ρ) (j + 1) = fr.p.eval w.ρ :=
        (rneI_eq (H := fh.p.eval w.ρ) (P := fp.p.eval w.ρ) (by linarith [r7.1]) (by linarith [r7.2])
          (by linarith [r9.1]) (by linarith [r9.2])).trans (by linarith [r11.1, r11.2])
      have r := fma_nearest a1 b1 d1 (k := kr) (j := j + 1) (m := t + m) (S := f.p.eval w.ρ)
        (by rw [ev, pow_add]; linear_combination (2 ^ m) * z4) (by omega)
        (by rw [show 52 + (j + 1) = 53 + j by omega]; exact bnd.1) (by rw [show 53 + (j + 1) = 54 + j by omega]; exact bnd.2) c2
      obtain ⟨n1, n2⟩ := rneI_err (f.p.eval w.ρ) (j + 1)
      rw [q] at r n1 n2
      rw [pow_succ] at n1 n2
      have J := I.push (f := ⟨f.p.addMul (-2 * pow2 j) fr.p, ⟨-pow2 j, pow2 j⟩⟩)
        (by simp only [Fact.True, Rng.Has, Poly.eval_addMul, pow2_eq]; constructor <;> linarith)
      have sm : (fr.p.eval w.ρ).natAbs < 2 ^ 62 := by
        have pj : (0 : Int) < 2 ^ j := by positivity
        have b2 : ((f.p.eval w.ρ).natAbs : Int) < 2 ^ 54 * 2 ^ j := by rw [← pow_add]; exact_mod_cast bnd.2
        have u1 : fr.p.eval w.ρ < 2 ^ 54 := by
          apply lt_of_mul_lt_mul_left _ pj.le; have := le_abs_self (f.p.eval w.ρ); rw [Int.natCast_natAbs] at b2; linarith
        have u2 : -2 ^ 54 < fr.p.eval w.ρ := by
          apply lt_of_mul_lt_mul_left _ pj.le; have := neg_abs_le (f.p.eval w.ρ); rw [Int.natCast_natAbs] at b2; linarith
        omega
      refine J.nextF hb (plain_op ..) (f := fr) ?_ (rep_view w c3 ?_ sm)
      · have := (I.facts _ _ hr).1
        simp only [St.push, Trie.get_set]; rw [if_neg (by omega)]; exact hr
      · exact (show w.σ s.cur = _ from I.head hb) ▸ r
    · cases e
  · cases e

theorem Inv.fwide (I : Inv w s) (hA : s.nA < monoBase) {ka kb kc kr u i : Nat} {r : St × Def}
    (h : s.fwide ka kb kc kr u i = some r) (hd : w.ρ s.nA = r.2.eval w.σ w.ρ) : Inv w r.1 := by
  unfold St.fwide at h
  split at h
  · rename_i np nc a b c rest f hb hf
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      obtain ⟨a1, b1, d1, e⟩ := I.fmaPoly hp
      have z := zero_of_allDvd (ρ := w.ρ) c2
      rw [Poly.eval_sub, sub_eq_zero] at z
      rw [z] at e
      have t := (I.facts _ _ hf).2
      obtain ⟨R, r1, r2, r3, -⟩ := fma_wide a1 b1 d1 e (small_of_within c3 t) c1
      obtain ⟨n1, n2⟩ := near_has (q := R) (j := 0) (t := pow2 u) t (by rw [pow2_eq]; simpa using r2) (by rw [pow2_eq]; simpa using r3)
      have r4 : IsF kr (w.σ s.cur) R := by rw [show w.σ s.cur = _ from I.head hb]; exact r1
      have eR : w.ρ s.nA = R := by
        rw [hd, Def.eval, r4.2, pow2_eq, Int.mul_ediv_cancel _ (by positivity)]
      have ev := Poly.eval_var w.one hA
      have J1 := Inv.push (s := s.newAtom _) (f := ⟨.var s.nA, _⟩) (I.setAtom (eR ▸ n1)) (by simpa only [Fact.True, ev, eR] using n1)
      have J2 := J1.push (f := ⟨f.p.sub (.var s.nA), ⟨-(pow2 u / 2), pow2 u / 2⟩⟩)
        (by simp only [Fact.True, Poly.eval_sub, ev, eR]; simpa using n2)
      have J3 := J2.setWide (n := s.cur) (k := kr) (i := s.nF) (f := ⟨.var s.nA, f.r.near 0 (pow2 u / 2)⟩)
        (by simp [St.push, St.newAtom, Trie.get_set]) (by simp only [ev, eR]; exact r4)
      exact J3.advance (st := .op (.fma np nc) a b c) (rest := rest) hb trivial
    · cases h
  · cases h

theorem Inv.fok (I : Inv w s) {ka kb kc kr u i : Nat} {s' : St} (h : s.fok ka kb kc kr u i = some s') : Inv w s' := by
  unfold St.fok at h
  split at h
  · rename_i np nc a b c rest hb
    split at h
    · rename_i p f hp hf
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
        obtain ⟨-, -, -, e⟩ := I.fmaPoly hp
        have z := zero_of_allDvd (ρ := w.ρ) c6
        rw [Poly.eval_sub, sub_eq_zero] at z
        rw [z] at e
        unfold St.fmaPoly at hp
        split at hp
        · rename_i x y v hx hy hv
          have ok := fmaOk_of (I.viewF hx).2 (I.viewF hy).2 (I.viewF hv).2 c1 c2 c3 e
            (small_of_within c7 (I.facts _ _ hf).2) c5 c4
          refine I.nextNew hb (plain_op ..) (constFact_is ?_)
          rw [show w.σ s.cur = W.ofBool (F64.fmaOk ..) from I.head hb, ok]
          exact rep_ofBool true
        · cases hp
      · cases h
    · cases h
  · rename_i m a b c rest hb
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have ok := reduceOk_of (m := m) (j := 1074 - m - ka) (I.viewF hx).2 (by omega) hc.2 hc.1.1
      refine I.nextNew hb (plain_op ..) (constFact_is ?_)
      rw [show w.σ s.cur = W.ofBool (F64.reduceOk ..) from I.head hb, ok]
      exact rep_ofBool true
    · cases h
  · cases h

theorem Inv.freduce (I : Inv w s) (hA : s.nA < monoBase) {k : Nat} {r : St × Def}
    (h : s.freduce k = some r) (hd : w.ρ s.nA = r.2.eval w.σ w.ρ) : Inv w r.1 := by
  unfold St.freduce at h
  split at h
  · rename_i m a b c rest hb
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      obtain ⟨t, v⟩ := I.viewF hx
      generalize hj : 1074 - m - k = j at *
      have r1 := reduce_exact (m := m) (j := j) v (by omega) c2
      have er := rneI_err (x.p.eval w.ρ) j
      obtain ⟨n1, n2⟩ := near_has (t := pow2 j) t (by rw [pow2_eq]; exact er.1) (by rw [pow2_eq]; exact er.2)
      simp only [Def.eval] at hd
      have ev := Poly.eval_var w.one hA
      have e2 : (x.p.addMul (-pow2 j) (.var s.nA)).eval w.ρ = x.p.eval w.ρ - 2 ^ j * rneI (x.p.eval w.ρ) j := by
        rw [Poly.eval_addMul, ev, hd, pow2_eq]; ring
      have J1 := Inv.push (s := s.newAtom _) (f := ⟨.var s.nA, _⟩) (I.setAtom (hd ▸ n1)) (by simpa only [Fact.True, ev, hd] using n1)
      have J2 := J1.push (f := ⟨x.p.addMul (-pow2 j) (.var s.nA), ⟨-(pow2 j / 2), pow2 j / 2⟩⟩)
        (by simpa only [Fact.True, e2] using n2)
      refine J2.nextF hb (plain_op ..) (St.push_get _ _) (rep_view w c3 ?_ ?_)
      · show IsF k (w.σ s.cur) _
        rw [show w.σ s.cur = _ from I.head hb, e2]; exact r1
      · have : (2 : Int) ^ j ≤ 2 ^ 53 := pow_le_pow_right₀ (by norm_num) c2
        simp only [e2]
        omega
    · cases h
  · cases h

theorem Inv.fview (I : Inv w s) {n k k' i : Nat} {z : Cof} {s' : St} (h : s.fview n k k' i z = some s') : Inv w s' := by
  unfold St.fview at h
  split at h
  · rename_i f g hf hg
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hn : n < vbase := by
        by_contra hn; simp [St.viewF, hn] at hf
      have e := zero_of_allDvd (ρ := w.ρ) hc.1
      rw [I.addZeros hd, Poly.eval_addMul, Poly.eval_scale, pow2_eq, pow2_eq] at e
      refine I.bind hg (rep_view w hn ((I.viewF hf).2.regrid ?_) (small_of_within hc.2 (I.facts _ _ hg).2))
      have e1 : (2 : Int) ^ k = 2 ^ (k - k') * 2 ^ (min k k') := by rw [← pow_add]; congr 1; omega
      have e2 : (2 : Int) ^ k' = 2 ^ (k' - k) * 2 ^ (min k k') := by rw [← pow_add]; congr 1; omega
      rw [e1, e2]; linear_combination (2 ^ (min k k')) * e
    · cases h
  · cases h

theorem bitsOfF_sound {ρ : Nat → Int} {k : Nat} {x f : Fact} (h : bitsOfF k x = some f) (t : x.True ρ) :
    f.True ρ ∧ 0 ≤ f.p.eval ρ ∧ f.p.eval ρ < pow2 64 ∧ (x.p.eval ρ).natAbs < 2 ^ 62 ∧
      ∀ v : W, IsF k v (x.p.eval ρ) ↔ (v.toNat : Int) = f.p.eval ρ := by
  unfold bitsOfF at h
  have p52 : pow2 52 = 2 ^ 52 := pow2_eq _
  have p53 : pow2 53 = 2 ^ 53 := pow2_eq _
  have p63 : pow2 63 = 2 ^ 63 := pow2_eq _
  split at h
  · rename_i hk
    split at h
    · rename_i hc
      cases h
      have b := Rng.within_has hc t
      simp only [Fact.True, Poly.eval_add, Poly.eval_const]
      refine ⟨Rng.has_add t (Rng.has_pt _), by rw [p52]; omega, by rw [pow2_64, p52]; omega, by omega, fun v => ?_⟩
      rw [bits_pos hk (by omega) (by omega), p52, add_comm]
    · split at h
      · rename_i hc
        cases h
        have b := Rng.within_has hc t
        simp only [Fact.True, Poly.eval_sub, Poly.eval_const]
        refine ⟨Rng.has_sub (Rng.has_pt _) t, by rw [p52]; omega, by rw [pow2_64, p52]; omega, by omega, fun v => ?_⟩
        rw [bits_neg hk (by omega) (by omega), p52, p63]
      · cases h
  · cases h

theorem Inv.fbits (I : Inv w s) {n k : Nat} {s' : St} (h : s.fbits n k = some s') : Inv w s' := by
  simp only [St.fbits, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, f, hf, rfl⟩ := h
  obtain ⟨t, v⟩ := I.viewF hx
  obtain ⟨b1, -, -, -, b5⟩ := bitsOfF_sound hf t
  refine (I.push b1).bind (s.push_get f) ?_
  rw [← (b5 _).1 v]; exact Rep.self _

theorem Inv.fint (I : Inv w s) {n k i : Nat} {s' : St} (h : s.fint n k i = some s') : Inv w s' := by
  unfold St.fint at h
  split at h
  · rename_i f x hf hx
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, b2, b3, b4, b5⟩ := bitsOfF_sound hg (I.facts _ _ hx).2
      have r := (I.ofAtom hf).2.congr (y := g.p.eval w.ρ) (by simpa using Poly.dvd_of_allDvd (ρ := w.ρ) hc.2)
      refine I.bind hx (rep_view w hc.1 ((b5 _).2 ?_) b4)
      have := r.dec_eq (lo := 0) b2 (by omega)
      rw [dec_zero] at this
      exact this.symm
    · cases h
  · cases h

theorem Inv.fcaseAt (I : Inv w s) {v : W} {f : Fact} (hf : Rep v (f.p.eval w.ρ)) {k : Nat} {r : Poly} {src : Atom × Bool}
    {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) {g : Rng} (h : s.fcaseAt f k r src asg = some g) :
    g.Has (r.eval w.ρ) ∧ IsF k v (r.eval w.ρ) := by
  unfold St.fcaseAt at h
  split at h
  · rename_i x y hx hy
    rw [Option.ite_none_right_eq_some] at h
    obtain ⟨hc, h⟩ := h
    · cases h
      simp only [Bool.and_eq_true] at hc
      have d := Poly.dvd_of_allDvd (ρ := w.ρ) hc.1
      have z := zero_of_allDvd (ρ := w.ρ) hc.2
      rw [Poly.eval_subst w.one ha] at d z
      rw [Poly.eval_add, Poly.eval_sub, Poly.eval_const] at d
      rw [Poly.eval_addMul] at z
      obtain ⟨t, q⟩ := I.viewF hy
      have rx := (I.ofAtom hx).2
      obtain ⟨a, fl⟩ := src
      cases fl
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at d z ⊢
        have e : r.eval w.ρ = y.p.eval w.ρ := by linarith
        have : v = a.eval w.σ := (hf.congr d).eq_ofInt.trans rx.eq_ofInt.symm
        rw [e, this]
        exact ⟨by simpa using Rng.has_scale 1 t, q⟩
      · simp only [↓reduceIte] at d z ⊢
        have e : r.eval w.ρ = -y.p.eval w.ρ := by linarith
        have r2 : Rep (a.eval w.σ + 0x8000000000000000) (x.p.eval w.ρ + pow2 63) :=
          rep_add rx (by rw [rep_iff]; decide)
        have : v = a.eval w.σ + 0x8000000000000000 := by
          refine (hf.congr (y := x.p.eval w.ρ + pow2 63) ?_).eq_ofInt.trans r2.eq_ofInt.symm
          have e64 : pow2 64 = 2 * pow2 63 := by decide
          have := dvd_sub d (dvd_refl (pow2 64))
          convert this using 1; rw [e64]; ring
        rw [e, this]
        exact ⟨by simpa using Rng.has_scale (-1) t, q.flip⟩
  · cases h

theorem Inv.fcases (I : Inv w s) {n k : Nat} {atoms : List Nat} {r : Poly} {srcs : List (Atom × Bool)} {s' : St}
    (h : s.fcases n k atoms r srcs = some s') : Inv w s' := by
  simp only [St.fcases, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, g, hg, h⟩ := h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have rf := (I.ofAtom hf).2
    obtain ⟨_, asg, _, ha, hk⟩ := enum_case I.atoms _ _ _ (by simp [AsgOk]) hg
    have t := enum_sound I.atoms (fun _ _ _ ha hk => (I.fcaseAt rf ha hk).1) _ _ _ (by simp [AsgOk]) hg
    exact (I.push (f := ⟨r, g⟩) t).bind (s.push_get _) (rep_view w hc.1 (I.fcaseAt rf ha hk).2 (small_of_within hc.2 t))
  · cases h

theorem xor_top {a b : W} {y : Int} (hb : Rep b y) (d : pow2 63 ∣ y) : a ^^^ b = a + b := by
  obtain ⟨-, q, hq⟩ := disj_aux (a := 0) (k := 63) (by norm_num) (by decide) hb d
  have hl := b.isLt
  have : q = 0 ∨ q = 1 := by omega
  rcases this with rfl | rfl
  · have : b = 0 := BitVec.eq_of_toNat_eq (by simpa using hq)
    simp [this]
  · have : b = BitVec.intMin 64 := BitVec.eq_of_toNat_eq (by rw [hq]; decide)
    subst this
    have hand : ∀ x : W, x.msb = false → x ^^^ BitVec.intMin 64 = x + BitVec.intMin 64 := by
      intro x hx
      have h0 : x &&& BitVec.intMin 64 = 0#64 := by
        ext i hi
        by_cases e : i = 63
        · subst e; simpa [BitVec.msb_eq_getLsbD_last] using fun h => by simp [BitVec.msb_eq_getLsbD_last, h] at hx
        · have : (BitVec.intMin 64)[i] = false := by
            rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_intMin]; simp; omega
          simp [this]
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0]
      ext i hi
      have := congrArg (·[i]) h0
      simp at this ⊢
      cases h1 : x[i] <;> cases h2 : (BitVec.intMin 64)[i] <;> simp_all
    cases hm : a.msb
    · exact hand a hm
    · have h2 := hand (a ^^^ BitVec.intMin 64) (by simp [hm, BitVec.msb_intMin])
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h2
      have h3 : BitVec.intMin 64 + BitVec.intMin 64 = 0#64 := by decide
      calc a ^^^ BitVec.intMin 64 = (a ^^^ BitVec.intMin 64) + BitVec.intMin 64 + BitVec.intMin 64 := by
            rw [BitVec.add_assoc, h3, BitVec.add_zero]
        _ = a + BitVec.intMin 64 := by rw [← h2]

theorem Inv.xorTop (I : Inv w s) {s' : St} (h : s.xorTop = some s') : Inv w s' := by
  unfold St.xorTop at h
  split at h
  · rename_i a b c rest hb
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i hc
        cases h
        have tx := I.ofAtom hx
        have ty := I.ofAtom hy
        refine I.nextNew hb (plain_op ..) ⟨by simpa using Rng.has_add tx.1 ty.1, ?_⟩
        rw [show w.σ s.cur = a.eval w.σ ^^^ b.eval w.σ from I.head hb, Poly.eval_add]
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc | hc
        · rw [BitVec.xor_comm, xor_top tx.2 (Poly.dvd_of_allDvd hc), BitVec.add_comm]; exact rep_add tx.2 ty.2
        · rw [xor_top ty.2 (Poly.dvd_of_allDvd hc)]; exact rep_add tx.2 ty.2
      · cases h
    · cases h
  · cases h

end NistP.Arith
