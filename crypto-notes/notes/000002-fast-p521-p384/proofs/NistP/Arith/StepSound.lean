import NistP.Arith.FloatSound
/-! # Every command of the arithmetic checker keeps the invariant -/
namespace NistP.Arith
open Isa

variable {cx : Ctx} {w : World cx} {s : St}

/-- The number a slice denotes. -/
def sliceNat (σ : Nat → W) (sl : Slice) : Nat := ((sl.src.eval σ).toNat >>> sl.lo) % 2 ^ sl.len

theorem Inv.slice (I : Inv w s) {sl : Slice} {pc : Piece} {raw : Bool} {f : Fact} (h : s.slice sl pc raw = some f) :
    f.True w.ρ ∧ pow2 sl.len ∣ (sliceNat w.σ sl : Int) - f.p.eval w.ρ ∧
      (raw = false → f.p.eval w.ρ = sliceNat w.σ sl) := by
  unfold St.slice at h
  split at h
  · rename_i v hv
    cases h
    refine ⟨constFact_true _ _, ?_, ?_⟩ <;> simp [sliceNat, hv, Atom.eval]
  · rename_i n hn
    split at h
    · rename_i x fl fm hx hl hm
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
        have tx := I.ofAtom hx
        have tl : fl.True w.ρ := by
          split at hl
          · cases hl; exact constFact_true _ _
          · exact (I.facts _ _ hl).2
        have tm := (I.facts _ _ hm).2
        have d := Poly.dvd_of_allDvd (ρ := w.ρ) c4
        rw [Poly.eval_addMul, Poly.eval_sub] at d
        have bl := Rng.within_has c2 tl
        have := slice_dvd (M := f.p.eval w.ρ) tx.2 c1 bl.1 bl.2 (by convert d using 1; ring)
        refine ⟨tm, by simpa only [sliceNat, hn] using this, fun hr => ?_⟩
        rcases c3 with c3 | c3
        · rw [hr] at c3; cases c3
        · have bm := Rng.within_has c3 tm
          simpa only [sliceNat, hn] using slice_eq this bm.1 bm.2
      · cases h
    · cases h

theorem Inv.cat (I : Inv w s) {raw : Bool} : ∀ {l : List Slice} {ps : List Piece} {pos : Nat} {f : Fact},
    s.cat raw l ps pos = some f → f.True w.ρ ∧ pow2 64 ∣ pow2 pos * (catNat w.σ l : Int) - f.p.eval w.ρ
  | [], _, _, _, h => by cases h; exact ⟨constFact_true _ _, by simp [catNat]⟩
  | sl :: r, ps, pos, f, h => by
    simp only [St.cat] at h
    split at h
    · rename_i a b ha hb
      cases h
      obtain ⟨ta, da, ea⟩ := I.slice ha
      obtain ⟨tb, db⟩ := I.cat hb
      refine ⟨by simpa only [Fact.True, Poly.eval_addMul] using Rng.has_add tb (Rng.has_scale _ ta), ?_⟩
      have e : (catNat w.σ (sl :: r) : Int) = sliceNat w.σ sl + pow2 sl.len * catNat w.σ r := by
        simp [catNat, sliceNat, pow2_eq]
      have p : pow2 (pos + sl.len) = pow2 pos * pow2 sl.len := by simp [pow2_eq, pow_add]
      have k : pow2 64 ∣ pow2 pos * ((sliceNat w.σ sl : Int) - a.p.eval w.ρ) := by
        by_cases hr : (raw && decide (64 ≤ pos + sl.len)) = false
        · rw [ea hr]; simp
        · simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hr
          refine dvd_trans ?_ (mul_dvd_mul_left (pow2 pos) da)
          rw [← p, pow2_eq, pow2_eq]; exact pow_dvd_pow 2 hr.2
      rw [p] at db
      have := dvd_add k db
      simp only [Poly.eval_addMul]
      rw [e]; convert this using 1; ring
    · cases h

theorem Inv.catIs (I : Inv w s) {raw : Bool} {l : List Slice} {ps : List Piece} {f : Fact}
    (h : s.cat raw l ps 0 = some f) : f.Is w.ρ (catEval w.σ l) := by
  obtain ⟨t, d⟩ := I.cat h
  refine ⟨t, (Rep.ofNat _).congr ?_⟩
  simpa [pow2_eq] using d

theorem Fact.Is.subst {ρ : Nat → Int} (h0 : ρ 0 = 1) {asg : List (Nat × Int)} (ha : AsgOk ρ asg) {f : Fact} {v : W}
    (h : f.Is ρ v) : (f.subst asg).Is ρ v := by
  have e := Poly.eval_subst h0 ha f.p
  unfold Fact.subst
  simp only
  split
  · rename_i c hc
    have := Poly.eval_isConst (ρ := ρ) hc
    exact ⟨by simp only [this]; exact Rng.has_pt _, by simp only [e]; exact h.2⟩
  · exact ⟨by simp only [e]; exact h.1, by simp only [e]; exact h.2⟩

theorem Inv.constAt (I : Inv w s) {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) {a : Atom} {f : Fact} {v : Int}
    (h : s.ofAtom a = some f) (hv : (f.p.subst asg).isConst = some v) : (v % pow2 64).toNat = (a.eval w.σ).toNat := by
  have := Poly.eval_isConst (ρ := w.ρ) hv
  rw [Poly.eval_subst w.one ha] at this
  rw [← this, (I.ofAtom h).2.toNat]

theorem Inv.catConst (I : Inv w s) {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) :
    ∀ {l : List Slice} {v : Nat}, s.catConst asg l = some v → v = catNat w.σ l
  | [], _, h => by cases h; rfl
  | sl :: r, v, h => by
    simp only [St.catConst, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, c, hc, t, ht, rfl⟩ := h
    rw [I.constAt ha hf hc, I.catConst ha ht, catNat]

theorem Inv.stmtBase (I : Inv w s) {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) {st : Stmt} {f : Fact}
    (hs : st.Sat w.F w.σ s.cur) (h : s.stmtBase asg st = some f) : Plain st ∧ f.Is w.ρ (w.σ s.cur) := by
  cases st with
  | op o a b c =>
    simp only [St.stmtBase] at h
    split at h
    · rename_i x y z hx hy hz
      refine ⟨plain_op .., ?_⟩
      rw [show w.σ s.cur = _ from hs]
      exact opBase_sound ((I.ofAtom hx).subst w.one ha) ((I.ofAtom hy).subst w.one ha) ((I.ofAtom hz).subst w.one ha) h
    · cases h
  | cat l =>
    simp only [St.stmtBase, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    refine ⟨plain_cat .., constFact_true _ _, ?_⟩
    rw [show w.σ s.cur = _ from hs, I.catConst ha hv, constFact_eval]
    exact Rep.ofNat _
  | sel x alts =>
    simp only [St.stmtBase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, v, hv, t, ht, rfl⟩ := h
    refine ⟨plain_sel .., ?_⟩
    rw [I.constAt ha hg hv] at ht
    rw [show w.σ s.cur = _ from hs]
    exact (I.ofAtom ht).subst w.one ha
  | app => cases h
  | assert => cases h

theorem Inv.caseAt (I : Inv w s) {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) {st : Stmt} {p : Poly} {r : Rng}
    (hs : st.Sat w.F w.σ s.cur) (h : s.caseAt st p asg = some r) :
    Plain st ∧ r.Has (p.eval w.ρ) ∧ Rep (w.σ s.cur) (p.eval w.ρ) := by
  simp only [St.caseAt, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, d, hd, h⟩ := h
  split at h
  · rename_i hz
    cases h
    obtain ⟨hp, t, hr⟩ := I.stmtBase ha hs hf
    have e := Poly.eval_isConst (ρ := w.ρ) hd
    rw [Poly.eval_sub, Poly.eval_subst w.one ha] at e
    have e' : p.eval w.ρ = f.p.eval w.ρ + d := by omega
    refine ⟨hp, e' ▸ Rng.has_add t (Rng.has_pt d), hr.congr ?_⟩
    rw [e']
    simpa using Int.dvd_of_emod_eq_zero hz
  · cases h

theorem Inv.rawOp (I : Inv w s) {o : Op} {a b c : Atom} {k : Nat} {f : Fact} (h : s.rawOp o a b c k = some f) :
    f.Is w.ρ (o.eval (a.eval w.σ) (b.eval w.σ) (c.eval w.σ)) := by
  unfold St.rawOp at h
  split at h
  · rename_i x y hx hy
    have tx := I.ofAtom hx
    have ty := I.ofAtom hy
    split at h
    · cases h; exact ⟨by simpa using Rng.has_add tx.1 ty.1, by simpa using tx.2.add ty.2⟩
    · cases h; exact ⟨by simpa using Rng.has_sub tx.1 ty.1, by simpa using tx.2.sub ty.2⟩
    · cases h
      exact ⟨by simpa [Poly.eval_mul w.one] using Rng.has_mul tx.1 ty.1,
        by simpa [Poly.eval_mul w.one] using tx.2.mul ty.2⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      have tz := I.viewU hz
      exact ⟨by simpa using Rng.has_add (Rng.has_add tx.1 ty.1) tz.1,
        by simp only [Poly.eval_add, tz.2]; exact tx.2.adc ty.2⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      have tz := I.viewU hz
      exact ⟨by simpa using Rng.has_sub (Rng.has_sub tx.1 ty.1) tz.1,
        by simp only [Poly.eval_sub, tz.2]; exact tx.2.sbb ty.2⟩
    · split at h
      · split at h
        · rename_i v _ hv
          cases h
          exact ⟨by simpa using Rng.has_scale _ tx.1, by simp only [Poly.eval_scale]; exact tx.2.shl hv⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem shl_eq_cat (σ : Nat → W) (a : Atom) {b c : W} (h : b.toNat < 64) :
    Op.eval .shl (a.eval σ) b c = catEval σ [⟨.c 0, 0, b.toNat⟩, ⟨a, 0, 64 - b.toNat⟩] := by
  apply BitVec.eq_of_toNat_eq
  have e : 2 ^ 64 = 2 ^ b.toNat * 2 ^ (64 - b.toNat) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
  simp only [Op.eval, h, ↓reduceIte, catEval, catNat, Atom.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_zero, Nat.mul_zero, Nat.add_zero]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
  rw [e, ← Nat.mul_mod_mul_left, Nat.mod_mod, Nat.mul_comm]

theorem maskSlices_sound (σ : Nat → W) {a : Atom} {v : W} {l : List Slice} (h : maskSlices a v = some l) :
    a.eval σ &&& v = catEval σ l := by
  unfold maskSlices at h
  simp only at h
  generalize tzAux 64 v.toNat = lo at h
  generalize (v.toNat >>> lo + 1).log2 = len at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    apply BitVec.eq_of_toNat_eq
    have e : (a.eval σ).toNat &&& v.toNat = 2 ^ lo * ((a.eval σ).toNat >>> lo % 2 ^ len) := by
      rw [hc.2]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi : lo ≤ i
      · simp [hi, Bool.and_comm]
      · simp [hi]
    have lt := (a.eval σ &&& v).isLt
    rw [BitVec.toNat_and] at lt ⊢
    simp only [catEval, catNat, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
    rw [show (Atom.c 0).eval σ = 0 from rfl]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_zero, Nat.zero_add]
    rw [← e, Nat.mod_eq_of_lt lt]
  · cases h

theorem asCat_sound {F : Calls} {σ : Nat → W} {i : Nat} {st : Stmt} {l : List Slice} (hs : st.Sat F σ i)
    (h : asCat st = some l) : Plain st ∧ σ i = catEval σ l := by
  unfold asCat at h
  split at h
  · cases h; exact ⟨plain_cat _, hs⟩
  · cases h; exact ⟨plain_op .., hs.trans (ext_eq_cat ..)⟩
  · split at h
    · cases h; exact ⟨plain_op .., hs.trans (shr_eq_cat _ _ ‹_›)⟩
    · cases h
  · split at h
    · cases h; exact ⟨plain_op .., hs.trans (shl_eq_cat _ _ ‹_›)⟩
    · cases h
  · exact ⟨plain_op .., hs.trans (maskSlices_sound σ h)⟩
  · exact ⟨plain_op .., hs.trans ((BitVec.and_comm ..).trans (maskSlices_sound σ h))⟩
  · cases h

theorem skip_sound {F : Calls} {σ : Nat → W} : ∀ {n cur : Nat} {l : List Stmt} {r : Nat × List Stmt},
    skipStmts n cur l = some r → Sat F σ cur l → Sat F σ r.1 r.2 ∧ (Ok F σ r.2 → Ok F σ l)
  | 0, _, _, _, h, hs => by cases h; exact ⟨hs, id⟩
  | _ + 1, _, [], _, h, _ => by cases h
  | _ + 1, _, .op .. :: _, _, h, hs => by
    have := skip_sound (by simpa only [skipStmts, Stmt.width] using h) hs.2; exact ⟨this.1, fun k => ok_cons trivial (this.2 k)⟩
  | _ + 1, _, .cat .. :: _, _, h, hs => by
    have := skip_sound (by simpa only [skipStmts, Stmt.width] using h) hs.2; exact ⟨this.1, fun k => ok_cons trivial (this.2 k)⟩
  | _ + 1, _, .sel .. :: _, _, h, hs => by
    have := skip_sound (by simpa only [skipStmts, Stmt.width] using h) hs.2; exact ⟨this.1, fun k => ok_cons trivial (this.2 k)⟩
  | _ + 1, _, .app .. :: _, _, h, _ => by cases h
  | _ + 1, _, .assert .. :: _, _, h, _ => by cases h

theorem Inv.disj (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) (hp : Plain st)
    {x y : Atom} {k a : Nat} {s' : St}
    (hv : w.σ s.cur = x.eval w.σ ||| y.eval w.σ ∨ w.σ s.cur = x.eval w.σ ^^^ y.eval w.σ)
    (h : s.disj rest x y k a = some s') : Inv w s' := by
  unfold St.disj at h
  split at h
  · rename_i f g hf hg
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have tf := I.viewU hf
      have tg := I.ofAtom hg
      have b := (Rng.within_has hc.1.2 tf.1).2
      have d := Poly.dvd_of_allDvd (ρ := w.ρ) hc.2
      refine I.nextNew hb hp ⟨by simpa using Rng.has_add tf.1 tg.1, ?_⟩
      simp only [Poly.eval_add]
      rw [tf.2] at b ⊢
      rcases hv with hv | hv <;> rw [hv]
      · exact rep_or_disj hc.1.1 b tg.2 d
      · exact rep_xor_disj hc.1.1 b tg.2 d
    · cases h
  · cases h

theorem Inv.setFe (I : Inv w s) {nV : Nat} {lines : List Expr} {fe : Trie Poly} (h : FeOk w nV lines fe) :
    Inv w { s with fe := fe, nV := nV, lines := lines } :=
  ⟨I.atoms, I.facts, I.rep, I.mults, I.sat, I.ok, I.last, h, I.wide, I.guess⟩

theorem FeOk.set {nV : Nat} {lines : List Expr} {fe : Trie Poly} (h : FeOk w nV lines fe) {j : Nat} {p : Poly}
    (k : ∀ env : List Int, (∀ j, j < cx.spec.inp.elems.length → env.getD j 0 = (cx.spec.inp.vals w.x).getD j 0) →
      cx.spec.inp.elems.length ≤ nV →
      (∀ j p, fe.get j = some p → j < nV ∧ (cx.spec.m : Int) ∣ env.getD j 0 - p.eval w.ρ) →
      j < nV ∧ (cx.spec.m : Int) ∣ env.getD j 0 - p.eval w.ρ) : FeOk w nV lines (fe.set p j) := by
  obtain ⟨env, h1, h2, h3, h4, h5⟩ := h
  refine ⟨env, h1, h2, h3, h4, fun i q hq => ?_⟩
  rw [Trie.get_set] at hq
  split at hq
  · cases hq; subst i; exact k env h4 h2 h5
  · exact h5 i q hq

theorem getD_append_lt (env : List Int) (v : Int) {j : Nat} (h : j < env.length) :
    (env ++ [v]).getD j 0 = env.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem FeOk.skip {nV : Nat} {e : Expr} {lines : List Expr} {fe : Trie Poly} (h : FeOk w nV (e :: lines) fe) :
    FeOk w (nV + 1) lines fe := by
  obtain ⟨env, h1, h2, h3, h4, h5⟩ := h
  refine ⟨env ++ [e.eval env], by simp [h1], by omega, h3, fun j hj => ?_, fun j p hp => ?_⟩
  · rw [getD_append_lt _ _ (by omega)]; exact h4 j hj
  · have := h5 j p hp
    rw [getD_append_lt _ _ (by omega)]; exact ⟨by omega, this.2⟩

theorem FeOk.line {nV : Nat} {e : Expr} {lines : List Expr} {fe : Trie Poly} (h : FeOk w nV (e :: lines) fe)
    {p : Poly} (hp : exprPoly cx.spec.m fe.get e = some p) : FeOk w (nV + 1) lines (fe.set p nV) := by
  obtain ⟨env, h1, h2, h3, h4, h5⟩ := h
  refine ⟨env ++ [e.eval env], by simp [h1], by omega, h3, fun j hj => ?_, fun j q hq => ?_⟩
  · rw [getD_append_lt _ _ (by omega)]; exact h4 j hj
  · rw [Trie.get_set] at hq
    split at hq
    · cases hq; subst j
      refine ⟨by omega, ?_⟩
      have : (env ++ [e.eval env]).getD nV 0 = e.eval env := by simp [← h1]
      rw [this]
      exact exprPoly_sound w.one (fun i q hq => (h5 i q hq).2) hp
    · have := h5 j q hq
      rw [getD_append_lt _ _ (by omega)]; exact ⟨by omega, this.2⟩

theorem Inv.appElem (I : Inv w s) {c : Call} (hc : s.last = some c) {k v : Nat} {e : Fe} {ins qs : List Poly} {p q : Poly}
    (he : c.spec.out.elems[k]? = some e) (hv : c.spec.prog.outs[k]? = some v)
    (hi : s.fesOf c.spec.inp.words (listAt c.args) c.spec.inp.elems = some ins)
    (hp : s.feOf c.spec.out.words (outAt c) e = some p)
    (hl : linesPoly cx.spec.m c.spec.prog.lines ins = some qs) (hq : qs[v]? = some q)
    (hm : c.spec.m % cx.spec.m = 0) : (cx.spec.m : Int) ∣ (p.sub q).eval w.ρ := by
  obtain ⟨y, h1, _, h3⟩ := I.last c hc
  have ep := I.feOf (at_out w.virt h1) hp
  have ei := I.fesOf (at_list w.virt c.args) hi
  have d := h3.2 k
  have dm : (cx.spec.m : Int) ∣ (c.spec.m : Int) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hm)
  have l := linesPoly_sound (ρ := w.ρ) w.one (m := cx.spec.m) c.spec.prog.lines
    (env := c.spec.inp.vals (c.args.map (·.eval w.σ))) (ps := ins) (by simp [Side.vals, ← ei])
    (fun i p hp => by simp [Side.vals, ← ei, List.getD_eq_getElem?_getD, hp]) hl v q hq
  have e1 : (c.spec.out.vals y).getD k 0 = p.eval w.ρ := by
    simp [Side.vals, List.getD_eq_getElem?_getD, he, ep]
  have e2 : (c.spec.prog.eval (c.spec.inp.vals (c.args.map (·.eval w.σ)))).getD k 0 =
      (Slp.runLines (c.spec.inp.vals (c.args.map (·.eval w.σ))) c.spec.prog.lines).getD v 0 := by
    simp [Slp.eval, List.getD_eq_getElem?_getD, hv]
  rw [e1, e2] at d
  have := dvd_add (dm.trans d) l
  rw [Poly.eval_sub]; convert this using 1; ring

theorem Trie.get_restrict {α : Type} {t : Trie α} {ok : α → Bool} {k : Nat} {v : α} : ∀ {l : List Nat} {acc : Trie α},
    (t.restrict ok l acc).get k = some v → (t.get k = some v ∧ ok v = true) ∨ acc.get k = some v
  | [], _, h => .inr h
  | j :: r, acc, h => by
    simp only [Trie.restrict] at h
    split at h
    · rename_i u hu
      rcases Trie.get_restrict h with h | h
      · exact .inl h
      · split at h
        · rw [Trie.get_set] at h
          split at h
          · cases h; subst k; exact .inl ⟨hu, ‹_›⟩
          · exact .inr h
        · exact .inr h
    · exact Trie.get_restrict h

@[simp] theorem Trie.get_fresh {α : Type} (n k : Nat) : (Trie.fresh n : Trie α).get k = none := by
  simp [Trie.get_eq, Trie.fresh, Trie.getC]

theorem Trie.of_restrict {α : Type} {t : Trie α} {ok : α → Bool} {k : Nat} {v : α} {l : List Nat} {acc : Trie α}
    (h : (t.restrict ok l acc).get k = some v) (e : acc.get k = none := by simp) : t.get k = some v ∧ ok v = true :=
  (Trie.get_restrict h).resolve_right (by simp [e])

theorem Inv.prune (I : Inv w s) (a b c d e : List Nat) : Inv w (s.doPrune a b c d e) where
  atoms := fun k r h => I.atoms k r (Trie.of_restrict h).1
  facts := fun k r h => I.facts k r (Trie.of_restrict h).1
  rep := fun n j h => by
    obtain ⟨h1, h2⟩ := Trie.of_restrict h
    obtain ⟨f, hf, hr⟩ := I.rep n j h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h2
    have := (Trie.of_restrict hg).1
    rw [hf] at this; cases this
    exact ⟨f, hg, hr⟩
  mults := fun k r h => I.mults k r (Trie.of_restrict h).1
  sat := I.sat
  ok := I.ok
  last := fun _ h => by cases h
  guess := I.guess
  fe := by
    obtain ⟨env, h1, h2, h3, h4, h5⟩ := I.fe
    exact ⟨env, h1, h2, h3, h4, fun j p h => h5 j p (Trie.of_restrict h).1⟩
  wide := fun n k j h => by
    obtain ⟨h1, h2⟩ := Trie.of_restrict h
    obtain ⟨f, hf, hr⟩ := I.wide n k j h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h2
    have := (Trie.of_restrict hg).1
    rw [hf] at this; cases this
    exact ⟨f, hg, hr⟩

set_option maxHeartbeats 1000000 in
theorem step0_sound (I : Inv w s) {c : Cmd} {s' : St} (h : step0 cx s c = some s') : Inv w s' := by
  cases c with
  | assume k =>
    simp only [step0, St.doAssume, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, i, hi, f, hf, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨g, hg, hr⟩ := I.rep _ _ hi
      rw [hf] at hg; cases hg
      have t := (I.facts _ _ hf).2
      have b := Rng.within_has hc.2 t
      have a := I.guess e (List.mem_of_getElem? he) hc.1
      rw [← hr.dec_eq b.1 (by omega)] at a
      exact I.narrow hf (Rng.has_meet t ⟨b.1, a⟩)
    · cases h
  | prune a b c d e => cases h; exact I.prune ..
  | inSum k =>
    simp only [step0, St.doInSum, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, p, hp, rfl⟩ := h
    refine I.push ?_
    simp only [Fact.True, I.feOf (at_in w) hp]
    exact w.inRange.2.1 e (List.mem_of_getElem? he)
  | inRel k =>
    simp only [step0, St.doInRel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, p, hp, rfl⟩ := h
    refine I.push ?_
    simp only [Fact.True, I.relOf (at_in w) hp]
    exact w.inRange.2.2.1 e (List.mem_of_getElem? he)
  | inMult k => exact I.dvdMult (at_in w) w.inRange h
  | appMult k =>
    simp only [step0, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨y, h1, h2, _⟩ := I.last c hc
    exact I.dvdMult (at_out w.virt h1) h2 h
  | multComb z mz =>
    simp only [step0, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, ⟨u, hu, hp⟩, rfl⟩ := h
    refine I.pushMult ?_
    simpa [I.addZeros hu] using I.addMults hp
  | lin c0 l mono =>
    simp only [step0, St.doLin, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    have t := I.lin (constFact_true _ _) hf
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact I.push (Rng.has_meet t (Poly.range_has I.atoms hr))
    · cases h; exact I.push t
  | mul i j =>
    simp only [step0, St.doMul] at h
    split at h
    · rename_i f g hf hg
      cases h
      refine I.push ?_
      simp only [Fact.True, Poly.eval_mul w.one]
      split
      · subst j; rw [hf] at hg; cases hg; exact Rng.has_sq (I.facts _ _ hf).2
      · exact Rng.has_mul (I.facts _ _ hf).2 (I.facts _ _ hg).2
    · cases h
  | div i d =>
    simp only [step0, St.doDiv, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine I.push (Rng.has_exactDiv hc.1 ?_)
      rw [Poly.eval_divBy hc.2]; exact (I.facts _ _ hf).2
    · cases h
  | boolSq i =>
    simp only [step0, St.doBoolSq, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    split at h
    · rename_i hc
      cases h
      have := Rng.within_has hc (I.facts _ _ hf).2
      refine I.push ?_
      simp only [Fact.True, Poly.eval_sub, Poly.eval_mul w.one]
      have : f.p.eval w.ρ = 0 ∨ f.p.eval w.ρ = 1 := by omega
      rcases this with e | e <;> rw [e] <;> exact Rng.has_pt 0
    · cases h
  | reexp i z =>
    simp only [step0, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, p, hp, rfl⟩ := h
    refine I.push ?_
    simp only [Fact.True, I.addZeros hp]; exact (I.facts _ _ hf).2
  | refine i k l =>
    simp only [step0, St.doRefine, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, r, hr, rfl⟩ := h
    exact I.narrow hf (I.refineAt (I.facts _ _ hf).2 (by simp [AsgOk]) hr)
  | refineCases i atoms hints =>
    simp only [step0, St.doRefineCases, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, r, hr, rfl⟩ := h
    exact I.narrow hf (enum_sound I.atoms (fun _ _ _ ha hk => I.refineAll (I.facts _ _ hf).2 ha hk) _ _ _
      (by simp [AsgOk]) hr)
  | cong i d r =>
    simp only [step0, St.doCong, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact I.narrow hf (Rng.has_residue hc.1 (by simpa using Poly.dvd_of_allDvd (ρ := w.ρ) hc.2) (I.facts _ _ hf).2)
    · cases h
  | tighten a i =>
    simp only [step0, St.doTighten, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, h⟩ := h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine I.setAtom ?_
      rw [← Poly.eval_var w.one hc.2, ← hc.1]; exact (I.facts _ _ hf).2
    · cases h
  | renode n j z =>
    simp only [step0, St.doRenode] at h
    split at h
    · rename_i f g hf hg
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, h⟩ := h
      split at h
      · rename_i hc
        cases h
        have := Poly.dvd_of_allDvd (ρ := w.ρ) hc
        rw [I.addZeros hd, Poly.eval_sub] at this
        exact I.bind hg ((I.ofAtom hf).2.congr this)
      · cases h
    · cases h
  | skip n =>
    simp only [step0, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have := skip_sound hr I.sat
    exact ⟨I.atoms, I.facts, I.rep, I.mults, this.1, fun k => I.ok (this.2 k), I.last, I.fe, I.wide, I.guess⟩
  | raw k =>
    simp only [step0, St.doRaw] at h
    split at h
    · rename_i o a b c rest hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      refine I.nextNew hb (plain_op ..) ?_
      rw [show w.σ s.cur = _ from I.head hb]; exact I.rawOp hf
    · cases h
  | «alias» i k =>
    simp only [step0, St.doAlias] at h
    split at h
    · rename_i o a b c rest hb
      split at h
      · rename_i f g hf hg
        split at h
        · rename_i hc
          cases h
          refine I.next hb (plain_op ..) hg ?_
          rw [show w.σ s.cur = _ from I.head hb]
          exact (I.rawOp hf).2.congr (by simpa using Poly.dvd_of_allDvd (ρ := w.ρ) hc)
        · cases h
      · cases h
    · cases h
  | prodHi i j l k =>
    simp only [step0, St.doProdHi] at h
    split at h
    · rename_i a b c rest hb
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_mul w.one, one_mul, (I.viewU hx).2, (I.viewU hy).2] at sp
          exact rep_umulh sp
        · cases h
      · cases h
    · rename_i a b c rest hb
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_mul w.one, one_mul, (I.viewS hx).2, (I.viewS hy).2] at sp
          exact rep_smulh sp
        · cases h
      · cases h
    · rename_i a b c rest hb
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_mul w.one, one_mul, (I.viewU hx).2, (I.viewU hy).2] at sp
          exact rep_mul52hi sp
        · cases h
      · cases h
    · cases h
  | prodLo i j l =>
    simp only [step0, St.doProdLo] at h
    split at h
    · rename_i a b c rest f hb hf
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          simp only [Bool.and_eq_true] at hc
          have d := Poly.dvd_of_allDvd (ρ := w.ρ) hc.2
          have r := Rng.within_has hc.1 (I.facts _ _ hf).2
          rw [Poly.eval_sub, Poly.eval_mul w.one, (I.viewU hx).2, (I.viewU hy).2] at d
          exact rep_mul52lo r.1 r.2 d
        · cases h
      · cases h
    · rename_i a b c rest f hb hf
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          have d := Poly.dvd_of_allDvd (ρ := w.ρ) hc
          rw [Poly.eval_sub, Poly.eval_mul w.one, (I.viewU hx).2, (I.viewU hy).2] at d
          exact rep_mul32u.congr d
        · cases h
      · cases h
    · rename_i a b c rest f hb hf
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          have d := Poly.dvd_of_allDvd (ρ := w.ρ) hc
          rw [Poly.eval_sub, Poly.eval_mul w.one, (I.viewS hx).2, (I.viewS hy).2] at d
          exact rep_mul32s.congr d
        · cases h
      · cases h
    · cases h
  | carry i j k l t =>
    simp only [step0, St.doCarry] at h
    split at h
    · rename_i n a b c rest hb
      split at h
      · rename_i x y z hx hy hz
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_add, Poly.eval_add, one_mul, (I.viewU hx).2, (I.viewU hy).2, (I.viewU hz).2] at sp
          exact rep_carry sp
        · cases h
      · cases h
    · rename_i n a b c rest hb
      split at h
      · rename_i x y z hx hy hz
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_sub, Poly.eval_sub, neg_one_mul, (I.viewU hx).2, (I.viewU hy).2, (I.viewU hz).2] at sp
          exact rep_borrow sp
        · cases h
      · cases h
    · rename_i a b c rest hb
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_sub, neg_one_mul, (I.viewU hx).2, (I.viewU hy).2] at sp
          exact rep_ltu sp
        · cases h
      · cases h
    · rename_i a b c rest hb
      split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨f, hf, sp⟩ := I.isSplit hc
          refine I.next hb (plain_op ..) hf ?_
          rw [show w.σ s.cur = _ from I.head hb]
          rw [Poly.eval_sub, neg_one_mul, (I.viewS hx).2, (I.viewS hy).2] at sp
          exact rep_lts sp
        · cases h
      · cases h
    · cases h
  | sar i l t =>
    simp only [step0, St.doSar] at h
    split at h
    · rename_i a v c rest hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      split at h
      · rename_i hc
        cases h
        obtain ⟨f, hf, sp⟩ := I.isSplit hc
        refine I.next hb (plain_op ..) hf ?_
        rw [show w.σ s.cur = _ from I.head hb]
        rw [one_mul, (I.viewS hx).2] at sp
        exact rep_sar sp
      · cases h
    · cases h
  | sext i =>
    simp only [step0, St.doSext] at h
    split at h
    · rename_i k n b c rest hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      have t := I.viewS hf
      simp only [St.viewS, Option.bind_eq_some_iff] at hf
      obtain ⟨g, hg, hf⟩ := hf
      split at hf
      · cases hf
        refine I.next hb (plain_op ..) (I.congView hg).1 ?_
        rw [show w.σ s.cur = _ from I.head hb, t.2]
        exact rep_sext
      · cases hf
    · cases h
  | cat ps raw =>
    simp only [step0, St.doCat] at h
    split at h
    · rename_i st rest hb
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, f, hf, rfl⟩ := h
      have t := asCat_sound (I.head hb) hl
      refine I.nextNew hb t.1 ?_
      rw [t.2]; exact I.catIs hf
    · cases h
  | nonzero =>
    simp only [step0, St.doNonzero] at h
    split at h
    · rename_i a b c rest hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      split at h
      · rename_i hc
        cases h
        have t := I.ofAtom hf
        simp only [Bool.or_eq_true] at hc
        have z := t.2.ne_zero (hc.imp (Rng.within_has · t.1) (Rng.within_has · t.1))
        refine I.nextNew hb (plain_op ..) ⟨constFact_true _ _, ?_⟩
        rw [show w.σ s.cur = _ from I.head hb]
        simp only [Op.eval, W.ofBool, z, decide_false, constFact_eval]
        exact Rep.self 0
      · cases h
    · cases h
  | disj k a =>
    simp only [step0, St.doDisj] at h
    split at h
    · rename_i x y c rest hb
      have hv : w.σ s.cur = x.eval w.σ ||| y.eval w.σ := I.head hb
      cases h1 : s.disj rest x y k a with
      | some t => rw [h1] at h; cases h; exact I.disj hb (plain_op ..) (.inl hv) h1
      | none => rw [h1] at h; exact I.disj hb (plain_op ..) (.inl (hv.trans (BitVec.or_comm ..))) h
    · rename_i x y c rest hb
      have hv : w.σ s.cur = x.eval w.σ ^^^ y.eval w.σ := I.head hb
      cases h1 : s.disj rest x y k a with
      | some t => rw [h1] at h; cases h; exact I.disj hb (plain_op ..) (.inr hv) h1
      | none => rw [h1] at h; exact I.disj hb (plain_op ..) (.inr (hv.trans (BitVec.xor_comm ..))) h
    · cases h
  | cases atoms r =>
    simp only [step0, St.doCases] at h
    split at h
    · rename_i st rest hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨g, hg, rfl⟩ := h
      have hs := I.head hb
      obtain ⟨_, asg, _, ha, hk⟩ := enum_case I.atoms _ _ _ (by simp [AsgOk]) hg
      have c := I.caseAt ha hs hk
      exact I.nextNew hb c.1 ⟨enum_sound I.atoms (fun _ _ _ ha hk => (I.caseAt ha hs hk).2.1) _ _ _
        (by simp [AsgOk]) hg, c.2.2⟩
    · cases h
  | assert =>
    simp only [step0, St.doAssert] at h
    split at h
    · rename_i a rest hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨f, hf, h⟩ := h
      split at h
      · rename_i hc
        cases h
        have t := I.ofAtom hf
        simp only [Bool.or_eq_true] at hc
        exact I.advance hb (t.2.ne_zero (hc.imp (Rng.within_has · t.1) (Rng.within_has · t.1)))
      · cases h
    · cases h
  | app which sums =>
    simp only [step0, St.doApp] at h
    split at h
    · rename_i f args k rest hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨h1, h2, h3⟩ := w.calls e (List.mem_of_getElem? he) _ (I.sideOk (at_list w.virt args) hc.2)
        rw [hc.1] at h1 h2 h3
        have J := I.advance hb h1
        refine ⟨J.atoms, J.facts, J.rep, J.mults, J.sat, J.ok, fun c hc => ?_, J.fe, J.wide, J.guess⟩
        cases hc
        exact ⟨_, I.head hb, h2, h3⟩
      · cases h
    · cases h
  | appSum k =>
    simp only [step0, St.doAppSum, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, e, he, p, hp, rfl⟩ := h
    obtain ⟨y, h1, h2, _⟩ := I.last c hc
    refine I.push ?_
    simp only [Fact.True, I.feOf (at_out w.virt h1) hp]
    exact h2.2.1 e (List.mem_of_getElem? he)
  | appRel k =>
    simp only [step0, St.doAppRel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, e, he, p, hp, rfl⟩ := h
    obtain ⟨y, h1, h2, _⟩ := I.last c hc
    refine I.push ?_
    simp only [Fact.True, I.relOf (at_out w.virt h1) hp]
    exact h2.2.2.1 e (List.mem_of_getElem? he)
  | appElem k =>
    simp only [step0, St.doAppElem, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    split at h
    · rename_i e v ins he hv hi
      split at h
      · rename_i p q hp hq
        split at h
        · rename_i hm
          cases h
          simp only [Option.bind_eq_some_iff] at hq
          obtain ⟨qs, hl, hq⟩ := hq
          exact I.pushMult (I.appElem hc he hv hi hp hl hq hm)
        · cases h
      · cases h
    · cases h
  | feIn j =>
    simp only [step0, St.doFeIn, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, p, hp, rfl⟩ := h
    refine I.setFe (I.fe.set fun env h1 h2 _ => ?_)
    have hj : j < cx.spec.inp.elems.length := (List.getElem?_eq_some_iff.1 he).1
    refine ⟨by omega, ?_⟩
    rw [h1 j hj, I.feOf (at_in w) hp]
    simp [Side.vals, List.getD_eq_getElem?_getD, he]
  | line =>
    simp only [step0, St.doLine] at h
    split at h
    · rename_i e rest hl
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      exact I.setFe ((hl ▸ I.fe).line hp)
    · cases h
  | fexact ka kb kc kr m l => exact I.fexact h
  | fnear => exact I.fnear h
  | fview n k k' i z => exact I.fview h
  | fok ka kb kc kr u i => exact I.fok h
  | fbits n k => exact I.fbits h
  | fint n k i => exact I.fint h
  | fcases n k atoms r srcs => exact I.fcases h
  | xorTop => exact I.xorTop h
  | skipLine =>
    simp only [step0, St.doSkipLine] at h
    split at h
    · rename_i e rest hl
      cases h
      exact I.setFe (hl ▸ I.fe).skip
    · cases h
  | cut j g l z mz =>
    simp only [step0, St.doCut] at h
    split at h
    · rename_i p f hp hf
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, d', hd', h⟩ := h
      split at h
      · rename_i hc
        cases h
        refine I.setFe (I.fe.set fun env _ _ h3 => ?_)
        have a := h3 j p hp
        have b := I.addMults hd'
        have c := Poly.dvd_of_allDvd (ρ := w.ρ) hc
        rw [I.addZeros hd, Poly.eval_sub] at b
        refine ⟨a.1, ?_⟩
        have := dvd_sub (dvd_add a.2 b) c
        convert this using 1; ring
      · cases h
    · cases h
  | _ => cases h

theorem Inv.wordAtom (I : Inv w s) (hA : s.nA < monoBase) {n : Nat} {r : Rng}
    (hd : w.ρ s.nA = dec r.lo (w.σ n)) (hr : dec r.lo (w.σ n) ≤ r.hi) : Inv w (s.wordAtom n r).1 := by
  have t : r.Has (w.ρ s.nA) := hd ▸ ⟨(dec_range _ _).1, hr⟩
  have e := Poly.eval_var w.one hA
  refine Inv.bind (s := (s.newAtom r).push ⟨.var s.nA, r⟩) (f := ⟨.var s.nA, r⟩)
    (Inv.push (s := s.newAtom r) (I.setAtom t) (by simpa only [Fact.True, e] using t)) (St.push_get _ _) ?_
  simp only [e, hd]; exact Rep.dec _ _

theorem Inv.dvdAtom (I : Inv w s) (hA : s.nA < monoBase) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y)
    {d : Side} (hd : d.InRange y) {k i : Nat} {r : St × Def} (h : s.dvdAtom d at' k i = some r)
    (hr : w.ρ s.nA = r.2.eval w.σ w.ρ) : Inv w r.1 := by
  simp only [St.dvdAtom, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, p, hp, f, hf, h⟩ := h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Def.eval] at hr
    have z := Poly.dvd_of_allDvd (ρ := w.ρ) hc.2
    rw [zero_dvd_iff, Poly.eval_sub, I.relOf ha hp] at z
    have dv : e.2 ∣ f.p.eval w.ρ := by
      have := hd.2.2.2 e (List.mem_of_getElem? he)
      rwa [show relVal (d.words.int y) e.1 = f.p.eval w.ρ by omega] at this
    have q : e.2 * w.ρ s.nA = f.p.eval w.ρ := by rw [hr]; exact Int.mul_ediv_cancel' dv
    have ev := Poly.eval_var w.one hA
    have t : (f.r.exactDiv e.2).Has (w.ρ s.nA) := Rng.has_exactDiv hc.1 (q ▸ (I.facts _ _ hf).2)
    refine Inv.push (Inv.push (s := s.newAtom _) (I.setAtom t) (by simpa only [Fact.True, ev] using t)) ?_
    simp only [Fact.True, Poly.eval_addMul, ev, ← q, neg_mul, add_neg_cancel]; exact Rng.has_pt 0
  · cases h

theorem step1_sound (I : Inv w s) (hA : s.nA < monoBase) {c : Cmd} {r : St × Def} (h : step1 cx s c = some r)
    (hd : w.ρ s.nA = r.2.eval w.σ w.ρ) : Inv w r.1 := by
  cases c with
  | input i =>
    simp only [step1] at h
    split at h
    · rename_i hi
      cases h
      refine I.wordAtom hA hd ?_
      rw [show w.σ i = _ from at_in w i (.n i) (by simp [inAt, hi])]; exact (wordRng_has w.inRange i).2
    · cases h
  | inDvd k i => exact I.dvdAtom hA (at_in w) w.inRange h hd
  | appDvd k i =>
    simp only [step1, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨y, h1, h2, _⟩ := I.last c hc
    exact I.dvdAtom hA (at_out w.virt h1) h2 h hd
  | fround ka kb kc kr u m i => exact I.fround hA h hd
  | fwide ka kb kc kr u i => exact I.fwide hA h hd
  | freduce k => exact I.freduce hA h hd
  | havoc n lo => cases h; exact I.wordAtom hA hd (dec_range _ _).2
  | split i k =>
    simp only [step1, St.doSplit, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    simp only [Def.eval] at hd
    have e := Poly.eval_var w.one hA
    have t : (f.r.fdiv (pow2 k)).Has (w.ρ s.nA) := hd ▸ Rng.has_fdiv (pow2_pos k) (I.facts _ _ hf).2
    refine Inv.push (Inv.push (s := s.newAtom _) (I.setAtom t) (by simpa only [Fact.True, e] using t)) ?_
    simp only [Fact.True, Poly.eval_addMul, e, hd, Rng.Has]
    have h1 := Int.emod_nonneg (f.p.eval w.ρ) (pow2_pos k).ne'
    have h2 := Int.emod_lt_of_pos (f.p.eval w.ρ) (pow2_pos k)
    rw [Int.emod_def] at h1 h2
    constructor <;> linarith
  | atomise i =>
    simp only [step1, St.doAtomise, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    simp only [Def.eval, pow2_eq, pow_zero, Int.ediv_one] at hd
    have e := Poly.eval_var w.one hA
    have t : f.r.Has (w.ρ s.nA) := hd ▸ (I.facts _ _ hf).2
    refine Inv.push (Inv.push (s := s.newAtom _) (I.setAtom t) (by simpa only [Fact.True, e] using t)) ?_
    simp only [Fact.True, Poly.eval_sub, e, hd, sub_self]; exact Rng.has_pt 0
  | bool =>
    simp only [step1, St.doBool] at h
    split at h
    · rename_i o a b c rest hb
      split at h
      · rename_i ho
        cases h
        refine (I.wordAtom (n := s.cur) (r := ⟨0, 1⟩) hA hd ?_).advance (st := .op o a b c) hb trivial
        rw [dec_zero, show w.σ s.cur = _ from I.head hb]
        show _ ≤ (1 : Int)
        exact_mod_cast bool_le ho
      · cases h
    · cases h
  | andLe i =>
    simp only [step1, St.doAndLe] at h
    split at h
    · rename_i a b c rest hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      refine (I.wordAtom (n := s.cur) (r := ⟨0, f.r.hi⟩) hA hd ?_).advance (st := .op .and a b c) hb trivial
      rw [dec_zero, show w.σ s.cur = a.eval w.σ &&& b.eval w.σ from I.head hb]
      cases h1 : s.viewU a 64 i with
      | some t =>
        rw [h1] at hf; cases hf
        have t := I.viewU h1
        have := t.1.2
        rw [t.2] at this
        exact le_trans (by exact_mod_cast and_le_left) this
      | none =>
        rw [h1] at hf
        have t := I.viewU hf
        have := t.1.2
        rw [t.2] at this
        exact le_trans (by exact_mod_cast and_le_right) this
    · cases h
  | appWord j =>
    simp only [step1, St.doAppWord, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    split at h
    · rename_i hj
      cases h
      obtain ⟨y, h1, h2, _⟩ := I.last c hc
      refine I.wordAtom hA hd ?_
      rw [out_word w.virt h1 hj]; exact (wordRng_has h2 j).2
    · cases h
  | _ => cases h

end NistP.Arith
