import NistP.Cores.Glue.Poly
import NistP.Cores.Glue.Sound
/-! # Soundness of the checks on polynomials -/
namespace NistP.Arith.Glue
open NistP.Arith.Net NistP.FPoly

variable {m : Nat}

theorem _root_.NistP.SlpHom.chainRun {A B : Type} [Add A] [Sub A] [Neg A] [Mul A] [IntCast A]
    [Add B] [Sub B] [Neg B] [Mul B] [IntCast B] {φ : A → B} (h : SlpHom φ) (as : List (Slp × List Expr)) (env : List A) :
    (Chain.run env as).map φ = Chain.run (env.map φ) as := by
  induction as generalizing env with
  | nil => rfl
  | cons t as ih => obtain ⟨f, a⟩ := t; simp only [Chain.run, ih, List.map_append, h.slp, h.exprs]

theorem _root_.NistP.SlpHom.chain {A B : Type} [Add A] [Sub A] [Neg A] [Mul A] [IntCast A]
    [Add B] [Sub B] [Neg B] [Mul B] [IntCast B] {φ : A → B} (h : SlpHom φ) (t : Chain) (x : List A) :
    (t.eval x).map φ = t.eval (x.map φ) := by
  simp only [Chain.eval, h.exprs, h.chainRun]

variable {v : Nat → ZMod m}

structure Defs.Ok (d : Defs m) (v : Nat → ZMod m) : Prop where
  defs : DefsOk v d.defs
  rep : DefsOk v d.rep

theorem hm0 (m : Nat) : ((m : Nat) : ZMod m) = 0 := ZMod.natCast_self m

theorem Defs.lin_val (h0 : 0 < m) {d : Defs m} (hd : DefsOk v d.rep) (l : Lin) : val v (d.lin l).t = l.eval v := by
  have H := hom v (hm0 m) h0
  have : ∀ t, val v (termsP d.rep t).t = linSum v t := by
    intro t
    induction t with
    | nil => exact (H.int 0).trans (by simp [linSum])
    | cons a r ih =>
      obtain ⟨i, c⟩ := a
      rw [termsP, linSum, H.add, H.mul, H.int, ih, hd i]
  rw [Defs.lin, H.add, H.int, this, Lin.eval]

theorem Defs.lins_val (h0 : 0 < m) {d : Defs m} (hd : DefsOk v d.rep) (l : List Lin) :
    (l.map d.lin).map (fun p => val v p.t) = l.map (·.eval v) := by
  simp only [List.map_map]; exact List.map_congr_left fun e _ => Defs.lin_val h0 hd e

theorem defsOk_append {a b : List (FPoly m)} (ha : DefsOk v a)
    (hb : ∀ j (h : j < b.length), val v b[j].t = v (a.length + j)) : DefsOk v (a ++ b) := fun i => by
  by_cases h : i < a.length
  · have := ha i
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left h] using this
  · by_cases h2 : i - a.length < b.length
    · have := hb _ h2
      rw [show a.length + (i - a.length) = i by omega] at this
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h), h2] using this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; exact val_var v i

theorem reps_ok : ∀ (b : List (FPoly m)) (k : Nat), (∀ j (h : j < b.length), val v b[j].t = v (k + j)) →
    ∀ j (h : j < (reps k b).length), val v (reps k b)[j].t = v (k + j)
  | [], _, _, j, h => by simp [reps] at h
  | p :: r, k, hb, 0, _ => by
    simp only [reps, List.getElem_cons_zero]
    split
    · exact hb 0 (by simp)
    · exact val_var v k
  | p :: r, k, hb, j + 1, h => by
    have := reps_ok r (k + 1) (fun i hi => by
      have := hb (i + 1) (by simpa using hi); rwa [show k + 1 + i = k + (i + 1) by omega]) j (by simpa [reps] using h)
    simpa [reps, show k + (j + 1) = k + 1 + j by omega] using this

theorem of_map_eq {b : List (FPoly m)} {k n : Nat} (h : b.map (fun p => val v p.t) = (List.range' k n).map v) :
    ∀ j (h : j < b.length), val v b[j].t = v (k + j) := fun j hj => by
  have hl : b.length = n := by simpa using congrArg List.length h
  have := congrArg (·[j]?) h
  simpa [hj, List.getElem?_range', hl ▸ hj] using this

/-- The stages named in `cs` compute these chains. -/
def Chains (cs : List (Option Chain)) (R : Nat → List (ZMod m) → List (ZMod m) → Prop) : Prop :=
  ∀ id c, cs.getD id none = some c → ∀ a b, R id a b → b = c.eval a

theorem Defs.step_ok (h0 : 0 < m) {cs R} (hR : Chains cs R) {d : Defs m} (hd : d.Ok v) {s : FStep}
    (hs : s.Holds (withPick R) v) : (d.step cs s).Ok v := by
  unfold Defs.step
  simp only
  split
  · rename_i hc
    have key : ∀ new : List (FPoly m), new.map (fun p => val v p.t) = (List.range' s.base s.n).map v →
        Defs.Ok ⟨d.defs ++ new, d.rep ++ reps s.base new⟩ v := fun new e =>
      ⟨defsOk_append hd.defs (hc.1 ▸ of_map_eq e), defsOk_append hd.rep (hc.2 ▸ reps_ok new _ (of_map_eq e))⟩
    apply key
    split
    · rename_i c hc'
      split
      · rename_i hi
        rw [FStep.Holds, withPick, ite_eq_left hi] at hs
        rw [(hom v (hm0 m) h0).chain, Defs.lins_val h0 hd.rep, hR _ c hc' _ _ hs]
      · exact map_vars v _ _
    · exact map_vars v _ _
  · exact hd

theorem defsOf_ok (h0 : 0 < m) {cs R} (hR : Chains cs R) (nIn : Nat) {steps : List FStep}
    (hs : ∀ s ∈ steps, s.Holds (withPick R) v) : (defsOf m cs nIn steps).Ok v := by
  have i0 : DefsOk v (vars m 0 nIn) := by
    simpa using defsOk_append (v := v) (a := []) (fun i => val_var v i) (of_map_eq (map_vars v 0 nIn))
  have : ∀ (l : List FStep) (d : Defs m), d.Ok v → (∀ s ∈ l, s.Holds (withPick R) v) → (l.foldl (Defs.step cs) d).Ok v := by
    intro l
    induction l with
    | nil => exact fun d h _ => h
    | cons s r ih =>
      exact fun d h hl => ih _ (Defs.step_ok h0 hR h (hl s (List.mem_cons_self ..))) fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact this steps _ ⟨i0, i0⟩ hs

theorem same_sound (h0 : 0 < m) {defs : List (FPoly m)} (hd : DefsOk v defs) : ∀ {p q ex}, same defs p q ex = true →
    p.map (fun p => val v p.t) = q.map (fun p => val v p.t)
  | [], [], _, _ => rfl
  | a :: p, b :: q, ex, h => by
    simp only [same, Bool.and_eq_true] at h
    simp only [List.map_cons, sameAfter_sound v (hm0 m) h0 hd h.1, same_sound h0 hd h.2]
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem runs_sound (h0 : 0 < m) {d : Defs m} (hd : d.Ok v) {q ins outs h} (hc : runs d q ins outs h = true) :
    q.eval (ins.map (·.eval v)) = outs.map (·.eval v) := by
  unfold runs at hc
  split at hc
  · rename_i env he
    have e := equivLines_sound v (hm0 m) h0 hd.defs _ _ _ he
    rw [← Defs.lins_val h0 hd.rep outs, ← same_sound h0 hd.defs hc, Slp.eval, ← Defs.lins_val h0 hd.rep ins, ← e,
      List.map_map]
    exact List.map_congr_left fun i _ => ((hom v (hm0 m) h0).getD env i).symm
  · cases hc

theorem picks_sound (h0 : 0 < m) {d : Defs m} (hd : d.Ok v) {R s lo len x c tbl ex}
    (hc : picks d s lo len x c tbl ex = true) (hs : s.Holds (withPick R) v) :
    v s.base = c.eval v * (tbl.map (·.eval v)).getD (((x.eval v).val >>> lo) % 2 ^ len) 0 := by
  simp only [picks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have e := same_sound h0 hd.defs h5
  rw [Defs.lins_val h0 hd.rep] at e
  rw [FStep.Holds, h1, withPick_pick h2, h3, Pick] at hs
  obtain ⟨r, hr⟩ : ∃ r, s.args = x :: r := by
    cases ha : s.args with
    | nil => simp [ha] at h4
    | cons y r => simp [ha] at h4; exact ⟨r, by rw [h4]⟩
  rw [hr] at hs e
  simp only [List.range'_one, List.map_cons, List.map_nil, List.tail_cons, List.headD_cons, List.cons.injEq, and_true] at hs e
  rw [hs, e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tbl[(x.eval v).val >>> lo % 2 ^ len]? with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    rw [(hom v (hm0 m) h0).mul, Defs.lin_val h0 hd.rep, Defs.lin_val h0 hd.rep]

theorem closes_sound (h0 : 0 < m) {cs R steps res t depth} (hR : Chains cs R) (hc : closes m cs steps res t depth = true)
    {a b : List (ZMod m)} (ha : a.length = t.nIn) (h : Rel (withPick R) steps res a b) : b = t.eval a := by
  obtain ⟨v, h1, h2, h3⟩ := h
  have hd := defsOf_ok h0 hR t.nIn h2
  have e := same_sound h0 hd.defs hc
  rw [Defs.lins_val h0 hd.rep, (hom v (hm0 m) h0).chain, map_vars] at e
  rw [h3, e, h1, ha, List.range_eq_range']

/-! ## The same on polynomials -/

abbrev ev (v : Nat → ZMod m) (p : FPoly m) : ZMod m := val v p.t

theorem runsTo_sound (h0 : 0 < m) {d : Defs m} (hd : d.Ok v) {q ins hs outs} (h : runsTo d q ins hs = some outs) :
    outs.map (ev v) = q.eval (ins.map (ev v)) := by
  obtain ⟨env, he, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Slp.eval, ← equivLines_sound v (hm0 m) h0 hd.defs _ _ _ he, List.map_map]
  exact List.map_congr_left fun i _ => (hom v (hm0 m) h0).getD env i

theorem sameP_sound (h0 : 0 < m) {d : Defs m} (hd : d.Ok v) {p q} (h : sameP d p q = true) : p.map (ev v) = q.map (ev v) :=
  (Isa.foundOk_elim h).elim fun _ h => same_sound h0 hd.defs h

theorem pickP_sound (h0 : 0 < m) {d : Defs m} (hd : d.Ok v) {R steps lo len x c tbl r}
    (hs : ∀ s ∈ steps, FStep.Holds (withPick R) v s) (h : pickP d steps lo len x c tbl = some r) :
    ev v r = ev v c * (tbl.map (ev v)).getD (((v x).val >>> lo) % 2 ^ len) 0 := by
  obtain ⟨s, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hc := List.find?_some he
  have hs := hs s (List.mem_of_find?_eq_some he)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have e := same_sound h0 hd.defs h5
  rw [Defs.lins_val h0 hd.rep] at e
  rw [FStep.Holds, h1, withPick_pick h2, h3, Pick] at hs
  obtain ⟨r, hr⟩ : ∃ r, s.args = .var x :: r := by
    cases ha : s.args with
    | nil => simp [ha] at h4
    | cons y r => simp [ha] at h4; exact ⟨r, by rw [h4]⟩
  rw [hr] at hs e
  simp only [List.range'_one, List.map_cons, List.map_nil, List.tail_cons, List.headD_cons, List.cons.injEq, and_true,
    Lin.eval_var] at hs e
  rw [ev, val_var, hs, e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tbl[(v x).val >>> lo % 2 ^ len]? with
  | none => simp
  | some t => exact (hom v (hm0 m) h0).mul c t

end NistP.Arith.Glue
