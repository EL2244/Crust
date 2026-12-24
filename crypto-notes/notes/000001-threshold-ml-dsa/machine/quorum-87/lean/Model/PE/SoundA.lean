import Model.PE.Plain
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape

theorem toLog_reads {F V : Type} [Field F] {φ : Pl → V} {l : List (Ent F)} {zp : Nat → F} {t : Nat} {v : V}
    (hv : ((toLog φ l zp).rel t).Reads v) : ∃ x ∈ l, ∃ p, x.rel.Reads p ∧ φ p = v := by
  cases e : l[t]? with
  | none => simp only [toLog, e] at hv; rcases hv with ⟨_, x, _⟩ | ⟨_, x, _⟩ <;> cases x
  | some x =>
    rw [toLog_rel _ _ e] at hv
    exact ⟨x, List.mem_of_getElem? e, mapR_reads hv⟩

structure Sz (R : Par) : Prop where
  M2_pos : 0 < R.M2
  work : R.c1 - 12 ≤ 2 ^ 22
  nP : R.nP ≤ 2 ^ 22
  nq : R.nq ≤ 2 ^ 22
  fold : 2 * 972 + 2 * R.M2 ≤ 2 ^ 19
  k_ge : 9 ≤ R.k
section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare)
include h hk
theorem sz : Sz R := by
  have e := nbatch R
  have c := keygen_counts.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Par.M2, Par.c1, Par.nsm, Par.nP, Par.nq, k_plain R, Par.lens, e, if_false, c] <;> decide
theorem log_facts (cs : List Common) : (R.rounds cs).flatten.length ≤ 2 ^ 22 ∧
    InCols R.M2 ((R.rounds cs).flatten.map Ent.sh) ∧
    ∀ e ∈ (R.rounds cs).flatten, ∀ p, e.rel.Reads p → LowP R (R.plc cs p) := by
  obtain ⟨h1, h2, -⟩ := (good_keygen realC).log (R.zp cs)
  obtain ⟨-, c2, -, c4⟩ := keygen_counts
  have e1 : (R.rounds cs).flatten = (keygen realC).log (R.zp cs) := rounds_log R cs
  rw [e1]
  refine ⟨?_, ?_, fun x hx p hp => ?_⟩
  · rw [← List.length_map (f := Ent.sh), h1, c2]; decide
  · exact (keygen_fits realC _).M_le
  · obtain ⟨t, ht⟩ := List.getElem?_of_mem hx
    have a := h2.reads ht p hp
    rw [h1, c4] at a
    simp only [Par.plc]
    match p, a with
    | .src n, a => have : n < 22628 := a; simp only [keygenPlace, LowP, Par.nsm]; omega
    | .inp n, a => have : n < 0 := a; omega
    | .msk .W n, a => have : n < 9186 := a; simp only [keygenPlace, LowP, Par.nsm]; omega
    | .msk .O n, a => have : n < 4167 := a; simp only [keygenPlace, LowP, Par.nP]; omega
    | .msk .X n, a => have : n < 0 := a; omega
theorem log_reads (cs : List Common) {t : Nat} {v : Val} (hv : ((R.log cs).rel t).Reads v) : LowP R v := by
  unfold Par.log at hv
  obtain ⟨x, hx, p, h1, rfl⟩ := toLog_reads hv
  exact (log_facts h hk cs).2.2 x hx p h1
theorem layout_ok : R.layout.Ok :=
  have z := sz h hk
  ⟨(by decide : 0 < 972), z.M2_pos, zetaL_pow_inj, fun a b ha hb => nat_inj
    (by have := z.fold; have : a ≤ 2 * R.M2 := ha; unfold P; omega)
    (by have := z.fold; have : b ≤ 2 * R.M2 := hb; unfold P; omega)⟩
end

theorem rowOf_take' {F : Type} [Field F] (ns : List Nat) (xs : List (Nat → F)) {m : Nat} (hm : ns.length ≤ m) :
    rowOf ns (xs.take m) = rowOf ns xs := by
  induction ns generalizing xs m with
  | nil => funext t; cases xs.take m <;> cases xs <;> rfl
  | cons n ns ih =>
    cases m with
    | zero => simp at hm
    | succ m => cases xs with
      | nil => rfl
      | cons x xs => funext t; simp only [List.take_succ_cons, rowOf, ih xs (by simpa using hm)]
theorem getD_take' {α : Type} (l : List α) {r m : Nat} (hm : r < m) (d : α) : (l.take m).getD r d = l.getD r d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hm]
theorem log_take {R : Par} [Plain R] (hk : 2 ≤ R.k) (cs : List Common) {m : Nat} (hm : R.k ≤ m) :
    R.zp (cs.take m) = R.zp cs ∧ R.plc (cs.take m) = R.plc cs ∧ R.rounds (cs.take m) = R.rounds cs ∧ R.log (cs.take m) = R.log cs := by
  have e1 : R.zp (cs.take m) = R.zp cs := by
    unfold Par.zp; rw [List.drop_take, List.map_take, rowOf_take' _ _ (by have := k_plain R; omega)]
  have e2 : R.plc (cs.take m) = R.plc cs := rfl
  have e3 : R.rounds (cs.take m) = R.rounds cs := by rw [rounds_eq, rounds_eq, e1]
  exact ⟨e1, e2, e3, by unfold Par.log; rw [e1, e2, e3]⟩

section Ren
variable {F E V V' : Type} [Field F] [Field E] (e : V → V')
def renA (a : Aff V F) : Aff V' F := ⟨a.c, a.ts.map fun t => (t.1, e t.2)⟩
def renR (r : Rel V F) : Rel V' F := ⟨r.prods.map fun p => (renA e p.1, renA e p.2), renA e r.lin⟩
def renL (lg : Log V F) : Log V' F := ⟨lg.R, fun t => renR e (lg.rel t), lg.zp⟩
def renLay (L : Layout F E V) : Layout F E V' := ⟨L.X, L.M1, L.M2, L.ζ, L.p2, fun a k => e (L.el a k), L.seg⟩
theorem renA_eval (a : Aff V F) (s : V' → F) : (renA e a).eval s = a.eval fun v => s (e v) := by
  simp only [renA, Aff.eval, lsum_map]
variable (L : Layout F E V) (lg : Log V F) (s : V' → F)
theorem cell_ren (t : Nat) : (renLay e L).cell (renL e lg) t = (L.cell lg t).map fun p => (p.1, renA e p.2.1, renA e p.2.2) :=
  Eq.trans (congrArg (Grid.place L.M1 L.M2 L.seg · t) (funext fun r => show (if r < lg.R then _ else _) = _ by split <;> rfl))
    (Grid.place_map _ _ _ _ (fun r => if r < lg.R then (lg.rel r).prods else []) fun p => (renA e p.1, renA e p.2))
theorem xv_ren (γ : E) : (renLay e L).xv (renL e lg) γ s = L.xv lg γ fun v => s (e v) := by
  funext t; rw [Layout.xv, Layout.xv, cell_ren]; cases L.cell lg t <;> simp only [Option.map, Option.elim, renA_eval] <;> rfl
theorem yv_ren : (renLay e L).yv (renL e lg) s = L.yv lg fun v => s (e v) := by
  funext t; rw [Layout.yv, Layout.yv, cell_ren]; cases L.cell lg t <;> simp only [Option.map, Option.elim, renA_eval] <;> rfl
theorem z0_ren (γ : E) : (renLay e L).z0 (renL e lg) γ s = L.z0 lg γ fun v => s (e v) := by
  simp only [Layout.z0, renL, renR, renA_eval]; rfl
theorem X2_ren (γ γ' ε : E) : (renLay e L).X2 (renL e lg) γ γ' s ε = L.X2 lg γ γ' (fun v => s (e v)) ε := by
  unfold Layout.X2; rw [xv_ren]; rfl
theorem Y2_ren (γ' ε : E) : (renLay e L).Y2 (renL e lg) γ' s ε = L.Y2 lg γ' (fun v => s (e v)) ε := by
  unfold Layout.Y2; rw [yv_ren]; rfl
theorem z2_ren (γ γ' γ'' : E) (s2 s4 : Nat → E) :
    (renLay e L).z2 (renL e lg) γ s2 γ' s4 γ'' s = L.z2 lg γ s2 γ' s4 γ'' fun v => s (e v) := by
  have : (renLay e L).z1 (renL e lg) γ s2 γ' s = L.z1 lg γ s2 γ' fun v => s (e v) := by
    unfold Layout.z1 Layout.H1; rw [z0_ren]; rfl
  unfold Layout.z2 Layout.H2; rw [this]; rfl
theorem renA_mapA {φ : Pl → V} {ψ : Pl → V'} {a : A F} (h : ∀ p, a.Reads p → e (φ p) = ψ p) : renA e (mapA φ a) = mapA ψ a := by
  simp only [renA, mapA, List.map_map]
  congr 1
  exact List.map_congr_left fun t ht => by simp only [Function.comp, h t.2 ⟨t, ht, rfl⟩]
theorem renL_toLog {φ : Pl → V} {ψ : Pl → V'} {l : List (Ent F)} (zp : Nat → F)
    (h : ∀ x ∈ l, ∀ p, x.rel.Reads p → e (φ p) = ψ p) : renL e (toLog φ l zp) = toLog ψ l zp := by
  simp only [renL, toLog]
  congr 1
  funext t
  cases c : l[t]? with
  | none => rfl
  | some x =>
    have := h x (List.mem_of_getElem? c)
    simp only [renR, mapR, List.map_map]
    congr 1
    · exact List.map_congr_left fun q hq => by
        simp only [Function.comp]
        rw [renA_mapA e fun p hp => this p (.inl ⟨q, hq, .inl hp⟩), renA_mapA e fun p hp => this p (.inl ⟨q, hq, .inr hp⟩)]
    · exact renA_mapA e fun p hp => this p (.inr hp)
end Ren

end E2E.PE.Snd
