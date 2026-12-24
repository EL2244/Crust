import Model.PF2.LazyDef
/-! What a call reads of a batch is the same in both games. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.U E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast

theorem yb_lay (phs b) (B : HBat) (x : Base) : (lay phs b (glue B x)).yb = B.yb := rfl
theorem w_lay (E k phs b) (B : HBat) (x : Base) : (lay phs b (glue B x)).w E k = B.w E k := by
  funext a m; simp only [HBat.w, yb_lay]
theorem w_glue (E k) (B : HBat) (x : Base) : (glue B x).w E k = B.w E k := by
  funext a m; simp only [HBat.w, show (glue B x).yb = B.yb from rfl]

structure Same (φ : LPh) (B C : HBat) : Prop where
  H : B.H = C.H
  x : B.d.x = C.d.x
  yb : B.yb = C.yb
  att : ∀ t ∈ φ.ts, B.d.nonceKit t = C.d.nonceKit t
  ex : φ.g ≠ none → ∀ e, e < 7680 → B.d.ex (8192 * phNo φ.I + 10 + e) = C.d.ex (8192 * phNo φ.I + 10 + e)
  lt : φ.g ≠ none → ∀ y, phNo φ.I = slice y → B.lt y = C.lt y
theorem same_lay {phs} (h : Apart phs) {φ} (m : φ ∈ phs) (B : HBat) (x : Base) : Same φ (lay phs φ.b (glue B x)) (φ.over B) where
  H := rfl
  x := rfl
  yb := rfl
  att t c := by
    simp only [lay]
    rw [own_one m ⟨rfl, c⟩ fun ψ a p => h.eq a m p.1 (.inr ⟨t, p.2, c⟩)]
    exact over_att c
  ex g e c := by
    have q : (8192 * phNo φ.I + 10 + e) / 8192 = phNo φ.I := by omega
    simp only [lay]
    rw [own_one m ⟨rfl, q.symm⟩ fun ψ a p => h.eq a m p.1 (.inl (p.2.trans q))]
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 g
    have c1 : ¬ (8192 * phNo φ.I + 10 + e) % 8192 < 10 := by omega
    have c2 : (8192 * phNo φ.I + 10 + e) % 8192 < 7690 := by omega
    simp only [Option.map_some, Option.getD_some, LPh.over, hy, q, c1, c2, if_true, if_false]
  lt g y c := by
    simp only [lay]
    rw [own_one m ⟨rfl, c⟩ fun ψ a p => h.eq a m p.1 (.inl (p.2.trans c.symm))]
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 g
    have q : inPh (phNo φ.I) y := c.symm
    simp only [Option.map_some, Option.getD_some, LPh.over, hz, q, if_true]

/-- Two challenges for each kit, and at most three kits. -/
def PFit (φ : LPh) : Prop := (φ.o.getD []).length ≤ 2 * φ.ts.length ∧ φ.ts.length ≤ 3
theorem row_ts {φ : LPh} (f : PFit φ) {x} (h : x ∈ φ.hph.rows) : x.2.1 / 2 ∈ φ.ts := wt_ts f.1 h
theorem rows_le {φ : LPh} (f : PFit φ) : φ.hph.rows.length ≤ 6 := by
  have a := f.1; have b := f.2
  have e : φ.hph.rows.length = (φ.o.getD []).length := wt_len ..
  omega

namespace Same
variable {φ : LPh} {B C : HBat} (h : Same φ B C) (k : FKey)
include h
theorem z : B.z k = C.z k := by funext a y n; simp only [HBat.z, h.yb]
omit k in
theorem nonce : B.d.nonce = C.d.nonce := by funext a m; simp only [BatchDraw.nonce, h.x]
theorem v {t} (c : t / 2 ∈ φ.ts) (a y) : B.v k a t y = C.v k a t y := by simp only [HBat.v, h.nonce, h.att _ c]
theorem bit {t} (c : t / 2 ∈ φ.ts) (a y) : B.bit k a t y = C.bit k a t y := by simp only [HBat.bit, h.v k c, h.att _ c]
theorem vs (f : PFit φ) : (φ.hph.rows.map fun x => B.v k x.1 x.2.1 x.2.2) = φ.hph.rows.map fun x => C.v k x.1 x.2.1 x.2.2 :=
  List.map_congr_left fun _ m => h.v k (row_ts f m) _ _
theorem bits (f : PFit φ) : (φ.hph.rows.map fun x => B.bit k x.1 x.2.1 x.2.2) = φ.hph.rows.map fun x => C.bit k x.1 x.2.1 x.2.2 :=
  List.map_congr_left fun _ m => h.bit k (row_ts f m) _ _
omit k in
theorem st (g : φ.g ≠ none) (l a b) {n} (c : n % 262144 / 8192 = phNo φ.I) : B.st l a b n = C.st l a b n := by
  unfold HBat.st rdS
  split
  · exact h.lt g _ c.symm
  · rfl
omit k in
theorem xi (g : φ.g ≠ none) (p : phNo φ.I < 32) (i : Id) {e} (c : e < 60) : B.xi (phNo φ.I) i e = C.xi (phNo φ.I) i e := by
  unfold HBat.xi keyAmong
  rw [h.H]
  refine congrArg _ (funext fun j => ?_)
  rw [h.st g _ _ _ (n := 262144 + _) (by omega), h.st g _ _ _ (n := 524288 + _) (by omega)]
omit k in
theorem keyAt (g : φ.g ≠ none) (p : phNo φ.I < 32) (x : ChalIxIn) (i : Id) {j} (c : j < 6) :
    B.keyAt x (phNo φ.I) i j = C.keyAt x (phNo φ.I) i j := by
  unfold HBat.keyAt tab
  refine List.map_congr_left fun e m => ?_
  have := List.mem_range.1 m
  rw [h.xi g p i (show 10 * j + e < 60 by omega)]
theorem terms (f : PFit φ) (g : φ.g ≠ none) (p : phNo φ.I < 32) (x : ChalIxIn) (m : x.m ≤ 128) :
    termsOf k B φ.hph x = termsOf k C φ.hph x := by
  funext i
  unfold termsOf
  rw [h.bits k f, h.H]
  split
  · rfl
  · unfold tab
    refine List.map_congr_left fun e c => ?_
    have c := List.mem_range.1 c
    have q : padAt B.st .late C.H i (8192 * phNo φ.I + e) = padAt C.st .late C.H i (8192 * phNo φ.I + e) := by
      unfold padAt
      exact congrArg (fun p => pad Fin.val C.H p i) (funext fun a => funext fun b => h.st g _ _ _ (by omega))
    have I : φ.hph.I = φ.I := rfl
    rw [I, q, h.ex g e (by omega), h.xi g p i (Nat.mod_lt e (by decide))]
end Same

theorem over_over {φ : LPh} (hg : φ.g = none) (g) (B : HBat) :
    LPh.over { φ with g := some g } (φ.over B) = LPh.over { φ with g := some g } B := by
  refine hb_ext rfl rfl rfl rfl rfl rfl rfl (fun t => ?_) (fun m => ?_) (fun y => ?_)
  · by_cases c : t ∈ φ.ts
    · exact over_att c
    · rw [over_att' (φ := { φ with g := some g }) c, over_att' (φ := { φ with g := some g }) c, over_att' c]
  · simp only [LPh.over, hg]
    by_cases c : m / 8192 = phNo φ.I <;> by_cases c1 : m % 8192 < 10 <;> simp only [c, c1, if_true, if_false]
  · simp only [LPh.over, hg]

theorem bats_comp (s : StL) (β b) : (comp s β).bats[b]? = (s.bats[b]?).map fun B => lay s.phs b (glue B (β b)) := by
  simp only [comp, List.getElem?_mapIdx]
/-- Both games find the same phase. -/
theorem at_cases (s : StL) (b : Nat) (I : List Nat) :
    (s.at b I = none ∧ ∀ β, (comp s β).at b I = none) ∨ ∃ B φ u, s.bats[b]? = some B ∧ s.phs[u]? = some φ ∧ φ.b = b ∧ φ.I = I ∧
      s.at b I = some (φ.over B, φ, u) ∧ ∀ β, (comp s β).at b I = some (lay s.phs b (glue B (β b)), φ.hph, u) := by
  have e : ∀ β, ((comp s β).phs.zipIdx.find? fun x => decide (x.1.b = b ∧ x.1.I = I)) =
      (s.phs.zipIdx.find? fun x => decide (x.1.b = b ∧ x.1.I = I)).map (Prod.map LPh.hph id) := fun β => by
    simp only [comp, List.zipIdx_map, List.find?_map]; rfl
  unfold StL.at St2.at
  simp only [bats_comp, e]
  cases hb : s.bats[b]? with
  | none => exact .inl ⟨rfl, fun _ => rfl⟩
  | some B =>
    cases hf : s.phs.zipIdx.find? fun x => decide (x.1.b = b ∧ x.1.I = I) with
    | none => exact .inl ⟨rfl, fun _ => rfl⟩
    | some x =>
      have p := _root_.of_decide_eq_true (List.find?_some (p := fun x : LPh × Nat => decide (x.1.b = b ∧ x.1.I = I)) hf)
      exact .inr ⟨B, x.1, x.2, rfl, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf), p.1, p.2, rfl, fun _ => rfl⟩

/-- All outputs have the property P. -/
def Ends {α : Type} (P : α → Prop) : Prog Bytes Y α → Prop
  | .ret a => P a
  | .ask _ k => ∀ y, Ends P (k y)
  | .coin _ k => ∀ b, Ends P (k b)
theorem Ends.supp {α : Type} {P : α → Prop} {T : Prog Bytes Y α} (h : Ends P T) (O) {r} (hr : (under O T).Supp r) : P r := by
  obtain ⟨x, hx, rfl⟩ := supp_map hr
  clear hr
  induction T with
  | ret a => rw [supp_pure hx]; exact h
  | ask q k ih => obtain ⟨a, ha, hx⟩ := supp_bind hx; rw [supp_pure ha] at hx; exact ih _ (h _) hx
  | coin d k ih => obtain ⟨a, _, hx⟩ := supp_bind hx; exact ih _ (h _) hx
theorem Ends.bind {α β : Type} {P : β → Prop} (T : Prog Bytes Y α) {f : α → Prog Bytes Y β} (h : ∀ a, Ends P (f a)) :
    Ends P (T.bind f) := by
  induction T with
  | ret a => exact h a
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem Ends.bind' {α β : Type} {P : β → Prop} {Q : α → Prop} {T : Prog Bytes Y α} (hT : Ends Q T) {f : α → Prog Bytes Y β}
    (h : ∀ a, Q a → Ends P (f a)) : Ends P (T.bind f) := by
  induction T with
  | ret a => exact h a hT
  | ask q k ih => exact fun y => ih y (hT y)
  | coin d k ih => exact fun y => ih y (hT y)
theorem Ends.map {α β : Type} {P : β → Prop} (T : Prog Bytes Y α) {f : α → β} (h : ∀ a, P (f a)) : Ends P (T.map f) :=
  Ends.bind T h
theorem Ends.fail {α : Type} (P : α → Prop) : Ends P (Prog.fail : Prog Bytes Y α) := fun b => b.elim

attribute [local irreducible] pickPts wShift selOf askAll in
theorem ends_pick (E : Env) (A : Mat) (μ : Y) (ψ : List FP) : ∀ l, Ends (fun o => o.length = l.length) (pickSeed E A μ ψ l)
  | [] => rfl
  | x :: l => by
    rw [pickSeed]
    exact Ends.bind _ fun y => Ends.bind _ fun ys => Ends.bind' (ends_pick E A μ ψ l) fun o e => congrArg (· + 1) e

structure Inv (n : Nat) (s : StL) : Prop where
  len : s.bats.length ≤ ((s.bats.map (·.K)).map (· / 4)).sum
  cap : s.bats.length ≤ n
  K : ∀ B ∈ s.bats, B.K ≤ 32
  ph : ∀ φ ∈ s.phs, φ.b < s.bats.length ∧ Shape φ.I ∧ PFit φ
  apart : Apart s.phs
theorem last_mem {I : List Nat} (h : Shape I) : I.getLastD 0 ∈ I := by
  cases I with
  | nil => have := h.2.1; simp at this
  | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
theorem psi_apart {n s} (h : Inv n s) {K b I ts} (p : PsiOk K b I ts (s.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.ret) :
    ∀ ψ ∈ s.phs, ψ.b = b → phNo ψ.I ≠ phNo I ∧ ∀ t ∈ ts, t ∉ ψ.ts := fun ψ m e => by
  have a := p.2.2.2.2.2.2.1 _ (List.mem_map_of_mem m) e
  refine ⟨fun c => a.1 _ (last_mem p.1) ?_, a.2⟩
  have s1 := (h.ph ψ m).2.1
  have l1 := s1.2.2.2.1; have l2 := p.1.2.2.2.1
  have : I.getLastD 0 = ψ.I.getLastD 0 := by unfold phNo at c; omega
  rw [this]; exact last_mem s1
theorem sample_K {n f K kr H Ks} (h : SampleOk n f K kr H Ks) : 4 ≤ K ∧ K ≤ 32 := by
  have := h.2.2.1; omega

attribute [local irreducible] encRespProg tab pickSeed muProg back HBat.keyAt batchDraw draws unifT iid in
theorem inv_keep (E k n) (s : StL) (q) (h : Inv n s) : Ends (fun r => Inv n r.2) (funL E k n s q) := by
  cases q with
  | hash x => exact Ends.map _ fun _ => h
  | kg q => exact fun r => ⟨h.len, h.cap, h.K, h.ph, h.apart⟩
  | sample f K H xk =>
    simp only [funL]
    split
    · exact Ends.fail _
    · next c =>
      have c := Classical.not_not.1 c
      have k := sample_K c; have l := h.len; have c6 := c.2.2.2.2.2.2
      refine fun d => ⟨?_, ?_, fun B m => ?_, fun φ m => ⟨?_, (h.ph φ m).2⟩, h.apart⟩
      · simp only [List.length_append, List.map_append, List.sum_append, List.length_cons, List.length_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rcases List.mem_append.1 m with m | m
        · exact h.K B m
        · rw [List.mem_singleton.1 m]; exact k.2
      · have := (h.ph φ m).1; simp only [List.length_append]; omega
  | psi b I M kn ts =>
    simp only [funL]
    split
    rotate_left
    · exact Ends.fail _
    · next B sh hB _ =>
      split
      · exact Ends.fail _
      · next c =>
        have c := Classical.not_not.1 c
        have a := psi_apart h c
        refine fun x er => Ends.bind _ fun μ => Ends.bind' (ends_pick _ _ _ _ _) fun o ho => Inv.mk h.len h.cap h.K (fun φ m => ?_) ?_
        · rcases List.mem_append.1 m with m | m
          · exact h.ph φ m
          · rw [List.mem_singleton.1 m]; 
            have l1 := o_len o; have l2 := c.2.2.2.1; have l3 := nonces_le3 c.1
            simp only [List.length_zipIdx, List.length_map] at ho
            exact ⟨(List.getElem?_eq_some_iff.1 hB).1, c.1, Nat.le_trans l1 (by show _ ≤ 2 * ts.length; omega), by show ts.length ≤ 3; omega⟩
        · intro u v φ ψ hu hv e x
          rw [List.getElem?_append] at hu hv
          split at hu <;> split at hv
          · exact h.apart u v φ ψ hu hv e x
          · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hv)
            have := a φ (List.mem_of_getElem? hu) e
            rcases x with x | ⟨t, x, y⟩
            · exact absurd x this.1
            · exact absurd x (this.2 t y)
          · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hu)
            have := a ψ (List.mem_of_getElem? hv) e.symm
            rcases x with x | ⟨t, x, y⟩
            · exact absurd x.symm this.1
            · exact absurd y (this.2 t x)
          · have := (List.getElem?_eq_some_iff.1 hu).1; have := (List.getElem?_eq_some_iff.1 hv).1
            simp only [List.length_cons, List.length_nil] at *; omega
  | test b I => simp only [funL]; repeat' split
                all_goals first | with_reducible exact Ends.fail _ | exact h
  | chalIx b I g =>
    simp only [funL]
    rcases at_cases s b I with ⟨e, _⟩ | ⟨B, φ, u, _, hu, _, _, e, _⟩ <;> simp only [e]
    · exact Ends.fail _
    · split
      · exact Ends.fail _
      · refine fun al lt => ⟨h.len, h.cap, h.K, fun ψ m => ?_, h.apart.set hu _⟩
        rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact h.ph ψ m
        · exact h.ph φ (List.mem_of_getElem? hu)
  | encResp b I i j => simp only [funL]; repeat' split
                       all_goals first | with_reducible exact Ends.fail _ | exact Ends.map _ fun _ => h
  | key b I i j x => simp only [funL]; repeat' split
                     all_goals first | with_reducible exact Ends.fail _ | exact Inv.mk h.len h.cap h.K h.ph h.apart

end E2E.PF2
