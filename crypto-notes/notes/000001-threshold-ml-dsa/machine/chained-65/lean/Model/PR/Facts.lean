import Model.PR.Inv
import Model.PR.Shift
namespace E2E.PR
open Lean.Grind MM Fields Classical
open MM.Reshare (cmb)
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.test Par.Form view

section
variable {F E : Type} [Field F] [Field E] (R : Par) (pt : Id → F) (X : Ext F E) (st : Lab → Id → Id → Nat → F)
  (del : Bool → Id → List F) (key : Nat → F) (n d : Nat)
def sh (i : Id) : Val → F
  | .inl m => R.share pt st false (del false) i m
  | .inr m => R.share pt st true (del true) i m
def term (i : Id) (m : Nat) : F :=
  R.wt pt i * (if m < n then key m else sh R pt st del i (.inl (d + (m - n)))) - R.part pt st i m + padAt st .late R.S i m
def row (γ : E) (i : Id) : E :=
  if i ∈ R.S then cmb X n γ (eltAt X (fun m => sh R pt st del i (.inl m)) d) key
  else cmb X n γ (eltAt X (fun m => sh R pt st del i (.inr m)) n) fun m => sh R pt st del i (.inr m)
end
def delP (tr : List Reply) (b : Bool) (j : Id) : List FP := if b then ((tr.headD .nil).prv.kept j).p else ((tr.headD .nil).prv.plain j).p
def delQ (tr : List Reply) (b : Bool) (j : Id) : List Fq := if b then ((tr.headD .nil).prv.kept j).q else ((tr.headD .nil).prv.plain j).q
theorem shP_eq (R : Par) (v i tr) : R.shP v i tr = sh R ptP v.s.p (delP tr) i := by funext x; cases x <;> rfl
theorem shQ_eq (R : Par) (v i tr) : R.shQ v i tr = sh R ptQ v.s.q (delQ tr) i := by funext x; cases x <;> rfl
theorem delP_append {tr : List Reply} (h : 0 < tr.length) (r) : delP (tr ++ r) = delP tr := by
  cases tr with | nil => cases h | cons => rfl
theorem delQ_append {tr : List Reply} (h : 0 < tr.length) (r) : delQ (tr ++ r) = delQ tr := by
  cases tr with | nil => cases h | cons => rfl

theorem addPad_tab {F : Type} [Field F] (st : Lab → Id → Id → Nat → F) (l G i n) (g : Nat → F) :
    addPad st l G i (tab n g) = tab n fun m => g m + padAt st l G i m := by
  unfold addPad tab
  apply List.ext_getElem <;> simp
theorem tab_congr {α : Type} {n : Nat} {g g' : Nat → α} (h : ∀ m, m < n → g m = g' m) : tab n g = tab n g' :=
  List.map_congr_left fun m hm => h m (List.mem_range.1 hm)
theorem tab_getD {α : Type} {n m : Nat} (g : Nat → α) (z : α) : (tab n g).getD m z = if m < n then g m else z := by
  unfold tab; by_cases h : m < n <;> simp [h]

variable {R : Par} (hk : R.kind = .reshare)
include hk

theorem npk : ¬ R.pk := fun x => by have := x.1; rw [hk] at this; cases this
theorem lst1 : R.lst 1 = some ⟨some .dealt, R.places, R.places, fun _ => (0, 0)⟩ := by simp [Par.lst, npk hk]
theorem lst3 : R.lst 3 = some ⟨some .coin, R.S, R.places, fun _ => (16, 32)⟩ := by simp [Par.lst, hk, npk hk]
theorem lst4 : R.lst 4 = some ⟨some .rows, R.places, R.N, fun _ => (16, 32)⟩ := by simp [Par.lst, hk, npk hk]
theorem stop_old {i} (h : i ∈ R.S) : R.stop i = 4 := by simp [Par.stop, hk, h]
theorem stop_new {i} (h : i ∉ R.S) : R.stop i = 5 := by simp [Par.stop, hk, h]
theorem stop_ge (i) : 4 ≤ R.stop i := by by_cases h : i ∈ R.S; rw [stop_old hk h]; omega; rw [stop_new hk h]; omega

theorem send4 {v key i} {tr : List Reply} (h : tr.length = 4) : R.send v key i tr =
    { ent := ⟨coords XP' (row R ptP XP' v.s.p (delP tr) (key.p.getD · 0) 2944 16 (R.coinP' (tr.getD 3 .nil).com) i),
              coords XQ' (row R ptQ XQ' v.s.q (delQ tr) (key.q.getD · 0) 1280 32 (R.coinQ' (tr.getD 3 .nil).com) i)⟩ } := by
  unfold Par.send Par.sendR row
  rw [if_pos hk]; dsimp only
  rw [if_pos h, shP_eq, shQ_eq]
  by_cases c : i ∈ R.S <;> simp only [c, if_true, if_false]
theorem send3 {v key i} {tr : List Reply} (h : tr.length = 3) (hi : i ∈ R.S) : R.send v key i tr =
    { ent := ⟨tab 16 fun m => sh R ptP v.s.p (delP tr) i (.inl m), tab 32 fun m => sh R ptQ v.s.q (delQ tr) i (.inl m)⟩ } := by
  unfold Par.send Par.sendR
  rw [if_pos hk]; dsimp only
  rw [if_neg (by omega), if_neg (fun c => c hi), if_neg (by omega), if_neg (by omega), if_pos h, shP_eq, shQ_eq]
theorem send2 {v key i} {tr : List Reply} (h : tr.length = 2) (hi : i ∈ R.S) : R.send v key i tr =
    { sum := ⟨tab 2960 (term R ptP v.s.p (delP tr) (key.p.getD · 0) 2944 16 i),
              tab 1312 (term R ptQ v.s.q (delQ tr) (key.q.getD · 0) 1280 32 i)⟩ } := by
  unfold Par.send Par.sendR
  rw [if_pos hk]; dsimp only
  rw [if_neg (by omega), if_neg (fun c => c hi), if_neg (by omega), if_pos h, shP_eq, shQ_eq, addPad_tab, addPad_tab]
  rfl
theorem send0 {v key i} {tr : List Reply} (h : tr.length = 0) (hi : i ∈ R.S) : R.send v key i tr = R.dealMsg v i := by
  unfold Par.send Par.sendR
  rw [if_pos hk]; dsimp only
  rw [if_neg (by omega), if_neg (fun c => c hi), if_pos h]
theorem sendE {v key i} {tr : List Reply} (h4 : tr.length ≠ 4)
    (h : i ∈ R.S → tr.length ≠ 0 ∧ tr.length ≠ 2 ∧ tr.length ≠ 3) : R.send v key i tr = {} := by
  unfold Par.send Par.sendR
  rw [if_pos hk]; dsimp only
  rw [if_neg h4]
  by_cases c : i ∈ R.S
  · rw [if_neg (fun x => x c), if_neg (h c).1, if_neg (h c).2.1, if_neg (h c).2.2]
  · rw [if_pos c]

theorem send_congr {v v' : View} {key key' : Vec} {i : Id} {tr : List Reply}
    (h0 : tr.length = 0 → i ∈ R.S → R.dealMsg v' i = R.dealMsg v i)
    (h2 : tr.length = 2 → i ∈ R.S →
      (∀ m, m < 2960 → term R ptP v'.s.p (delP tr) (key'.p.getD · 0) 2944 16 i m = term R ptP v.s.p (delP tr) (key.p.getD · 0) 2944 16 i m) ∧
      ∀ m, m < 1312 → term R ptQ v'.s.q (delQ tr) (key'.q.getD · 0) 1280 32 i m = term R ptQ v.s.q (delQ tr) (key.q.getD · 0) 1280 32 i m)
    (h3 : tr.length = 3 → i ∈ R.S →
      (∀ m, m < 16 → sh R ptP v'.s.p (delP tr) i (.inl m) = sh R ptP v.s.p (delP tr) i (.inl m)) ∧
      ∀ m, m < 32 → sh R ptQ v'.s.q (delQ tr) i (.inl m) = sh R ptQ v.s.q (delQ tr) i (.inl m))
    (h4 : tr.length = 4 →
      row R ptP XP' v'.s.p (delP tr) (key'.p.getD · 0) 2944 16 (R.coinP' (tr.getD 3 .nil).com) i
        = row R ptP XP' v.s.p (delP tr) (key.p.getD · 0) 2944 16 (R.coinP' (tr.getD 3 .nil).com) i ∧
      row R ptQ XQ' v'.s.q (delQ tr) (key'.q.getD · 0) 1280 32 (R.coinQ' (tr.getD 3 .nil).com) i
        = row R ptQ XQ' v.s.q (delQ tr) (key.q.getD · 0) 1280 32 (R.coinQ' (tr.getD 3 .nil).com) i) :
    R.send v' key' i tr = R.send v key i tr := by
  by_cases c4 : tr.length = 4
  · rw [send4 hk c4, send4 hk c4, (h4 c4).1, (h4 c4).2]
  by_cases hi : i ∈ R.S
  · by_cases c0 : tr.length = 0
    · rw [send0 hk c0 hi, send0 hk c0 hi, h0 c0 hi]
    by_cases c2 : tr.length = 2
    · rw [send2 hk c2 hi, send2 hk c2 hi, tab_congr (h2 c2 hi).1, tab_congr (h2 c2 hi).2]
    by_cases c3 : tr.length = 3
    · rw [send3 hk c3 hi, send3 hk c3 hi, tab_congr (h3 c3 hi).1, tab_congr (h3 c3 hi).2]
    · rw [sendE hk c4 fun _ => ⟨c0, c2, c3⟩, sendE hk c4 fun _ => ⟨c0, c2, c3⟩]
  · rw [sendE hk c4 fun c => absurd c hi, sendE hk c4 fun c => absurd c hi]

omit hk in
theorem view_key (C ω i) (J : Join) (k : Vec) : view C ω i { J with key := k } = view C ω i J := by unfold view; rfl

def setOut (a : RunOut) (o : Sec) : RunOut := match a with | .pass _ cs f => .pass o cs f | a => a
def keysOn (t : RunSt) (g : Id → Vec) (u : RunSt) : RunSt :=
  { u with join := fun j => (u.join j).map fun J => { J with key := if (t.join j).isSome then g j else J.key } }

attribute [local irreducible] Par.send Par.out
theorem conv_nil (v i o) : R.conv v i o = .nil := by unfold Par.conv; rw [if_neg (by rw [hk]; decide)]

theorem emit_congr {ω ω' : Om} {s : RunSt} {jn : Id → Option Join} {J : Join} {k : Vec} {i : Id} {tr : List Reply}
    (h : ¬ (tr.length = R.stop i ∧ R.keeps i) → R.send (view R.C ω' i J) k i tr = R.send (view R.C ω i J) J.key i tr) :
    R.emit ω' { s with join := jn } { J with key := k } i tr =
      (setOut (R.emit ω s J i tr).1 (R.out (view R.C ω' i J) i tr), { (R.emit ω s J i tr).2 with join := jn }) := by
  unfold Par.emit; dsimp only; rw [view_key]
  split
  · rw [conv_nil hk, conv_nil hk]; rfl
  · rename_i c; rw [h c]; rfl

theorem step_congr {ω ω' : Om} (t : RunSt) (g : Id → Vec) (x : RunIn)
    (hown : ∀ J, t.join (Par.actor x) = some J → (t.tr (Par.actor x)).length < R.stop (Par.actor x) →
      R.send (view R.C ω' (Par.actor x) J) (g (Par.actor x)) (Par.actor x) (t.tr (Par.actor x))
        = R.send (view R.C ω (Par.actor x) J) J.key (Par.actor x) (t.tr (Par.actor x)))
    (hsend : ∀ J, (R.step ω t x).2.join (Par.actor x) = some J →
      R.send (view R.C ω' (Par.actor x) J) (g (Par.actor x)) (Par.actor x) ((R.step ω t x).2.tr (Par.actor x))
        = R.send (view R.C ω (Par.actor x) J) J.key (Par.actor x) ((R.step ω t x).2.tr (Par.actor x)))
    (hpeek : ∀ i ∈ R.hon R.S, ∀ J, R.dealMsg (view R.C ω' i J) i = R.dealMsg (view R.C ω i J) i) :
    R.step ω' (Par.rekey t g) x =
      (setOut (R.step ω t x).1 (R.out (R.viewAt ω' (R.step ω t x).2 (Par.actor x)) (Par.actor x) ((R.step ω t x).2.tr (Par.actor x))),
       keysOn t g (R.step ω t x).2) := by
  have hb : ¬ R.kind = .batch := by rw [hk]; decide
  have e0 : keysOn t g t = Par.rekey t g := by
    unfold keysOn Par.rekey; congr 1; funext j; cases t.join j <;> rfl
  cases x with
  | peek i J =>
    by_cases c : i ∈ R.places ∧ R.C i = false
    · simp only [Par.step, if_pos c]
      have e : R.send (view R.C ω' i J) .nil i [] = R.send (view R.C ω i J) .nil i [] :=
        send_congr hk (fun _ hi => hpeek i (mem_hon.2 ⟨hi, c.2⟩) J) (fun c => nomatch c) (fun c => nomatch c) (fun c => nomatch c)
      rw [e]
      exact Prod.ext rfl e0.symm
    · simp only [Par.step, if_neg c]; exact Prod.ext rfl e0.symm
  | fin i =>
    simp only [Par.step, Par.rekey, hb, false_and, if_false]
    cases t.join i <;> exact Prod.ext rfl e0.symm
  | join i J =>
    simp only [Par.actor] at hsend ⊢
    by_cases c : i ∈ R.places ∧ R.C i = false ∧ (t.join i).isNone
    · have c' : i ∈ R.places ∧ R.C i = false ∧ ((Par.rekey t g).join i).isNone := by simpa [Par.rekey] using c
      have hn : t.join i = none := by simpa using c.2.2
      simp only [Par.step, if_pos c, if_pos c', emit_join, emit_tr, upd_self] at hsend ⊢
      have h1 := emit_congr hk (ω := ω) (ω' := ω') (s := { t with join := upd t.join i (some J) })
        (jn := upd (Par.rekey t g).join i (some J)) (J := J) (k := J.key) (i := i) (tr := []) fun _ => by
          rw [← hsend J rfl]
          exact send_congr hk (fun _ _ => rfl) (fun c => nomatch c) (fun c => nomatch c) (fun c => nomatch c)
      refine h1.trans (Prod.ext ?_ ?_)
      · simp only [Par.viewAt, emit_join, upd_self, Option.getD_some]
      · simp only [keysOn, emit_join]; congr 1; funext j
        by_cases e : j = i
        · subst e; simp [upd_self, hn]
        · rw [upd_ne _ _ e, upd_ne _ _ e]; simp only [Par.rekey]; cases t.join j <;> rfl
    · have c' : ¬ (i ∈ R.places ∧ R.C i = false ∧ ((Par.rekey t g).join i).isNone) := by simpa [Par.rekey] using c
      simp only [Par.step, if_neg c, if_neg c']; exact Prod.ext rfl e0.symm
  | reply i x =>
    simp only [Par.actor] at hown hsend ⊢
    cases hJ : t.join i with
    | none =>
      have : (Par.rekey t g).join i = none := by simp [Par.rekey, hJ]
      simp only [Par.step, hJ, this]; exact Prod.ext rfl e0.symm
    | some J =>
      have hJ' : (Par.rekey t g).join i = some { J with key := g i } := by simp [Par.rekey, hJ]
      have ed : ∀ d, keysOn t g { t with dead := d } = { Par.rekey t g with dead := d } := fun d => by rw [← e0]; rfl
      simp only [Par.step, hJ, hJ'] at hsend ⊢
      show (if t.dead i = true ∨ R.stop i ≤ (t.tr i).length then _ else
        if ¬ (R.Form i (t.tr i).length x ∧ R.Own ω' { J with key := g i } i (t.tr i) x) then _ else
        match R.falseTags t.tags J i (t.tr i) x with | j :: _ => _ | [] => if R.test ((t.tr i).map Reply.com) x.com then _ else _) = _
      by_cases c1 : t.dead i = true ∨ R.stop i ≤ (t.tr i).length
      · simp only [if_pos c1]; exact Prod.ext rfl e0.symm
      have eo : R.Own ω' { J with key := g i } i (t.tr i) x ↔ R.Own ω J i (t.tr i) x := by
        unfold Par.Own; rw [view_key]; dsimp only; rw [hown J hJ (Nat.lt_of_not_le fun c => c1 (.inr c))]
      simp only [if_neg c1, eo] at hsend ⊢
      by_cases c2 : ¬ (R.Form i (t.tr i).length x ∧ R.Own ω J i (t.tr i) x)
      · simp only [if_pos c2]; exact Prod.ext rfl (ed _).symm
      simp only [if_neg c2] at hsend ⊢
      cases hf : R.falseTags t.tags J i (t.tr i) x with
      | cons j l => simp only [hb, if_false]; exact Prod.ext rfl (ed _).symm
      | nil =>
        simp only [hf] at hsend ⊢
        by_cases c3 : R.test ((t.tr i).map (·.com)) x.com
        · simp only [if_pos c3, emit_join, emit_tr, upd_self] at hsend ⊢
          refine (emit_congr hk (ω := ω) (s := t) (jn := (Par.rekey t g).join) fun _ => hsend J hJ).trans (Prod.ext ?_ ?_)
          · simp only [Par.viewAt, emit_join, hJ, Option.getD_some]
          · simp only [keysOn, emit_join, ← e0]
        · simp only [if_neg c3]; exact Prod.ext rfl (ed _).symm

end E2E.PR
