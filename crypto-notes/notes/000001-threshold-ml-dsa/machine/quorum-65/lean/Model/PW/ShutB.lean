import Model.PW.ShutA
/-! The late answers on true and on shown data. -/
namespace E2E.PW.Su
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Memo := Table ((Nat × Nat) × Id × Nat) (List Y)
noncomputable def st (n : Nat) (O : Bytes → Y) : Step Memo (Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP)) (Y ⊕ TA Tb Y) :=
  fun m q => under O ((rowPool n).ideal (univ Y) m q)
variable (n : Nat) (O : Bytes → Y) {α β : Type}
/-- The program neither reads nor changes the stored streams. -/
def Free (T : TP α) : Prop := ∃ d : Dist α, ∀ m g, (T.run (st n O) m).E g = d.E fun a => g (a, m)
variable {n O}
theorem free_ret (a : α) : Free n O (.ret a) := ⟨.pure a, fun _ _ => by simp only [run, E_pure]⟩
theorem free_fail : Free n O (Prog.fail : TP α) := ⟨under O Prog.fail, fun _ _ => by rw [E_run_fail, under_fail]⟩
theorem free_bind {T : TP α} {K : α → TP β} (h : Free n O T) (hK : ∀ a, Free n O (K a)) : Free n O (T.bind K) :=
  let ⟨d, e⟩ := h
  ⟨d.bind fun a => choose (hK a), fun m g => by rw [E_run_bind, e, E_bind]; exact E_congr _ fun a => choose_spec (hK a) m g⟩
theorem free_map {T : TP α} (f : α → β) (h : Free n O T) : Free n O (T.map f) := free_bind h fun _ => free_ret _
theorem free_coin (d : Dist α) : Free n O (.coin d .ret) := ⟨d, fun _ _ => by simp only [run, E_bind, E_pure]⟩
theorem run_lift (P : Prog Bytes Y α) (m : Memo) (g : α × Memo → Rat) : ((liftT P).run (st n O) m).E g = (under O P).E fun a => g (a, m) := by
  induction P with
  | ret a => rw [under_ret]; exact E_pure ..
  | ask x k ih => simp only [liftT, run, E_bind, st, TPool.ideal, under_ask, under_ret]; exact ih _
  | coin d k ih => simp only [liftT, run, E_bind, under_coin]; exact E_congr _ ih
theorem free_lift (P : Prog Bytes Y α) : Free n O (liftT P) := ⟨under O P, run_lift P⟩
theorem free_tb (dat b I) : Free n O ((srcV dat).tb b I) :=
  ⟨(rowPool n).tl, fun _ _ => by simp only [srcV, run, E_bind, st, TPool.ideal, under_coin, under_ret, E_pure]⟩
theorem free_try (j s y x c) : Free n O (tryT j s y x c) := by
  unfold tryT
  split
  · exact free_ret _
  · split
    · exact free_ret _
    · exact ⟨.pure false, fun _ _ => by simp only [run, E_bind, st, TPool.ideal, under_ret, E_pure]⟩
theorem free_each {f : α → TP β} (h : ∀ a, Free n O (f a)) : ∀ l, Free n O (eachT f l)
  | [] => free_ret _
  | a :: l => free_bind (h a) fun _ => free_map _ (free_each h l)
theorem Free.le {T : TP α} (h : Free n O T) {m m' : Memo} {f f' : α × Memo → Rat} (hf : ∀ a, f (a, m) ≤ f' (a, m')) :
    (T.run (st n O) m).E f ≤ (T.run (st n O) m').E f' := by
  obtain ⟨d, e⟩ := h
  rw [e, e]; exact E_mono _ hf
theorem encResp_old {m : Memo} {j x l} (h : look m (j, x) = some l) (K : Y ⊕ TA Tb Y → TP α) (g) :
    ((Prog.ask (.inr (.encResp j x)) K).run (st n O) m).E g = ((K (.inr (.vals l))).run (st n O) m).E g := by
  simp only [run, E_bind, st, TPool.ideal, h, under_ret]
theorem encResp_new {m : Memo} {j x} (h : look m (j, x) = none) (K : Y ⊕ TA Tb Y → TP α) (g) :
    ((Prog.ask (.inr (.encResp j x)) K).run (st n O) m).E g =
      (iid (unif (univ Y)) (rowPool n).len).E fun l => ((K (.inr (.vals l))).run (st n O) (((j, x), l) :: m)).E g := by
  simp only [run, E_bind, st, TPool.ideal, h, under_coin, under_ret]

def zOf (zf : Nat → Nat → Fq) : Option Nat → List Fq | some g => tab 1280 (zf g) | none => []
def pub (y : Dat) : Dat := pubDat y.cs y.v y.js (zOf y.zf y.js) y.T
theorem shown_eq (cs r T) : shownOf cs r T = pub (datOf cs r T) := by
  unfold shownOf pub datOf zOpen
  dsimp only
  cases firstChalIx (r.map (·.2.1)) <;> rfl
theorem open_none : ∀ u, u < 8 → (cf (sOf none (pos u)) u).val = 0 → 6 ≤ u ∧ sOf none (u - 5) / 3 = u - 5 := by decide +kernel
theorem open_some : ∀ g, g < 6 → ∀ u, u < 8 → (cf (sOf (some g) (pos u)) u).val = 0 →
    (u < 6 → g = u) ∧ (6 ≤ u → sOf (some g) (u - 5) / 3 = u - 5) := by decide +kernel
theorem open_use {js : Option Nat} (h : ∀ g, js = some g → g < 6) {u : Nat} (hu : u < 8) (c : cf (sOf js (pos u)) u = 0) :
    (u < 6 → js = some u) ∧ (6 ≤ u → sOf js (u - 5) / 3 = u - 5) := by
  have c' : (cf (sOf js (pos u)) u).val = 0 := by rw [c]; rfl
  cases js with
  | none => have := open_none u hu c'; exact ⟨fun _ => by omega, fun _ => this.2⟩
  | some g => have := open_some g (h g rfl) u hu c'; exact ⟨fun l => congrArg some (this.1 l), this.2⟩
theorem s_zero (js : Option Nat) : sOf js 0 / 3 = 0 := by
  cases js with
  | none => rfl
  | some g => show (if g / 2 ≤ 0 then 3 * (g / 2) + 1 + g % 2 else 3 * 0) / 3 = 0; split <;> omega

variable {B : HBat} {V : Views} {y : Dat}
theorem x_pub (h : y.Ok) (I : List Nat) {j : Nat} (hj : j < 3) (c : sOf y.js j / 3 = j) (l : Id) : xOf V I (pub y) l j = xOf V I y l j := by
  unfold xOf; rw [h.2 j hj c]; rfl
theorem part_pub (h : y.Ok) (I : List Nat) {j : Nat} (hj : j < 3) (c : sOf y.js j / 3 = j) (i : Id) : partY B V I (pub y) i j = partY B V I y i j := by
  unfold partY; rw [x_pub h I hj c]; rfl
theorem getD_tab (f : Nat → Fq) {a m : Nat} (h : m < a) : (tab a f).getD m 0 = f m := by simp [tab, List.getD, h]
attribute [local irreducible] zShare partY encRespText packP in
theorem text_pub (h : y.Ok) (I : List Nat) (i : Id) {u : Nat} (hu : u < 8) (c : cf (sOf y.js (pos u)) u = 0) :
    text B V I (pub y) i u = text B V I y i u := by
  have o := open_use h.1 hu c
  unfold text
  split
  · next l =>
    have z : ∀ m, m < 1280 → (pub y).zf u m = y.zf u m := fun m hm => by
      show (zOf y.zf y.js).getD m 0 = _
      rw [o.1 l]; exact getD_tab _ hm
    rw [show (pub y).cs = y.cs from rfl]
    unfold tab
    exact congrArg encRespText (List.map_congr_left fun m hm => by rw [z m (List.mem_range.1 hm)])
  · next l => rw [part_pub h I (by omega) (o.2 (by omega))]
noncomputable def strP (B : HBat) (V : Views) (b : Nat) (y : Dat) (i : Id) (I : List Nat) (u : Nat) : TP (AH × Option Nat) :=
  if cf (sOf y.js (pos u)) u = 0 then (liftT (askAll (usePts u (keyX (y.T i i) u)))).map fun l => (.bytes (xorY (text B V I y i u) l), none)
  else .ask (.inr (.encResp (b, phNo I) (i, sOf y.js (pos u)))) fun a => match a with
    | .inr (.vals l) => .ret (.bytes (xorY (text B V I y i u) (slice u l)), none)
    | _ => Prog.fail
/-- Both streams are missing, or they give the same strings. -/
def Both (t t' : Nat → Bytes) (a a' : Option (List Y)) : Prop := (a = none ∧ a' = none) ∨ ∃ l l', a = some l ∧ a' = some l' ∧ Same t t' l l'

attribute [local irreducible] text xorY slice usePts keyX partY xOf tryT eachT termA iid
section
variable (hT : StText) (hB : BatOk B) (hV : V.Ok B) (h : y.Ok) {b : Nat} {i : Id} {I : List Nat} {m m' : Memo}
  (hm : ∀ s, Both (text B V I y i) (text B V I (pub y) i) (look m ((b, phNo I), i, s)) (look m' ((b, phNo I), i, s)))
  {f f' : (AH × Option Nat) × Memo → Rat} (h0 : ∀ r, f (r, m) ≤ f' (r, m'))
  (h1 : ∀ r s l l', Same (text B V I y i) (text B V I (pub y) i) l l' →
    f (r, (((b, phNo I), i, s), l) :: m) ≤ f' (r, (((b, phNo I), i, s), l') :: m'))
include hT hB hV h hm h0 h1
theorem str_le {u : Nat} (hu : u < 8) : ((strP B V b y i I u).run (st n O) m).E f ≤ ((strP B V b (pub y) i I u).run (st n O) m').E f' := by
  unfold strP
  rw [show (pub y).js = y.js from rfl, show (pub y).T = y.T from rfl]
  split
  · next c => rw [text_pub h I i hu c]; exact (free_map _ (free_lift _)).le h0
  · rcases hm (sOf y.js (pos u)) with ⟨a, a'⟩ | ⟨l, l', a, a', e⟩
    · rw [encResp_new a, encResp_new a']
      refine hide (fun u => (hT B V hB hV I y i u).1) (fun u => (hT B V hB hV I (pub y) i u).1) (fun u => (hT B V hB hV I y i u).2.2 _) _ _ _
        fun l l' e => ?_
      simp only [run, E_pure]
      rw [e u hu]; exact h1 _ _ _ _ e
    · rw [encResp_old a, encResp_old a']
      simp only [run, E_pure]
      rw [e u hu]; exact h0 _
theorem late_le (w : Job) (hI : w.codes = I) (hs : (nonces I).length ≤ 3) (hw : w.Late) :
    ((serveY B V b y i w).run (st n O) m).E f ≤ ((serveY B V b (pub y) i w).run (st n O) m').E f' := by
  subst hI
  cases w with
  | psi I M => exact hw.elim
  | test I cs => exact hw.elim
  | row I =>
    show ((Prog.ret (AH.vec ⟨partY B V I y i 0, []⟩, none) : TP _).run _ m).E f ≤ ((Prog.ret (AH.vec ⟨partY B V I (pub y) i 0, []⟩, none) : TP _).run _ m').E f'
    rw [part_pub h I (by decide) (s_zero _)]
    exact (free_ret _).le h0
  | part I j => exact str_le hT hB hV h hm h0 h1 (u := j + 5) (by have : j < (nonces I).length := hw.2; have : (nonces I).length ≤ 3 := hs; omega)
  | encResp I g => exact str_le hT hB hV h hm h0 h1 (u := g) (by have : g < 2 * (nonces I).length := hw; have : (nonces I).length ≤ 3 := hs; omega)
  | key I g x => exact (free_map _ (free_try ..)).le h0
  | chk I j ys =>
    have hj : j < 3 := Nat.lt_of_lt_of_le hw hs
    have e : serveY B V b (pub y) i (.chk I j ys) = serveY B V b y i (.chk I j ys) := by
      unfold serveY
      dsimp only
      rw [show (pub y).js = y.js from rfl, show (pub y).T = y.T from rfl]
      by_cases c : sOf y.js j / 3 = j
      · simp only [x_pub h I hj c]
      · simp only [c, and_false, if_false]
    rw [e]
    refine Free.le ?_ h0
    unfold serveY
    dsimp only
    split
    · exact free_fail
    · exact free_map _ (free_each (fun _ => free_try ..) _)
end

end E2E.PW.Su
