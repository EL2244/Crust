import Model.PW.Stmt
import Model.PF2.LinkA
import Model.PF2.ChalIxA
namespace E2E.PW.Sv
open Lean.Grind MM Fields Classical Skel Skel.U PF2 Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

section gen
variable {J S C K X A α β : Type} [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] {P : TPool J S C K X} {O : X → A}
  {κ : J × S → K} {m : Table J C}
/-- Over the true pool, T gives a and leaves the tables as they are. -/
def Det (P : TPool J S C K X) (O : X → A) (κ : J × S → K) (m : Table J C) (T : Prog (X ⊕ TQ J S K) (A ⊕ TA C A) α) (a : α) : Prop :=
  ∀ g, (under O (T.via (P.real κ) m)).E g = g (a, m)
theorem det_ret (a : α) : Det P O κ m (.ret a) a := fun g => under_ret O (a, m) g
theorem det_bind {T f} {a : α} {c : β} (h1 : Det P O κ m T a) (h2 : Det P O κ m (f a) c) : Det P O κ m (T.bind f) c := fun g => by
  have a1 := h1 fun r => ((f r.1).run (fun t q => under O (P.real κ t q)) r.2).E g
  have a2 := h2 g
  rw [under_via] at a1 a2
  rw [under_via, E_run_bind, a1]; exact a2
theorem det_map {T} {a : α} (h : Det P O κ m T a) (f : α → β) : Det P O κ m (T.map f) (f a) := det_bind h (det_ret _)
theorem det_ask {q k x} {a : α} (h : ∀ G, (under O (P.real κ m q)).E G = G (x, m)) (h2 : Det P O κ m (k x) a) :
    Det P O κ m (.ask q k) a := fun g => by
  rw [Prog.via, under_bind, h]; exact h2 g
theorem real_encResp {j s c} (h : look m j = some c) (hs : s ∈ P.sx) (G) :
    (under O (P.real κ m (.inr (.encResp j s)))).E G = G (.inr (.vals ((P.pts c s (κ (j, s))).map O)), m) := by
  simp only [TPool.real, h, hs, not_true_eq_false, if_false, under_map, under_askList]
theorem real_test {j s c x} {b : Bool} (h : look m j = some c) (hs : s ∈ P.sx) (hb : b = true ↔ x = κ (j, s)) (G) :
    (under O (P.real κ m (.inr (.test j s x)))).E G = G (.inr (.bit b), m) := by
  have e : decide (x = κ (j, s)) = b := by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hb.symm
  have n : ¬ (look m j = none ∨ s ∉ P.sx) := fun c => c.elim (fun z => by rw [h] at z; cases z) (· hs)
  simp only [TPool.real]
  rw [if_neg n, under_ret, e]
theorem cut (a b c : List α) {n k : Nat} (ha : a.length = n) (hb : b.length = k) : ((a ++ (b ++ c)).drop n).take k = b := by
  subst ha hb; rw [List.drop_left, List.take_left]
theorem pre_len (f : Nat → List α) (h : ∀ u, (f u).length = if u < 6 then 61 else 268) (u : Nat) :
    ((List.range u).flatMap f).length = if u < 6 then 61 * u else 366 + 268 * (u - 6) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h]
    split <;> split <;> omega
theorem range8 : ∀ u, u < 8 → List.range 8 = List.range u ++ u :: (List.range 8).drop (u + 1) := by decide
theorem slice_at (f : Nat → List α) (h : ∀ u, (f u).length = if u < 6 then 61 else 268) {u : Nat} (hu : u < 8) :
    slice u ((List.range 8).flatMap f) = f u := by
  have a := pre_len f h u
  have b := h u
  rw [range8 u hu, List.flatMap_append, List.flatMap_cons]
  unfold slice
  split
  · next c => rw [if_pos c] at a b; exact cut _ _ _ a b
  · next c => rw [if_neg c] at a b; exact cut _ _ _ a b
end gen

theorem tab_length {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
theorem tab_self {l : List FP} {n : Nat} (h : l.length = n) : tab n (l.getD · 0) = l :=
  List.ext_getElem (by rw [tab_length, h]) fun i _ h2 => by simp [tab, List.getD, List.getElem?_eq_getElem h2]
theorem f0 (a d : FP) : a + 0 * d = a := by grind
theorem f1 (a b : FP) {c : FP} (h : c ≠ 0) : a = b + c * ((a - b) / c) := by grind
theorem f2 (b d : FP) {c : FP} (h : c ≠ 0) : (b + c * d - b) / c = d := by grind
theorem moved_zero {x : List FP} (h : x.length = 10) (d : List FP) : moved x d 0 = x :=
  (tab_ext fun _ _ => f0 _ _).trans (tab_self h)
theorem solved_iff {y x d : List FP} {c : FP} (hc : c ≠ 0) (hy : y.length = 10) (hd : d.length = 10) :
    y = moved x d c ↔ solved y x c = d := by
  constructor
  · intro e
    refine Eq.trans (tab_ext fun i hi => ?_) (tab_self hd)
    rw [e, moved, getD_tab _ _ _ hi]; exact f2 _ _ hc
  · intro e
    refine (tab_self hy).symm.trans (tab_ext fun i hi => ?_)
    rw [← e, solved, getD_tab _ _ _ hi]; exact f1 _ _ hc
theorem use_len (u : Nat) (x : List FP) : (usePts u x).length = if u < 6 then 61 else 268 := by
  unfold usePts; split <;> exact tab_length ..
theorem mem_sx (n : Nat) (i : Id) {s : Nat} (h : s < 9) : (i, s) ∈ (rowPool n).sx :=
  List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨s, List.mem_range.2 h, rfl⟩⟩
theorem sOf_lt (js : Option Nat) {j : Nat} (h : j < 3) : sOf js j < 9 := by
  unfold sOf; split
  · split <;> omega
  · omega
theorem pos_lt {u : Nat} (h : u < 8) : pos u < 3 := by unfold pos; split <;> omega
theorem W_le {B : HBat} {V : Views} (h : V.Ok B) : V.W.length ≤ 128 := by
  have n : (V.W.map Fin.val).Nodup := List.Pairwise.map _ (fun _ _ k e => k (Fin.ext e)) h.sets.1
  have := n.length_le_of_subset (l₂ := List.range 128) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h.sets.2.2.1 i (List.mem_append_left _ hi))
  rwa [List.length_map, List.length_range] at this

variable {P : TPool (Nat × Nat) (Id × Nat) Tb (List FP) Bytes} {O : Bytes → Y} {κ : (Nat × Nat) × Id × Nat → List FP}
  {m : Table (Nat × Nat) Tb} {α β : Type}
theorem lift_run (T : Prog Bytes Y α) (g) : (under O ((liftT T).via (P.real κ) m)).E g = (under O T).E fun a => g (a, m) := by
  induction T with
  | ret a => rw [under_ret]; exact under_ret O (a, m) g
  | ask x k ih =>
    rw [under_ask, ← ih, liftT, Prog.via, under_bind, TPool.real, under_ask, under_ret]
  | coin d k ih =>
    rw [under_coin]
    exact (under_coin O d (fun y => (liftT (k y)).via (P.real κ) m) g).trans (Dist.E_congr _ ih)
theorem det_all (l : List Bytes) : Det P O κ m (liftT (askAll l)) (l.map O) := fun g => by rw [lift_run, under_askAll]
theorem det_each {f : α → TP β} (r : α → β) : ∀ l : List α, (∀ a ∈ l, Det P O κ m (f a) (r a)) → Det P O κ m (eachT f l) (l.map r)
  | [], _ => det_ret _
  | a :: l, h => det_bind (h a List.mem_cons_self) (det_map (det_each r l fun x hx => h x (List.mem_cons_of_mem _ hx)) _)
theorem det_try {j s T y x c} {b : Bool} (h : look m j = some T) (hs : s ∈ P.sx) (hx : x.length = 10) (hd : (κ (j, s)).length = 10)
    (hb : b = true ↔ y = moved x (κ (j, s)) c) : Det P O κ m (tryT j s y x c) b := by
  unfold tryT
  split
  · next e =>
    rw [e, moved_zero hx] at hb
    rw [show decide (y = x) = b by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hb.symm]
    exact det_ret _
  · next e =>
    split
    · next l =>
      have : b = false := Bool.eq_false_iff.2 fun t => l (by rw [hb.1 t]; exact tab_length ..)
      rw [this]; exact det_ret _
    · next l => exact det_ask (real_test h hs (hb.trans (solved_iff e (Classical.not_not.1 l) hd))) (det_ret _)
theorem det_str (n : Nat) {p T} (h : look m p = some T) (i : Id) {s u : Nat} (hs : s < 9) (hu : u < 8) (F : List Y → α) {k}
    (hk : ∀ l, k (.inr (.vals l)) = .ret (F (slice u l))) :
    Det (rowPool n) O κ m (if cf s u = 0 then (liftT (askAll (usePts u (keyX (T i i) u)))).map F else .ask (.inr (.encResp p (i, s))) k)
      (F ((usePts u (moved (keyX (T i i) u) (κ (p, i, s)) (cf s u))).map O)) := by
  split
  · next e => rw [e, moved_zero (x := keyX (T i i) u) (tab_length ..)]; exact det_map (det_all _) F
  · next e =>
    refine det_ask (real_encResp h (mem_sx n i hs)) ?_
    have z : slice u (((rowPool n).pts T (i, s) (κ (p, i, s))).map O) = (usePts u (moved (keyX (T i i) u) (κ (p, i, s)) (cf s u))).map O := by
      simp only [rowPool]
      rw [List.map_flatMap, slice_at _ (fun u => by rw [List.length_map, use_len]) hu, if_neg e]
    rw [hk, z]; exact det_ret _
theorem text_eq {B V I} {y : Dat} {T i u} (h : ∀ j, j < 3 → partY B V I { y with T := T } i j = partY B V I y i j) (hu : u < 8) :
    text B V I { y with T := T } i u = text B V I y i u := by
  unfold text
  split
  · rfl
  · rw [h _ (by omega)]

attribute [local irreducible] text partY keyX termA usePts shiftT tryT xOf cf sOf pos rowPool in
theorem _root_.E2E.PW.served : StServe := by
  intro hA n O κ m B V b y i w hB hV hI hy hi hw hm hκ
  obtain ⟨a1, a2, a3⟩ := hA B V hB hV w.codes y hy (fun x => κ ((b, phNo w.codes), x)) i hi
  have n3 := nonces_le3 hI
  have kl : ∀ xi u, (keyX xi u).length = 10 := fun _ _ => by unfold keyX; exact tab_length ..
  have tl : ∀ c j k x, (termA c j k x).length = 10 := fun _ _ _ _ => by unfold termA; exact tab_length ..
  show Det (rowPool n) O κ m _ _
  cases w with
  | psi I M => exact hw.elim
  | test I cs => exact hw.elim
  | row I =>
    simp only [serveY, ans0]
    rw [a1 0 (by omega)]; exact det_ret _
  | part I j =>
    have u8 : j + 5 < 8 := by have : j < (nonces I).length := hw.2; have : (nonces I).length ≤ 3 := n3; omega
    simp only [serveY, ans0]
    rw [text_eq a1 u8, a2 _ u8]
    exact det_str n hm i (sOf_lt _ (pos_lt u8)) u8 (fun l => (AH.bytes (xorY _ l), none)) fun _ => rfl
  | encResp I g =>
    have u8 : g < 8 := by have : g < 2 * (nonces I).length := hw; have : (nonces I).length ≤ 3 := n3; omega
    simp only [serveY, ans0]
    rw [text_eq a1 u8, a2 _ u8]
    exact det_str n hm i (sOf_lt _ (pos_lt u8)) u8 (fun l => (AH.bytes (xorY _ l), none)) fun _ => rfl
  | key I g x =>
    have u8 : g < 8 := by have : g < 2 * (nonces I).length := hw; have : (nonces I).length ≤ 3 := n3; omega
    have s9 := sOf_lt y.js (pos_lt u8)
    simp only [serveY, ans0]
    rw [a2 _ u8]
    split
    · next e => exact det_map (det_try (b := true) hm (mem_sx n i s9) (kl ..) (hκ _ s9) ⟨fun _ => e, fun _ => rfl⟩) _
    · next e => exact det_map (det_try (b := false) hm (mem_sx n i s9) (kl ..) (hκ _ s9) ⟨fun t => (nomatch t), fun t => absurd t e⟩) _
  | chk I j ys =>
    have j3 : j < 3 := by have : j < (nonces I).length := hw; have : (nonces I).length ≤ 3 := n3; omega
    have s9 := sOf_lt y.js j3
    simp only [serveY, ans0]
    rw [if_neg (by have := W_le hV; omega)]
    intro g
    refine (det_map (det_each (fun x : Id × Nat => decide ((slot11 ys x.2).tail = termA (acc V B.H (shiftT V I y fun x => κ ((b, phNo I), x))
      (phNo I) i) j x.1 ((slot11 ys x.2).headD 0))) _ fun x hx => det_try hm (mem_sx n i s9) (tl ..) (hκ _ s9) ?_) _ g).trans (congrArg g ?_)
    · have e := a3 j j3 x.1 (List.fst_mem_of_mem_zipIdx hx) ((slot11 ys x.2).headD 0)
      exact decide_eq_true_iff.trans (iff_of_eq (congrArg (_ = ·) e))
    · rw [List.map_map]
      refine congrArg (fun l => (((AH.vec ⟨l, []⟩, none), m) : (AH × Option Nat) × _)) (List.map_congr_left fun x _ => ?_)
      exact ite_congr decide_eq_true_eq (fun _ => rfl) fun _ => rfl

end E2E.PW.Sv
