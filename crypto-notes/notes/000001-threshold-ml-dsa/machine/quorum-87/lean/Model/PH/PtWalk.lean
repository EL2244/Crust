import Model.PH.PtWalkB
/-! The number of such calls in one command. -/
namespace E2E.SK.Hc
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {E : Env} {s : RWorld K} {P : RProc K}

theorem bmap {Q A : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (f : α → β) : Budget c (T.map f) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
abbrev Bd (T : BP K α) (n : Nat) : Prop := Budget BQ.isCls T n
theorem NT.bd {T : BP K α} (h : NT T) (n : Nat) : Bd T n := h.budget.mono (Nat.zero_le _)
theorem NT.then {T : BP K α} {f : α → BP K β} {n : Nat} (h : NT T) (hf : ∀ x, Bd (f x) n) : Bd (T.bind f) n :=
  (h.budget.bind hf).mono (by omega)
theorem Bd.next {T : BP K α} {f : α → BP K β} {n : Nat} (h : Bd T n) (hf : ∀ x, NT (f x)) : Bd (T.bind f) n :=
  Budget.bind (m := 0) h fun x => (hf x).budget
theorem bd_ite {c : Prop} [Decidable c] {a b : BP K α} {n : Nat} (ha : Bd a n) (hb : Bd b n) : Bd (if c then a else b) n := by
  split
  · exact ha
  · exact hb
theorem bd_lift {T : Prog Bytes Y α} {n : Nat} (h : Budget cls T n) : Bd (liftB (K := K) T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih => exact ⟨h.1, fun a => by cases a <;> first | exact ih _ (h.2 _) | exact fun b => b.elim⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem bd_each {f : α → BP K β} {w : α → Nat} (h : ∀ a, Bd (f a) (w a)) : ∀ l, Bd (RO.each f l) (l.map w).sum
  | [] => trivial
  | a :: l => (h a).bind fun _ => (bd_each h l).next fun _ => trivial
theorem cls_le (x : Bytes) : cls x ≤ 1 := by unfold cls; split <;> omega
theorem all_bud : ∀ l : List Bytes, Budget cls (askAll l) (l.map cls).sum
  | [] => trivial
  | x :: l => ⟨Nat.le_add_right .., fun y => (bmap (all_bud l) (y :: ·)).mono (by rw [List.map_cons, List.sum_cons]; omega)⟩
theorem sum_range {g : Nat → Nat} {B w : Nat} (h : ∀ c, g c ≤ if c < B then w else 0) (m : Nat) : ∀ k, ((List.range' k m).map g).sum ≤ (B - k) * w := by
  induction m with
  | zero => exact fun _ => Nat.zero_le _
  | succ m ih =>
    intro k
    have a := h k; have b := ih (k + 1)
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    split at a
    · rw [show B - k = B - (k + 1) + 1 by omega, Nat.add_mul]; omega
    · rw [show B - k = B - (k + 1) by omega]; omega
theorem sum_tab {f : Nat → α} {g : α → Nat} {B w : Nat} (h : ∀ c, g (f c) ≤ if c < B then w else 0) (m : Nat) : ((tab m f).map g).sum ≤ B * w := by
  rw [tab, List.map_map, List.range_eq_range']
  exact sum_range (g := g ∘ f) h m 0
theorem cls_head {a : Nat} {x : Bytes} (h : a ≠ 248 ∧ a ≠ 246) : cls (a :: x) = 0 :=
  if_neg fun z => z.2.elim (fun e => h.1 (Option.some.inj e)) fun e => h.2 (Option.some.inj e)
theorem sum_len : ∀ l : List Bytes, (l.map cls).sum ≤ l.length
  | [] => Nat.le_refl _
  | x :: l => by have := cls_le x; have := sum_len l; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
def weight : Shut → Nat | .encResp g _ => if g < 9 then 85 else 0 | .part _ _ j => if j < 3 then 1280 else 0
theorem cls_encResp {g : Nat} (h : ¬ g < 9) (x c) : cls (encRespPt g x c) = 0 := cls_head (a := 254 - g) (x := six x ++ [c]) (by omega)
theorem cls_part {j c : Nat} (h : ¬ j < 3 ∨ ¬ c < 1280) (x) : cls (partPt j x c) = 0 :=
  cls_head (a := 250 - 2 * j - c / 256) (x := six x ++ [c % 256]) (by omega)
theorem cls_seed (x j) : cls (gPt x j) = 0 := cls_head (a := 255) (x := six x ++ [j]) (by omega)
theorem encResp_sum (g x m) : ((tab m (encRespPt g x)).map cls).sum ≤ if g < 9 then m else 0 := by
  split
  · exact Nat.le_trans (sum_len _) (by rw [tab, List.length_map, List.length_range]; exact Nat.le_refl _)
  · next h => exact sum_tab (B := 0) (w := 0) (fun c => by rw [cls_encResp h]; exact Nat.zero_le _) _
theorem part_sum (j x m) : ((tab m (partPt j x)).map cls).sum ≤ if j < 3 then 1280 else 0 := by
  split
  · refine sum_tab (B := 1280) (w := 1) (fun c => ?_) _
    split
    · exact cls_le _
    · next h => exact Nat.le_of_eq (cls_part (.inr h) x)
  · next h => exact sum_tab (B := 0) (w := 0) (fun c => by rw [cls_part (.inl h)]; exact Nat.zero_le _) _
attribute [local irreducible] askAll tab keyOf keyO zShare partOf packP encRespText in
theorem shut_bud (o key : Sec) (I : List Nat) (y : Shut) : Budget cls (shut o key I y) (weight y) := by
  cases y with
  | encResp g c => unfold shut encRespProg weight; exact (bmap (all_bud _) _).mono (encResp_sum ..)
  | part G L j => unfold shut partProg weight; exact (bmap (all_bud _) _).mono (part_sum ..)
theorem shuts_sum (G I L cs) : ((shuts G I L cs).map weight).sum ≤ 4096 := by
  have a := sum_tab (f := fun j => Shut.part G L (j + 1)) (g := weight) (B := 2) (w := 1280) (fun c => by
    rw [weight]; split <;> split <;> omega) ((nonces I).length - 1)
  have b := sum_range (g := fun g => if g < 9 then 85 else 0) (B := 9) (w := 85) (fun _ => Nat.le_refl _) cs.length 0
  rw [← List.zipIdx_map_snd, List.map_map] at b
  rw [shuts, List.map_append, List.sum_append, List.map_map]
  exact Nat.le_trans (Nat.add_le_add a b) (by decide)
theorem zero_sum : ∀ {l : List Bytes}, (∀ x ∈ l, cls x = 0) → (l.map cls).sum = 0
  | [], _ => rfl
  | x :: l, h => by rw [List.map_cons, List.sum_cons, h x List.mem_cons_self, zero_sum fun y m => h y (List.mem_cons_of_mem _ m)]
theorem pick_sum (A : Mat) (μ : Y) (wt) : ((pickPts A μ wt).map cls).sum = 0 := zero_sum fun z m => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
  exact if_neg fun c => by have := c.1; simp only [bytesOf, List.length_append, List.length_map, List.length_finRange] at this; omega
attribute [local irreducible] pickPts selOf wShift askAll gPt in
theorem seed_bud (A : Mat) (μ : Y) (ψ : List Fields.FP) : ∀ l, Budget cls (pickSeed E A μ ψ l) 0
  | [] => trivial
  | x :: l => ⟨Nat.le_of_eq (cls_seed ..), fun y => (Budget.bind (all_bud (pickPts A μ (wShift A x.1 y))) fun ys =>
      bmap (seed_bud A μ ψ l) (selOf E (pickPts A μ (wShift A x.1 y)) ys :: ·)).mono (by rw [pick_sum]; exact Nat.zero_le _)⟩
attribute [local irreducible] pickSeed in
theorem picks_bud (A R cs wh μ ψ I) : Budget cls (picksOf E A R cs wh μ ψ I) 4096 := by
  unfold picksOf; exact (bmap (seed_bud ..) _).mono (Nat.zero_le _)
attribute [local irreducible] Key.pk cls in
theorem mu_bud (k : Key) (M : Bytes) : Budget cls (muProg k M) 4096 :=
  ⟨Nat.le_trans (cls_le _) (by decide), fun _ => ⟨Nat.le_trans (cls_le _) (by have := cls_le k.pk; omega), fun _ => trivial⟩⟩
theorem bd_inPhase {n t f m} (hf : ∀ P rid cs k φ, Bd (f P rid cs k φ) m) : Bd (inPhase s n t f) m := by
  unfold inPhase; split
  · split
    · exact bd_ite trivial (hf ..)
    · trivial
  · trivial
attribute [local irreducible] form muProg in
theorem bd_begin {n rid cs k ms I M} : Bd (rbegin U E s n P rid cs k ms I M) 4096 :=
  bd_ite trivial (Bd.next (bd_lift (mu_bud k M)) fun _ => (nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_tags ..).bind fun _ =>
    (nt_vtags ..).bind fun _ => (nt_getH rfl).bind fun _ => (nt_getBytes rfl).map _)
attribute [local irreducible] form valV readLong picksOf shut shuts in
theorem bd_online {n cs k t φ x sum lk} : Bd (ronline U E s n P cs k t φ x sum lk) 4096 := by
  unfold ronline
  refine bd_ite ((nt_getBit rfl).then fun _ => bd_ite trivial ((nt_checks ..).then fun _ => bd_ite trivial
      (Bd.next (bd_lift (picks_bud ..)) fun o => ?_)))
    (bd_ite ((nt_checks ..).then fun _ => bd_ite trivial (bmap ((bd_each (w := weight)
      (fun y => bmap (bd_lift (shut_bud P.out P.share.sec φ.I y)) (sent lk y)) _).mono (shuts_sum ..)) _)) trivial)
  cases o with
  | none => trivial
  | some L => exact (nt_hashP _).bind fun _ => (nt_tags ..).map _
attribute [local irreducible] shut in
theorem bd_free {n t φ g bit x} : Bd (rfree s n P t φ g bit x) 4096 :=
  bd_ite trivial (bd_ite trivial (bd_ite (Bd.next ((bd_each (w := weight) (fun _ => bd_lift (shut_bud ..)) _).mono (by
    cases bit
    · exact Nat.zero_le _
    · show weight (.encResp ..) + 0 ≤ _
      rw [weight]; split <;> omega)) fun _ => trivial) trivial))
end E2E.SK.Hc

namespace E2E.RO
open Skel Skel.Prog E2E E2E.SK.Hc
variable {K : Kem1}
theorem cls_ctrl (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) :
    Budget BQ.isCls (rctrl U cap E np named s q) (q.isHash + 2 ^ 12 * q.isMsg) := by
  unfold rctrl
  generalize s.wake q = s
  cases h : hashes q with
  | false => exact (nt_step np named q h).bd _
  | true =>
    cases q with
    | hash x => exact ⟨cls_le x, fun a => by cases a <;> first | trivial | exact fun b => b.elim⟩
    | request n ms I M =>
      simp only [rstep]; split
      · split
        · exact bd_begin
        · trivial
      · trivial
    | phase n t x sum lk => exact bd_inPhase fun _ _ _ _ _ => bd_online
    | free n t g bit x => exact bd_inPhase fun _ _ _ _ _ => bd_free
    | _ => cases h
end E2E.RO
