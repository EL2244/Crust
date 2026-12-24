import Rime.Estimates.Repair.Proof.LongDigest.Shape
import Rime.Estimates.Repair.Proof.OverUp
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Still.Keygen.Shape (hashes few_check few_H few_then few_root steps_less light Few)
open Rime.Estimates.Repair.Still.Keygen.Cd (spends_more steps_more)
variable {G : Setting} {T : Signer G} [M : Caps] {α : Type}

section
variable {Q Q' Q'' Z₀ Z₁ σ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
theorem calls_sub {c c' : Q → Bool} (hc : ∀ y, c' y = true → c y = true) {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e : (c' x).toNat ≤ (c x).toNat := by cases h' : c' x <;> simp [hc x, h']
    exact ⟨e.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem spends_both {c c' : Q → Bool} {p : Prog Q R β} {n n' : ℕ} {P : β → Prop} (h : Law.Calls c p n)
    (h' : Law.Spends c' p n' fun a _ => P a) : Law.Spends c p n fun a _ => P a := by
  induction p generalizing n n' with
  | ret a => exact h'
  | draw q k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem spends_right' {C : Q'' ⊕ Z₀ ⊕ Z₁ → Bool} {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends (Sum.elim (fun y => C (.inl y)) fun z => C (.inr (.inr z))) p n P) : Law.Spends C (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret b => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_serveWI {h : (y : Q) → σ → Prog Q' R' (R y × σ)} {c : Q' → Bool} {m m' : Q → Bool} {K : ℕ} {P : σ → Prop}
    (hm : ∀ y t, m y = true → P t → Law.Spends c (h y t) K fun r _ => P r.2)
    (hn : ∀ y t, m y = false → P t → Law.Spends c (h y t) (m' y).toNat fun r _ => P r.2)
    {p : Prog Q R β} {a b : ℕ} (ha : Law.Calls m' p a) (hb : Law.Calls m p b) {t : σ} (ht : P t) :
    Law.Spends c (p.serve h t) (a + b * K) fun r _ => P r.2 := by
  induction p generalizing t a b with
  | ret x => exact ht
  | draw q k ih => exact fun x hx => ih x (ha x hx) (hb x hx) ht
  | ask y k ih =>
    have h0 : (m' y).toNat ≤ a := ha.1
    refine Law.spends_bind.2 ?_
    cases hy : m y
    · have e : a + b * K = (m' y).toNat + (a - (m' y).toNat + b * K) := by omega
      rw [e]
      exact ((hn y t hy ht).add _).imp fun r mm ⟨j, hj, hmm⟩ =>
        spends_more (ih r.1 (ha.2 r.1) (by simpa [hy] using hb.2 r.1) hj) (by omega)
    · have h1 : 1 ≤ b := by simpa [hy] using hb.1
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have e : a + (b + 1) * K = K + (a + b * K) := by rw [Nat.add_mul]; omega
      rw [e]
      exact ((hm y t hy ht).add _).imp fun r mm ⟨j, hj, hmm⟩ =>
        spends_more (ih r.1 (ha.2 r.1) (by simpa [hy] using hb.2 r.1) hj) (by omega)
end
theorem steps_imp {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} {Inv Inv' : L.σ → Prop} {w w' : ℕ} (h : L.Steps o c Inv w) (pre : ∀ s, Inv' s → Inv s)
    (post : ∀ s, Inv s → Inv' s) (l : w ≤ w') : L.Steps o c Inv' w' :=
  ⟨fun i => spends_more ((h.first i).imp fun y _ hy => post _ hy) l,
    fun x s hx hs => spends_more ((h.host x s hx (pre _ hs)).imp fun y _ hy => post _ hy) l,
    fun a s hs => Law.calls_mono (h.last a s (pre _ hs)) l⟩
theorem comp_stepsI {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (C : Q'' ⊕ L.Z ⊕ L'.Z → Bool)
    (m m' : Q' ⊕ L.Z → Bool) (a b K W : ℕ) (P : L'.σ → Prop)
    (first : ∀ i, Law.Calls (fun _ => true) (L.first i) 0) (last : ∀ x s, Law.Calls (fun _ => true) (L.last x s) 0)
    (ha : ∀ x s, o x = false → Law.Calls m' (L.host x s) a) (hb : ∀ x s, o x = false → Law.Calls m (L.host x s) b)
    (hm : ∀ y t, m y = true → P t → Law.Spends C (L'.inner L.V y t) K fun r _ => P r.2)
    (hn : ∀ y t, m y = false → P t → Law.Spends C (L'.inner L.V y t) (m' y).toNat fun r _ => P r.2)
    (first' : ∀ i, Law.Spends C (right (V₀ := L.V) (L'.first i)) W fun y _ => P y.2)
    (last' : ∀ x t, P t → Law.Calls C (right (V₀ := L.V) (L'.last x t)) W)
    (l : a + b * K ≤ W) : (L.comp L').Steps o C (fun s => True ∧ P s.2) W := by
  have zero {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} (h : Law.Calls (fun _ => true) p 0) {t : L'.σ} (ht : P t) :
      Law.Spends C (p.serve (L'.inner L.V) t) 0 fun r _ => P r.2 :=
    spends_more (spends_serveWI hm hn (Keygen.Cost.any h _) (Keygen.Cost.any h _) ht) (by simp)
  refine ⟨fun i => Law.spends_bind.2 ((first' i).imp fun y mm hy => Law.spends_map.2 ?_), fun x s hx hs => Law.spends_map.2 ?_,
    fun x s hs => ?_⟩
  · exact (spends_more (zero (first y.1) hy) (Nat.zero_le mm)).imp fun r _ h => ⟨trivial, h⟩
  · exact (spends_more (spends_serveWI hm hn (ha x s.1 (by simpa using hx)) (hb x s.1 (by simpa using hx)) hs.2) l).imp
      fun r _ h => ⟨trivial, h⟩
  · have z := (zero (last x s.1) hs.2).add W
    rw [Nat.zero_add] at z
    exact Law.calls_bind.2 (z.imp fun r mm ⟨j, hj, e⟩ => Law.calls_mono (last' r.1 r.2 hj) (by omega))

def sf : Still.Call T ⊕ Spot G → Bool := onBelow fun | .ora z => hashes z | _ => false
theorem text_sf (hm : Home G) {p : Y T α} (hp : Law.Calls hashes p.run 0) : Law.Calls (sf (T := T)) (text hm p) 0 := by
  refine Law.calls_mono (calls_via (k := 1) hp fun z => ?_) (by simp)
  unfold route
  split <;> first | exact calls_call _ (Nat.zero_le _) | exact calls_call _ (by simp [sf, onBelow])
theorem marks_sf : Marks (T := T) sf 0 0 0 0 0 0 where
  side _ := le_rfl
  hash _ := le_rfl
  check hm p r := Law.calls_mono (text_sf hm (few_check p r)) (Nat.zero_le _)
  stream hm gid q key j ct := Law.calls_mono (text_sf hm (by unfold stream; exact few_then (few_H _) fun _ => few_H _)) (Nat.zero_le _)
  gid hm w := by
    refine Law.calls_mono (text_sf hm ?_) (Nat.zero_le _)
    cases w with
    | foreign z V pub => exact few_then (few_root z) fun _ => few_H _
    | corrupt gid => trivial
  bare hm k x := Law.calls_mono (text_sf hm (by cases x <;> exact few_H _)) (Nat.zero_le _)
  light x hx := by cases x <;> first | exact le_rfl | simp [Light] at hx
  loads x hx := by cases x <;> first | exact le_rfl | simp [Loads] at hx
  adopt _ _ _ := le_rfl
  spare _ _ _ := le_rfl

variable (ld : Party G)
theorem answer_calls (d : Data G) (z : Ora T) :
    Law.Calls (onBelow Dealt.Call.isOra) (answerOf (T := T) ld d z) (hashes z).toNat := by
  cases z
  case s x => exact calls_call _ le_rfl
  case f y => exact calls_call _ le_rfl
  all_goals exact calls_via (k := 0) (calls_false _) fun _ => calls_call _ le_rfl
theorem answer_msgs (d : Data G) (z : Ora T) : Law.Calls (onBelow (!Dealt.Call.isOra ·)) (answerOf (T := T) ld d z) 0 := by
  cases z
  case s x => exact calls_call _ le_rfl
  case f y => exact calls_call _ le_rfl
  all_goals exact calls_via (k := 0) (calls_false _) fun _ => calls_call _ le_rfl
variable {ld}

theorem kemShape_of (tl : Tools) (h : Still.Keygen.KemShape) : KemShape := by
  intro G T c C' ld w r o' fit
  have cnt := Moves.counts G T 7
  obtain ⟨krd, kst⟩ := h G T c C' ld w r o' fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ _ _ _ _ _ krd
  have kpro := (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ krd).1
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  refine ⟨⟨fun s x hx => R.host s x hx, fun d x k hx => R.weigh ((), ()) x k hx⟩, ?_⟩
  have st := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ _ _ _ _ _ kpro (steps_less cnt.2.1 _) cnt.2.2.1 kst
  refine steps_imp st (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) ?_
  have hS : 8 * G.n + 16 ≤ Still.Keygen.work G w := by
    simp only [Still.Keygen.work]; nlinarith [hn, Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1)), Nat.zero_le G.width]
  simp only [work, max_self]
  nlinarith [hS, Nat.zero_le (Still.Keygen.work G w)]
theorem prfShape_of (tl : Tools) (h : Still.Keygen.PrfShape) : PrfShape := by
  intro G T c C' ld w r o' fit
  have cnt := Moves.counts G T 7
  obtain ⟨krd, Inv, fits, kst⟩ := h G T c C' ld w r o' fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ _ _ _ _ _ krd
  have kpro := (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ krd).1
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  refine ⟨⟨fun s x hx => R.host s x hx, fun d x k hx => R.weigh ((), d) x k hx⟩, fun s => True ∧ Inv s.2, fun s h => fits _ h.2, ?_⟩
  have st := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ _ _ _ _ _ kpro (steps_less cnt.2.1 _) cnt.2.2.1 kst
  refine steps_more st ?_
  have hS : 8 * G.n + 16 ≤ Still.Keygen.work G w := by
    simp only [Still.Keygen.work]; nlinarith [hn, Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1)), Nat.zero_le G.width]
  simp only [work, max_self]
  nlinarith [hS, Nat.zero_le (Still.Keygen.work G w)]
theorem profiled_of (tl : Tools) (h : Still.Keygen.Profiled) : Profiled := by
  intro G T C' ld w r fit
  have cnt := Moves.counts G T 7
  obtain ⟨prd, Inv, fits, pall, pora, pmsg⟩ := h G T C' ld w r fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ _ _ _ _ _ prd
  have ppro := (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prd).1
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have ora (z : Ora T) (t : (Still.Keygen.toDealt T C' ld r).σ) : (Still.Keygen.toDealt T C' ld r).host (.ora z) t =
      (·, t) <$> Still.Keygen.readsOf ld t.2.1.data (.ora z) := prd.host t (.ora z) rfl
  have below {D : Dealt.Call T → Bool} (y : Still.Call T) (t : (Still.Keygen.toDealt T C' ld r).σ)
      (hy : (y matches .spare .. | .name _ | .start _ | .away ..) = true) (ht : Inv t) :
      Law.Spends (onBelow D) ((Still.Keygen.toDealt T C' ld r).host y t) 0 fun r _ => Inv r.2 :=
    spends_both (calls_sub (fun y h => by cases y <;> simp_all [onBelow]) (light r y t hy))
      (pall.host y t (by cases y <;> simp_all [Still.Call.isOra]) ht)
  refine ⟨⟨fun s x hx => R.host s x hx, fun d x k hx => R.weigh ((), d) x k hx⟩, fun s => True ∧ Inv s.2,
    fun s h => fits _ h.2, ?_, ?_, ?_⟩
  · have st := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ _ _ _ _ _ ppro (steps_less cnt.2.1 _) cnt.2.2.1 pall
    refine steps_more st ?_
    have hw : 2 ≤ width G := le_max_left _ _
    have hc : width G ≤ G.n + 2 := max_le (by omega) (Nat.succ_le_succ ((Finset.card_le_univ _).trans (by simp)))
    have hS : 8 * G.n + 16 ≤ Still.Keygen.work G w := by
      simp only [Still.Keygen.work]; nlinarith [hn, Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1)), Nat.zero_le G.width]
    have hm := Nat.mul_le_mul hS (show width G ≤ Still.Keygen.work G w by omega)
    simp only [work, max_eq_right (le_trans one_le_two hw), max_self]
    nlinarith [hS, hm, Nat.zero_le (Still.Keygen.work G w)]
  · refine comp_stepsI (toStill T) _ Call.isOra _ (onBelow Heavy) sf 0 1 (w + 1) (w + 1) Inv cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s hx => Law.calls_mono (host_calls marks_sf 7 s x hx) (by simp [bound]))
      (fun x s hx => Law.calls_mono (host_calls marks_heavy 7 s x hx) (by simp [bound])) ?_ ?_
      (fun i => spends_right' (pora.first i)) (fun x t ht => calls_right' (pora.last x t ht)) (by omega)
    · rintro (y | z) t hy ht
      · exact spends_right' (pora.host y t (by cases y <;> simp_all [Heavy, onBelow, Still.Call.isOra]) ht)
      · cases hy
    · rintro (y | z) t hy ht
      · cases y
        case ora z =>
          show Law.Spends _ (right ((Still.Keygen.toDealt T C' ld r).host (.ora z) t)) _ _
          rw [ora]
          exact spends_right' (spends_of (Law.calls_map.2 (calls_right' (answer_calls ld _ z))) (leaves_map _ fun _ => ht))
        case name p => exact spends_right' (below _ t rfl ht)
        case start i => exact spends_right' (below _ t rfl ht)
        case away i x => exact spends_right' (below _ t rfl ht)
        case spare n o q => exact spends_right' (below _ t rfl ht)
        all_goals simp [Heavy, onBelow] at hy
      · exact ⟨le_rfl, fun _ => ht⟩
  · refine comp_stepsI (toStill T) _ Call.isOra _ (onBelow Heavy) (fun _ => false) 0 1 1 1 Inv cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s _ => calls_false _) (fun x s hx => Law.calls_mono (host_calls marks_heavy 7 s x hx) (by simp [bound])) ?_ ?_
      (fun i => spends_right' (pmsg.first i)) (fun x t ht => calls_right' (pmsg.last x t ht)) (by omega)
    · rintro (y | z) t hy ht
      · exact spends_right' (pmsg.host y t (by cases y <;> simp_all [Heavy, onBelow, Still.Call.isOra]) ht)
      · cases hy
    · rintro (y | z) t hy ht
      · cases y
        case ora z =>
          show Law.Spends _ (right ((Still.Keygen.toDealt T C' ld r).host (.ora z) t)) _ _
          rw [ora]
          exact spends_right' (spends_of (Law.calls_map.2 (calls_right' (answer_msgs ld _ z))) (leaves_map _ fun _ => ht))
        case name p => exact spends_right' (below _ t rfl ht)
        case start i => exact spends_right' (below _ t rfl ht)
        case away i x => exact spends_right' (below _ t rfl ht)
        case spare n o q => exact spends_right' (below _ t rfl ht)
        all_goals simp [Heavy, onBelow] at hy
      · exact ⟨le_rfl, fun _ => ht⟩
end Rime.Estimates.Repair.Keygen
