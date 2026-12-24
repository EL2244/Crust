-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyRound`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyShowLive
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyShowPad
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAgree
import MoulinHelped.Counted.Proof.Programs.BoxBase
open Common Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ β : ℕ} {t : Task G} {x : Ctx G} {r : Broadcast G}

theorem ev_at' {y : α} {p : Cost.Rep α} (c : Code) (k : ℕ) {u : Val} (h : p y u) (e : run E c v = pure (u, k) := by rfl) : Ev E v y p c k :=
  ⟨u, k, e, h, le_rfl⟩
scoped instance (priority := 1200) evPoints {y : Bool} [h : Ev E v x ctx c m] [h' : Ev E v y (sized b) c' m'] : Ev E v (x.t.plan.points x.t x.i x.o y) vals
    (.ite c' (.comp .snd (.comp (placeCode 3) c)) (.comp .fst (.comp (placeCode 3) c))) (m' + (m + (2 * 3 + 1) + 1 + 1 + 1) + 1) :=
  seek E v ((fun f : Bool → Vals => f y) (x.t.plan.points x.t x.i x.o))
scoped instance (priority := 1200) {y : Bool} [h : Ev E v (x.t.plan.points x.t x.i x.o y) vals c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v (x.t.plan.points x.t x.i x.o y n) twin (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p.1.1 n, Nat.mul_le_mul_left 2 p'.2⟩
scoped instance (priority := 1200) {y : Bool} [h : Ev E v (x.t.plan.points x.t x.i x.o y n) twin c m] :
    Ev E v (x.t.plan.points x.t x.i x.o y n).1 fp (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
scoped instance (priority := 1200) {y : Bool} [h : Ev E v (x.t.plan.points x.t x.i x.o y n) twin c m] :
    Ev E v (x.t.plan.points x.t x.i x.o y n).2 fq (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
scoped instance : Bits Moulin.P 45 := ⟨by decide +kernel⟩
scoped instance (priority := 1100) {f : Fin n → ℤ} {p} [h : Ev E v (if e : a < n then f ⟨a, e⟩ else 0) p c m] : Ev E v (nth f a) p c m := h

def ctxr : Cost.Rep (Ctx G) := fun x w => ctx0 x w ∧ vals (x.t.plan.nonceMask x.t x.i x.o) (place 3 w)
scoped instance (priority := 420) [h : Ev E v x ctxr c m] : Ev E v x ctx0 c m := h.as fun _ u => u.1
scoped instance (priority := 1200) [h : Ev E v x ctxr c m] : Ev E v (x.t.plan.nonceMask x.t x.i x.o) vals (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ u => u.2
scoped instance (priority := 1200) [h : Ev E v (x.t.plan.nonceMask x.t x.i x.o) vals c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v (x.t.plan.nonceMask x.t x.i x.o n) twin (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p.1.1 n, Nat.mul_le_mul_left 2 p'.2⟩
scoped instance (priority := 1200) [h : Ev E v (x.t.plan.nonceMask x.t x.i x.o n) twin c m] :
    Ev E v (x.t.plan.nonceMask x.t x.i x.o n).1 fp (.comp .fst c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
scoped instance (priority := 1200) [h : Ev E v (x.t.plan.nonceMask x.t x.i x.o n) twin c m] :
    Ev E v (x.t.plan.nonceMask x.t x.i x.o n).2 fq (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
theorem ev_ctxr (h : Ev E v x ctx0 c m) (h' : Ev E v (x.t.plan.nonceMask x.t x.i x.o) vals c' m') : Ev E v x ctxr
    (.pair (.comp (placeCode 0) c) (.pair (.comp (placeCode 1) c) (.pair (.comp (placeCode 2) c) (.pair c' (.num 0))))) (3 * m + m' + 20) :=
  (((seek E v x.t).two ((seek E v x.i).two ((seek E v x.o).two (h'.two evEnd)))).as (r' := ctxr) (by
    rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, -⟩; exact ⟨⟨p₁, p₂, p₃⟩, p₄⟩)).le (by omega)
theorem ev_plainr (h : Ev E v x ctx c m) (e : x.t.slots = 0) : Ev E v x ctxr
    (.pair (.comp (placeCode 0) c) (.pair (.comp (placeCode 1) c) (.pair (.comp (placeCode 2) c)
      (.pair (.comp .snd (.comp (placeCode 3) c)) (.num 0))))) (4 * m + 40) :=
  (ev_ctxr (h.as fun _ u => u.1) (((h.place 3 (r' := sides vals) fun _ u => u.2).comp (c' := .snd) (m' := 1) fun _ u =>
    ⟨_, _, rfl, by rw [Plan.cx_plain e]; exact u.2.1, le_rfl⟩))).le (by omega)

theorem ev_roundPad (h : Ev E v x ctx0 c m) (h' : Ev E v n (upto N) c' m') (e : N ≤ 2 ^ 22 := by decide) :
    Ev E v (padOver x.i x.t.rounders x.o.streams .rounding) (lower n twin) (.comp padTo_made.code (.pair (.pair (.pair (.pair
      (.comp (placeCode 3) (.comp (placeCode 0) c)) (.comp (placeCode 1) c)) (.comp (placeCode 0) (.comp (placeCode 2) c))) (.num 3)) c'))
      (3 * m + m' + N * 135740 + (2 ^ 20 + 50)) :=
  (ev_padTo (a := 128) (seek E v x.t.rounders).into' (seekAs E v x.i (sized 257)) (seek E v x.o.streams) (seek E v Use.rounding) h' (by decide) e).le (by omega)
theorem share_made : Made 9000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctxr x u → Ev E u (x.t.plan.additiveShare x.t x.i x.o) vecP g (19 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E x u h => ?_, ?_⟩
  · have h1 := fun (z : Held (Cost.both twin (lower (2 ^ 21) twin))) (i : Held (upto (2 ^ 22))) =>
      have := (seek E (pair (pair u z.w) i.w) (i.a < 2 ^ 21)).branch (e := if i.a < 2 ^ 21 then (z.a.2 i.a).1 else 0) (r := fp) (fun _ => test_zero)
        (fun l => have := ev_at (E := E) (v := pair (pair u z.w) i.w) (f := z.a.2) (r := twin) Ev.want Ev.wantCode l
          (seekAs E _ (z.a.2 i.a).1 fp).as fun _ p => by rwa [if_pos l]) fun l => Ev.blank.as fun _ p => by rw [if_neg l]; exact p
      seekAs E (pair (pair u z.w) i.w) (z.a.1.1 * (x.t.plan.nonceMask x.t x.i x.o i.a).1 + if i.a < 2 ^ 21 then (z.a.2 i.a).1 else 0) fp
    exact ((ev_pair (seekAs E u (weightIn x.t.rounders x.i) twin) (ev_roundPad (ev_id h.out.1) (ev_upto (N := 2 ^ 21) (by decide)))).keep fun w q =>
      ev_table_fits (N := 2 ^ 22) (n := 2 ^ 22) (f := x.t.plan.additiveShare x.t x.i x.o) (ev_upto (by decide)) (fun i _ => (h1 ⟨_, w, q⟩ i).as fun _ p => by
        by_cases l : i.a < 2 ^ 21
        · rw [if_pos l] at p; exact p
        · rw [if_neg l, ← show (padOver x.i x.t.rounders x.o.streams .rounding i.a).1 = 0 by rw [padOver_far _ _ _ (not_lt.1 l)]; rfl] at p; exact p)
      fun i l => by
        show fp (weightIn x.t.rounders x.i * x.t.plan.nonceMask x.t x.i x.o i + padOver x.i x.t.rounders x.o.streams .rounding i).1 _
        rw [h.out.2.2 i l, padOver_far _ _ _ (le_trans (by decide) l), mul_zero, add_zero]; exact twin_zero.1).mono
      (fun _ p => ⟨p.1, p.2.trans (by norm_num)⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance [h : Ev E v x ctxr c m] : Ev E v (x.t.plan.additiveShare x.t x.i x.o) vecP (.comp share_made.code c) (m + 19 * 2 ^ 34 + 1) :=
  h.comp fun u p => share_made.spec G E x u ⟨p⟩
scoped instance {d : Pair} [h : Ev E v d (pairs a) c m] : Ev E v d (Cost.both (table (sized a)) (table (sized a))) c m := h.as fun _ u => u.1
theorem rounded_made : Made 9000 fun g => ∀ (G : Setup) E (t : Task G) (f : ℕ → Fp) (a : ℕ) (d : Pair) u₁ u₂ u₃ u₄, Has row t.row u₁ →
    Has (table fp) f u₂ → Has (upto (2 ^ 18)) a u₃ → Has (pairs 70) d u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (rounded t (after a f) d) (pairs 72) g (2 ^ 28) := by
  apply Exists.intro; refine ⟨fun G E t f a d u₁ u₂ u₃ u₄ _ _ _ _ => ?_, ?_⟩
  · have h1 := ev_fin_fits (N := 1280) (n := 5 * 256) (E := E) (v := pair (pair (pair u₁ u₂) u₃) u₄) (r := sized 72)
      (f := fun k => d.1 k + (-(q * t.row.lift1) * f (a + k) - d.1 k : Fp).valMinAbs) (ev_upto (by decide)) fun i => seekAs _ _ _ _
    have h2 := ev_fin_fits (N := 1536) (n := 6 * 256) (E := E) (v := pair (pair (pair u₁ u₂) u₃) u₄) (r := sized 72)
      (f := fun k => d.2 k + (-(q * t.row.lift2) * f (a + (1280 + k)) - d.2 k : Fp).valMinAbs) (ev_upto (by decide)) fun i => seekAs _ _ _ _
    exact ((h1.two h2).as (r' := pairs 72) fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨⟨p.1, p'.1⟩, by
      have := p.2; have := p'.2; simp only [Val.size]; omega⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_dith {d : ℕ → Pair} (h : Ev E v d diths c m) : Ev E v d (lower 64 (pairs 70)) c m := h.as fun _ u => u.2
theorem ys_made : Made 10000 fun g => ∀ (G : Setup) E (x : Ctx G) u₁ u₂, Has ctx0 x u₁ → Has vecP (x.t.plan.additiveShare x.t x.i x.o) u₂ →
    Ev E (pair u₁ u₂) (x.t.plan.roundedShare x.t x.i x.o) (lower 64 (pairs 72)) g (2 ^ 35) :=
  ⟨_, fun G E x u₁ u₂ _ h => (ev_lower (N := 64) (ev_upto (by decide)) fun i l => use4 (seek E _ x.t.row)
    (show Ev E (pair (pair u₁ u₂) i.w) _ (table fp) (.comp .snd .fst) 3 from ⟨_, _, rfl, h.out.1, le_rfl⟩)
    ((seek E _ (2816 * i.a)).upto (N := 2 ^ 18) (by omega)) (ev_at (ev_dith (seek E _ x.o.dither)) Ev.wantCode l)
    fun _ _ _ _ p₁ p₂ p₃ p₄ => rounded_made.spec G E x.t _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem y_made : Made 20000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctxr x u →
    Ev E u (x.t.plan.roundedShare x.t x.i x.o) (lower 64 (pairs 72)) g (21 * 2 ^ 34 + 20) :=
  ⟨_, fun G E x u h => (use2 (ev_id h.out.1) (seek E u (x.t.plan.additiveShare x.t x.i x.o)) fun _ _ p q =>
    ys_made.spec G E x _ _ ⟨p⟩ ⟨q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {d : Pair} {p} [h : Ev E v (if n < 1280 then nth d.1 n else nth d.2 (n - 1280)) p c m] : Ev E v (flat d n) p c m := h
set_option maxHeartbeats 800000 in
theorem told_made : Made 40000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctxr x u → Ev E u (x.t.plan.roundingMessage x.t x.i x.o) vals g (23 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E x u h => ?_, ?_⟩
  · have ht : x.t.candidates ≤ 64 := h.out.1.1.cands.2
    have h0 := fun w (z : Held (Cost.both twin (lower 180224 twin))) (i : Held (upto (2 ^ 18))) (d : Held (Cost.both (pairs 72) twin)) =>
      ev_pair (Ev.blank (x := (0 : Fp)) (r := fp)) (show Ev E (pair (pair (pair (pair u w) z.w) i.w) d.w) (((flat d.a.1 (i.a % 2816) : ℤ) : Fq) -
        z.a.1.2 * (x.t.plan.nonceMask x.t x.i x.o i.a).2 + d.a.2.2) fq _ _ by exact seekAs E _ _ _)
    have h1 := fun (y : Held (lower 64 (pairs 72))) (z : Held (Cost.both twin (lower 180224 twin))) (i : Held (upto (2 ^ 18)))
        (l : i.a < 2816 * x.t.candidates) =>
      hold (fun d : Pair × Twin => ((0 : Fp), ((flat d.1 (i.a % 2816) : ℤ) : Fq) - z.a.1.2 * (x.t.plan.nonceMask x.t x.i x.o i.a).2 + d.2.2))
        (ev_pair (ev_at (n := 64) (E := E) (v := pair (pair (pair u y.w) z.w) i.w) (f := y.a) (r := pairs 72) (x := i.a / 2816) Ev.want Ev.wantCode (by omega))
        (ev_at (f := z.a.2) (r := twin) (x := i.a) (n := 180224) Ev.want Ev.wantCode (by omega))) (h0 y.w z i)
    have h3 := hold (fun y : ℕ → Pair => cut (0, 2816 * x.t.candidates) (ofQ (fun n => (flat (y (n / 2816)) (n % 2816) : ℤ)) -
      x.t.plan.weightedMask x.t x.i x.o + padOver x.i x.t.rounders x.o.streams .rounding)) (y_made.spec G E x u h) fun y =>
      (ev_pair (seekAs E (pair u y.w) (weightIn x.t.rounders x.i) twin) (ev_roundPad (ev_at' .fst 1 h.out.1)
        (ev_upto (N := 180224) (by decide)))).keep fun w q => ev_vals (N := 2 ^ 18) (x := cut (0, 2816 * x.t.candidates)
        (ofQ (fun n => (flat (y.a (n / 2816)) (n % 2816) : ℤ)) - weightIn x.t.rounders x.i • x.t.plan.nonceMask x.t x.i x.o + padOver x.i x.t.rounders x.o.streams .rounding))
        ((seek E (pair (pair u y.w) w) (2816 * x.t.candidates)).upto (by omega)) (by decide)
        (fun i l => (h1 y ⟨_, w, q⟩ i l).as fun _ p => by simpa [cut, l, ofQ] using p) fun i l => cut_zero (Nat.zero_le _) l
    exact ((seek E u (x.i ∈ x.t.rounders)).branch (fun _ => test_zero) (fun e => h3.as fun _ p => by rw [Plan.roundingMessage, if_pos e]; exact p)
      fun e => ev_vals0.as fun _ p => by rw [Plan.roundingMessage, if_neg e]; exact p).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

scoped instance {g : ℕ} [h : Ev E v r.rows rows c m] [h₁ : Ev E v g (sized a) c₁ m₁] [h₂ : Ev E v n (sized b) c₂ m₂] : Ev E v (r.rows g n) (sized 2)
    (ap .get (.comp .snd c) (ap .add (ap .mul (.comp .fst c) c₁) c₂)) (2 * m + m₁ + m₂ + 22 * a + 3 * b + 80) := by
  obtain ⟨w, j, e, ⟨-, s, hs, e₁, e₂, -, e₃⟩, l⟩ := h.out
  have h0 : Ev E v () (fun _ u => u = w) c m := ⟨w, j, e, rfl, l⟩
  have h3 : Ev E v s (sized 19) (.comp .fst c) (m + 1 + 1) := h0.comp fun _ u =>
    ⟨_, _, rfl, ⟨u ▸ e₁, by rw [u, e₁]; exact size_le_of_lt (d := 18) (x := s) (by omega)⟩, le_rfl⟩
  have h4 : Ev E v (r.rows 0) (table (sized 2)) (.comp .snd c) (m + 1 + 1) := h0.comp fun _ u => ⟨_, _, rfl, u ▸ e₂, le_rfl⟩
  have h5 : Ev E v (s * g + n) _ (ap .add (ap .mul (.comp .fst c) c₁) c₂) _ := Ev.wantCode
  rw [e₃]
  exact (h4.op .get h5 (k := 2 * (max (19 + a) b + 1)) fun _ _ p p' => ⟨p'.1 ▸ p _, Nat.mul_le_mul_left 2 p'.2⟩).le (by omega)
scoped instance {p : Cost.Rep α} [h : Narrow' p s] : Narrow' (maybe p) (s + 3) := ⟨fun o w u => by
  cases o with
  | none => rw [show w = num 0 from u]; simp [Val.size]
  | some y => have := h.out _ _ u.2; rw [size_split (.inl (by rw [u.1]; simp)), u.1]; simp only [Val.size, Nat.size_one]; omega⟩
theorem audit_made : Made 10000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) u₁ u₂, Has ctxr x u₁ → Has (common β) r u₂ →
    Ev E (pair u₁ u₂) (x.t.plan.audit x.t x.i x.o r) body g (43 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun G E β x r u₁ u₂ h h' => ?_, ?_⟩
  · have ht : x.t.attempts ≤ 32 := h.out.1.1.tries.2
    have hr : r.audited ⊆ range 64 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, u, _⟩ := h'.out; u.2
    have h1 := fun (i : Held (upto 64)) (l : i.a < 64) =>
      have := ev_at (ev_dith (seek E (pair (pair u₁ u₂) i.w) x.o.dither)) (x := i.a) Ev.wantCode l
      seekAs E (pair (pair u₁ u₂) i.w) (if x.i ∈ x.t.rounders ∧ i.a ∈ r.audited then some (x.o.dither i.a) else none) (maybe (pairs 70))
    have h2 := (ev_table_fits (N := 64) (f := (x.t.plan.audit x.t x.i x.o r).seeds) (ev_upto (by decide)) h1 fun i l => by
      simp only [Plan.audit]; rw [if_neg fun e => by have := mem_range.1 (hr e.2); omega]; rfl).as
      (r' := fits (2 ^ 26) (table (maybe (pairs 70)))) fun _ p => ⟨p.1, p.2.trans (by norm_num)⟩
    have h3 := seekAs E (pair u₁ u₂) (cut (40, 40) fun g => ∑ n ∈ range (2816 * x.t.audits) with r.rows g n,
      (if n % 2816 < 1280 then (x.t.row.lift1 : Fp) else x.t.row.lift2, 1) *
        x.t.plan.nonceMask x.t x.i x.o (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816)) vals
    exact (ev_body (x := x.t.plan.audit x.t x.i x.o r) ev_vals0 h3 ev_entry0 ev_deal0 h2).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Early
