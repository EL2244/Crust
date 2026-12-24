-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyMake`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatPackSize
open Cost MoulinMajority.Check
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
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {κ : Kit G} {β π : ℕ} {t : Task G}

theorem tries_cases (h : t.Ok) : t.attempts ≤ 32 ∧ t.attempts % 4 = 0 ∧ (t.attempts = 0 ↔ ∀ S key K, t ≠ .batch S key K) := by
  cases t with
  | batch S key K => obtain ⟨K, _, _, _⟩ := K; have := h.2.2.2; simp only [Task.attempts] at this ⊢; exact ⟨by omega, by omega, by simp; omega⟩
  | _ => simp [Task.attempts]
theorem signs_eq (h : t.Ok) : t.plan.signs = if t.attempts = 0 then 30984 else 62716 * t.attempts := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
theorem masks_eq (h : t.Ok) : t.plan.masks = if t.attempts = 0 then 6151 else 3981 * t.attempts := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
theorem kept_eq (h : t.Ok) : t.plan.kept = if t.attempts = 0 then 13171 else 6130 * t.attempts + 2816 + (4 + 1284 * t.attempts) := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
theorem keptq_eq (h : t.Ok) : t.plan.keptModQ = if t.attempts = 0 then 2741 else 5632 * t.attempts + t.macCount.2 := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
theorem first_eq (h : t.Ok) : t.plan.firstKeptMask = if t.attempts = 0 then 5665 else 5632 * t.attempts + 2816 := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
theorem products_eq (h : t.Ok) : t.plan.products = if t.attempts = 0 then 44305 else 72329 * t.attempts := by
  cases t with
  | batch S key K => exact (if_neg fun e => (tries_cases h).2.2.1 e _ _ _ rfl).symm
  | _ => rfl
def sizeOne (p : ℕ) : ℕ := 2 ^ (((List.range 17).argmin fun j => 2 ^ j + ceilDiv p (2 ^ j)).getD 0)
def sizeAt (K : ℕ) : ℕ := if K = 0 then 256 else if K = 4 then 512 else if K = 32 then 2048 else 1024
theorem size_cases : ∀ K ≤ 32, K % 4 = 0 → let p := if K = 0 then 44305 else 72329 * K
    sizeOne p = sizeAt K ∧ sizeAt K ≤ 2 ^ 11 ∧ ceilDiv p (sizeAt K) ≤ 2 ^ 11 := by decide +kernel
theorem k1_eq (h : t.Ok) : t.plan.k1 = sizeAt t.attempts := by
  rw [show t.plan.k1 = sizeOne t.plan.products from rfl, products_eq h]; exact (size_cases _ (tries_cases h).1 (tries_cases h).2.1).1
theorem k_le (h : t.Ok) : t.plan.k1 ≤ 2 ^ 11 ∧ t.plan.k2 ≤ 2 ^ 11 := by
  rw [Plan.k2, k1_eq h, products_eq h]; exact (size_cases _ (tries_cases h).1 (tries_cases h).2.1).2
theorem count_eq (h : t.Ok) : t.plan.count t false = (if t.receivers = ∅ then (t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2, 16) else (0, 0)) ∧
    t.plan.count t true = if t.receivers = ∅ then (t.plan.kept + 8, t.plan.keptModQ + 16) else (5976, 2736) := by
  cases t with
  | reshare S key ρ => exact ⟨(if_neg h.2.2.2.2.2.ne_empty).symm, (if_neg h.2.2.2.2.2.ne_empty).symm⟩
  | _ => exact ⟨(if_pos rfl).symm, (if_pos rfl).symm⟩
abbrev numbers : _root_.Cost.Rep (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := _root_.Cost.both (upto (2 ^ 21)) (_root_.Cost.both (upto (2 ^ 17)) (_root_.Cost.both (upto (2 ^ 18)) (_root_.Cost.both (upto (2 ^ 18))
  (_root_.Cost.both (upto (2 ^ 18)) (_root_.Cost.both (upto (2 ^ 11)) (upto (2 ^ 11)))))))
def numbersOf (t : Task G) := (t.plan.signs, t.plan.masks, t.plan.kept, t.plan.keptModQ, t.plan.firstKeptMask, t.plan.k1, t.plan.k2)
theorem numbers_made : Made 1000 fun g => ∀ (G : Setup) E (t : Task G) u₁ u₂, t.Ok → Has (upto 32) t.attempts u₁ →
    Has (upto 34560) t.macCount.2 u₂ → Ev E (pair u₁ u₂) (numbersOf t) numbers g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G E t u₁ u₂ h _ g => ?_, ?_⟩
  · have ht := (tries_cases h).1; have hg := g.out.2
    have signs : Ev E (pair u₁ u₂) t.plan.signs (upto (2 ^ 21)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 30984 else 62716 * t.attempts)).as fun _ p =>
      ⟨by rw [signs_eq h]; exact p.1, by rw [signs_eq h]; split_ifs <;> omega⟩
    have masks : Ev E (pair u₁ u₂) t.plan.masks (upto (2 ^ 17)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 6151 else 3981 * t.attempts)).as fun _ p =>
      ⟨by rw [masks_eq h]; exact p.1, by rw [masks_eq h]; split_ifs <;> omega⟩
    have kept : Ev E (pair u₁ u₂) t.plan.kept (upto (2 ^ 18)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 13171 else 6130 * t.attempts + 2816 + (4 + 1284 * t.attempts))).as fun _ p =>
      ⟨by rw [kept_eq h]; exact p.1, by rw [kept_eq h]; split_ifs <;> omega⟩
    have keptq : Ev E (pair u₁ u₂) t.plan.keptModQ (upto (2 ^ 18)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 2741 else 5632 * t.attempts + t.macCount.2)).as fun _ p =>
      ⟨by rw [keptq_eq h]; exact p.1, by rw [keptq_eq h]; split_ifs <;> omega⟩
    have first : Ev E (pair u₁ u₂) t.plan.firstKeptMask (upto (2 ^ 18)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 5665 else 5632 * t.attempts + 2816)).as fun _ p =>
      ⟨by rw [first_eq h]; exact p.1, by rw [first_eq h]; split_ifs <;> omega⟩
    have products : Ev E (pair u₁ u₂) t.plan.products (upto (2 ^ 22)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 44305 else 72329 * t.attempts)).as fun _ p =>
      ⟨by rw [products_eq h]; exact p.1, by rw [products_eq h]; split_ifs <;> omega⟩
    have k1 : Ev E (pair u₁ u₂) t.plan.k1 (upto (2 ^ 11)) _ _ := (Ev.wantCode (e := if t.attempts = 0 then 256 else if t.attempts = 4 then 512 else
      if t.attempts = 32 then 2048 else 1024)).as fun _ p => ⟨by rw [k1_eq h]; exact p.1, (k_le h).1⟩
    have k2 : Ev E (pair u₁ u₂) t.plan.k2 (upto (2 ^ 11)) _ _ :=
      (Ev.wantCode (e := (t.plan.products + t.plan.k1 - 1) / t.plan.k1)).as fun _ p => ⟨p.1, (k_le h).2⟩
    exact (ev_pair signs (ev_pair masks (ev_pair kept (ev_pair keptq (ev_pair first (ev_pair k1 k2)))))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem counts_made : Made 500 fun g => ∀ (G : Setup) E (t : Task G) u₁ u₂, t.Ok → t.macCount.2 ≤ 34560 → Has numbers (numbersOf t) u₁ → Has (sized 2) (t.receivers = ∅) u₂ →
    Ev E (pair u₁ u₂) (t.plan.count t) (sides (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 18)))) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun G E t u₁ u₂ h hg p _ => ?_, ?_⟩
  · have ht := (tries_cases h).1
    have h0 := fun (z : Held numbers) => ev_sides (f := fun b : Bool => if b then (if t.receivers = ∅ then (z.a.2.2.1 + 8, z.a.2.2.2.1 + 16) else (5976, 2736))
        else if t.receivers = ∅ then (z.a.1 + z.a.2.1 + 32 + 16 * z.a.2.2.2.2.2.1 + 16 * z.a.2.2.2.2.2.2, 16) else (0, 0))
      (seekAs E (pair z.w u₂) (if t.receivers = ∅ then (z.a.1 + z.a.2.1 + 32 + 16 * z.a.2.2.2.2.2.1 + 16 * z.a.2.2.2.2.2.2, 16) else (0, 0))
        (_root_.Cost.both (sized 32) (sized 32)))
      (seekAs E (pair z.w u₂) (if t.receivers = ∅ then (z.a.2.2.1 + 8, z.a.2.2.2.1 + 16) else (5976, 2736)) (_root_.Cost.both (sized 32) (sized 32)))
    have e := count_eq h; have := k_le h
    have := signs_eq h; have := masks_eq h; have := kept_eq h; have := keptq_eq h
    exact ((h0 ⟨_, u₁, p.out⟩).as (r' := sides (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 18)))) fun _ q => ⟨⟨⟨e.1 ▸ q.1.1.1, by rw [e.1]; split_ifs at * <;> simp only <;> omega⟩,
      e.1 ▸ q.1.2.1, by rw [e.1]; split_ifs <;> simp only <;> omega⟩, ⟨⟨e.2 ▸ q.2.1.1.1, by rw [e.2]; split_ifs at * <;> simp only <;> omega⟩,
      e.2 ▸ q.2.1.2.1, by rw [e.2]; split_ifs at * <;> simp only <;> omega⟩, q.2.2⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem many_of {l : List (Party G)} : ∀ {w}, many (sized 257) n l w → (∀ j ∈ l, j ∈ seats t) → many (seatOf t) n l w := by
  induction l generalizing n with
  | nil => exact fun h _ => many_nil.2 (many_nil.1 h)
  | cons j l ih =>
    intro w h e
    obtain ⟨u, s, rfl, p, q⟩ := h.split
    exact (many.cons ⟨p, e j (by simp)⟩ (ih q fun y g => e y (by simp [g]))).le h.1
theorem ev_listed {l : List (Party G)} (h : Ev E v l (many (sized 257) n) c m) (e : ∀ j ∈ l, j ∈ seats t) : Ev E v l (many (seatOf t) n) c m :=
  h.as fun _ u => many_of u e
theorem ev_crew [Fair G] {S : Finset (Party G)} (h : Ev E v S seatSet c m) (e : #S ≤ n) (e' : S ⊆ t.parties ∪ t.receivers) : Ev E v S (crew t n) c m :=
  h.as fun _ u => many_of (seatSet_sort u e) fun j g => mem_seats.2 (e' ((mem_sort _).1 g))
scoped instance : Narrow' (upto 128) 9 := ⟨fun _ _ u => u.1 ▸ size_le_of_lt (d := 8) (u.2.trans_lt (by decide))⟩
theorem seekUp' (E : Library) (v : Val) (n N : ℕ) [h : Up E v n k c m] [l : Le k N] : Ev E v n (upto N) c m :=
  h.ev.as fun _ u => ⟨u.1, u.2.trans l.out⟩
theorem drawn_made (κ : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G κ β π] (t : Task G) u w, task t u → many seat 128 (holds t) w →
    Ev E (pair u w) (t.dealers, (holds t).take (2 * t.f + 1)) (_root_.Cost.both (many seat 128) (many seat 128)) g (2 ^ 17 + 4 * π) :=
  ⟨_, fun E β π _ t u w h h' => by
    have : Has task t u := ⟨h⟩; have : Has (many seat 128) (holds t) w := ⟨h'⟩
    have := (ev_snd (E := E) (v := u) h').firsts (i := 2 * t.f + 1) Ev.wantCode (by decide) (by have := task_f h.2.1; omega)
    rw [dealers_eq]; exact Ev.want.le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem seats_true (t : Task G) : t.dealtTo true = if t.receiverList = [] then t.partyList else t.receiverList := by
  unfold Task.dealtTo Task.partyList Task.receiverList; simp only [← List.length_eq_zero_iff, length_sort, card_eq_zero, if_true]; split_ifs <;> rfl
variable (κ) in
theorem view_made : Made (2 ^ 17) fun g => ∀ E β π [Lends E G κ β π] (t : Task G) u, task t u → Ev E u t view g (2 ^ 32 + 2 ^ 9 * π) := by
  apply Exists.intro; refine ⟨fun E β π l t u h => ?_, ?_⟩
  · have ok : t.Ok := h.2.1
    have : Has task t u := ⟨h⟩
    have h1 := fun w₀ (p₀ : many seat 128 (holds t) w₀) w₁ (p₁ : _root_.Cost.both (many seat 128) (many seat 128) (t.dealers, (holds t).take (2 * t.f + 1)) w₁)
        w₂ (p₂ : _root_.Cost.both (upto 41092) (upto 34560) t.macCount w₂) w (p : numbers (numbersOf t) w) =>
      let V := pair (pair (pair (pair u w₀) w₁) w₂) w
      have D : Ev E V t.dealers (many seat 128) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, p₁.1, le_rfl⟩
      have a0 := ev_crew (t := t) (seek E V t.parties) (card_old ok) subset_union_left
      have a1 := ev_crew (t := t) (seek E V t.receivers) (card_new t) subset_union_right
      have a5 := ev_listed (t := t) D fun _ g => seats_sub (x := false) g
      have a2 : Ev E V t.dealers.toFinset (crew t 128) _ _ := a5.as fun _ g => by rw [crew, sort_dealers]; exact g
      have a3 : Ev E V t.rounders (crew t 128) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, by
        rw [crew, sort_rounders]; exact many_of p₁.2 fun j g => mem_seats.2 (mem_union_left _ (holders_sub t (by simpa [holds] using List.mem_of_mem_take g))), le_rfl⟩
      have a4 := ev_crew (t := t) (seek E V (t.parties ∪ t.receivers)) (card_seats ok) Subset.rfl
      have a6 := ev_sides (f := t.dealtTo) a5
        (ev_listed ((seekAs E V (if t.receiverList = [] then t.partyList else t.receiverList) (many seat 128)).as fun _ g => seats_true t ▸ g) fun _ => seats_sub)
      have a7 := (ev_bySeat (ev_listed (t := t) (seek E V (seats t)) fun _ => id) fun z _ => evPoint (h := ev_snd z.ok.1)).as
        (r' := atSeats t (upto 128)) fun _ g j e => by have := g.2 j; rwa [if_pos e] at this
      have a8 := seek E V t.row
      have a9 := seek E V t.f
      have a10 := seek E V t.attempts
      have a11 : Ev E V t.width (upto 128) _ _ := (Ev.wantCode (e := t.dealers.length - t.f)).upto ((Nat.sub_le ..).trans (length_dealers ok))
      have a12 := ev_sides (f := t.degree) (seek E V (t.degree false)) (seek E V (t.degree true))
      have a13 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.1) ⟨_, w, p⟩
      have a14 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.1) ⟨_, w, p⟩
      have a15 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.2.1) ⟨_, w, p⟩
      have a16 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.2.2.1) ⟨_, w, p⟩
      have a17 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.2.2.2.1) ⟨_, w, p⟩
      have a18 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.2.2.2.2.1) ⟨_, w, p⟩
      have a19 := (fun z : Held numbers => seek E (pair (pair (pair (pair u w₀) w₁) w₂) z.w) z.a.2.2.2.2.2.2) ⟨_, w, p⟩
      have a20 := use2 (ev_snd p) (seek E V (t.receivers = ∅)) fun _ _ g g' => counts_made.spec G E t _ _ ok p₂.2.2 ⟨g⟩ ⟨g'⟩
      have a21 := seek E V t.slots
      have a22 : Ev E V t.holders (crew t 128) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl,
        many_of p₀ fun j g => mem_seats.2 (mem_union_left _ (holders_sub t ((mem_sort _).1 g))), le_rfl⟩
      have a23 := seekUp' E V t.audits 32
      have a24 := seekUp' E V t.candidates 64
      have a25 : Ev E V t.macCount (_root_.Cost.both (upto 41092) (upto 34560)) (.comp .snd .fst) 3 := ⟨_, _, rfl, p₂, le_rfl⟩
      have a26 := seek E V #t.signers
      (a0.two (a1.two (a2.two (a3.two (a4.two (a5.two (a6.two (a7.two (a8.two (a9.two (a10.two (a11.two (a12.two (a13.two (a14.two (a15.two (a16.two (a17.two (a18.two (a19.two (a20.two (a21.two (a22.two (a23.two (a24.two (a25.two (a26.two evEnd))))))))))))))))))))))))))).as (r' := view) (e' := t) (by
        rintro _ ⟨_, _, rfl, g0, _, _, rfl, g1, _, _, rfl, g2, _, _, rfl, g3, _, _, rfl, g4, _, _, rfl, g5, _, _, rfl, g6, _, _, rfl, g7, _, _, rfl, g8, _, _, rfl, g9, _, _, rfl, g10, _, _, rfl, g11, _, _, rfl, g12, _, _, rfl, g13, _, _, rfl, g14, _, _, rfl, g15, _, _, rfl, g16, _, _, rfl, g17, _, _, rfl, g18, _, _, rfl, g19, _, _, rfl, g20, _, _, rfl, g21, _, _, rfl, g22, _, _, rfl, g23, _, _, rfl, g24, _, _, rfl, g25, _, _, rfl, g26, -⟩
        exact ⟨ok, inferInstance, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26⟩)
    exact ((seek E u (holds t)).keep fun w₀ p₀ => ((drawn_made κ).spec E β π t u w₀ h p₀).keep fun w₁ p₁ =>
      (seek E (pair (pair u w₀) w₁) t.macCount).keep fun w₂ p₂ => (use2 (seek E (pair (pair (pair u w₀) w₁) w₂) t.attempts) (⟨_, 3, rfl, p₂.2, le_rfl⟩ : Ev E _ _ (upto 34560) (.comp .snd .snd) 3)
        fun _ _ p q => numbers_made.spec G E t _ _ ok ⟨p⟩ ⟨q⟩).keep (h1 w₀ p₀ w₁ p₁ w₂ p₂)).le (by
      simp only [sizes, wd_eq]; norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Early
