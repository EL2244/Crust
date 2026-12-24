import Potluck.Quantum.SimRaw
/-! Games 3 and 4: unless two points clash, the hidden gate hashes may be drawn first and written afterwards. -/
namespace Faest.Quantum.Sim
open Prog hiding pure bind
open Ctx
open Single (Token)
variable {C : Ctx} {α : Type}

noncomputable def wrAt (iv : BitVec 128) (X : Vector C.Key C.P.nmult) (ζ : Vector C.Ans C.P.nmult) (H : Fn C.P.M) : Fn C.P.M :=
  updOn H (pt iv X) fun e => ζ[e]

noncomputable def writes : List (Obs C) → Fn C.P.M → Fn C.P.M
  | [], H => H
  | o :: l, H => wrAt o.1.2 o.2.1 o.2.2 (writes l H)

/-- Draw the hidden hashes of each session. -/
noncomputable def draw (H : Fn C.P.M) : List (Raw C) → (List (Obs C) → Rat) → Rat
  | [], f => f []
  | x :: xs, f => avg fun ζ => draw H xs fun l => f (x.obs H ζ :: l)

/-- A hidden point of `x` is a known or hidden point of `y`. -/
def Hits (x y : Raw C) : Prop := x.iv = y.iv ∧ ∃ e < C.P.nmult,
  x.labs.getD e 0 ^^^ x.off = y.labs.getD e 0 ∨ x.labs.getD e 0 ^^^ x.off = y.labs.getD e 0 ^^^ y.off

def Clash : List (Raw C) → Prop
  | [] => False
  | x :: xs => x.off = 0 ∨ (∃ y ∈ xs, Hits x y ∨ Hits y x) ∨ Clash xs

section
variable (hP : ParamsOK C.P)
include hP

theorem pt_eq {iv iv' l} {X : Vector C.Key C.P.nmult} {i : Fin C.P.nmult} {e} (he : e < C.P.nmult)
    (h : pt iv X i = ⟨.H5, C.h5Input iv' e l⟩) : iv = iv' ∧ i.val = e ∧ X[i] = l :=
  h5Input_inj (Nat.lt_trans i.isLt hP.nmult_lt) (Nat.lt_trans he hP.nmult_lt) (congrArg Query.inp h)

theorem pt_inj (iv) (X : Vector C.Key C.P.nmult) (i j) (h : pt iv X i = pt iv X j) : i = j :=
  Fin.ext (pt_eq hP j.isLt h).2.1

theorem wrAt_miss {iv iv' labs off l e} (he : e < C.P.nmult) (h : iv = iv' → labs.getD e 0 ^^^ off ≠ l) (ζ) (H : Fn C.P.M) :
    wrAt iv (hidOf labs off) ζ H ⟨.H5, C.h5Input iv' e l⟩ = H ⟨.H5, C.h5Input iv' e l⟩ :=
  updOn_ne _ _ fun i q => by
    obtain ⟨a, rfl, c⟩ := pt_eq hP he q
    exact h a (by simpa only [hidOf, Fin.getElem_fin, Vector.getElem_ofFn] using c)

theorem known_miss {x y : Raw C} (h : x.iv = y.iv → ∀ e < C.P.nmult, x.labs.getD e 0 ^^^ x.off ≠ y.labs.getD e 0) (ζ H) :
    C.h5V (wrAt x.iv (hidOf x.labs x.off) ζ H) y.iv y.labs = C.h5V H y.iv y.labs := by
  refine List.map_congr_left fun le m => ?_
  have g := List.mem_zipIdx_iff_getElem?.1 m
  have he : le.2 < C.P.nmult := y.len ▸ (List.getElem?_eq_some_iff.1 g).1
  rw [wrAt_miss hP he fun a => by simpa only [List.getD_eq_getElem?_getD (l := y.labs), g, Option.getD_some] using h a _ he]

theorem known_keep {x y : Raw C} (h : ¬ Hits x y) (ζ H) :
    C.h5V (wrAt x.iv (hidOf x.labs x.off) ζ H) y.iv y.labs = C.h5V H y.iv y.labs :=
  known_miss hP (fun a e he c => h ⟨a, e, he, .inl c⟩) ζ H

theorem real_keep {x y : Raw C} (h : ¬ Hits x y) (ζ H) : y.real (wrAt x.iv (hidOf x.labs x.off) ζ H) = y.real H := by
  simp only [Raw.real, known_keep hP h, readAt]
  refine congrArg _ (congrArg _ (funext fun e => wrAt_miss hP e.isLt (fun a c => h ⟨a, e, e.isLt, .inr ?_⟩) ζ H))
  simpa only [hidOf, Fin.getElem_fin, Vector.getElem_ofFn] using c

theorem real_self {x : Raw C} (h : x.off ≠ 0) (ζ H) :
    x.real (wrAt x.iv (hidOf x.labs x.off) ζ H) = x.tok (C.h5V H x.iv x.labs) ζ := by
  rw [Raw.real, known_miss hP fun _ e _ c => h (by rw [← bv_xor_cancel_left (x.labs.getD e 0) x.off, c]; simp)]
  refine congrArg _ (Vector.ext fun e he => ?_)
  simp only [readAt, Vector.getElem_ofFn, wrAt, updOn_pt _ (pt_inj hP _ _), Fin.getElem_fin]

theorem Es_wrAt {L} (hL : ∀ iv e l, (⟨.H5, C.h5Input iv e l⟩ : Query) ∈ L) (iv X) (f : Fn C.P.M → Rat) (B) :
    Es L f B = avg fun ζ => Es L (fun H => f (wrAt iv X ζ H)) B := by
  rw [← Es_avg, ← Es_tower (S := (List.finRange _).map (pt iv X)) (by simp [pt, hL])]
  refine Es_congr fun H => Eq.trans ?_ (Reg.vecToFun fun v => f (updOn H (pt iv X) v)).symm
  rw [← Es_enc (pt_inj hP iv X) (L := (List.finRange _).map (pt iv X)) (fun e => List.mem_map_of_mem (List.mem_finRange e)) _ H]
  refine Es_congr_on fun H' s => congrArg f (funext fun q => ?_)
  by_cases h : ∃ e, pt iv X e = q
  · obtain ⟨e, rfl⟩ := h; rw [updOn_pt _ (pt_inj hP _ _)]
  · rw [updOn_ne _ _ fun e c => h ⟨e, c⟩]; exact s q (by simpa using h)

theorem draw_known (H : Fn C.P.M) {x : Raw C} {xs} (h : ∀ y ∈ xs, ¬ Hits y x) (G : List (Obs C) → List (BitVec 10) → Rat) :
    (draw H xs fun l => G l (C.h5V (writes l H) x.iv x.labs)) = draw H xs fun l => G l (C.h5V H x.iv x.labs) := by
  induction xs generalizing G with
  | nil => rfl
  | cons y ys ih =>
    refine avg_congr fun ζ => Eq.trans ?_ (ih (fun z m => h z (List.mem_cons_of_mem _ m)) fun l => G (y.obs H ζ :: l))
    simp only [writes, Raw.obs, known_keep hP (h y List.mem_cons_self)]

theorem Es_draw {L} (hL : ∀ iv e l, (⟨.H5, C.h5Input iv e l⟩ : Query) ∈ L) {xs : List (Raw C)} (h : ¬ Clash xs)
    (F : List (Token C × BitVec 128) → Fn C.P.M → Rat) (B) :
    Es L (fun H => F (xs.map fun x => (x.real H, x.iv)) H) B = Es L (fun H => draw H xs fun l => F (l.map (·.1)) (writes l H)) B := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    simp only [Clash, not_or, not_exists, not_and] at h
    rw [Es_wrAt hP hL x.iv (hidOf x.labs x.off)]
    simp only [draw, Es_avg]
    refine avg_congr fun ζ => Eq.trans (Es_congr fun H => ?_) ((ih h.2.2 fun l H =>
      F ((x.tok (C.h5V H x.iv x.labs) ζ, x.iv) :: l) (wrAt x.iv (hidOf x.labs x.off) ζ H)).trans (Es_congr fun H => ?_))
    · rw [List.map_cons, real_self hP h.1, List.map_congr_left fun y m => congrArg (·, y.iv) (real_keep hP (h.2.1 y m).1 ζ H)]
    · exact draw_known hP H (fun y m => (h.2.1 y m).2) fun l hl =>
        F ((x.tok hl ζ, x.iv) :: l.map (·.1)) (wrAt x.iv (hidOf x.labs x.off) ζ (writes l H))

theorem override_writes (k : C.Key) (l : List (Token C × C.QRec)) (H : Fn C.P.M) :
    ovr (C.override (· == k) { recs := l.map (·.2) }) H = writes (l.map (obsOf k)) H := by
  induction l with
  | nil => funext q; simp [ovr, override, writes]
  | cons r l ih =>
    funext q
    simp only [List.map_cons, writes, ← ih, obsOf, wrAt]
    by_cases h : ∃ e, pt r.2.masks.iv (hidOf r.2.masks.vals k) e = q
    · obtain ⟨e, rfl⟩ := h
      have x (v : C.Key) : v ^^^ k ^^^ v = k := by rw [BitVec.xor_comm, bv_xor_cancel_left]
      rw [updOn_pt _ (pt_inj hP _ _)]
      simp only [ovr, override, pt, parse_h5_iv, parse_h5_e _ _ (Nat.lt_trans e.isLt hP.nmult_lt), parse_h5_lab]
      simp [hidOf, x]
    · rw [updOn_ne _ _ fun e c => h ⟨e, c⟩]
      obtain ⟨t, inp⟩ := q
      simp only [ovr, override]
      generalize ofBits 128 inp = iv
      generalize (ofBits 32 (inp.drop 128)).toNat = e
      generalize ofBits C.P.lam (inp.drop 160) = X
      by_cases c : t = .H5 ∧ e < C.P.nmult ∧ inp = C.h5Input iv e X
      · rw [ite_eq_left c, ite_eq_left c, List.findSome?_cons, ite_eq_right]
        rintro ⟨rfl, hk⟩
        obtain ⟨rfl, he, rfl⟩ := c
        refine h ⟨⟨e, he⟩, ?_⟩
        simp only [pt, hidOf, Fin.getElem_fin, Vector.getElem_ofFn, ← eq_of_beq hk, BitVec.xor_comm X, bv_xor_cancel_left]
      · rw [ite_eq_right c, ite_eq_right c]
end

theorem draw_nonneg (H : Fn C.P.M) (xs) {f : List (Obs C) → Rat} (h : ∀ l, 0 ≤ f l) : 0 ≤ draw H xs f := by
  induction xs generalizing f with
  | nil => exact h _
  | cons x xs ih => exact avg_nonneg fun _ => ih fun _ => h _

/-! ## Independent sessions, newest first -/

def reps (p : Prog Sig.empty α) : Nat → Prog Sig.empty (List α)
  | 0 => .pure []
  | n + 1 => p.bind fun a => (reps p n).bind fun l => .pure (a :: l)

theorem ev_expect {β : Type} (H : Fn C.P.M) (T : Prog C.O β) (p : Prog Sig.empty α) (f : β → α → Rat) :
    (T.ev H fun b => p.expect (f b)) = p.expect fun a => T.ev H (f · a) := by
  simp only [ev_eq_expect]; exact expect_comm _ _ _

theorem Es_expect (L) (p : Prog Sig.empty α) (f : Fn C.P.M → α → Rat) (B) :
    Es L (fun H => p.expect (f H)) B = p.expect fun a => Es L (f · a) B := by
  induction L generalizing B with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, expect_avg_comm]

theorem vec_reps {β : Type} {H : Fn C.P.M} {T : Prog C.O β} {p : Prog Sig.empty α} {g : α → β}
    (h : ∀ f, T.ev H f = p.expect fun x => f (g x)) (n) (f : List β → Rat) :
    ((vec T n).ev H fun v => f v.toList) = (reps p n).expect fun xs => f (xs.map g).reverse := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [vec, ev_bind, ev_pure, h, ev_expect, reps, expect_bind, expect_pure, Vector.toList_push, List.map_cons, List.reverse_cons]
    exact expect_congr' fun x => ih fun l => f (l ++ [g x])

theorem vec_draw {β : Type} {H : Fn C.P.M} {T : Prog C.O β} {p : Prog Sig.empty (Raw C)} {g : β → Obs C}
    (h : ∀ f : Obs C → Rat, (T.ev H fun r => f (g r)) = p.expect fun x => avg fun ζ => f (x.obs H ζ)) (n) (f : List (Obs C) → Rat) :
    ((vec T n).ev H fun v => f (v.toList.reverse.map g)) = (reps p n).expect fun xs => draw H xs f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [vec, ev_bind, ev_pure, reps, expect_bind, expect_pure, Vector.toList_push, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, draw]
    rw [ev_comm, h fun o => (vec T n).ev H fun v => f (o :: v.toList.reverse.map g)]
    refine expect_congr' fun x => ?_
    rw [expect_avg_comm]
    exact avg_congr fun ζ => ih fun l => f (x.obs H ζ :: l)

theorem reps_exists (p : Prog Sig.empty α) (P : α → Prop) (n) :
    ((reps p n).expect fun xs => ind (∃ y ∈ xs, P y)) ≤ n * p.expect fun y => ind (P y) := by
  induction n with
  | zero => simp [reps, ind_false]
  | succ n ih =>
    simp only [reps, expect_bind, expect_pure, List.mem_cons, exists_eq_or_imp]
    refine Rat.le_trans (expect_mono _ fun x => expect_mono _ fun xs => ind_or_le _ _) ?_
    simp only [expect_add, expect_const]
    grind

theorem reps_clash {p : Prog Sig.empty (Raw C)} {a b : Rat} (hb : 0 ≤ b) (h0 : (p.expect fun x => ind (x.off = 0)) ≤ a)
    (h1 : ∀ y, (p.expect fun x => ind (Hits x y)) ≤ b) (n) : ((reps p n).expect fun xs => ind (Clash xs)) ≤ n * a + n * n * b := by
  have h2 : (p.expect fun x => p.expect fun y => ind (Hits x y ∨ Hits y x)) ≤ 2 * b := by
    refine Rat.le_trans (expect_mono _ fun x => expect_mono _ fun y => ind_or_le _ _) ?_
    simp only [expect_add]
    rw [expect_comm]
    have := expect_le p h1
    grind
  induction n with
  | zero => simp [reps, Clash, ind_false]
  | succ n ih =>
    simp only [reps, expect_bind, expect_pure, Clash]
    refine Rat.le_trans (expect_mono _ fun x => expect_mono _ fun xs =>
      Rat.le_trans (ind_or_le _ _) (Rat.add_le_add_left.2 (ind_or_le _ _))) ?_
    simp only [expect_add, expect_const]
    have h3 := expect_mono p fun x => reps_exists p (fun y => Hits x y ∨ Hits y x) n
    rw [expect_mul_left] at h3
    have h4 := Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left h2 Rat.natCast_nonneg)
    clear h1 h2 h3
    grind

/-! ## The probabilities of the bad events -/

section
variable (hP : ParamsOK C.P) (N : Nat) {H : Fn C.P.M} (hH : ¬ SimBad.Fat fun x => H (SimBad.enc4 C x)) (k : C.Key) (pk : PK C.P)

local instance {β : Type} [Nonempty β] {n} : Nonempty (Vector β n) := ⟨Vector.replicate _ Classical.ofNonempty⟩

include hH in
theorem iv_le (lbl v) : avg (fun p => ind (ivV H p lbl = v)) ≤ Mult.rho C := by
  have : avg (fun p : BitVec 128 => ind ((H (SimBad.enc4 C (p, lbl))).setWidth 128 = v)) ≤ Mult.rho C := by
    simpa [hH] using SimBad.avg_iv (fun x => H (SimBad.enc4 C x)) lbl v
  exact this

include hP in
theorem raw_off : ((raw N H k pk).expect fun x => ind (x.off = 0)) ≤ 1 / 2 ^ C.P.lam := by
  simp only [expect_raw, rawOf, rawAt, avg_const, avg_ind_setWidth_eq hP.ell_ge, expect_const, Rat.le_refl]

theorem two_nonneg : (0 : Rat) ≤ C.P.nmult * (2 / 2 ^ C.P.lam) :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (div_pos' (by decide) (Rat.pow_pos (by decide))))

include hP hH in
theorem raw_hits (y : Raw C) : ((raw N H k pk).expect fun x => ind (Hits x y)) ≤ Mult.rho C * (C.P.nmult * (2 / 2 ^ C.P.lam)) := by
  rw [expect_raw]
  refine expect_le _ fun ans => Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (iv_le hH (lblV H pk) y.iv) two_nonneg)
  rw [← avg_mul_right]
  refine avg_mono fun ivpre => avg_le fun nodes => avg_le fun coms => avg_le fun c => ?_
  simp only [Hits, rawOf, rawAt, avg_const, ind_and, avg_mul_left]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  generalize C.labels _ = labs
  have := avg_ind_exists_le_mul (List.range C.P.nmult) (fun e (u : BitVec C.P.ell) =>
    u.setWidth C.P.lam ∈ [labs.getD e 0 ^^^ y.labs.getD e 0, labs.getD e 0 ^^^ (y.labs.getD e 0 ^^^ y.off)])
    (ε := 2 / 2 ^ C.P.lam) fun e _ => avg_ind_setWidth_mem hP.ell_ge _
  rw [List.length_range] at this
  refine Rat.le_trans (avg_mono fun u => ind_mono ?_) this
  rintro ⟨e, he, h | h⟩ <;> refine ⟨e, List.mem_range.2 he, ?_⟩ <;> rw [← h, bv_xor_cancel_left]
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

include hH in
theorem reps_many (n) (l : List (BitVec 128)) :
    ((reps (raw N H k pk) n).expect fun xs => ind (∃ v, 7 ≤ (xs.map (·.iv)).count v + l.count v)) ≤ Mult.G (Mult.rho C) 6 l n := by
  induction n generalizing l with
  | zero =>
    exact ind_le_of (Mult.G_nonneg Mult.rho_nonneg _ _ _) fun ⟨v, h⟩ => Mult.one_le_G Mult.rho_nonneg (v := v) (by simpa using h) _
  | succ n ih =>
    simp only [reps, expect_bind, expect_pure]
    refine Rat.le_trans (expect_mono _ fun x => Rat.le_trans (expect_mono _ fun xs => ind_mono ?_) (ih (x.iv :: l))) ?_
    · rintro ⟨v, h⟩
      exact ⟨v, by simp only [List.map_cons, List.count_cons] at h ⊢; omega⟩
    · simp only [expect_raw, rawOf, rawAt, avg_const, expect_const]
      exact Mult.G_step Mult.rho_nonneg _ (iv_le hH _) l n 6
end

end Faest.Quantum.Sim
