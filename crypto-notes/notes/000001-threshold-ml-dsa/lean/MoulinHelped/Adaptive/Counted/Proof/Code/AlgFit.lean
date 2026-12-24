-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.AlgFit`.
import MoulinMajority.Proof.AlgFit
import Moulin.Counted.Linear
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatCode
import MoulinHelped.Counted.Proof.Programs.AlgDot
import MoulinHelped.Counted.Proof.Programs.AlgThrough
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}
variable {ι : Type}

def timesRoot (q : Vals) (x : ℕ) : Vals := cut (64, 64) fun k => (if k = 0 then 0 else q (k - 1)) - (x : Twin) * q k
def roots (l : List (ι × ℕ)) (p : ι) : Vals := l.foldl (fun q b => if b.1 = p then q else timesRoot q b.2) (cut (1, 1) fun _ => 1)
def basisOn (l : List (ι × ℕ)) (p : ι × ℕ) : Vals := (apart l p.1 p.2)⁻¹ • roots l p.1
open Polynomial in
theorem roots_coeff (p : ι) : ∀ (l : List (ι × ℕ)) (q : Vals) (Q : Twin[X]), (∀ k < 64, q k = Q.coeff k) → ∀ k < 64,
    l.foldl (fun q b => if b.1 = p then q else timesRoot q b.2) q k =
      (Q * (l.map fun b : ι × ℕ => if b.1 = p then 1 else Polynomial.X - C (b.2 : Twin)).prod).coeff k
  | [], q, Q, h => by simpa using h
  | b :: l, q, Q, h => by
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    refine roots_coeff p l _ _ fun k e => ?_
    split_ifs
    · rw [mul_one, h k e]
    · have : timesRoot q b.2 k = (if k = 0 then 0 else q (k - 1)) - (b.2 : Twin) * q k := by
        rw [timesRoot, cut, if_pos e, if_pos e]
      rw [this, mul_sub, coeff_sub, coeff_mul_C, h k e, mul_comm]
      cases k with
      | zero => simp
      | succ k => rw [coeff_mul_X, if_neg (by omega), Nat.add_sub_cancel, h k (by omega)]
variable {L : List ι} {S : Finset ι} {x : ι → ℕ} {y : ι → Vals} {f : ℕ}
open Polynomial in
theorem basis_eval (h : Lists L S) (hf : #S = f + 1) (hf' : f ≤ 63) {p : ι} (hp : p ∈ S) (e : ℕ) :
    ∑ k ∈ range (f + 1), (e : Twin) ^ k * basisOn (L.map fun a => (a, x a)) (p, x p) k = weight x S p e := by
  let Q : Twin[X] := ∏ b ∈ S.erase p, (Polynomial.X - C (x b : Twin))
  have hQ : ((L.map fun a => (a, x a)).map fun b : ι × ℕ => if b.1 = p then 1 else Polynomial.X - C (b.2 : Twin)).prod = Q := by
    rw [List.map_map, h.prod]; simp only [Q]; rw [← filter_ne', prod_filter]; exact prod_congr rfl fun _ _ => by simp
  have hd : Q.natDegree < f + 1 := Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans
    ((sum_le_card_nsmul _ _ 1 fun b _ => natDegree_X_sub_C_le _).trans (by simp [card_erase_of_mem hp, hf])))
  have hc (k) (hk : k ∈ range (f + 1)) : roots (L.map fun a => (a, x a)) p k = Q.coeff k := by
    rw [roots, roots_coeff p _ _ 1 (fun k _ => by rcases k with _ | k <;> simp [cut, coeff_one]) k (by simp at hk; omega),
      one_mul, hQ]
  rw [weight_eq h, weightOn, apart_eq h p e, show ∏ b ∈ S.erase p, ((e : Twin) - x b) = Q.eval (e : Twin) by simp [Q, eval_prod],
    eval_eq_sum_range' hd, sum_mul]
  exact sum_congr rfl fun k hk => by rw [basisOn, Pi.smul_apply, hc k hk, smul_eq_mul]; ring
def based (l : List ((ι × ℕ) × Vals)) : List (Vals × Vals) := l.map fun z => (basisOn (l.map Prod.fst) z.1, z.2)
def coefs (B : List (Vals × Vals)) (k : ℕ) : Vals := (B.map fun z => z.1 k • z.2).sum
theorem curve_coefs (h : Lists L S) (hf : #S = f + 1) (hf' : f ≤ 63) (e : ℕ) :
    curve f (coefs (based (L.map fun a => ((a, x a), y a)))) e = through x S y e := by
  simp only [curve, coefs, based, List.map_map, Function.comp_def, h.sum, smul_sum, ← mul_smul]
  rw [sum_comm, through]
  exact sum_congr rfl fun a ha => by rw [← sum_smul, basis_eval h hf hf' ha]
theorem fit_coefs (h : Lists L S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128) (hf : f + 1 ≤ #S) (hf' : f ≤ 63) {r : _root_.Cost.Rep Vals}
    (C : ℕ → Vals) (hC : C = coefs (based ((L.map fun a => ((a, x a), y a)).take (f + 1))))
    (u : maybe (lower (f + 1) r) (if ∀ z ∈ (L.map fun a => ((a, x a), y a)).drop (f + 1), z.2 = curve f C z.1.2 then some C else none) w) :
    maybe (lower (f + 1) r) (fit x S f y) w := by
  have h0 : Lists (L.take (f + 1)) (L.take (f + 1)).toFinset := ⟨h.nodup.sublist (List.take_sublist ..), fun _ => List.mem_toFinset.symm⟩
  have sub : (L.take (f + 1)).toFinset ⊆ S := fun a e => (h.mem a).1 (List.mem_of_mem_take (List.mem_toFinset.1 e))
  have card : #(L.take (f + 1)).toFinset = f + 1 := by rw [← h0.length, List.length_take, h.length]; omega
  rw [← List.map_take] at hC
  have key : (∀ z ∈ (L.map fun a => ((a, x a), y a)).drop (f + 1), z.2 = curve f C z.1.2) ↔ ∀ a ∈ S, y a = curve f C (x a) := by
    rw [← List.map_drop, List.forall_mem_map]
    refine ⟨fun g a ha => ?_, fun g a ha => g a ((h.mem a).1 (List.mem_of_mem_drop ha))⟩
    rcases List.mem_append.1 ((List.take_append_drop (f + 1) L).symm ▸ (h.mem a).2 ha) with e | e
    · rw [hC, curve_coefs h0 card hf', through_at (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) _ (List.mem_toFinset.2 e)]
    · exact g a e
  split_ifs at u with e <;> rw [key] at e
  · obtain ⟨c', e'⟩ := fit_of_curve e
    rw [e']; exact ⟨u.1, fun i l => fit_unique hx h128 hf e' e i (by omega) ▸ u.2 i l⟩
  · cases e' : fit x S f y with
    | none => exact u
    | some c' =>
      refine absurd (fun a ha => ?_) e
      rw [hC, curve_coefs h0 card hf', fit_spec e' a ha, ← through_curve (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) card.ge c']
      exact sum_congr rfl fun b hb => by rw [fit_spec e' b (sub hb)]

theorem timesRoot_made : Made 1500 fun g => ∀ E (z : Held (_root_.Cost.both (short 64) (sized 32))), Ev E z.w (timesRoot z.a.1 z.a.2) (short 64) g (2 ^ 21) :=
  ⟨_, fun _ z => Ev.le (by unfold timesRoot; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {q : Vals} [h : Ev E v q (short 64) c m] [h' : Ev E v n (sized 32) c' m'] :
    Ev E v (timesRoot q n) (short 64) (.comp timesRoot_made.code (.pair c c')) (m + m' + 1 + 2 ^ 21 + 1) := call2 (timesRoot_made.spec E) h h'
theorem basis_made : Made 5000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (z : Held (_root_.Cost.both (many node 64) node : _root_.Cost.Rep (List (ι × ℕ) × ι × ℕ))),
    Ev E z.w (basisOn z.a.1 z.a.2) (short 64) g (2 ^ 28) :=
  ⟨_, fun ι _ _ E z => by
    have h1 : Ev E z.w (roots z.a.1 z.a.2.1) (short 64) _ _ := Ev.foldl (short 64) (Ev.want (r := many node 64)) ev_into fun y => ev_into
    have h2 : Ev E z.w (z.a.1, z.a.2.1, z.a.2.2) (_root_.Cost.both (many node 256) (_root_.Cost.both cnt (sized 32))) .id 1 :=
      ev_id ⟨z.ok.1.le (z.ok.1.1.trans (by decide)), z.ok.2⟩
    exact Ev.le (by unfold basisOn; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem based_made : Made 5500 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E (r : _root_.Cost.Rep Vals) (z : Held (many (_root_.Cost.both node r) 64 : _root_.Cost.Rep (List ((ι × ℕ) × Vals)))),
    Ev E z.w (based z.a) (many (_root_.Cost.both (short 64) r) 64) g (2 ^ 35) :=
  ⟨_, fun ι _ _ E r z => by
    have (y : Held (_root_.Cost.both node r : _root_.Cost.Rep ((ι × ℕ) × Vals))) := call2 (v := pair z.w y.w) (x := z.a.map Prod.fst) (y := y.a.1)
      (basis_made.spec ι E) (Ev.want (r := many node 64)) (Ev.want (r := node))
    exact Ev.le (by unfold based; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_sf {x : α} {r : _root_.Cost.Rep α} (h : r x w.fst) : Ev E (pair v w) x r (.comp .fst .snd) 3 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_ss {x : α} {r : _root_.Cost.Rep α} (h : r x w.snd) : Ev E (pair v w) x r (.comp .snd .snd) 3 := ⟨_, _, rfl, h, le_rfl⟩
theorem combo_rev {δ : Type} (l : List δ) (g : δ → Twin × Vals) : combo (l.map g).reverse = (l.map fun z => (g z).1 • (g z).2).sum := by
  rw [combo, List.map_reverse, List.sum_reverse, List.map_map]; rfl
theorem coefAt_made : Made 1500 fun g => ∀ E N (B : List (Vals × Vals)) (i : ℕ) u w w', N ≤ longer → upto N N u →
    many (_root_.Cost.both (short 64) (short N)) 64 B w → sized 8 i w' → Ev E (pair (pair u w) w') (coefs B i) (short N) g (2 ^ 13 + 200931 * N) :=
  ⟨_, fun E N B i u w w' hN h₀ h₁ h₂ => by
    have A : Ev E (pair (pair u w) w') B _ (.comp .snd .fst) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have A' := A.revMap (f := fun z => (z.1 i, z.2)) (s := _root_.Cost.both twin (short N)) fun z => ev_pair
      ((ev_sf z.ok.1.1.1).op (k := 16) .get (ev_snd h₂).inRound
        fun _ _ p p' => ⟨p'.1 ▸ p i, Nat.mul_le_mul_left 2 p'.2⟩) (ev_ss z.ok.2)
    exact (((⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair u w) w') N (upto N) (.comp .fst .fst) 3).two A').comp fun _ ⟨x, y, e, p, p'⟩ => e ▸
      (combo_made.spec E 64 N N _ x y (by omega) hN p p').as fun _ q => by rw [combo_rev] at q; exact q).le (Lin.le N (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem ev_below {g : ℕ → α} {r : _root_.Cost.Rep α} (hn : Ev E v n (upto N) d j) (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (g i.a) r c m) :
    Ev E v ((List.range n).map g).reverse (many r N) (upToBy d (.num 0) (.pair (.comp c .fst) .snd)) (N * (m + 2 * N.size + 21) + j + 10) :=
  (ev_loop (f := fun i => ((List.range i).map g).reverse) (m' := 1) (many r N) hn ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ fun i e u p =>
    (((h i e).inRound.two (ev_snd p)).as fun _ ⟨_, _, q, a, b⟩ => by
      rw [q, List.range_succ, List.map_append, List.reverse_append]; exact (many.cons a b).le (by have := hn.most; simp; omega))).le
    (by rw [show 1 + m + 1 + 1 + 1 + 2 * N.size + 17 = m + 2 * N.size + 21 by omega]; omega)
theorem curveAt_made : Made 3000 fun g => ∀ E N (f : ℕ) (C : ℕ → Vals) (x : ℕ) u wf wC wx, N ≤ longer → upto N N u → upto 63 f wf →
    lower (f + 1) (short N) C wC → sized 32 x wx → Ev E (pair (pair (pair u wf) wC) wx) (curve f C x) (short N) g (2 ^ 24 + 2 ^ 14 + 200931 * N) :=
  ⟨_, fun E N f C x u wf wC wx hN h₀ h₁ h₂ h₃ => by
    have F : Ev E (pair (pair (pair u wf) wC) wx) f (upto 63) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, h₁, le_rfl⟩
    have F' : Ev E (pair (pair (pair u wf) wC) wx) (f + 1) (sized _) _ _ := Ev.wantCode
    have A' := ev_below (g := fun e => ((x : Twin) ^ e, C e)) (r := _root_.Cost.both twin (short N)) (F'.upto (N := 64) (Nat.succ_le_succ h₁.2)) fun z e =>
      have Z : Ev E (pair (pair (pair (pair u wf) wC) wx) z.w) z.a (sized 8) .snd 1 := ev_snd (sized_le (by decide +kernel) (upto_sized z.ok))
      ev_pair (call2 (f := fun a b : ℕ => (a : Twin) ^ b) (powT.spec E) (ev_snd h₃).inRound Z) (ev_at (b := 8) (⟨_, _, rfl, h₂, le_rfl⟩ :
        Ev E (pair (pair (pair (pair u wf) wC) wx) z.w) C (lower (f + 1) (short N)) (.comp .snd (.comp .fst .fst)) 5) Z e)
    refine (((⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair (pair u wf) wC) wx) N (upto N) (.comp .fst (.comp .fst .fst)) 5).two A').comp fun _ ⟨x, y, e, p, p'⟩ => e ▸
      (combo_made.spec E 64 N N _ x y (by omega) hN p p').as fun _ q => by
        rw [combo_rev] at q; rwa [curve, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]).le (Lin.le N (by decide +kernel)),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_eqBy {x y : Vals} (h : Ev E v (x, y) (_root_.Cost.both (short N) (short N)) c m) (hn : Ev E v N (upto N) d j) (e : N ≤ longer) : Ev E v (x = y) (sized 2)
    (.comp (upToBy .snd (.num 1) (.ite .snd (.comp (.comp eqC.code (.pair (.comp .fst .fst) .snd)) .fst) (.num 0))) (.pair c d)) (m + j + 500 * N + 20) := by
  refine ((h.two hn).comp (m' := 500 * N + 18) fun _ ⟨u, w, g, p, p'⟩ => g ▸ ((evAllBelow (hn := ⟨ev_snd p'⟩) (h := fun i => Ev.comp (e := ())
    (r := fun _ t => t = pair u i.w) ⟨_, 5, rfl, rfl, le_rfl⟩ fun _ q => q ▸ eqC.spec E ⟨_, u, p.1.1.1, p.2.1.1⟩ (i.place e))).test
    ⟨fun g => funext fun i => (lt_or_ge i N).elim (g i) fun l => (p.1.2 i l).trans (p.2.2 i l).symm, fun g i _ => congrFun g i⟩).le ?_).le (by omega)
  have : N.size ≤ 23 := Nat.size_le.2 (e.trans_lt (by decide))
  have := Nat.mul_le_mul_left N (show 1 + max (1 + (5 + 400 + 1) + 1) 1 + 1 + 2 * N.size + 17 ≤ 500 by omega)
  omega
theorem fitList_made : Made 11000 fun g => ∀ (ι : Type) [Data ι] [Inj ι] E N (l : List ((ι × ℕ) × Vals)) (f : ℕ) u wl wf, N ≤ longer →
    upto N N u → many (_root_.Cost.both node (short N)) 129 l wl → upto 63 f wf → let C := coefs (based (l.take (f + 1)))
    Ev E (pair u (pair wl wf)) (if ∀ y ∈ l.drop (f + 1), y.2 = curve f C y.1.2 then some C else none) (maybe (lower (f + 1) (short N))) g
      (N * (129 * 201431) + 2 ^ 35 + 2 ^ 32) :=
  ⟨_, fun ι _ _ E N l f u wl wf hN h₀ h₁ h₂ => by
    have hf := h₂.2
    have L : Ev E (pair u (pair wl wf)) l _ (.comp .fst .snd) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have F : Ev E (pair u (pair wl wf)) f (upto 63) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    have F' : Ev E (pair u (pair wl wf)) (f + 1) (sized _) _ _ := Ev.wantCode
    have h1 : Ev E (pair u (pair wl wf)) (l.take (f + 1)) (many (_root_.Cost.both node (short N)) 64) _ _ :=
      (inferInstance : Ev E _ (l.take (f + 1)) _ _ _).as fun _ p => p.le ((List.length_take_le ..).trans (by omega))
    have h2 : Ev E (pair u (pair wl wf)) (l.drop (f + 1)) (many (_root_.Cost.both node (short N)) (128 - f)) _ _ :=
      (inferInstance : Ev E _ (l.drop (f + 1)) _ _ _).as fun _ p => p.le (by have := h₁.1; simp; omega)
    have h3 := (call1 (based_made.spec ι E (short N)) h1).keep fun wB p => ev_lower (f := coefs (based (l.take (f + 1)))) (r := short N)
      (F'.inRound.upto (N := f + 1) le_rfl) fun i e => (Ev.comp (e := ()) (r := fun _ t => t = pair (pair u wB) i.w)
        (c := .pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd) ⟨_, 11, rfl, rfl, le_rfl⟩ fun _ q => q ▸
        coefAt_made.spec E N _ i.a u wB i.w hN h₀ p ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 7) (by omega)⟩)
    intro C
    refine' (h3.keep fun wC p => ?a).le ?b
    case a =>
      have T (y : Held (_root_.Cost.both node (short N) : _root_.Cost.Rep ((ι × ℕ) × Vals))) : Ev E (pair (pair (pair u (pair wl wf)) wC) y.w) (y.a.2 = curve f C y.a.1.2) (sized 2) _ _ :=
        have g := Ev.comp (E := E) (v := pair (pair (pair u (pair wl wf)) wC) y.w) (e := ()) (r := fun _ t => t = pair (pair (pair u wf) wC) y.w.fst.snd)
          (c := .pair (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp (.comp .snd .snd) (.comp .fst .fst))) (.comp .snd .fst)) (.comp (.comp .snd .fst) .snd))
          ⟨_, 23, rfl, rfl, le_rfl⟩ fun _ q => q ▸ curveAt_made.spec E N f C y.a.1.2 u wf wC _ hN h₀ h₂ p y.ok.1.2
        ev_eqBy (ev_pair (ev_ss y.ok.2) g)
          (⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair (pair u (pair wl wf)) wC) y.w) N (upto N) (.comp .fst (.comp .fst .fst)) 5) hN
      have D := h2.inRound (s := wC)
      exact (inferInstance : Ev E _ (∀ y ∈ l.drop (f + 1), y.2 = curve f C y.1.2) (sized 2) _ _).branch (fun _ => test_zero)
        (fun e => (evSome p).as fun _ q => by rwa [if_pos e]) fun e => evNone.as fun _ q => by rwa [if_neg e]
    case b =>
      have e₁ : (f + 1).size ≤ 7 := Nat.size_le.2 (by omega)
      have e₂ : (128 - f).size ≤ 8 := Nat.size_le.2 (by omega)
      have g₁ := Nat.mul_le_mul_left (f + 1) (show 11 + (2 ^ 13 + 200931 * N) + 1 + 4 * (f + 1).size + 28 ≤ 2 ^ 24 + 2 ^ 15 + 201431 * N by omega)
      have g₂ := Nat.mul_le_mul_left (128 - f) (show 3 + max (5 + (3 + (23 + (2 ^ 24 + 2 ^ 14 + 200931 * N) + 1) + 1 + 5 + 500 * N + 20) + 1) 1 + 1 +
        (128 - f).size + 23 ≤ 2 ^ 24 + 2 ^ 15 + 201431 * N by omega)
      have g₃ := Nat.add_mul (f + 1) (128 - f) (2 ^ 24 + 2 ^ 15 + 201431 * N)
      rw [show f + 1 + (128 - f) = 129 by omega] at g₃
      simp only [show wd 63 = 7 by decide +kernel, show wd 129 = 9 by decide +kernel, show Nat.size 129 = 8 by decide +kernel]
      omega, Sized.out.trans (by decide +kernel)⟩
theorem ev_fitShort [Data ι] [Inj ι] (h : Lists L S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128) (hf : f + 1 ≤ #S) (hN : N ≤ longer)
    (g : Ev E v (L.map fun a => ((a, x a), y a), f) (_root_.Cost.both (many (_root_.Cost.both node (short N)) k) (upto 63)) c m) :
    Ev E v (fit x S f y) (maybe (lower (f + 1) (short N))) (.comp fitList_made.code (.pair (.num N) (.comp (.pair .fst .snd) c)))
      (m + N * (129 * 201431) + 2 ^ 35 + 2 ^ 33) := by
  have hl : (L.map fun a => ((a, x a), y a)).length ≤ 129 := by
    have := card_le_card_of_injOn (t := range 129) x (fun j e => by simpa [Nat.lt_succ_iff] using h128 j e) hx
    rwa [List.length_map, h.length, ← card_range 129]
  refine (((ev_upto hN).two (g.comp (e' := ()) (c' := .pair .fst .snd) (m' := 3) (r' := fun _ t => ∃ a b, t = pair a b ∧
    many (_root_.Cost.both node (short N)) 129 (L.map fun a => ((a, x a), y a)) a ∧ upto 63 f b) fun _ u => ⟨_, _, rfl, ⟨_, _, rfl, u.1.le hl, u.2⟩, le_rfl⟩)).comp
    fun _ ⟨u, _, e, p, a, b, e', q, q'⟩ => e ▸ e' ▸ (fitList_made.spec ι E N _ f u a b hN p q q').as fun _ p =>
      fit_coefs h hx h128 hf q'.2 _ rfl p).le (by omega)
abbrev fitCode (c : Code) : Code := .comp fitList_made.code (.pair (.num long) (.comp (.pair .fst .snd) c))
theorem ev_fitOn [Data ι] [Inj ι] (h : Lists L S) (hx : Set.InjOn x S) (h128 : ∀ a ∈ S, x a ≤ 128) (hf : f + 1 ≤ #S)
    (g : Ev E v (L.map fun a => ((a, x a), y a), f) (_root_.Cost.both (many (_root_.Cost.both node vals) k) (upto 63)) c m) :
    Ev E v (fit x S f y) (maybe (lower (f + 1) vals)) (fitCode c) (m + 397 * 2 ^ 38) :=
  (ev_fitShort (N := long) h hx h128 hf long_le g).le (by unfold long; omega)
variable {G : Setup}
theorem ev_fit [Fair G] {S : Finset (Party G)} {y : Party G → Vals} {ρ : ℕ} (e : S ⊆ G.members ρ) (hf : f + 1 ≤ #S)
    (h : Ev E v ((S.sort (· ≤ ·)).map fun a => ((a, G.point a), y a), f) (_root_.Cost.both (many (_root_.Cost.both node vals) 256) (upto 63)) c m) :
    Ev E v (fit G.point S f y) (maybe (lower (f + 1) vals)) (fitCode c) (m + 397 * 2 ^ 38) :=
  ev_fitOn (.sort S) (((Fair.ok (G := G)).2 ρ).1.injOn.mono (coe_subset.2 e)) (fun a _ => point_le a) hf h
end MoulinHelped.Adaptive.Code
