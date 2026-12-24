import MoulinHelped.Counted.Proof.Programs.AlgKeep
import MoulinHelped.Counted.Proof.Programs.SeatParts
import MoulinHelped.Counted.Proof.Programs.SimPure
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

theorem many_mem {r : Cost.Rep α} {P : α → Prop} : ∀ {l : List α} {w}, many r n l w → (∀ x ∈ l, P x) → many (fun x u => r x u ∧ P x) l.length l w
  | [], _, h, _ => many_nil.2 (many_nil.1 h)
  | x :: l, _, h, p => by
    obtain ⟨u, t, rfl, h1, h2⟩ := h.split
    exact many.cons ⟨h1, p x (by simp)⟩ (many_mem h2 fun y e => p y (by simp [e]))
theorem weight_eq (s : Finset (Party G)) (a : Party G) : MoulinMajority.weight G.point s a 0 =
    ((s.erase a).sort (· ≤ ·)).foldl (fun y b => y * (-(G.point b : Twin) * ((G.point a : Twin) - G.point b)⁻¹)) 1 := by
  rw [← List.foldl_map, ← List.prod_eq_foldl, ← prod_sort, MoulinMajority.weight]
  simp only [Nat.cast_zero, zero_sub]; congr!
theorem weight_made : Made (2 ^ 12) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (z : Held (Cost.both seatSet (seat (G := G)))),
    #z.a.1 ≤ 64 → Ev E z.w (MoulinMajority.weight G.point z.a.1 z.a.2 0) twin g (2 ^ 28 + 2 ^ 8 * π) :=
  ⟨_, fun G k E β π _ z h => by
    rw [weight_eq]
    exact (Ev.foldl twin (Ev.fewer (b := 64) inferInstance (by rw [length_sort]; exact card_erase_le.trans h)) inferInstance
      fun _ => Ev.want).le (by norm_num [wd_eq, sz, nsz]; omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_weight {k β π} [Lends E G k β π] {s : Finset (Party G)} {a : Party G} (h : Ev E v (s, a) (Cost.both seatSet seat) c m) (e : #s ≤ 64) :
    Ev E v (MoulinMajority.weight G.point s a 0) twin (.comp weight_made.code c) (m + (2 ^ 28 + 2 ^ 8 * π) + 1) :=
  h.comp fun u p => weight_made.spec G k E β π ⟨_, u, p⟩ e
theorem evAt {r : Cost.Rep α} {x : α} {u : Val} (c : Code) (h : r x u) (e : run E c v = pure (u, n)) : Ev E v x r c n := ⟨_, _, e, h, le_rfl⟩
def least (s : Finset (Party G)) (f : ℕ) : List (Party G) := ((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)
theorem total_eq (s : Finset (Party G)) (f : ℕ) (x : Party G → OutputShares) :
    secretOf s f x = (least s f).foldl (fun y j => y + MoulinMajority.weight G.point (least s f).toFinset j 0 • x j) 0 := by
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ (l := least s f) ((sort_nodup ..).sublist (List.take_sublist ..))]
  unfold secretOf through least; congr!
theorem least_made : Made (2 ^ 10) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (z : Held (Cost.both (seatSet (G := G)) (upto 63))),
    Ev E z.w (least z.a.1 z.a.2) (many seat 64) g (2 ^ 17 + 2 ^ 8 * π) :=
  ⟨_, fun G k E β π _ z => ((Ev.firsts (i := z.a.2 + 1) (inferInstance : Ev E z.w ((z.a.1 \ G.corrupt).sort (· ≤ ·)) _ _ _) Ev.wantCode le_rfl
    (by have := z.ok.2.2; omega)).fewer ((List.length_take_le ..).trans (Nat.succ_le_succ z.ok.2.2))).le
    (by norm_num [wd_eq, sz, nsz, sizes]; omega), Sized.out.trans (by decide +kernel)⟩
theorem total_made (g : Code) (b : ℕ) [Sized g b] : Made (b + 2 ^ 14) fun c => ∀ (G : Setup) k E β π [Lends E G k β π] u n
    (z : Held (Cost.both (seatSet (G := G)) (upto 63))) (x : Party G → OutputShares), (∀ j ∈ z.a.1, Ev E (pair u (code j)) (x j) keep g n) →
    Ev E (pair u z.w) (secretOf z.a.1 z.a.2 x) keep c (64 * n + 2 ^ 48 + 2 ^ 44 + 2 ^ 43 + (2 ^ 14 + 2 ^ 8) * π) :=
  ⟨_, fun G k E β π _ u n z x H => by
    rw [total_eq]
    have L := call1 (f := fun y => least y.1 y.2) (least_made.spec G k E β π) (ev_snd (v := u) z.ok)
    have S {l} (hl : many seat 64 (least z.a.1 z.a.2) l) : seatSet (least z.a.1 z.a.2).toFinset l :=
      ⟨by rw [(code_of_many hl).1]; exact congrArg code (sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset).symm,
        (List.toFinset_card_le _).trans (hl.1.trans (by decide))⟩
    have step := fun l (hl : many seat 64 (least z.a.1 z.a.2) l) (y : Held (Cost.both keep fun j w => seat j w ∧ j ∈ z.a.1)) =>
      call2 (f := (· + ·)) (addK.spec E) (v := pair (pair (pair u z.w) l) y.w) (evAt (.comp .fst .snd) y.ok.1 rfl)
        (call2 (f := (· • ·)) (smulK.spec E)
          (ev_weight (ev_pair (evAt (.comp .snd .fst) (S hl) rfl) (evAt (.comp .snd .snd) y.ok.2.1 rfl)) ((List.toFinset_card_le _).trans hl.1))
          (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl))
    refine (L.keep fun l hl => Ev.foldl keep (k := 64) (ev_snd (many.le (k := (least z.a.1 z.a.2).length) ?_ hl.1)) inferInstance (step l hl)).le ?_
    · exact many_mem hl fun j e => (mem_sdiff.1 (mem_sort _ |>.1 (List.mem_of_mem_take e))).1
    · norm_num [nsz]; omega, Sized.out.trans (by norm_num; omega)⟩
theorem ev_total {k β π} [Lends E G k β π] {g : Code} [Sized g b] {y : α} {r : Cost.Rep α} {s : Finset (Party G)} {f : ℕ} {x : Party G → OutputShares}
    (h : Ev E v y r c m) (h' : Ev E v (s, f) (Cost.both seatSet (upto 63)) c' m') (H : ∀ u, r y u → ∀ j ∈ s, Ev E (pair u (code j)) (x j) keep g n) :
    Ev E v (secretOf s f x) keep (.comp (total_made g b).code (.pair c c')) (m + m' + 1 + (64 * n + 2 ^ 48 + 2 ^ 44 + 2 ^ 43 + (2 ^ 14 + 2 ^ 8) * π) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ (total_made g b).spec G k E β π u n ⟨_, w, p'⟩ x (H u p)
def low (o : OutputShares) : OutputShares := fun x i => if i < 2816 then o x i else 0
theorem low_foldl {ι : Type} (g : ι → OutputShares) : ∀ (l : List ι) (o : OutputShares),
    low (l.foldl (fun y j => y + g j) o) = l.foldl (fun y j => low (y + g j)) (low o)
  | [], _ => rfl
  | j :: l, o => by
    rw [List.foldl_cons, List.foldl_cons, low_foldl g l]; congr 1; funext x i; by_cases e : i < 2816 <;> simp [low, e]
theorem lowMac_made : Made (2 ^ 12) fun g => ∀ E (z : Held (Cost.both keep (Cost.both twin keep))),
    Ev E z.w (low (z.a.1 + z.a.2.1 • z.a.2.2)) keep g (3 * 2 ^ 30) :=
  ⟨_, fun E z => (ev_keep fun x => Ev.once (x := (z.a.1 x.a, z.a.2.1, z.a.2.2 x.a)) (r := Cost.both vals (Cost.both twin vals))
    (f := fun y i => if i < 2816 then y.1 i + y.2.1 * y.2.2 i else 0) (ev_pair Ev.want (ev_pair Ev.want Ev.want)) fun y =>
      ev_vals (ev_upto (N := 2816) (by decide)) (by decide) (fun i l => (Ev.want (e := y.a.1 i.a + y.a.2.1 * y.a.2.2 i.a) (r := twin)).as
        fun _ g => by rw [if_pos l]; exact g) fun i l => if_neg (by omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lowTotal_made (g : Code) (b : ℕ) [Sized g b] : Made (b + 2 ^ 14) fun c => ∀ (G : Setup) k E β π [Lends E G k β π] u n
    (z : Held (Cost.both (seatSet (G := G)) (upto 63))) (x : Party G → OutputShares), (∀ j ∈ z.a.1, Ev E (pair u (code j)) (x j) keep g n) →
    Ev E (pair u z.w) (low (secretOf z.a.1 z.a.2 x)) keep c (64 * n + 2 ^ 38 + (2 ^ 14 + 2 ^ 8) * π) :=
  ⟨_, fun G k E β π _ u n z x H => by
    rw [total_eq, low_foldl, show low 0 = 0 by funext x i; simp [low]]
    have L := call1 (f := fun y => least y.1 y.2) (least_made.spec G k E β π) (ev_snd (v := u) z.ok)
    have S {l} (hl : many seat 64 (least z.a.1 z.a.2) l) : seatSet (least z.a.1 z.a.2).toFinset l :=
      ⟨by rw [(code_of_many hl).1]; exact congrArg code (sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset).symm,
        (List.toFinset_card_le _).trans (hl.1.trans (by decide))⟩
    have step := fun l (hl : many seat 64 (least z.a.1 z.a.2) l) (y : Held (Cost.both keep fun j w => seat j w ∧ j ∈ z.a.1)) =>
      call2 (f := fun (a : OutputShares) (y : Twin × OutputShares) => low (a + y.1 • y.2)) (lowMac_made.spec E) (v := pair (pair (pair u z.w) l) y.w) (evAt (.comp .fst .snd) y.ok.1 rfl)
        (ev_pair
          (ev_weight (ev_pair (evAt (.comp .snd .fst) (S hl) rfl) (evAt (.comp .snd .snd) y.ok.2.1 rfl)) ((List.toFinset_card_le _).trans hl.1))
          (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl))
    refine (L.keep fun l hl => Ev.foldl keep (k := 64) (ev_snd (many.le (k := (least z.a.1 z.a.2).length) ?_ hl.1)) inferInstance (step l hl)).le ?_
    · exact many_mem hl fun j e => (mem_sdiff.1 (mem_sort _ |>.1 (List.mem_of_mem_take e))).1
    · norm_num [nsz]; omega, Sized.out.trans (by norm_num; omega)⟩
theorem sum_made (g : Code) (b : ℕ) [Sized g b] : Made (b + 2 ^ 12) fun c => ∀ (G : Setup) k E β π [Lends E G k β π] u n
    (z : Held (Cost.both (seatSet (G := G)) (upto 63))) (x : Party G → OutputShares), (∀ j ∈ z.a.1, Ev E (pair u (code j)) (x j) keep g n) →
    Ev E (pair u z.w) (∑ j ∈ (least z.a.1 z.a.2).toFinset, x j) keep c (64 * n + 2 ^ 44 + 2 ^ 43 + 2 ^ 8 * π) :=
  ⟨_, fun G k E β π _ u n z x H => by
    rw [List.sum_toFinset _ (l := least z.a.1 z.a.2) ((sort_nodup ..).sublist (List.take_sublist ..)), List.sum_eq_foldl, List.foldl_map]
    have L := call1 (f := fun y => least y.1 y.2) (least_made.spec G k E β π) (ev_snd (v := u) z.ok)
    have step := fun l (y : Held (Cost.both keep fun j w => seat j w ∧ j ∈ z.a.1)) =>
      call2 (f := (· + ·)) (addK.spec E) (v := pair (pair (pair u z.w) l) y.w) (evAt (.comp .fst .snd) y.ok.1 rfl)
        (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl)
    refine (L.keep fun l hl => Ev.foldl keep (k := 64) (ev_snd (many.le (k := (least z.a.1 z.a.2).length) ?_ hl.1)) inferInstance (step l)).le ?_
    · exact many_mem hl fun j e => (mem_sdiff.1 (mem_sort _ |>.1 (List.mem_of_mem_take e))).1
    · norm_num [nsz]; omega, Sized.out.trans (by norm_num; omega)⟩
end MoulinHelped.Counted.Programs.Simulator
