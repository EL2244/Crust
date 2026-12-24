import MoulinMajority.Counted.Proof.Coordinator.GateLongChop
import MoulinMajority.Counted.Proof.Coordinator.GateLongPlan
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 2100
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Wire
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {a b m m' n k p : ℕ} {d y : Bytes}

def window (d : Bytes) (p : ℕ) : ℕ :=
  (cellOf (Cost.body d) 512 (p / 2 ^ 6) + cellOf (Cost.body d) 512 (p / 2 ^ 6 + 1) * 2 ^ 512) / 2 ^ (p % 2 ^ 6 * 2 ^ 3)
theorem window_byte (h : k < 64) : window d p / 2 ^ (8 * k) % 2 ^ 8 = ((d.drop p).getD k 0).val := by
  have e : window d p = Cost.body (((d.drop (64 * (p / 64))).take 128).drop (p % 64)) := by
    have := cellOf_double (x := Cost.body (d.drop (64 * (p / 64)))) (w := 8 * 64) (j := 0)
    rw [show 2 * (8 * 64) = 8 * 128 from rfl, cellOf_body, cellOf_body, cellOf_body] at this
    simp only [Nat.mul_zero, zero_add, Nat.mul_one, List.drop_drop, Nat.add_zero] at this
    rw [body_drop, this, window, show 512 = 8 * 64 from rfl, cellOf_body, cellOf_body, mul_comm 8 (p % 64), Nat.mul_add 64]; rfl
  rw [e, body_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take]
  rw [if_pos (by omega), show 64 * (p / 64) + (p % 64 + k) = p + k by omega]
theorem highFirst_congr {y y' : Bytes} : ∀ n, (∀ i < n, y.getD i 0 = y'.getD i 0) → highFirst y n = highFirst y' n
  | 0, _ => rfl
  | n + 1, h => by rw [highFirst, highFirst, h n (by omega), highFirst_congr n fun i e => h i (by omega)]
theorem window_vb : highFirst (le 33 (window d p / 2 ^ 8)) (min (nb (d.drop p)) 33) = vb (d.drop p) :=
  highFirst_congr _ fun i e => Fin.ext (by
    have e : i < 33 := by omega
    have := window_byte (d := d) (p := p) (k := i + 1) (by omega)
    rw [show ((d.drop p).drop 1).getD i 0 = (d.drop p).getD (i + 1) 0 by simp [add_comm 1 i, add_assoc], ← this]
    simp only [le, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range e, Option.map_some, Option.getD_some,
      Fin.val_ofNat]
    rw [Nat.div_div_eq_div_mul, pow8, ← pow_add, show 8 + 8 * i = 8 * (i + 1) by omega]; rfl)
theorem evCall {α β γ : Type} {x : α} {y : β} {z : γ} {r r' r''} {g : Code} (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (H : ∀ u u', r x u → r' y u' → Ev E (pair u u') z r'' g k) : Ev E v z r'' (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => e ▸ H u u' p p'
theorem high_made : Made 200 fun g => ∀ E (y : Bytes) (n : ℕ) u w, sized 266 y u → upto 33 n w →
    Ev E (pair u w) (highFirst y n) (sized 266) g 61500 := by
  apply Exists.intro; refine ⟨fun E y n u w h h' => ?_, ?_⟩
  · have : Has _ y u := ⟨h⟩
    apply Ev.le
    · apply ev_loop (f := highFirst y) (sized 266) (ev_snd h') (ev_num 0 266); intro i e s p
      have A := (ev_snd (E := E) (v := pair (pair u w) i.w) p).shl (ev_num 8 5) le_rfl
      have := h'.2
      have l : highFirst y (i.a + 1) < 2 ^ 265 :=
        (highFirst_lt y (i.a + 1)).trans_le ((Nat.pow_le_pow_right (by decide) (show i.a + 1 ≤ 33 by omega)).trans (by decide))
      exact (Ev.wantCode (e := (y.getD i.a 0).val + highFirst y i.a * 2 ^ 8)).as fun _ g =>
        ⟨g.1, by rw [g.1]; exact Nat.succ_le_succ (Nat.size_le.2 l)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem header_made : Made 400 fun g => ∀ E (d : Bytes) p t, p < 2 ^ 299 → table (sized 513) (cellOf (Cost.body d) 512) t →
    Ev E (pair t (num p)) (nb (d.drop p), vb (d.drop p)) (Cost.both (sized 1027) (sized 266)) g 80000 := by
  apply Exists.intro; refine ⟨fun E d p t hp ht => ?_, ?_⟩
  · have P : Ev E (pair t (num p)) p _ _ _ := ev_snd (num_sized (by omega))
    have T : Ev E (pair t (num p)) _ _ .fst 1 := ⟨_, _, rfl, ht, le_rfl⟩
    have Q := P.shr (ev_num 6 4)
    have O := ev_num (E := E) (v := pair t (num p)) 1 2
    have A := evGet T Q
    have B := (evGet T (inferInstance : Ev E _ (p / 2 ^ 6 + 1) _ _ _)).shl (ev_num 512 11) le_rfl
    have W : Ev E (pair t (num p)) (window d p) (sized _) _ _ := (inferInstance : Ev E _
      (cellOf (Cost.body d) 512 (p / 2 ^ 6) + cellOf (Cost.body d) 512 (p / 2 ^ 6 + 1) * 2 ^ 512) _ _ _).shr
      ((P.low (ev_num 6 4)).shl (ev_num 3 3) le_rfl)
    apply Ev.le
    · apply W.comp; intro u hu
      have hu : sized 1027 (window d p) u := sized_le (by decide) hu
      have N : Ev E u (nb (d.drop p)) (sized 1027) _ _ := ((ev_id hu).low (ev_num 8 5)).as fun _ g => by
        have := window_byte (d := d) (p := p) (k := 0) (by omega)
        rwa [Nat.mul_zero, pow_zero, Nat.div_one, show ((d.drop p).getD 0 0).val = nb (d.drop p) from rfl] at this ▸ g
      have M : Ev E u (min (nb (d.drop p)) 33) (upto 33) _ _ := (Ev.wantCode (e := min (nb (d.drop p)) 33)).upto (min_le_right ..)
      have S := (ev_id (E := E) hu).shr (ev_num 8 5)
      have Y : Ev E u (le 33 (window d p / 2 ^ 8)) (sized (8 * 33 + 2)) _ _ := inferInstance
      have H := evCall Y M (high_made.spec E _ _)
      rw [window_vb] at H
      exact inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
abbrev spot : Cost.Rep (ℕ × ℕ) := Cost.both (sized 301) (sized 301)
abbrev spots : Cost.Rep Spots := Cost.both (sized 301) (Cost.both (many spot 7) (maybe spot))
theorem onward_made : Made 1000 fun g => ∀ E (x : Spots × ℕ × ℕ × ℕ) w, x.2.1 < 2 ^ 299 → x.1.1 ≤ x.2.1 →
    Cost.both spots (Cost.both (sized 301) (Cost.both (sized 1027) (sized 266))) x w → Ev E w (onward x.2.1 x.2.2.1 x.2.2.2 x.1) spots g 17100 := by
  apply Exists.intro; refine ⟨fun E x w hl hs h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have V : Ev E w x.2.2.2 (sized 266) _ _ := inferInstance
    have Z := V.bits
    have D : Ev E w (x.2.2.2 / 8) (sized 266) _ _ := V.shr (ev_num 3 3)
    have R : Ev E w (x.2.2.2 % 8) (sized 266) _ _ := V.low (ev_num 3 3)
    have T := Ev.wantCode (E := E) (v := w) (e := x.2.2.1 ≤ 33 ∧ x.2.2.2 % 8 = 0 ∧ x.2.2.1 = (x.2.2.2.size - 1) / 8 + 1 ∧
      1 + x.2.2.1 + x.2.2.2 / 8 ≤ x.2.1 - x.1.1)
    apply Ev.le
    · apply T.branch (p := Good x.2.2.1 x.2.2.2 (x.2.1 - x.1.1)) (fun _ => test_zero)
      · intro g
        have g4 := g.2.2.2
        have A := (Ev.wantCode (E := E) (v := w) (e := x.1.1 + (1 + x.2.2.1))).tight (b := 301) (num_sized (by omega)).2
        have B := (Ev.wantCode (E := E) (v := w) (e := x.1.1 + (1 + x.2.2.1) + x.2.2.2 / 8)).tight (b := 301) (num_sized (by omega)).2
        have C : Ev E w (x.1.1 + (1 + x.2.2.1), x.2.2.2 / 8) spot _ _ :=
          (A.two D).as fun _ ⟨_, _, e, u, u'⟩ => e ▸ ⟨u, sized_le (by decide) u'⟩
        have L : Ev E w x.1.2.1 (many spot 7) _ _ := inferInstance
        have F : Ev E w (if x.1.2.1.length < 7 then (x.1.1 + (1 + x.2.2.1), x.2.2.2 / 8) :: x.1.2.1 else x.1.2.1) (many spot 7) _ _ :=
          (Ev.wantCode (e := x.1.2.1.length < 7)).branch (fun _ => test_zero)
            (fun q => (C.two L).as fun _ ⟨_, _, e, u, u'⟩ => by rw [if_pos q, e]; exact (many.cons u u').le q)
            fun q => L.as fun _ u => by rwa [if_neg q]
        have S : Ev E w (some (x.1.1 + (1 + x.2.2.1), x.2.2.2 / 8)) (maybe spot) _ _ :=
          ((ev_num 1 2).two C).as fun _ ⟨_, _, e, u, u'⟩ => e ▸ ⟨u.1, u'⟩
        rw [onward, if_pos g]
        exact (B.two (F.two S)).as fun _ ⟨_, _, e, u, _, _, e', u', u''⟩ => e ▸ e' ▸ ⟨u, u', u''⟩
      · intro g
        have A := (Ev.wantCode (E := E) (v := w) (e := x.2.1 + 1)).tight (b := 301) (num_sized (by omega)).2
        have B : Ev E w x.1.2 (Cost.both (many spot 7) (maybe spot)) _ _ := inferInstance
        rw [onward, if_neg g]
        exact (A.two B).as fun _ ⟨_, _, e, u, u'⟩ => e ▸ ⟨u, u'⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem stride_made : Made 2000 fun g => ∀ E (d : Bytes) (s : Spots) t w, d.length < 2 ^ 299 →
    table (sized 513) (cellOf (Cost.body d) 512) t → spots s w →
    Ev E (pair (pair t (num d.length)) w) (stride d s) spots g (99000) := by
  apply Exists.intro; refine ⟨fun E d s t w hd ht h => ?_, ?_⟩
  · have S : Ev E (pair (pair t (num d.length)) w) s _ _ _ := ev_snd h
    have L : Ev E (pair (pair t (num d.length)) w) d.length (sized 301) (.comp .snd .fst) 3 := ⟨_, _, rfl, num_sized (by omega), le_rfl⟩
    have T : Ev E (pair (pair t (num d.length)) w) () (fun _ u => u = t) (.comp .fst .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have P : Ev E (pair (pair t (num d.length)) w) s.1 (sized 301) _ _ := inferInstance
    apply Ev.le
    · apply (inferInstance : Ev E _ (s.1 < d.length) _ _ _).branch (fun _ => test_zero)
      · intro g
        have H := evCall T P fun _ _ u u' => by rw [u, u'.1]; exact header_made.spec E d s.1 t (by omega) ht
        rw [stride, if_pos g]
        exact (S.two (L.two H)).comp fun _ ⟨_, _, e, u, _, _, e', u', u''⟩ =>
          onward_made.spec E (s, d.length, nb (d.drop s.1), vb (d.drop s.1)) _ hd g.le (e ▸ e' ▸ ⟨u, u', u''⟩)
      · intro g; rw [stride, if_neg g]; exact S
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem strides_made : Made 3000 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w (strides d d.length) spots g (2 ^ 23 + 18760 * a) := by
  apply Exists.intro; refine ⟨fun E a d w e h => ?_, ?_⟩
  · have := wd_short e; have := (sized_pack.1 h).2
    have : Has _ d w := ⟨h⟩
    have L : Ev E w d.length (sized (wd a)) _ _ := inferInstance
    have s := Nat.size_le.2 (show d.length < 2 ^ 258 by omega)
    have := Nat.mul_le_mul_left d.length (show 99000 + 9 + 2 * d.length.size + 17 ≤ 99600 by omega)
    refine (((cells_made.spec E a d w e h).two L).comp (m' := d.length * (99000 + 9 + 2 * d.length.size + 17) + 5 + 1 + 9)
      (c' := upToBy .snd (.pair (.num 0) (.pair (.num 0) (.num 0))) (.comp stride_made.code (.pair (.comp .fst .fst) .snd)))
      fun _ ⟨t, _, q, ht, q'⟩ => ?_).le (by omega)
    subst q; rw [q'.1]
    refine Ev.upToBy (N := d.length) (m := 99000 + 9) (m' := 5) (m'' := 1) (x := strides d 0) (r := spots) (fun i => spots (strides d i)) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
      ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, many_nil.2 rfl, rfl⟩, le_rfl⟩ (fun _ => id) (fun i _ u p => ?_) fun _ => id
    refine (Ev.comp (e := ()) (r := fun _ z => z = pair (pair t (num d.length)) u) (m := 5) (m' := 99000) ⟨_, _, rfl, rfl, le_rfl⟩
      fun _ z => ?_).le (by omega)
    rw [z, strides, Function.iterate_succ_apply']
    exact (stride_made.spec E d _ t u (by omega) ht p).as fun _ => id
  · exact Sized.out.trans (by decide +kernel)
theorem found_made : Made 4000 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w ((decodeParts d).map fun l => (l.take 7, l.getLast?)) (maybe (Cost.both (many (sized a) 7) (maybe (sized a)))) g
      (2 ^ 24 + 19200 * a) := by
  apply Exists.intro; refine ⟨fun E a d w e h => ?_, ?_⟩
  · have := wd_short e; have := (sized_pack.1 h).2
    have : Has _ d w := ⟨h⟩
    rw [strides_end (by omega)]
    apply Ev.le
    · apply (strides_made.spec E a d w e h).keep; intro u p
      generalize strides d d.length = s at p
      have : Has _ s u := ⟨p⟩
      have A : Ev E (pair w u) (s.2.1.reverse.map (partAt d)) (many (sized a) 7) _ _ :=
        Ev.want (e := s.2.1.reverse.map fun x => (d.drop x.1).take x.2)
      have B : Ev E (pair w u) (s.2.2.map (partAt d)) (maybe (sized a)) _ _ := Ev.want (e := s.2.2.map fun x => (d.drop x.1).take x.2)
      apply (Ev.wantCode (e := s.1 = d.length)).branch (fun _ => test_zero)
      · intro g; rw [if_pos g]
        exact ((ev_num 1 2).two (A.two B)).as fun _ ⟨_, _, e, u, _, _, e', u', u''⟩ => e ▸ e' ▸ ⟨u.1, u', u''⟩
      · intro g; rw [if_neg g]; exact (ev_num 0 1).as fun _ u => u.1
    · simp only [show Nat.size 7 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
