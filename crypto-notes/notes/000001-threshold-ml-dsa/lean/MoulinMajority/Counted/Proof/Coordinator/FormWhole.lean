import MoulinMajority.Counted.Proof.Coordinator.FormCut
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.Counted.Programs.Byte (vector places)

theorem tops_sum : ∀ f : Form, 16384 * (f.map fun y => tops y.2).sum ≤ (f.map (·.2)).sum + 16383 * f.length
  | [] => by simp
  | y :: f => by
    have := tops_sum f; have : 16384 * tops y.2 ≤ y.2 + 16383 := by simp only [tops, Byte.hi]; omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem tops_all {f : Form} (h : Form.Ok f) : (f.map fun y => tops y.2).sum ≤ 260 := by
  have := tops_sum f; have := h.1; have := h.2; simp only [long] at *; omega
@[irreducible] def fee (a b : ℕ) (y : Bool × ℕ) : ℕ := tops y.2 * a + b
theorem sum_fees {L : Form} (a b : ℕ) : (L.map (fee a b)).sum = (L.map fun y => tops y.2).sum * a + L.length * b := by
  induction L <;> simp [fee, *]; ring

theorem grow_made : Made 2000 fun g => ∀ E a (z : Cost.Held (Cost.both (Cost.both places vals) (Cost.both vector (sized a : Cost.Rep Bytes)))),
    (∀ i, long ≤ i → cat z.a.1.1 z.a.1.2 (unpack [z.a.2.1] z.a.2.2) i = 0) →
    Ev E z.w (cat z.a.1.1 z.a.1.2 (unpack [z.a.2.1] z.a.2.2)) vals g (tops z.a.2.1.2 * 785000000 + 14 * a + 3060000000) := by
  apply Exists.intro; refine ⟨fun E a z far => ?_, ?_⟩
  · have U := (⟨_, _, rfl, z.ok.2, le_rfl⟩ : Ev E z.w z.a.2 _ .snd 1).comp (e' := unpack [z.a.2.1] z.a.2.2)
      fun u p => unpackOne_made.spec E _ _ ⟨_, u, p⟩ (tops_le z.ok.2.1.2.2) (le_tops _)
    have P := (counts_of (inferInstance : Ev E z.w z.a.1.1 _ _ _) (by decide)).1
    have A := ev_pass (N := long) (f := fun z => cat z.1 z.2.1 z.2.2) (catC.spec E) (ev_pair P (ev_pair
      (ev_cells (inferInstance : Ev E z.w z.a.1.2 vals _ _)) (U.as (r' := cellsT) fun _ q => q.1.1))) long_le far
    exact (A.as fun _ => id).le (by unfold long; omega)
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] cat
theorem unpack_made : Made 2600 fun g => ∀ E a (f : Form) (d : Bytes) u w, a < 2 ^ 32 → form f u → sized a d w →
    Ev E (pair u w) (unpack f d) vals g (219500000000 + 90 * a) := by
  apply Exists.intro; refine ⟨fun E a f x u w e₀ h h' => ?_, ?_⟩
  · have S : ∀ (s : Cost.Held (Cost.both (Cost.both places vals) (sized a : Cost.Rep Bytes))) (y : Cost.Held vector),
        (∀ i, long ≤ i → cat s.a.1.1 s.a.1.2 (unpack [y.a] s.a.2) i = 0) → Ev E (pair (pair (pair u w) s.w) y.w)
        (((if y.a.1 = true then s.a.1.1.1 else s.a.1.1.1 + y.a.2, if y.a.1 = true then s.a.1.1.2 + y.a.2 else s.a.1.1.2),
          cat s.a.1.1 s.a.1.2 (unpack [y.a] s.a.2)), s.a.2.drop (Form.size [y.a])) (Cost.both (Cost.both (Cost.both (sized _) (sized _)) vals) (sized a)) _ _ :=
      fun s y far =>
      have : Ev E (pair (pair (pair u w) s.w) y.w) (cat s.a.1.1 s.a.1.2 (unpack [y.a] s.a.2)) vals _ _ :=
        (Ev.want : Ev E (pair (pair (pair u w) s.w) y.w) (s.a.1, y.a, s.a.2) (Cost.both (Cost.both places vals) (Cost.both vector (sized a))) _ _).comp
        (m' := tops y.a.2 * 785000000 + 14 * a + 3060000000) fun t p => grow_made.spec E a ⟨_, t, p⟩ far
      inferInstance
    have S (s y far) := (S s y far).le (n := fee 785000000 (18 * a + 3060002000) y.a) (by
        unfold fee
        have : wd a ≤ 33 := wd_eq a ▸ Nat.succ_le_succ (Nat.size_le.2 e₀)
        simp only [show wd long = 24 ∧ wd (2 ^ 25) = 27 by decide +kernel]; omega)
    refine (Ev.comp (e := ()) (c' := .comp .snd .fst) (m' := 3) (r := fun _ s => vals (unpack f x) s.fst.snd)
      (walkSum (fee 785000000 (18 * a + 3060002000))
        (fun d => Cost.both (Cost.both places vals) (sized a) ((Form.span d, unpack d x), x.drop (Form.size d)))
        (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) f _ .fst 1)
        (x := ()) (s₀ := fun _ s => s = pair (num 0) w) (c' := .pair (.num 0) .snd) ⟨_, _, rfl, rfl, le_rfl⟩
        (fun _ e => e ▸ ⟨⟨⟨⟨rfl, Nat.zero_le _⟩, rfl, Nat.zero_le _⟩, Blank.out (r := vals) (x := 0)⟩, h'⟩)
        (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩ fun i l => ?_).as fun _ g => ?_) fun _ p => p.1.2)
      fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le ?_
    · exact Programs.Byte.unpack_append d [y] x ▸ Byte.unpack_far _ x i ((Byte.ok_front h.2 e).2.trans l)
    · have ok := Byte.ok_front h.2 e
      have := Byte.span_sum (d ++ [y]); have := ok.2
      refine ⟨⟨⟨⟨g.1.1.1.1.trans ?_, by dsimp only; omega⟩, g.1.1.2.1.trans ?_, by dsimp only; omega⟩, ?_⟩, ?_⟩
      · rw [Byte.span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [Byte.span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [Programs.Byte.unpack_append]; exact g.1.2
      · rw [Byte.size_append, ← List.drop_drop]; exact g.2
    · have := tops_all h.2; have := Nat.mul_le_mul_right (18 * a + 3060002000) h.2.1
      simp only [sum_fees, show Nat.size 5 = 3 ∧ Nat.size 0 = 0 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1200) {f : Form} {d : Bytes} [h : Ev E v f form c m] [h' : Ev E v d (sized (2 ^ 28)) c' m'] :
    Ev E v (unpack f d) vals (.comp unpack_made.code (.pair c c')) (m + m' + 1 + 243700000000 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ Ev.le (n := 243700000000) (unpack_made.spec E (2 ^ 28) f d u w (by decide) g g') (by decide)

theorem pack_made : Made 2000 fun g => ∀ E (f : Form) (x : Vals) u w, form f u → vals x w →
    Ev E (pair u w) (pack f x) (sized (2 ^ 28)) g 326000000000 := by
  apply Exists.intro; refine ⟨fun E f x u w h h' => ?_, ?_⟩
  · have : Has vals x w := ⟨h'⟩
    have S : ∀ (s : Cost.Held (Cost.both places (sized (2 ^ 28) : Cost.Rep Bytes))) (y : Cost.Held vector), Ev E (pair (pair (pair u w) s.w) y.w)
        ((if y.a.1 = true then s.a.1.1 else s.a.1.1 + y.a.2, if y.a.1 = true then s.a.1.2 + y.a.2 else s.a.1.2),
          s.a.2 ++ pack [y.a] (skip s.a.1 x)) (Cost.both (Cost.both (sized _) (sized _)) (sized _)) _ _ := fun s y =>
      have A : tops y.a.2 ≤ 256 := tops_le y.ok.2.2
      have P := (counts_of (inferInstance : Ev E (pair (pair (pair u w) s.w) y.w) s.a.1 _ _ _) (by decide)).1
      have := ((ev_pair (ev_cells (inferInstance : Ev E (pair (pair (pair u w) s.w) y.w) (skip s.a.1 x) _ _ _)) (ev_snd y.ok)).comp (e' := pack [y.a] (skip s.a.1 x))
        fun u p => packOne_made.spec E _ ⟨_, u, p⟩ A (le_tops _)).within (b := 184549378) (by omega)
      inferInstance
    have S (s y) := (S s y).le (n := fee 1170000000 4300000000 y.a) (by simp only [fee, long, show wd long = 24 ∧ wd (2 ^ 28) = 30 by decide +kernel]; omega)
    refine (Ev.comp (e := ()) (c' := .snd) (m' := 1) (r := fun _ s => sized (2 ^ 28) (pack f x) s.snd)
      (walkSum (fee 1170000000 4300000000) (fun d => Cost.both places (sized (2 ^ 28)) (Form.span d, pack d x))
        (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) f _ .fst 1)
        (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 1)) (c' := .pair (.num 0) (.num 1)) ⟨_, _, rfl, rfl, le_rfl⟩
        (fun _ e => e ▸ ⟨⟨⟨rfl, Nat.zero_le _⟩, rfl, Nat.zero_le _⟩, rfl, by decide⟩)
        (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g => ?_) fun _ p => p.2) fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le ?_
    · have ok := Byte.ok_front h.2 e
      have := Byte.span_sum (d ++ [y]); have := ok.2; have := ok.size_lt
      refine ⟨⟨⟨g.1.1.1.trans ?_, by dsimp only; omega⟩, g.1.2.1.trans ?_, by dsimp only; omega⟩,
        sized_pack.2 ⟨g.2.1.trans ?_, by rw [Byte.pack_length]; omega⟩⟩
      · rw [Byte.span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [Byte.span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [Byte.pack_append]; rfl
    · have := tops_all h.2; have := Nat.mul_le_mul_right 4300000000 h.2.1
      simp only [sum_fees, show Nat.size 5 = 3 ∧ Nat.size 0 = 0 ∧ Nat.size 1 = 1 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1200) {f : Form} {x : Vals} {r} [h : Ev E v f form c m] [h' : Ev E v x r c' m'] [s : Cost.Sub r vals] :
    Ev E v (pack f x) (sized (2 ^ 28)) (.comp pack_made.code (.pair c c')) (m + m' + 1 + 326000000000 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ pack_made.spec E f x u w g (s.out _ _ g')
end MoulinMajority.Counted.Cheaters.Form
