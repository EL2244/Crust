import MoulinMajority.Counted.Proof.Coordinator.FormFast
import MoulinMajority.Counted.Proof.Programs.WireTab
open Cost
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
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.Counted.Programs.Byte (vector size_one hi pieces_snoc)

theorem again_sum {l : List X} {r : Cost.Rep X} (φ : X → ℕ) (I : List X → Val → Prop) (step : ∀ d x t, l = d ++ x :: t → ∀ u s, r x u → I d s →
      Ev E (pair (pair v s) u) () (fun _ => I (d ++ [x])) c (φ x)) : ∀ (t d : List X) u s, l = d ++ t → many r n t u → I d s →
    ∃ s' j, Cost.again (run E (Cost.cell c)) t.length (pair v (pair u s)) = pure (pair v (pair (num 0) s'), j) ∧ I l s' ∧
      j ≤ (t.map φ).sum + t.length * (n.size + 23) + 1
  | [], d, u, s, e, h, g => ⟨s, 1, by rw [many_nil.1 h]; rfl, by simpa [e] using g, by simp⟩
  | x :: t, d, _, s, e, h, g => by
    obtain ⟨u, u', rfl, h1, h2⟩ := h.split
    obtain ⟨s₁, j₁, g1, g2, g3⟩ := (step d x t e u s h1 g).out
    obtain ⟨s', j, g4, g5, g6⟩ := again_sum φ I step t (d ++ [x]) u' s₁ (by simp [e]) h2 g2
    have e1 : run E (Cost.cell c) (pair v (pair (pair u u') s)) = pure (pair (num 1) (pair v (pair u' s₁)), Nat.size 1 + 22 + j₁) := by
      simp only [run]
      show ((((run E c (pair (pair v s) u)).bind _).bind _).bind _).bind _ = _
      rw [g1]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
    refine ⟨s', Nat.size 1 + 22 + j₁ + j + (t.length + 1).size, ?_, g5, ?_⟩
    · rw [List.length_cons, Cost.again, e1]; show (if num 1 = num 0 then _ else Cost.again _ _ (pair v (pair u' s₁))).bind _ = _
      rw [if_neg (by simp), g4]; rfl
    · have := Nat.size_le_size h.1
      simp only [List.length_cons, Nat.size_one, Nat.succ_mul, List.map_cons, List.sum_cons] at *; omega
theorem walkSum {l : List X} {r : Cost.Rep X} {x : Y} {s₀ : Cost.Rep Y} {Z : Type} {e : Z} {s₁ : Cost.Rep Z} (φ : X → ℕ) (I : List X → Val → Prop)
    (h : Ev E v l (many r n) c m) (h' : Ev E v x s₀ c' m') (start : ∀ s, s₀ x s → I [] s) (step : ∀ d y t, l = d ++ y :: t → ∀ u s, r y u → I d s →
      Ev E (pair (pair v s) u) () (fun _ => I (d ++ [y])) c'' (φ y)) (stop : ∀ s, I l s → s₁ e s) :
    Ev E v e s₁ (Cost.walk c c' c'') (m + m' + (l.map φ).sum + n * (n.size + 23) + 16) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out; obtain ⟨s, j', h4, h5, h6⟩ := h'.out
  obtain ⟨s', i, g1, g2, g3⟩ := again_sum φ I step l [] u s rfl h2 (start s h5)
  have := Nat.mul_le_mul_right (n.size + 23) h2.1
  refine ⟨s', 1 + (j + j' + 1) + 1 + (3 + 1 + 1) + 1 + i + 1 + 3 + 1, ?_, stop s' g2, by omega⟩
  simp only [run, h1, h4]
  show ((Cost.again (run E (Cost.cell c'')) u.rounds (pair v (pair u s))).bind _).bind _ = _
  rw [h2.2.1, g1]; rfl
theorem evAllSum {L : List X} {r : Cost.Rep X} {p : X → Prop} (φ : X → ℕ) (h : Ev E v L (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ L → Ev E (pair v z.w) (p z.a) (sized 2) c' (φ z.a)) :
    Ev E v (∀ x ∈ L, p x) (sized 2) (walk c (.num 1) (.ite (.comp .snd .fst) (atCell c') (.num 0)))
      (m + (L.map φ).sum + n * (n.size + 34) + 20) := by
  refine (walkSum (fun x => φ x + 11) (fun d => sized 2 (∀ x ∈ d, p x)) h (ev_true trivial) (fun _ g => by simpa using g)
    (fun d y t e u s g g' => Ev.le (Ev.as (r := sized 2) (e := ∀ x ∈ d ++ [y], p x) ((Ev.soFar g').branch (fun _ => test_zero)
      (fun hp => (h' ⟨y, u, g⟩ (by simp [e])).atCell.test (by simp [or_imp, forall_and]; exact fun _ => hp))
      fun hp => ev_false fun e => hp fun x hx => e x (by simp [hx])) fun _ => id) (by dsimp only; omega)) fun _ => id).le ?_
  have := Nat.mul_le_mul_right 11 h.long
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_add]; omega

def One (x : (Bool × ℕ) × Bytes) : Prop := pack [x.1] (unpack [x.1] x.2) = x.2
theorem size_tops (y : Bool × ℕ) : Form.size [y] ≤ 90112 * tops y.2 ∧ 47104 * tops y.2 ≤ Form.size [y] + 47104 := by
  simp only [size_one, hi, tops, width]; split_ifs <;> omega
theorem one_made : Made 2500 fun g => ∀ E (z : Cost.Held (Cost.both vector (sized (2 ^ 28) : Cost.Rep Bytes))), z.a.2.length ≤ Form.size [z.a.1] →
    Ev E z.w (One z.a) (sized 2) g (42000 * Form.size [z.a.1] + 1980000000) := by
  apply Exists.intro; refine ⟨fun E z e => ?_, ?_⟩
  · have s := size_tops z.a.1
    have A : tops z.a.1.2 ≤ 256 := tops_le z.ok.1.2.2
    have D := Wire.evShort (b := 720896 * tops z.a.1.2 + 2) (inferInstance : Ev E z.w z.a.2 _ _ _) (by omega)
    have V : Ev E z.w z.a.1 vector _ _ := inferInstance
    have U := (ev_pair V D).comp (e' := unpack [z.a.1] z.a.2) fun u p => unpackOne_made.spec E _ _ ⟨_, u, p⟩ A (le_tops _)
    have P := (ev_pair (U.as (r' := table twin) fun _ q => q.1.1) V).comp (e' := pack [z.a.1] (unpack [z.a.1] z.a.2))
      fun u p => packOne_made.spec E _ ⟨_, u, p⟩ A (le_tops _)
    exact (inferInstance : Ev E z.w (pack [z.a.1] (unpack [z.a.1] z.a.2) = z.a.2) _ _ _).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def sizesOf (f : Form) : List ℕ := f.map fun y => Form.size [y]
theorem pack_split : ∀ (f : Form) (d : Bytes), f.size ≤ d.length →
    (pack f (unpack f d) = d.take f.size ↔ ∀ x ∈ f.zip (pieces (sizesOf f) d), One x)
  | [], d, _ => by simp [pack, Form.size]
  | y :: f, d, h => by
    have e : Form.size (y :: f) = Form.size [y] + Form.size f := Byte.size_append [y] f
    have A : pack (y :: f) (unpack (y :: f) d) =
        pack [y] (unpack [y] (d.take (Form.size [y]))) ++ pack f (unpack f (d.drop (Form.size [y]))) := by
      simp only [pack, unpack, List.take_take, min_self, List.append_nil]
      congr 2
      · refine sum_congr rfl fun i l => ?_
        have := mem_range.1 l
        cases q : y.1 <;> simp [cat, span, q, this]
      · funext i; simp [skip, cat]
    rw [A, e, List.take_add, sizesOf, List.map_cons, pieces, List.zip_cons_cons, List.forall_mem_cons,
      ← sizesOf, ← pack_split f _ (by rw [List.length_drop]; omega)]
    exact ⟨fun q => List.append_inj q (by rw [Byte.pack_len, List.length_take]; dsimp only; omega), fun q => congrArg₂ _ q.1 q.2⟩

theorem pieces_zip {g : X → ℕ} : ∀ {L : List X} {d : Bytes}, ∀ x ∈ L.zip (pieces (L.map g) d), x.2.length ≤ g x.1
  | y :: L, d, x, e => (List.mem_cons.1 e).elim (fun q => q ▸ List.length_take_le ..) (pieces_zip x)
theorem pieces_made : Made 300 fun g => ∀ E a n (l : List ℕ) (d : Bytes) u w, a < 2 ^ 32 → n ≤ 1024 → many (sized 27) n l u → sized a d w →
    Ev E (pair u w) (pieces l d) (many (sized a) n) g (n * (12 * a + 1400) + 64) := by
  apply Exists.intro; refine ⟨fun E a n l x u w e₀ e₁ h h' => ?_, ?_⟩
  · have S : ∀ (s : Cost.Held (Cost.both (sized a : Cost.Rep Bytes) (many (sized a : Cost.Rep Bytes) n))) (y : Cost.Held (sized 27 : Cost.Rep ℕ)), Ev E (pair (pair (pair u w) s.w) y.w)
        (s.a.1.drop y.a, s.a.1.take y.a :: s.a.2) (Cost.both (sized a) (many (sized a) (n + 1))) _ (12 * a + 1300) := fun s y =>
      (Ev.into' inferInstance).le (by have : wd a ≤ 33 := wd_eq a ▸ Nat.succ_le_succ (Nat.size_le.2 e₀); omega)
    have A : Ev E (pair u w) (pieces l x).reverse (many (sized a) n) _ _ :=
      Ev.comp (e := ()) (c' := .snd) (m' := 1) (r := fun _ s => many (sized a) n (pieces l x).reverse s.snd)
        ((⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) l _ .fst 1).walk (fun d => Cost.both (sized a) (many (sized a) n) (x.drop d.sum, (pieces d x).reverse))
          (x := ()) (s₀ := fun _ s => s = pair w (num 0)) (c' := .pair .snd (.num 0)) ⟨_, 3, rfl, rfl, le_rfl⟩
          (fun _ e => e ▸ ⟨h', many_nil.2 rfl⟩) (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g => by
            rw [pieces_snoc, List.sum_append, ← List.drop_drop, List.reverse_append]
            exact ⟨by simpa using g.1, g.2.le (by have := done_lt e h.1; simp [Byte.length_pieces]; omega)⟩) fun _ p => p.2)
        fun _ p => ⟨_, _, rfl, p, le_rfl⟩
    have := (inferInstance : Ev E (pair u w) (pieces l x).reverse.reverse _ _ _)
    rw [List.reverse_reverse] at this
    refine this.le ?_
    have h2 : n * n.size ≤ n * 11 := Nat.mul_le_mul_left n (Nat.size_le.2 (by omega))
    ring_nf at h2 ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
def Holds (x : (Form × ℕ) × Bytes) : Prop := x.2.length = x.1.1.size + x.1.2 ∧ pack x.1.1 (unpack x.1.1 x.2) = x.2.take x.1.1.size
theorem holds_made : Made 3500 fun g => ∀ E (z : Cost.Held (Cost.both padded (sized (2 ^ 28) : Cost.Rep Bytes))), z.a.2.length = z.a.1.1.size + z.a.1.2 →
    Ev E z.w (Holds z.a) (sized 2) g (42480 * (z.a.1.1.size + z.a.1.2) + 9900020000) := by
  apply Exists.intro; refine ⟨fun E z e => ?_, ?_⟩
  · have := z.ok.1.1.2.size_lt; have := z.ok.1.2.2
    have F : Ev E z.w z.a.1.1 (many vector 5) (.comp .fst .fst) 3 := ⟨_, _, rfl, z.ok.1.1.1, le_rfl⟩
    have S : Ev E z.w (sizesOf z.a.1.1) (many (sized 27) 5) _ 4000 := (ev_into (e := z.a.1.1.map fun y => Form.size [y])).le (by decide +kernel)
    have D := Wire.evShort (b := 8 * z.a.2.length + 2) (inferInstance : Ev E z.w z.a.2 _ _ _) le_rfl
    have P := (S.via D fun u w => pieces_made.spec E _ 5 _ _ u w (by omega) (by decide)).as (r' := many (sized (2 ^ 28)) 5)
      fun _ q => many_mono (fun _ _ => sized_le (by omega)) q q.1
    have Z : Ev E z.w (z.a.1.1.zip (pieces (sizesOf z.a.1.1) z.a.2)) (many (Cost.both vector (sized (2 ^ 28))) 5) _ _ := ev_into
    have A := evAllSum (p := One) (fun x => 1 + (42000 * Form.size [x.1] + 1980000000) + 1) Z fun x q =>
      (ev_snd x.ok).comp fun u p => one_made.spec E ⟨_, u, p⟩ (pieces_zip _ q)
    refine (A.test (by rw [← pack_split _ _ (by omega)]; exact (and_iff_right e).symm)).le ?_
    have : ∀ (f : Form) (L : List Bytes), ((f.zip L).map fun x => 1 + (42000 * Form.size [x.1] + 1980000000) + 1).sum ≤
        42000 * f.size + f.length * 1980000002 := fun f => by
      induction f with
      | nil => simp
      | cons y f ih =>
        rintro (_ | ⟨d, L⟩); · simp
        have := ih L; have := Byte.size_append [y] f
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, List.singleton_append] at *; omega
    have := this z.a.1.1 (pieces (sizesOf z.a.1.1) z.a.2); have := F.long
    simp only [show Nat.size 5 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
def heft (L : List (Form × ℕ)) : ℕ := (L.map fun x => x.1.size + x.2).sum
theorem pieces_full {g : X → ℕ} : ∀ {L : List X} {d : Bytes}, d.length = (L.map g).sum →
    (pieces (L.map g) d).flatten = d ∧ ∀ x ∈ L.zip (pieces (L.map g) d), x.2.length = g x.1
  | [], d, e => by simpa [pieces] using e
  | y :: L, d, e => by
    have := pieces_full (g := g) (L := L) (d := d.drop (g y)) (by rw [List.map_cons, List.sum_cons] at e; rw [List.length_drop]; omega)
    simp only [List.map_cons, pieces, List.flatten_cons, this.1, List.take_append_drop, List.zip_cons_cons, List.forall_mem_cons, true_and]
    exact ⟨by rw [List.map_cons, List.sum_cons] at e; rw [List.length_take]; omega, this.2⟩
theorem pieces_sum {g : X → ℕ} : ∀ {L : List X} {p : List Bytes}, List.Forall₂ (fun x y => y.length = g x) L p → p.flatten.length = (L.map g).sum
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, h, pieces_sum t]
theorem cut_eq (L : List (Form × ℕ)) (d : Bytes) : cutBy L d = let p := pieces (L.map fun x => x.1.size + x.2) d
    if d.length = heft L then (if ∀ x ∈ L.zip p, Holds x then some p else none) else none := by
  unfold cutBy; dsimp only
  by_cases e : d.length = heft L
  · rw [if_pos e]; congr 1
    rw [List.forall₂_iff_zip, Byte.length_pieces, List.length_map]; simp [Holds, (pieces_full e).1]
  · rw [if_neg e, if_neg fun q => e ?_]
    rw [← q.1]; exact pieces_sum (q.2.imp fun _ _ g => g.1)
theorem total_made : Made 100 fun c => ∀ E (z : Cost.Held (many (sized (α := ℕ) 27) 516)), Ev E z.w z.a.sum (sized 37) c (2 ^ 16) :=
  ⟨_, fun E z => ((ev_id z.ok).walk (fun d u => sized 37 d.sum u ∧ d.sum ≤ d.length * 2 ^ 26) (ev_num 0 37) (fun _ p => ⟨p, le_rfl⟩)
    (fun d y t e u s p q => by
      have A := Ev.soFar (E := E) (v := z.w) (u := u) q.1; have B := ev_snd (E := E) (v := pair z.w s) p
      have := done_lt e z.ok.1; have := q.2; have : y < 2 ^ 26 := lt_of_size (p.1 ▸ p.2)
      exact (inferInstance : Ev E _ (d.sum + y) _ _ _).as fun _ g => by
        simp only [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton]
        exact ⟨⟨g.1, g.1 ▸ size_le_of_lt (by omega)⟩, by omega⟩) fun _ p => p.1).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cut_made : Made (2 ^ 13) fun c => ∀ E a M (z : Cost.Held (Cost.both (many padded 516) (sized a : Cost.Rep Bytes))), M < 2 ^ 28 →
    (z.a.2.length = heft z.a.1 → z.a.2.length ≤ M) →
    Ev E z.w (cutBy z.a.1 z.a.2) (maybe (many (sized (2 ^ 28)) 516)) c (92100 * M + 4 * a + 5110000000000) := by
  apply Exists.intro; refine ⟨fun E a M z e₁ e₂ => ?_, ?_⟩
  · have S : Ev E z.w (z.a.1.map fun x => x.1.size + x.2) (many (sized 27) 516) _ (2 ^ 22) := ev_into.le (by decide +kernel)
    have T : Ev E z.w (heft z.a.1) _ _ _ := call1 (f := List.sum) (total_made.spec E) S
    rw [cut_eq]; dsimp only
    apply Ev.le
    apply (inferInstance : Ev E z.w (z.a.2.length = heft z.a.1) _ _ _).branch (fun _ => test_zero) (m' := 92100 * M + 5109000000000)
    · intro e
      have := e₂ e
      have D := Wire.evShort (b := 8 * M + 2) (inferInstance : Ev E z.w z.a.2 _ _ _) (by omega)
      have F := (pieces_full e).2
      have B (x) (q : x ∈ z.a.1) : x.1.size + x.2 ≤ 23070724 := by
        obtain ⟨_, u⟩ := held_of_many z.ok.1 x q
        have := u.1.2.size_lt; have := u.2.2; omega
      have P := (S.via D fun u w => pieces_made.spec E _ 516 _ _ u w (by omega) (by decide)).as (r' := many (sized (2 ^ 28)) 516)
        fun _ u => (many_imp u fun y hy _ g => sized_pack.2 ⟨(sized_pack.1 g).1, by
          obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hy
          have ho' : o < z.a.1.length := by simpa [Byte.length_pieces] using ho
          have := F (z.a.1[o], _) (List.mem_iff_getElem.2 ⟨o, by simp; omega, List.getElem_zip⟩)
          have := B _ (List.getElem_mem ho'); dsimp only at *; omega⟩).le u.1
      rw [if_pos e]
      have H : ∀ p : List Bytes, ((z.a.1.zip p).map fun x => 1 + (42480 * (x.1.1.size + x.1.2) + 9900020000) + 1).sum ≤
          42480 * heft z.a.1 + z.a.1.length * 9900020002 := by
        unfold heft
        induction z.a.1 with
        | nil => simp
        | cons y f ih =>
          rintro (_ | ⟨d, L⟩); · simp
          have := ih L
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at *; omega
      have := H (pieces (z.a.1.map fun x => x.1.size + x.2) z.a.2); have := z.ok.1.1
      generalize pieces _ _ = q at *
      refine' (P.keep fun u p => ?a).le ?b
      case a =>
        have : Has _ q u := ⟨p⟩
        have := evAllSum (p := Holds) (fun x => 1 + (42480 * (x.1.1.size + x.1.2) + 9900020000) + 1)
          (inferInstance : Ev E (pair z.w u) (z.a.1.zip q) _ _ _) fun x o => (ev_snd x.ok).comp fun u p => holds_made.spec E ⟨_, u, p⟩ (F _ o)
        exact Ev.want
      case b => simp only [show Nat.size 516 = 10 by decide]; omega
    · intro e; rw [if_neg e]; exact evNone
    · have := wd_le a; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
