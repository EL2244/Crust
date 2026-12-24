import Cost.Proof.Range.SeedPlan
import Cost.Proof.Range.Plain
/-! # Queries under the layer for seeds -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
open Cost.Nilas (lays_id lays_key lays_called reads_reg' reads_entries depth_sub depth_trim text_entries join_entries join_reg wired_of run_asks)
variable {Λ : Lent} {a g n n' k : ℕ} {F : Form} {M N : Reduction} {t u φ ψ : Shape}

/-- On (the code of a label and a seed, the table): the cell, or the call by `c`. -/
def seedRead (k c : Code) : Code := .comp (.ite .snd (.comp .snd .snd) (.comp (.comp c (.pair (.num 1) (.pair (.num 3) .fst))) .fst)) (.pair .id (ap .get .snd (.comp k .fst)))
def seedAnsBy (k ans c : Code) : Code := .ite (.comp .fst .fst) (.comp (seedRead k c) (.pair (.comp .snd .fst) (.comp .fst (.comp .fst .snd))))
  (.comp ans (.pair (.comp .snd .fst) (.comp .snd .snd)))
abbrev seedAns := seedAnsBy .id

/-! ## As circuits -/
theorem reads_rows {c : ℕ} (h : ∀ d, t.reads d ≤ c) : ∀ n d, (entries n t).reads d ≤ (c + 1) * depth n d
  | 0, d => by cases d <;> exact Nat.zero_le _
  | _ + 1, .none => Nat.zero_le _
  | n + 1, .all | n + 1, .part .. => (Nat.succ_le_succ (add_le_add (h _) (reads_rows h n _))).trans (by simp only [depth]; rw [Nat.mul_succ]; omega)
theorem depth_le : ∀ n d, depth n d ≤ n
  | 0, _ => le_rfl | _ + 1, .none => Nat.zero_le _ | n + 1, .all | n + 1, .part .. => Nat.succ_le_succ (depth_le n _)
theorem text_rows : ∀ n, (entries n t).text = n * (t.text + 1) + 1
  | 0 => by simp [entries, Shape.text, Val.size] | n + 1 => by simp only [entries, Shape.text, text_rows n]; ring
theorem join_rows (h : t.join t = t) (h' : ∀ x, Shape.both t x = Shape.node t x) : ∀ n, (entries n t).join (entries n t) = entries n t
  | 0 => join_entries (k := 1) 0
  | n + 1 => by simp only [entries, Shape.join, Shape.left, Shape.right, h, join_rows h h' n, Shape.around]; exact h' _
abbrev blockRows (n n' : ℕ) : Shape := .node (entries n (entries 5 (reg 129))) (entries n' (entries 4 (reg 129)))
abbrev answer (n n' : ℕ) : Shape := .node (blockRows n n') (entries 17 (reg 23))
def span (n n' : ℕ) (d : Need) : ℕ × ℕ × ℕ := (depth n d.fst.fst, depth n' d.fst.snd, depth 17 d.snd)
def wires (m : ℕ × ℕ × ℕ) : ℕ := 662 * m.1 + 530 * m.2.1 + 26 * m.2.2
def Below (m m' : ℕ × ℕ × ℕ) : Prop := m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2
theorem reads_two (d : Need) : (blockRows n n').reads d ≤ 662 * depth n d.fst + 530 * depth n' d.snd + 1 := by
  have a := reads_rows (t := entries 5 (reg 129)) (c := 661) (fun e => by have := reads_entries (k := 129) 5 e; have := depth_le 5 e; omega) n d.fst
  have b := reads_rows (t := entries 4 (reg 129)) (c := 529) (fun e => by have := reads_entries (k := 129) 4 e; have := depth_le 4 e; omega) n' d.snd
  cases d <;> first | exact Nat.zero_le _ | (change (entries n _).reads _ + (entries n' _).reads _ + 1 ≤ _; omega)
theorem reads_answer (d : Need) : (answer n n').reads d ≤ wires (span n n' d) + 2 := by
  have a := reads_two (n := n) (n' := n') d.fst; have b := reads_entries (k := 23) 17 d.snd
  cases d <;> first | exact Nat.zero_le _ | (change (blockRows n n').reads _ + (entries 17 _).reads _ + 1 ≤ _; simp only [wires, span]; omega)
theorem span_sub {d e : Need} (h : d.Sub e) : Below (span n n' d) (span n n' e) := ⟨depth_sub h.parts.1.parts.1, depth_sub h.parts.1.parts.2, depth_sub h.parts.2⟩
theorem streams_mono {m m'} (h : Below m m') : streams m ≤ streams m' :=
  add_le_add (add_le_add (blocks'_mono h.1) (blocks'_mono h.2.1)) (blocks_mono h.2.2)
/-- The units of the call. -/
def calling (g : ℕ) (m : ℕ × ℕ × ℕ) : ℕ := g * max 1 (streams m) + 2 ^ 15 * blocks m.2.2 + wires m + 1200
theorem read_lays {c kc : Code} {fields x₀ y₀ : Shape} {mk nk : ℕ} (hn : n ≤ 1280) (hn' : n' ≤ 1536) (h0 : 0 < n) (T : Val)
    (hk : Lays Λ a g kc fields (.node x₀ y₀) mk (fun _ => nk) fun _ => .all) (hw : (Shape.node x₀ y₀).size ≤ keyBits) (ht : (Shape.node x₀ y₀).text ≤ 100) (fr : Lays Λ a g (.comp c (.pair (.num 1) (.pair (.num 3) .fst)))
    (.node fields (.table T (.cell 0 (known (num 1)) (answer n n')))) (answer n n') 40 (fun d => calling g (span n n' d)) fun _ => .all) :
    ∃ u, Lays Λ a g (seedRead kc c) (.node fields (.table T (.cell 0 (known (num 1)) (answer n n')))) u (118000 + mk) (fun d => ((Shape.node x₀ y₀).whole + 10 + wires (span n n' d) + 2 * a) * a + nk +
      g * max 1 (streams (span n n' d)) + 2 ^ 15 * blocks (span n n' d).2.2 + 2 * wires (span n n' d) + 2000) fun _ => .all := by
  let p := Shape.cell 0 (known (num 1)) (answer n n')
  let t := Shape.node fields (.table T p); let u := Shape.cell 0 (blockRows n n') (entries 17 (reg 23))
  have inner : Lays Λ a g .snd p u 1 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 0) (k := fun d => (0, .part 1 .none d)) (by simp [lay, u, p, Shape.part, Shape.right, Shape.orNum, Shape.width, Shape.left]) le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := t)).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := Λ) (a := a) (g := g) (x := t) (y := p)).comp (N := fun _ => 0) (M := fun _ => .part 1 .all .none) fr
    fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : u.join (answer n n') = u := by
    have j₁ := join_rows (t := entries 5 (reg 129)) (join_entries 5) (fun _ => rfl) n; have j₂ := join_rows (t := entries 4 (reg 129)) (join_entries 4) (fun _ => rfl) n'
    simp only [u, Shape.join, Shape.width, Shape.left, Shape.right, Shape.around, join_entries, j₁, j₂]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  have tr (d : Need) : Below (span n n' (u.trim d)) (span n n' d) := by
    have a₁ := depth_trim (entries 5 (reg 129)) n d.fst.fst; have a₂ := depth_trim (entries 4 (reg 129)) n' d.fst.snd; have a₃ := depth_trim (reg 23) 17 d.snd
    have b : depth n ((blockRows n n').trim d.fst).fst ≤ depth n d.fst.fst ∧ depth n' ((blockRows n n').trim d.fst).snd ≤ depth n' d.fst.snd := by
      generalize d.fst = e at *
      cases e <;> first | exact ⟨le_rfl, le_rfl⟩ | exact ⟨a₁, a₂⟩
    cases d <;> first | exact ⟨le_rfl, le_rfl, le_rfl⟩ | exact ⟨b.1, b.2, a₃⟩
  have rd (d : Need) : u.reads d ≤ wires (span n n' d) + 3 := by
    have := reads_cell 0 (blockRows n n') (entries 17 (reg 23)) d
    have := reads_two (n := n) (n' := n') d.fst; have := reads_entries (k := 23) 17 d.snd
    have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
    simp only [u, wires, span]; omega
  have pick := h.mono (m' := 117600) (n' := fun d => calling g (span n n' d) + 4 + wires (span n n' d)) (K' := fun d => .part 1 .all (.part 1 .none (u.trim d)))
    (by
      have a₁ := text_rows (t := entries 5 (reg 129)) n; have a₂ := text_rows (t := entries 4 (reg 129)) n'
      rw [show (entries 5 (reg 129)).text = 21 by decide +kernel] at a₁; rw [show (entries 4 (reg 129)).text = 17 by decide +kernel] at a₂
      simp only [u, Shape.text, a₁, a₂, text_entries (show 23 < 2 ^ 64 by decide)]; omega) (fun d => by
      have := rd d; have s := tr d; have := blocks_mono s.2.2; have := s.1; have := s.2.1; have := s.2.2
      have := Nat.mul_le_mul_left g (max_le_max (le_refl 1) (streams_mono s))
      simp only [calling, wires] at *; omega) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩ (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  have look := ((lays_snd (L := Λ) (a := a) (g := g) (x := fields) (y := .table T p)).pair (lays_free lays_fst hk)).comp (N := fun _ => nk) (M := fun _ => .all) (lays_key hw)
    fun _ _ _ => ⟨by omega, trivial⟩
  refine ⟨u, ((lays_id.pair look).comp (M := fun _ => .all) (N := fun d => ((Shape.node x₀ y₀).whole + 10 + wires (span n n' d) + 2 * a) * a + nk) pick fun d e h => ⟨?_, Need.sub_all _⟩).mono
    (by omega) (fun d => by simp only [calling]; omega) fun _ => trivial⟩
  have s := span_sub (n := n) (n' := n') (show e.snd.snd.Sub (u.trim d) from h.parts.2.parts.2); have s' := tr d
  have := reads_cell 0 (known (num 1)) (answer n n') e.snd; have := reads_answer (n := n) (n' := n') e.snd.snd
  have : e.snd.cut (0 + 1) ≤ 1 := (Need.sub_all _).cut
  change 0 + (((Shape.node x₀ y₀).whole + p.reads e.snd + 2 * a) * a + nk) ≤ _
  obtain ⟨_, _, _⟩ := s; obtain ⟨_, _, _⟩ := s'
  rw [Nat.zero_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right a (by simp only [p, wires, reads_known] at *; omega)) _
abbrev asking : Shape := .node (known (num 1)) (.node (known (num 3)) fields)
theorem ask_lays (t : Shape) : Lays drawLent a g (.comp .ask (.pair (.num 1) (.pair (.num 3) .fst))) (.node fields t) (answer 1280 1536) 40
    (fun d => calling g (span 1280 1536 d)) fun _ => .all :=
  (lays_free ((lays_num (k := 1)).pair ((lays_num (k := 3)).pair lays_fst)) (lays_ask (t := asking) rfl)).mono (by omega) (fun d => by
    have := reads_answer (n := 1280) (n' := 1536) d
    change asking.whole + ((answer 1280 1536).reads d + 2 ^ 15 * blocks (span 1280 1536 d).2.2) + g * ((asking.size - 1) / 1088 + max 1 (streams (span 1280 1536 d))) ≤ _
    have : asking.whole ≤ 700 := by decide +kernel
    rw [show (asking.size - 1) / 1088 = 0 by decide +kernel, Nat.zero_add]; unfold calling; omega) fun _ => trivial
theorem tag_lays (t : Shape) : Lays (tagged drawLent) a g (.comp (.comp .ask (.pair (.num 0) .id)) (.pair (.num 1) (.pair (.num 3) .fst))) (.node fields t) (answer 1280 1536) 40
    (fun d => calling g (span 1280 1536 d)) fun _ => .all :=
  (lays_free ((lays_num (k := 1)).pair ((lays_num (k := 3)).pair lays_fst)) (lays_free ((lays_num (k := 0)).pair lays_id)
      (lays_ask (t := .node (known (num 0)) asking) (if_pos rfl)))).mono (by omega) (fun d => by
    have := reads_answer (n := 1280) (n' := 1536) d
    change (Shape.node (known (num 0)) asking).whole + ((answer 1280 1536).reads d + 2 ^ 15 * blocks (span 1280 1536 d).2.2) +
      g * (((Shape.node (known (num 0)) asking).size - 1) / 1088 + max 1 (streams (span 1280 1536 d))) ≤ _
    have : (Shape.node (known (num 0)) asking).whole ≤ 700 := by decide +kernel
    rw [show ((Shape.node (known (num 0)) asking).size - 1) / 1088 = 0 by decide +kernel, Nat.zero_add]
    unfold calling; omega) fun _ => trivial
variable {ans c : Code} {s : Val}
theorem wired_draw (e : M.ans = seedAns ans c) (hs : ((atop φ).fill s).Holds s) (fr : ∀ t, Lays Λ a g (.comp c (.pair (.num 1) (.pair (.num 3) .fst)))
    (.node fields t) (answer 1280 1536) 40 (fun d => calling g (span 1280 1536 d)) fun _ => .all) :
    Wired Λ a g M (atop φ) commitQuery (fun d => drawUnits a g (reach d)) s := by
  obtain ⟨u, r⟩ := read_lays (x₀ := label) (y₀ := entries 17 (reg 23)) le_rfl le_rfl (by decide) s.fst.fst (lays_id.mono le_rfl (fun _ => le_rfl) fun _ => Need.sub_all _) (by decide +kernel) (by decide +kernel) (fr _)
  have x := lays_free ((lays_free (lays_fst (L := Λ) (a := a) (g := g) (x := .node (known (num 1)) fields) (y := (atop φ).fill s)) lays_snd).pair
    (lays_free (lays_free lays_snd lays_fst) lays_fst)) r
  exact wired_of hs e (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) x) fun d => by
    have := Nat.mul_le_mul_right a (show (Shape.node label (entries 17 (reg 23))).whole + 10 + wires (span 1280 1536 d) + 2 * a ≤ 1230 + wires (span 1280 1536 d) + 2 * a by
      rw [show (Shape.node label (entries 17 (reg 23))).whole = 616 by decide +kernel]; omega)
    change _ ≤ drawUnits a g (span 1280 1536 d); simp only [drawUnits, wires] at *; omega
/-- A query of the base game (`lean/RangeKeys/Statement/Game.lean`) goes to the routine below. -/
theorem wired_base {m : Need → ℕ} {x y : Shape} {v w : Val} {kc : Code} (e : M.ans = seedAnsBy kc N.ans c) (hs : ((atop φ).fill (pair v w)).Holds (pair v w))
    (h : Wired Λ a g N φ (.node x y) m w) : Wired Λ a g M (atop φ) (.node (known (num 0)) (.node x y)) (fun d => m d + 16) (pair v w) := by
  obtain ⟨-, z, h1, h2⟩ := h
  have r : Lays Λ a g N.ans _ z.out z.pre (fun d => (z.back d).1) fun _ => .all := ⟨z, h1, rfl, le_rfl, fun d => ⟨le_rfl, Need.sub_all _⟩⟩
  have b := lays_free ((lays_free (lays_fst (L := Λ) (a := a) (g := g) (x := .node (known (num 0)) (.node x y)) (y := (atop φ).fill (pair v w))) lays_snd).pair
    (lays_free lays_snd lays_snd)) r
  exact wired_of hs e ((lays_free lays_fst lays_fst).zero b) fun d => by have := h2 d; beta_reduce at *; omega
theorem holds_atop {r} {G : Setting} {K} {u : Full.Shown G (dealing G r k)} {t rest w : Val} (h : seeds K u t) (h' : (φ.fill w).Holds w) :
    ((atop φ).fill (pair (pair t rest) w)).Holds (pair (pair t rest) w) := ⟨⟨⟨rfl, h.2⟩, rfl⟩, h'⟩
theorem passes_of {E} {tag : Shape → Shape} {v w : Val} (e : M.ans = seedAns N.ans c) (hs : ((atop (known (num 0))).fill (pair v w)).Holds (pair v w))
    (h : Range.Passes g E N tag w) : Passes g E M tag (pair v w) := fun j hj => ⟨fun x => by
    obtain ⟨y, m, a₁, a₂, a₃⟩ := (h j hj).1 x
    refine ⟨y, 3 + (7 + m + 1) + 1, a₁, by omega, ?_⟩
    rw [e, seedAns, seedAnsBy, run]
    change Prog.bind (if num 0 = num 0 then Prog.bind (run E N.ans (pair (pair (num j) x) w)) _ else _) _ = _
    rw [if_pos rfl, a₃]; rfl, fun Λ a t x hx => by
    obtain ⟨p, z, h1, h2⟩ := wired_base e hs ((h j hj).2 Λ a t x hx)
    exact ⟨p, z, h1, fun d => (h2 d).trans (by beta_reduce; omega)⟩⟩
theorem kept_seeds {E : Library} {G : Setting} {X : Full.Dealing G} {v w : Val} (e : M.ans = seedAns tableAns c) (l : Laid G w)
    (hs : ((atop (tables G.b)).fill (pair v w)).Holds (pair v w)) :
    KeptTable E g M (atop (tables G.b)) (.comp .fst (.comp .fst .snd)) (fun y => code (.base (.hash y) : Full.Move G X)) (pair v w) := by
  obtain ⟨tbl, rest, u, rest', h, n, T, rfl, h₁, -⟩ := l
  exact kept_table h₁ hs rfl (fun _ => ⟨_, (lays_free (lays_free lays_snd lays_fst) lays_fst).mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) fun f x => by
    rw [e, seedAns, seedAnsBy, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code x)) (pair (pair tbl rest) (pair (pair u rest') h))) rfl,
      tableAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code x)) (pair tbl rest)) rfl]
    exact value_comp (c := overlayCode) rfl
theorem plain_seeds {m} {j : ℕ} [Cost.Plain m ans j] [Cost.Plain m (.comp c (.pair (.num 1) (.pair (.num 3) .fst))) 1] (h : 1 ≤ j) : Cost.Plain m (seedAns ans c) j :=
  Plain.mono (by unfold seedAns seedAnsBy seedRead; infer_instance) (by simp [h])

/-! ## As programs -/
theorem size_blocks (x : Blocks × (Fin 17 → Fq)) : (code x).size ≤ 1650000 := by
  have one (y : Fin 16 → Fin 256) : (code y).size ≤ 130 := Small.out y
  have a := Nilas.size_fn (f := x.1.1) (b := 656) fun _ => Nilas.size_fn fun _ => one _
  have b := Nilas.size_fn (f := x.1.2) (b := 525) fun _ => Nilas.size_fn fun _ => one _
  have := op_size x.2
  change (code x.1.1).size + (code x.1.2).size + 1 + (code x.2).size + 1 ≤ _; omega
theorem seed_ex {Q : Type} {R : Q → Type} {J : Port Q R} {G : Setting} {r} {u : Full.Shown G (dealing G r k)} {t rest w : Val} {K : Keying G} {j : ℕ} (h : seeds K u t) (hj : ∀ y, Ev lib (code y) () (fun _ w => w = K.key y) K.c j) (e : Label G) (σ : Fin 17 → Fq)
    {p : Prog Q R (Blocks × (Fin 17 → Fq))} {m : ℕ} (hc : Ex lib 0 J (pair (num 1) (code (3, e, σ))) p asCode c m) :
    Ex lib 0 J (pair (code (.draw e σ : Full.Move G (dealing G r k))) (pair (pair t rest) w)) ((seedAt u (e, σ)).elim p pure) (sized (2 ^ 21)) (seedAnsBy K.c ans c) (m + j + 2200) := by
  let v := pair (code (e, σ)) t
  have sz := K.small (e, σ)
  obtain ⟨_, i, r₀, rfl, hi⟩ := (hj (e, σ)).out
  have got : run lib (.pair .id (ap .get .snd (.comp K.c .fst))) v = pure (pair v (code (seedAt u (e, σ))), 1 + (1 + (1 + i + 1) + 1 + 2 * (K.key (e, σ)).size + 1) + 1) := by
    rw [← h.1 (e, σ)]; simp only [ap, run, v, Val.fst, Val.snd, LawfulMonad.pure_bind, r₀]; rfl
  have rd : Ex lib 0 J v ((seedAt u (e, σ)).elim p pure) asCode (seedRead K.c c) (m + j + 2100) := by
    cases x : seedAt u (e, σ) with
    | none =>
      rw [x] at got
      exact ((ex_zero (k := 1) rfl ((hc.after (c' := .pair (.num 1) (.pair (.num 3) .fst)) (k := 2 + (Nat.size 3 + 1 + 1 + 1) + 1) rfl).after (c' := .fst) (k := 1) rfl)).after got).mono
        (fun _ _ => id) (by rw [show Nat.size 3 = 2 by decide]; omega)
    | some y =>
      rw [x] at got
      exact ((ex_pos (w := code (some y)) (k := 1) rfl nofun (Ex.pure (h := (⟨_, 3, rfl, rfl, le_rfl⟩ : Ev lib (pair v (code (some y))) y asCode _ 3)))).after got).mono
        (fun _ _ => id) (by omega)
  exact (ex_pos (w := num 1) (k := 3) rfl (by simp) (rd.after (k := 9) rfl)).mono (fun y z p => ⟨p, by rw [show z = code y from p]; exact (size_blocks y).trans (by decide)⟩) (by omega)
end Cost.Range.Seeds
