import Cost.Proof.Flurry.Kept
/-! # The simulator's acts, redrawn and served, and its reads -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Acted
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of sized_num nums nums_zero ev_load ev_store ev_get ev_update ev_code ev_left ev_and ev_not ev_same loadNums storeNums field_made ex_two)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure code_pair code_some sized_of_code code_of_sized rotMod size_nat dig_size writes_mono table_after)
open Cost.Nilas.Core (ev_ite ev_in ev_eq code_fst code_snd code_maybe)
open Cost.Short (ev_both)
open Circuit Shape
open _root_.Flurry.Sampled (redraw_bind)
open Cost.Nilas (askSide)
variable {F : Form} {G : Setting} {α β υ Z : Type} {V : Z → Type} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' k g : ℕ}
  {w : (x : Z ⊕ Own G) → υ → Prog (Bytes ⊕ Own G) (Plain G) (Over G V x × υ)} {K : Kept G} {u : υ}

abbrev JP (G : Setting) (g : ℕ) := wire (Plain G) g (long g)
/-- A run of an act, with the samplers and over the host `w`. -/
def sv (w : (x : Z ⊕ Own G) → υ → Prog (Bytes ⊕ Own G) (Plain G) (Over G V x × υ)) (p : Prog _ (Over G V) (α × Kept G)) (u : υ) :
    Prog _ (Plain G) (α × Kept G × υ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (redraw drawer p).serve w u
/-- The program leaves the host's state as it is, and is `p'` below. -/
def Fixes (w : (x : Z ⊕ Own G) → υ → Prog (Bytes ⊕ Own G) (Plain G) (Over G V x × υ)) (p : Prog _ (Over G V) α) (p' : Prog _ (Plain G) α) : Prop :=
  ∀ u, (redraw drawer p).serve w u = (·, u) <$> p'
theorem Fixes.pure (a : α) : Fixes w (pure a) (pure a) := fun _ => rfl
theorem Fixes.sample (χ : PMF α) : Fixes w (sample χ) (sample (drawer _ χ)) := fun _ => rfl
theorem Fixes.unif [Finite α] (χ : PMF α) : Fixes w (Common.sample χ) (Common.sample χ) := fun u => (Fixes.sample χ u).trans (by rw [drawer_finite])
theorem Fixes.bind {p p'} {f : α → Prog _ (Over G V) β} {f'} (h : Fixes w p p') (h' : ∀ a, Fixes w (f a) (f' a)) : Fixes w (p >>= f) (p' >>= f') := fun u => by
  rw [redraw_bind, serve_bind', h, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun a => h' a u)
theorem Fixes.ite {p q : Prog _ (Over G V) α} {p' q'} (e : Prop) [Decidable e] (h : Fixes w p p') (h' : Fixes w q q') :
    Fixes w (if e then p else q) (if e then p' else q') := by split_ifs <;> assumption
/-- In the state `K` the act refuses nothing, changes nothing, and is `p'` below. -/
def Looks (w : (x : Z ⊕ Own G) → υ → Prog (Bytes ⊕ Own G) (Plain G) (Over G V x × υ)) (K : Kept G) (a : Act (Kept G) (Over G V) α) (p' : Prog _ (Plain G) α) : Prop :=
  ∃ p, a.run K = (fun x => (some x, K)) <$> p ∧ Fixes w p p'
theorem Looks.up {p : Prog _ (Over G V) α} {p'} (h : Fixes w p p') : Looks w K (up p) p' := ⟨p, rfl, h⟩
theorem Looks.pure (a : α) : Looks w K (pure a) (pure a) := ⟨Pure.pure a, rfl, .pure a⟩
theorem Looks.bind {a : Act (Kept G) (Over G V) α} {p'} {f : α → Act (Kept G) (Over G V) β} {f'} (h : Looks w K a p') (h' : ∀ x, Looks w K (f x) (f' x)) :
    Looks w K (a >>= f) (p' >>= f') := by
  obtain ⟨p, e, h⟩ := h; choose q e' h' using h'
  exact ⟨p >>= q, by rw [act_run_bind, e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext e'), h.bind h'⟩
theorem Looks.map {a : Act (Kept G) (Over G V) α} {p'} (h : Looks w K a p') (f : α → β) : Looks w K (f <$> a) (f <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Looks.ite {a a' : Act (Kept G) (Over G V) α} {p q} (e : Prop) [Decidable e] (h : Looks w K a p) (h' : Looks w K a' q) :
    Looks w K (if e then a else a') (if e then p else q) := by split_ifs <;> assumption
theorem Looks.each : ∀ {n : ℕ} {f : Fin n → Act (Kept G) (Over G V) α} {f'}, (∀ i, Looks w K (f i) (f' i)) → Looks w K (each n f) (each n f')
  | 0, _, _, _ => .pure _
  | _ + 1, _, _, h => (h 0).bind fun _ => (Looks.each fun i => h i.succ).bind fun _ => .pure _
theorem Looks.get {f : Kept G → Act (Kept G) (Over G V) α} {p} (h : Looks w K (f K) p) : Looks w K (get >>= f) p :=
  let ⟨q, e, h⟩ := h; ⟨q, (act_run_bind K _ _).trans e, h⟩
section
variable {J : Port (Bytes ⊕ Own G) (Plain G)} {r : Rep α} {r' : Rep (Option β × Kept G × υ)}
theorem ex_looks {a : Act (Kept G) (Over G V) α} {p'} {f : α → Act (Kept G) (Over G V) β} (l : Looks w K a p') (h : Ex lib 0 J v p' r c m)
    (h' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sv w ((f z.a).run K) u) r' c' m') :
    Ex lib 0 J v (sv w ((a >>= f).run K) u) r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  obtain ⟨p, e, l⟩ := l
  have : sv w ((a >>= f).run K) u = p' >>= fun x => sv w ((f x).run K) u := by
    rw [act_run_bind, e, bind_map_left, sv, redraw_bind, serve_bind', l, bind_map_left, _root_.map_bind]; rfl
  exact this ▸ ex_then h h'
theorem ex_last {a : Act (Kept G) (Over G V) β} {p'} {r : Rep β} (l : Looks w K a p') (h : Ex lib 0 J v p' r c m)
    (h' : ∀ z : Held r, Ev lib (pair v z.w) (some z.a, K, u) r' c' m') : Ex lib 0 J v (sv w (a.run K) u) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  (show a >>= pure = a from bind_pure a) ▸ ex_looks l h fun z => ex_pure (h' z)
theorem ex_get {f : Kept G → Act (Kept G) (Over G V) β} (h : Ex lib 0 J v (sv w ((f K).run K) u) r' c m) : Ex lib 0 J v (sv w ((get >>= f).run K) u) r' c m := by
  rw [act_run_bind]; exact h
/-- A change of the state, computed once. -/
theorem ex_modify {f : PUnit → Act (Kept G) (Over G V) β} {d : Kept G → Kept G} {S : Rep (Kept G × υ)} (h : Ev lib v (d K, u) S c m)
    (h' : ∀ y, S (d K, u) y → Ex lib 0 J (pair v y) (sv w ((f ⟨⟩).run (d K)) u) r' c' m') :
    Ex lib 0 J v (sv w ((modify d >>= f).run K) u) r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  rw [act_run_bind]
  obtain ⟨y, j, e, p, l⟩ := h.out
  exact ((h' y p).after (c' := .pair .id c) (k := 1 + j + 1) (by rw [run, e]; rfl)).mono (fun _ _ => id) (by omega)
theorem ex_test {f : Unit → Act (Kept G) (Over G V) β} {p : Prop} (h : Ev lib v p (sized k) c m) (h' : p → Ex lib 0 J v (sv w ((f ()).run K) u) r' c' m')
    (h'' : Ev lib v (none, K, u) r' c'' m'') : Ex lib 0 J v (sv w ((test p >>= f).run K) u) r' (.ite c c' c'') (m + m' + m'' + 1) := by
  have : sv w ((test p >>= f).run K) u = if p then sv w ((f ()).run K) u else pure (none, K, u) := by rw [act_run_bind, test_run, pure_bind]; split_ifs <;> rfl
  exact this ▸ (ex_if h h' fun _ => ex_pure h'').mono (fun _ _ => id) (by omega)
theorem ex_need {f : α → Act (Kept G) (Over G V) β} {o : Option α} (h : Ev lib v o (maybe r) c m) (h' : Ev lib v (none, K, u) r' c' m')
    (h'' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sv w ((f z.a).run K) u) r' c'' m'') :
    Ex lib 0 J v (sv w ((need o >>= f).run K) u) r' (orElse c c'' c') (m + m' + m'' + 11) := by
  have (o : Option α) : sv w ((need o >>= f).run K) u = o.elim (pure (none, K, u)) fun x => sv w ((f x).run K) u := by rw [act_run_bind]; cases o <;> rfl
  exact this o ▸ (ex_opt (fun o => o.elim (pure (none, K, u)) fun x => sv w ((f x).run K) u) h (fun _ => ex_pure h') fun z _ => h'' z).mono (fun _ _ => id) (by omega)
theorem ex_act {p : Kept G → Prog _ (Over G V) (α × Kept G)} {f : α → Act (Kept G) (Over G V) β} {r : Rep (α × Kept G × υ)} (h : Ex lib 0 J v (sv w (p K) u) r c m)
    (h' : ∀ z : Held r, Ex lib 0 J (pair v z.w) (sv w ((f z.a.1).run z.a.2.1) z.a.2.2) r' c' m') :
    Ex lib 0 J v (sv w ((act p >>= f).run K) u) r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  have : sv w ((act p >>= f).run K) u = sv w (p K) u >>= fun x => sv w ((f x.1).run x.2.1) x.2.2 := by
    rw [act_run_bind, act_act_run, bind_map_left, sv, redraw_bind, serve_bind', sv, bind_map_left, _root_.map_bind]; rfl
  exact this ▸ ex_then h h'
theorem ex_either {a a' : Act (Kept G) (Over G V) β} {p : Prop} {_ : Decidable p} (h : Ev lib v p (sized k) c m) (h' : p → Ex lib 0 J v (sv w (a.run K) u) r' c' m')
    (h'' : ¬ p → Ex lib 0 J v (sv w (a'.run K) u) r' c'' m'') : Ex lib 0 J v (sv w ((if p then a else a').run K) u) r' (.ite c c' c'') (m + m' + m'' + 1) := by
  have : sv w ((if p then a else a').run K) u = if p then sv w (a.run K) u else sv w (a'.run K) u := by split_ifs <;> rfl
  exact this ▸ (ex_if h h' h'').mono (fun _ _ => id) (by omega)
end
/-- A value that is computed once and kept beside the input. -/
theorem ex_with {Q : Type} {R : Q → Type} {J : Port Q R} {x : α} {r : Rep α} {p : Prog Q R β} {r' : Rep β} (h : Ev lib v x r c m)
    (h' : ∀ y, r x y → Ex lib 0 J (pair v y) p r' c' m') : Ex lib 0 J v p r' (.comp c' (.pair .id c)) (m + m' + 3) := by
  obtain ⟨y, j, e, p, l⟩ := h.out
  exact ((h' y p).after (c' := .pair .id c) (k := 1 + j + 1) (by rw [run, e]; rfl)).mono (fun _ _ => id) (by omega)
theorem ev_some [Data α] {x : α} {s : β} {S : Rep β} {b : ℕ} (h : Ev E v x (sized k) c m) (h' : Ev E v s S c' m') (hb : k + 3 ≤ b := by decide) :
    Ev E v (some x, s) (res b S) (.pair (.pair (.num 1) c) c') (m + m' + 4) :=
  (ev_both ((code_some (code_of_sized h)).as (r' := sized b) fun _ p => by
    obtain ⟨_, _, -, q, -⟩ := h.out
    exact ⟨p, p ▸ (size_tag (by decide) (q.1 ▸ q.2)).trans hb⟩) h').le (by omega)
theorem ev_none [Data α] {s : β} {S : Rep β} {b : ℕ} (h' : Ev E v s S c' m') (hb : 1 ≤ b := by decide) :
    Ev E v ((none : Option α), s) (res b S) (.pair (.num 0) c') (m' + 2) := (ev_both (rd (.num 0) 1 ⟨rfl, hb⟩) h').le (by omega)

/-! ## Calls of the simulator's own oracles -/
abbrev mine' (x : Own G) : Prog (Bytes ⊕ Own G) (Plain G) x.Ans := own (V := fun _ : Bytes => Out) x
theorem ex_own {z : Own G} (h : Ev lib v z (sized k) c m) : Ex lib 0 (JP G g) v (mine' z) asCode (.comp askSide c) (m + hashFee g k) :=
  (Ex.from (n' := hashFee g k - 1) h fun y p => by
    obtain rfl : y = code z := p.1
    exact (own_ex (g := g) z).mono (r₁ := asCode) (fun _ _ u => u.1) (n' := hashFee g k - 1) (by
      have := p.2; have := toll_mono g (show (code z).size + 3 ≤ k + 2 ^ 10 by omega); have := long_le (g := g) (pair (num 1) (code z)); unfold hashFee; omega)).mono
    (fun _ _ => id) (by unfold hashFee; omega)
theorem code_inj_iff [Data α] [Faithful α] {x y : α} : code x = code y ↔ x = y := ⟨code_inj, congrArg _⟩
theorem ev_tag [Data α] [Data β] {x : α} {y : β} (t : ℕ) (h : Ev E v x (sized k) c m) (e : code y = code (t, x)) (ht : t < 8 := by decide) :
    Ev E v y (sized (k + 5)) (.pair (.num t) c) (m + 5) := by
  have s : t.size ≤ 3 := Nat.size_le.2 ht
  exact (h.tag (r' := sized (k + 5)) t fun u p => ⟨by rw [p.1, e]; rfl, by have := p.2; change t.size + 1 + u.size + 1 ≤ _; omega⟩).le (by omega)
theorem ev_two [Data α] [Data β] {x : α} {y : β} {k' : ℕ} (h : Ev E v x (sized k) c m) (h' : Ev E v y (sized k') c' m') :
    Ev E v (x, y) (sized (k + k' + 1)) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p.1, p'.1]; rfl, by have := p.2; have := p'.2; rw [e]; change _ + _ + 1 ≤ _; omega⟩
def pairBy (M : Mem G) (i j : Party G) (x : Paired G) : Prog _ (Plain G) x.Ans :=
  if j ∈ G.C then mine' (.g (.pair (M.named i j) x)) else mine' (.hidden (min i j) (max i j) x)
variable [hF : Fine F]
theorem few : F.N ≤ 128 := hF.out.2.2.1
instance (priority := 1100) : Sized (.num F.G.N) 9 := Range.sized_num' (few.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.N) 9 := Range.sized_num' (few.trans_lt (by decide))
theorem party_size (i : Party F.G) : (code i).size ≤ 8 := size_member few i
theorem ev_corrupt {j : Party F.G} (h : Ev E v j (sized k) c m) : Ev E v (j ∈ F.G.C) (sized 2) (ap .get (fixedSet_made F.N few F.C).code c) (m + 2 * k + 10510) :=
  (ev_get (f := fun j => j ∈ F.C) (r := sized 2) (m := 10500) ⟨((fixedSet_made F.N few F.C).spec E v).out⟩ h).le (by omega)
omit hF in
theorem ev_least {i j : Party F.G} (h : Ev E v i (sized 8) c m) (h' : Ev E v j (sized 8) c' m') :
    Ev E v (min i j) (sized 8) (.ite (.ite (ap .sub c c') (.num 0) (.num 1)) c c') (2 * m + 2 * m' + 30) :=
  ((ev_ite ((Range.ev_le (x := i.val) (y := j.val) ⟨h.out⟩ ⟨h'.out⟩).test Fin.le_def.symm) (fun _ => h) fun _ => h').as fun _ p => by rwa [min_def]).le (by omega)
omit hF in
theorem ev_most {i j : Party F.G} (h : Ev E v i (sized 8) c m) (h' : Ev E v j (sized 8) c' m') :
    Ev E v (max i j) (sized 8) (.ite (.ite (ap .sub c c') (.num 0) (.num 1)) c' c) (2 * m + 2 * m' + 30) :=
  ((ev_ite ((Range.ev_le (x := i.val) (y := j.val) ⟨h.out⟩ ⟨h'.out⟩).test Fin.le_def.symm) (fun _ => h') fun _ => h).as fun _ p => by rwa [max_def]).le (by omega)
theorem key_zero : (code (0 : PairKey)).size ≤ 258 := Small.out _
/-- On (the public states, i, j, the code of x). -/
theorem pairMade : Made 1400 fun c => ∀ g W n (M : Mem F.G) u i j (x : Paired F.G) k, memory W n M u → (code x).size ≤ k →
    Ex lib 0 (JP F.G g) (pair u (pair (code i) (pair (code j) (code x)))) (pairBy M i j x) asCode c (hashFee g (k + 300) + 14000) := by
  have : Sized (quote (code (0 : PairKey))) 258 := ⟨(size_quote _).trans_le key_zero⟩
  apply Exists.intro
  refine ⟨fun g W n M u i j x k h hx => ?_, ?_⟩
  · let v := pair u (pair (code i) (pair (code j) (code x)))
    have I : Ev lib v i (sized 8) (.comp .fst .snd) 3 := rd _ 3 ⟨rfl, party_size i⟩
    have J : Ev lib v j (sized 8) (.comp .fst (.comp .snd .snd)) 5 := rd _ 5 ⟨rfl, party_size j⟩
    have X : Ev lib v x (sized k) (.comp .snd (.comp .snd .snd)) 5 := rd _ 5 ⟨rfl, hx⟩
    have row := ev_get (ev_nth 4 (rd (x := M) (r := memory W n) .fst 1 h) fun _ p => p.named) I
    have key : Ev lib v (M.named i j) (sized 258) _ _ := row.keep fun y p => Ev.branch (p := y ≠ num 0) (t := ()) (rt := fun _ w => w = y) (c := .snd) (m := 1) (m' := 2000) (m'' := 258)
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => by simp [e])
      (fun e => (sized_of_code (Range.ev_nth few (rd (x := M.named i) (r := asCode) .snd 1 (p.resolve_left fun g => e g.1)) (ev_left J y)) (Small.out _)).le (by decide))
      fun e => ⟨_, _, run_quote lib _ (code (0 : PairKey)), ⟨by
        rcases p with p | p
        · rw [p.2]; rfl
        · obtain ⟨N, hN⟩ : ∃ N, F.G.N = N + 1 := ⟨F.N - 1, by have := i.isLt; change F.N = _; change _ < F.N at this; omega⟩
          have : List.ofFn (M.named i) = [] := by
            cases e' : List.ofFn (M.named i) with
            | nil => rfl
            | cons => rw [show code (M.named i) = code (List.ofFn (M.named i)) from rfl, e', not_not.1 e] at p; cases p
          simp [hN] at this, key_zero⟩, key_zero⟩
    have lo := ev_least I J; have hi := ev_most I J
    have m₁ := toll_mono g (show k + 258 + 1 + 5 + 5 + 2 ^ 10 ≤ k + 300 + 2 ^ 10 by omega)
    have m₂ := toll_mono g (show k + (8 + 8 + 1) + 1 + 5 + 5 + 2 ^ 10 ≤ k + 300 + 2 ^ 10 by omega)
    exact (ex_if (ev_corrupt J) (fun _ => ex_own (z := .g (.pair (M.named i j) x)) (ev_tag 1 (ev_tag (y := GIn.pair (M.named i j) x) 5 (ev_two X key) rfl) rfl))
      fun _ => ex_own (z := .hidden (min i j) (max i j) x) (ev_tag 3 (ev_tag (y := (5, x, min i j, max i j)) 5 (ev_two X (ev_two lo hi)) rfl) rfl)).mono (fun _ _ => id)
      (by unfold hashFee; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_pair {W n : ℕ} {M : Mem F.G} {i j} {x : Paired F.G} {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ} (h₁ : Ev lib v M (memory W n) c₁ m₁) (h₂ : Ev lib v i (sized 8) c₂ m₂)
    (h₃ : Ev lib v j (sized 8) c₃ m₃) (h₄ : Ev lib v x (sized k) c₄ m₄) : Ex lib 0 (JP F.G g) v (pairBy M i j x) asCode
      (.comp (pairMade (F := F)).code (.pair c₁ (.pair c₂ (.pair c₃ c₄)))) (m₁ + m₂ + m₃ + m₄ + hashFee g (k + 300) + 14010) :=
  (Ex.from (h₁.two (h₂.two (h₃.two h₄))) fun _ ⟨_, _, e, p, _, _, e', q, _, _, e'', r, s⟩ => by
    rw [e, e', e'', q.1, r.1, s.1]; exact pairMade.spec g W n M _ i j x k p (s.1 ▸ s.2)).mono (fun _ _ => id) (by omega)
omit hF in
theorem looks_pair (o : ∀ x, Fixes w (own x) (mine' x)) (M : Mem G) (i j x) : Looks w K (byPair M i j x) (pairBy M i j x) := .up (.ite _ (o _) (o _))

/-! ## Sets, turns and sums -/
theorem ev_set {S : Finset (Party F.G)} (h : Ev E v S asCode c m) : Ev E v (fun j => j ∈ S) (table (sized 2)) (Range.loaded F.N c) (m + 10000) :=
  (flags_code few h).as fun _ p => p
/-- On (the code of a set, the code of the words). -/
theorem placeMade : Made 600 fun c => ∀ E (D : Finset (Party F.G)) (y : Fin F.G.N → ZMod 512),
    Ev E (pair (code D) (code y)) (byPlace D y) (table (sized (wd 512))) c 2300000 := by
  apply Exists.intro
  refine ⟨fun E D y => ?_, ?_⟩
  · exact ((ev_both (ev_set (rd (x := D) .fst 1 rfl)) (ev_load few (rd (x := y) .snd 1 rfl))).keep fun z p =>
      evTable (N := 128) (s := fun _ => sized (wd 512)) (f := byPlace D y) (m := 17000) (hn := up_of few E _) (h := fun j => by
        have n : Ev E (pair (pair (pair (code D) (code y)) z) j.w) #{i | i ∈ D ∧ i < j.a} (upto 128) _ _ :=
          evCount (d := fun _ => ⟨inferInstance⟩) (hn := up_of few E _) (b := 2) (m := 80) (h := fun i =>
          (ev_and (ev_get (rd (r := table (sized 2)) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 p.1) (ev_snd i.ok))
            ((ev_not (Range.ev_le (x := j.a.val) (y := i.a.val) (rd (.comp .snd .fst) 3 j.ok) (ev_snd i.ok))).test (p' := i.a < j.a) (not_le.trans Fin.lt_def.symm))).le (by decide +kernel))
        have e : #{i | i ∈ D ∧ i < j.a} = #{i ∈ D | i < j.a} := by congr 1; ext; simp
        exact ((ev_get (x := (⟨#{i ∈ D | i < j.a}, (card_le_card fun _ h => mem_Iio.2 (mem_filter.1 h).2).trans_lt (by simp)⟩ : Fin F.G.N)) (b := 9)
          (rd (r := table asCode) (.comp .snd (.comp .snd .fst)) 5 p.2) (n.as fun _ q =>
            ⟨q.1.trans (congrArg num e), q.1 ▸ size_nat (k := 8) (q.2.trans_lt (by decide))⟩)).as fun _ q => ⟨q, q ▸ Small.out (α := ZMod 512) _⟩).le (by decide +kernel))).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev Index (F : Form) := Held (sized 8 : Rep (Party F.G))
def index' (j : Held (sized (wd F.N) : Rep (Party F.G))) : Index F := ⟨j.a, j.w, j.ok.1, j.ok.1 ▸ party_size _⟩
theorem loop_le (x m : ℕ) {j : ℕ} (h : j ≤ x + m) : F.N * j ≤ F.N * x + 128 * m :=
  (Nat.mul_le_mul_left _ h).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _)
theorem size_N : F.N.size ≤ 8 ∧ wd F.N ≤ 9 := by have : F.N.size ≤ 8 := Nat.size_le.2 (few.trans_lt (by decide)); exact ⟨this, by rw [wd_eq]; omega⟩
theorem ex_each {J : Port (Bytes ⊕ Own F.G) (Plain F.G)} {f : Party F.G → Prog _ (Plain F.G) α} {r : Rep α} (x : ℕ) (h : ∀ j : Index F, Ex lib 0 J (pair v j.w) (f j.a) r c (x + m)) :
    Ex lib 0 J v (each F.G.N f) (table r) (times (.num F.N) (.num 0) (eachBody c)) (F.N * x + 128 * (m + 60) + 21) :=
  (Ex.each (s := fun _ => r) (hk := up_of le_rfl lib v) (h := fun j => h (index' j))).mono (fun _ _ => id) (by
    have := size_N (F := F); have := loop_le (F := F) x (m + 60) (j := x + m + 4 * F.N.size + 28) (by omega); omega)
theorem ev_all {p : Party F.G → Prop} {b : ℕ} (x : ℕ) (h : ∀ j : Index F, Ev E (pair v j.w) (p j.a) (sized b) c (x + m)) :
    Ev E v (∀ j, p j) (sized 2) (upToBy (.num F.N) (.num 1) (.ite .snd (.comp c .fst) (.num 0))) (F.N * x + 128 * (m + 40) + 20) :=
  (evAll (hn := up_of le_rfl E v) (h := fun j => h (index' j))).le (by
    have := size_N (F := F); have := loop_le (F := F) x (m + 40) (j := 1 + max (1 + (x + m) + 1) 1 + 1 + 2 * F.N.size + 17) (by omega); omega)
/-- A sum over a set, term by term. -/
theorem ev_total {n : ℕ} [NeZero k] {f : Party F.G → Vec n (ZMod k)} {S : Finset (Party F.G)} {p : Party F.G → Prop} (e : ∀ j, j ∈ S ↔ p j) {b : ℕ}
    (h : ∀ j : Index F, Ev E (pair v j.w) (p j.a) (sized b) c m) (h' : ∀ j : Index F, Ev E (pair v j.w) (f j.a) (table (sized (wd k))) c' m')
    (add : ∀ (x y : Vec n (ZMod k)) a b, table (sized (wd k)) x a → table (sized (wd k)) y b → Ev E (pair a b) (x + y) (table (sized (wd k))) c'' m'') :
    Ev E v (∑ j ∈ S, f j) (table (sized (wd k))) (upToBy (.num F.N) (.num 0) (.comp (.comp c'' (.pair .fst .snd)) (.pair .snd (.comp (.ite c c' (.num 0)) .fst))))
      (128 * (m + m' + m'' + 60) + 40) := by
  have zero (u : Val) : Ev E u (0 : Vec n (ZMod k)) (table (sized (wd k))) (.num 0) 1 :=
    ⟨_, _, rfl, fun i => ⟨(get_zero _).trans (congrArg num ZMod.val_zero.symm), by rw [get_zero, wd_eq]; exact Nat.le_add_left 1 _⟩, le_rfl⟩
  have := Ev.sum (f := fun j => if p j then f j else 0) (table (sized (wd k))) (N := F.N) (hn := up_of (le_refl F.N) E v) (zero v)
    (fun j => ev_ite (h (index' j)) (fun _ => h' (index' j)) fun _ => zero _) fun z => evAfter (c' := .pair .fst .snd) (k := 3) (add _ _ _ _ z.ok.1 z.ok.2) rfl
  rw [← Finset.sum_filter, show Finset.filter p univ = S by ext j; simp [e]] at this
  have s := size_N (F := F)
  exact this.le ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (loop_le (F := F) 0 (m + m' + m'' + 60) (by omega)) _) _) _).trans (by omega))
omit hF in
theorem rotFive : Made 700 fun c => ∀ E (g : ZMod 512) (x : Share) u w, sized (wd 512) g u → vec 5 x w → Ev E (pair u w) (rot g x) (vec 5) c 3500000 :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    rw [Nilas.rot_eq]
    exact Ev.mono (r := table (sized _)) (by unfold Nilas.moved Short.lowTurn; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
omit hF in
theorem plain_rot (g : ZMod 512) (x : Cover) : plain (rot g x) = rot g (plain x) := funext fun i => by
  simp only [Nilas.rot_eq, plain, Nilas.moved]; split_ifs <;> rfl
omit hF in
theorem upper_rot (g : ZMod 512) (x : Cover) : upper (rot g x) = rot g (upper x) := funext fun i => by
  simp only [Nilas.rot_eq, upper, Nilas.moved]; split_ifs <;> rfl
omit hF in
theorem plain_sum (S : Finset α) (f : α → Cover) : plain (∑ j ∈ S, f j) = ∑ j ∈ S, plain (f j) := funext fun i => by simp [plain, Finset.sum_apply, Prod.fst_sum]
omit hF in
theorem upper_sum (S : Finset α) (f : α → Cover) : upper (∑ j ∈ S, f j) = ∑ j ∈ S, upper (f j) := funext fun i => by simp [upper, Finset.sum_apply, Prod.snd_sum]
/-- All other honest parties of the set have taken the step that the table records. -/
theorem ev_final {S : Finset (Party F.G)} {i : Party F.G} {done : Party F.G → Prop} {b : ℕ} (x : ℕ) (h : Ev E v (fun j => j ∈ S) (table (sized 2)) c m) (h' : Ev E v i (sized 8) c' m')
    (h'' : ∀ j : Index F, Ev E (pair v j.w) (done j.a) (sized b) c'' (x + m'')) :
    Ev E v (Final S i done) (sized 2) (upToBy (.num F.N) (.num 1) (.ite .snd (.comp (.ite (.ite (.ite (ap .get (.comp c .fst) .snd) (.ite (ap .get (fixedSet_made F.N few F.C).code .snd)
      (.num 0) (.num 1)) (.num 0)) (.ite (ap .eq .snd (.comp c' .fst)) (.num 0) (.num 1)) (.num 0)) c'' (.num 1)) .fst) (.num 0))) (F.N * x + 128 * (m + m' + m'' + 10700) + 20) :=
  ((ev_all (p := fun j => if (j ∈ S ∧ ¬ j ∈ F.G.C) ∧ ¬ j = i then done j else True) (b := b + 2) (m := m + m' + m'' + 10660) x fun j =>
    (ev_ite (ev_and (ev_and (ev_get (ev_left h j.w) (ev_snd j.ok)) (ev_not (ev_corrupt (ev_snd j.ok)))) (ev_not (ev_same (ev_snd j.ok) (ev_left h' j.w) code_inj_iff)))
      (fun _ => (h'' j).as fun _ => sized_le (by omega)) fun _ => (ev_true trivial).as fun _ => sized_le (by omega)).le (by omega)).test (by simp [Final, and_imp])).le (by omega)
end Cost.Flurry.Acted
