import Cost.Proof.Flurry.Queries
import Cost.Proof.Range.Procs
import Cost.Proof.EachLoop
/-! # Flurry on the machine: acts that refuse, sizes and codes -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size vec_size code_pair code_some code_of_sized sized_of_code ex_pure ex_if)
open Cost.Range (rd sized_num' up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update size_some)
variable {G : Setting} {F : Form} {Q σ α β γ : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' c₀ : Code} {a b k m m' m'' n n' n₀ N W : ℕ}
  {S S' : Rep σ} {r : Rep α} {r' : Rep β}

/-! ## Acts -/
/-- A refusal or a value, told by the first part. -/
def opt (r : Rep α) : Rep (Option α) := fun o w => o.elim (w.fst = num 0) fun a => w.fst = num 1 ∧ r a w.snd
theorem opt_code [Data α] {o : Option α} {w : Val} (h : sized b o w) : opt (sized b) o w := by
  obtain ⟨rfl, h⟩ := h
  cases o with
  | none => rfl
  | some x => exact ⟨rfl, rfl, le_trans (show (code x).size ≤ 2 + (code x).size + 1 by omega) h⟩
theorem opt_maybe {o : Option α} {w : Val} (h : maybe r o w) : opt r o w := by cases o; exacts [congrArg Val.fst h, h]
/-- From the context `v` and a state that `S` holds, the code plays the act, and `T` holds what it leaves. -/
def Ac (J : Port Q R) (v : Val) (S : Rep σ) (p : Act σ R α) (T : Rep (Option α × σ)) (c : Code) (n : ℕ) : Prop :=
  ∀ s w, S s w → Ex lib 0 J (pair v w) (p.run s) T c n
theorem Ac.mono {p : Act σ R α} {T T' : Rep (Option α × σ)} (h : Ac J v S p T c n) (hT : ∀ y z, T y z → T' y z) (hn : n ≤ n') : Ac J v S p T' c n' :=
  fun s w hs => (h s w hs).mono hT hn
theorem Ac.le {p : Act σ R α} {T : Rep (Option α × σ)} (h : Ac J v S p T c n) (hn : n ≤ n') : Ac J v S p T c n' := h.mono (fun _ _ => id) hn
abbrev bindCode (c c' c₀ : Code) : Code := .comp (.ite (.comp .fst (.comp .fst .snd))
  (.comp c' (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .fst .snd))) (.comp .snd .snd))) (.comp c₀ (.pair (.comp .fst .fst) (.comp .snd .snd)))) (.pair .id c)
/-- The general rule: the value joins the context, or the refusal runs in the old context. -/
theorem Ac.bind' {p : Act σ R α} {f : α → Act σ R β} {P : Rep (Option α × σ)} {T : Rep (Option β × σ)} (h : Ac J v S p P c n)
    (yes : ∀ a s z, P (some a, s) z → z.fst.fst = num 1 ∧ Ex lib 0 J (pair (pair v z.fst.snd) z.snd) ((f a).run s) T c' n')
    (no : ∀ s z, P (none, s) z → z.fst.fst = num 0 ∧ Ev lib (pair v z.snd) (none, s) T c₀ n₀) :
    Ac J v S (p >>= f) T (bindCode c c' c₀) (n + max n' n₀ + 30) := fun s w hs => by
  rw [act_run_bind]
  refine (Nilas.ex_bind' (m' := max n' n₀ + 20) (h s w hs) fun z => ?_).mono (fun _ _ => id) (by omega)
  obtain ⟨⟨_ | a, s'⟩, z, ok⟩ := z
  · obtain ⟨e, u⟩ := no s' z ok
    exact (ex_zero (k := 5) (e ▸ rfl) ((ex_pure u).after (k := 7) rfl)).mono (fun _ _ => id) (by omega)
  · obtain ⟨e, u⟩ := yes a s' z ok
    exact (ex_pos (w := num 1) (k := 5) (e ▸ rfl) (by simp) (u.after (k := 13) rfl)).mono (fun _ _ => id) (by omega)
theorem Ac.bind {p : Act σ R α} {f : α → Act σ R β} {T : Rep (Option β × σ)} (h : Ac J v S p (both (opt r) S') c n)
    (yes : ∀ a u, r a u → Ac J (pair v u) S' (f a) T c' n') (no : ∀ s w, S' s w → Ev lib (pair v w) (none, s) T c₀ n₀) :
    Ac J v S (p >>= f) T (bindCode c c' c₀) (n + max n' n₀ + 30) :=
  h.bind' (fun a s z u => ⟨u.1.1, yes a _ u.1.2 s _ u.2⟩) fun s z u => ⟨u.1, no s _ u.2⟩
theorem ac_need {o : Option α} (h : Ev lib v o (opt r) c m) : Ac J v S (need o) (both (opt fun a u => r a u ∧ o = some a) S) (.pair (.comp c .fst) .snd) (m + 4) :=
  fun s w hs => ex_pure ((Short.ev_both (r := opt fun a u => r a u ∧ o = some a) ((ev_left h w).as fun u e => by
    cases o; exacts [e, ⟨e.1, e.2, rfl⟩]) (ev_snd hs)).le (by omega))
theorem ac_test {p : Prop} (h : Ev lib v p (sized b) c m) :
    Ac J v S (test p) (both (opt fun _ _ => p) S) (.pair (.pair (.comp c .fst) (.num 0)) .snd) (m + 6) := fun s w hs => by
  obtain ⟨u, j, e, ⟨rfl, -⟩, l⟩ := (ev_left h w).out
  refine ex_pure (x := (if p then some () else none, s)) ⟨pair (pair (code p) (num 0)) w, j + 1 + 1 + 1 + 1, by simp only [run] at e ⊢; rw [e]; rfl, ⟨?_, hs⟩, by omega⟩
  by_cases hp : p <;> simp [opt, code, hp, Val.fst]
theorem ac_pure {x : α} (h : Ev lib v x r c m) : Ac J v S (pure x) (both (opt r) S) (.pair (.pair (.num 1) (.comp c .fst)) .snd) (m + 7) :=
  fun s w hs => ex_pure ((Short.ev_both (r := opt r) (x := some x) ((ev_left h w).tag 1 fun u e => ⟨rfl, e⟩) (ev_snd hs)).le (by simp; omega))
/-- The last step of an act. -/
theorem ac_done {x : α} {T : Rep (Option α × σ)} (h : ∀ s w, S s w → Ev lib (pair v w) (some x, s) T c m) : Ac J v S (pure x) T c m := fun s w hs => ex_pure (h s w hs)
theorem ac_ite {p : Prop} {dec : Decidable p} {x y : Act σ R α} {T : Rep (Option α × σ)} (h : Ev lib v p (sized b) c m) (h' : p → Ac J v S x T c' m')
    (h'' : ¬ p → Ac J v S y T c'' m'') : Ac J v S (if p then x else y) T (.ite (.comp c .fst) c' c'') (m + max m' m'' + 3) := fun s w hs => by
  rw [act_run_ite]
  exact (ex_if (ev_left h w) (fun e => h' e s w hs) fun e => h'' e s w hs).mono (fun _ _ => id) (by omega)
/-- A value that joins the context. -/
theorem ac_let {x : β} {p : Act σ R α} {T : Rep (Option α × σ)} (h : Ev lib v x r' c m) (h' : ∀ u, r' x u → Ac J (pair v u) S p T c' m') :
    Ac J v S p T (.comp c' (.pair (.pair .fst (.comp c .fst)) .snd)) (m + m' + 7) := fun s w hs => by
  obtain ⟨u, j, e, p', l⟩ := (ev_left h w).out
  exact ((h' u p' s w hs).after (c' := .pair (.pair .fst (.comp c .fst)) .snd) (k := 1 + j + 1 + 1 + 1) (by simp only [run] at e ⊢; rw [e]; rfl)).mono (fun _ _ => id) (by omega)
/-- A new context, computed from the old one. -/
theorem ac_from {x : β} {p : Act σ R α} {T : Rep (Option α × σ)} (h : Ev lib v x r' c m) (h' : ∀ u, r' x u → Ac J u S p T c' m') :
    Ac J v S p T (.comp c' (.pair (.comp c .fst) .snd)) (m + m' + 5) := fun s w hs => by
  obtain ⟨u, j, e, p', l⟩ := (ev_left h w).out
  exact ((h' u p' s w hs).after (c' := .pair (.comp c .fst) .snd) (k := j + 1 + 1) (by simp only [run] at e ⊢; rw [e]; rfl)).mono (fun _ _ => id) (by omega)
/-- A part of the code, on (its arguments, the public states, the state). -/
theorem ac_part {x : β} {y : γ} {r'' : Rep γ} {p : Act σ R α} {T : Rep (Option α × σ)} (h : Ev lib v x r' c m) (h' : Ev lib v y r'' c' m')
    (h'' : ∀ u u', r' x u → r'' y u' → ∀ s w, S s w → Ex lib 0 J (pair u (pair u' w)) (p.run s) T c'' m'') :
    Ac J v S p T (.comp c'' (.pair (.comp c .fst) (.pair (.comp c' .fst) .snd))) (m + m' + m'' + 8) := fun s w hs => by
  obtain ⟨u, j, e, p', l⟩ := (ev_left h w).out; obtain ⟨u', j', e', p'', l'⟩ := (ev_left h' w).out
  exact ((h'' u u' p' p'' s w hs).after (c' := .pair (.comp c .fst) (.pair (.comp c' .fst) .snd)) (k := j + (j' + 1 + 1) + 1)
    (by simp only [run] at e e' ⊢; rw [e, e']; rfl)).mono (fun _ _ => id) (by omega)
theorem res_opt [Data α] {y : Option α × σ} {z : Val} (h : res b S y z) : both (opt (sized b)) S y z := ⟨opt_code h.1, h.2⟩
/-- A map on the value. -/
theorem ac_map {p : Act σ R α} {f : α → β} (h : Ac J v S p (both (opt r) S') c n) (h' : ∀ a u, r a u → Ev lib (pair v u) (f a) r' c' m') :
    Ac J v S (f <$> p) (both (opt r') S') (bindCode c (.pair (.pair (.num 1) (.comp c' .fst)) .snd) (.pair (.num 0) .snd)) (n + m' + 40) := by
  rw [map_eq_pure_bind]
  exact (h.bind (n₀ := 3) (fun a u e => ac_pure (h' a u e)) fun s w hs => ⟨pair (num 0) w, 3, rfl, ⟨rfl, hs⟩, le_rfl⟩).le (by omega)
theorem refuse (s : σ) (w : Val) (hs : S s w) : Ev lib (pair v w) ((none : Option α), s) (both (opt r) S) (.pair (.num 0) .snd) 3 := ⟨pair (num 0) w, 3, rfl, ⟨rfl, hs⟩, le_rfl⟩
def toSteps (p : Act σ R α) : Steps Unit σ R α := fun s => (fun r => (r.1.elim (Except.error ()) Except.ok, r.2)) <$> p.run s
theorem steps_bind (p : Act σ R α) (f : α → Act σ R β) : toSteps (p >>= f) = toSteps p >>= fun a => toSteps (f a) := funext fun s => by
  change _ <$> (p >>= f).run s = Prog.bind (_ <$> p.run s) _
  rw [act_run_bind, _root_.map_bind]
  refine .trans ?_ (Cost.bind_bind ..).symm
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl
theorem steps_each : ∀ (n : ℕ) (f : Fin n → Act σ R α), toSteps (each n f) = each n fun i => toSteps (f i)
  | 0, _ => rfl
  | n + 1, f => by
    rw [each_succ_run, steps_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [steps_bind, steps_each n]; rfl
theorem ac_each {f : Fin n → Act σ R α} (hn : n ≤ N) (h : ∀ i : Fin n, Ac J (pair v (code i)) S (f i) (both (opt r) S) c m) :
    Ac J v S (each n f) (both (opt (table r)) S) (eachStCode (.num n) c) (N * (m + 4 * N.size + 65) + N.size + 18) := fun s w hs => ⟨by
  have key := (St.each' (E := lib) (δ := 0) (J := J) (Φ := fun _ => 0) (re := fun _ _ => True) (v := v) (S := S) (r' := r) (f := fun i => toSteps (f i)) (c := c) (n := m)
    (up_num hn).ev fun ⟨i, _, ok⟩ => ⟨fun s t hS => by
      obtain ⟨rfl, -⟩ := ok
      exact (h i s t hS).out.left _ (by rintro ⟨_ | a, s'⟩ y g ⟨⟨p, p'⟩, l⟩; exacts [⟨⟨p, trivial⟩, p', l⟩, ⟨p, p', l⟩])⟩).out s w hs
  rw [← steps_each] at key
  have e : (each n f).run s = (fun r : Except Unit (Fin n → α) × σ => (r.1.toOption, r.2)) <$> (toSteps (each n f)).run.run s := by
    change _ = _ <$> _ <$> _
    rw [Functor.map_map]
    exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun ⟨o, _⟩ => by cases o <;> rfl))
  rw [e]
  exact key.left _ (by rintro ⟨_ | a, s'⟩ y g ⟨p, p', l⟩; exacts [⟨⟨p.1, p'⟩, by omega⟩, ⟨⟨p, p'⟩, by omega⟩])⟩

/-! ## Sizes -/
theorem size_two [Data α] [Data β] (x : α) (y : β) : (code (x, y)).size = (code x).size + (code y).size + 1 := rfl
theorem size_tagged [Data α] (t : ℕ) (x : α) (ht : t < 32 := by decide) : (code x).size < (code (t, x)).size ∧ (code (t, x)).size ≤ (code x).size + 7 := by
  have : t.size ≤ 5 := Nat.size_le.2 ht
  change _ < t.size + 1 + (code x).size + 1 ∧ t.size + 1 + (code x).size + 1 ≤ _; omega
theorem share_size (x : Share) : (code x).size ≤ 32001 := (Small.out x).trans (by decide +kernel)
theorem tag_size (x : Fin 32 → Fin 256) : (code x).size ≤ 258 := Small.out x
theorem seed_size (x : Seed) : (code x).size ≤ 386 := Small.out x
theorem bytes_le {x : Bytes} (h : x.length ≤ k) : (code x).size ≤ 8 * k + 2 := by rw [bytes_size]; omega
variable [h : Fine F]
include h
theorem ranges : 1 ≤ F.T ∧ F.T ≤ F.N ∧ F.N ≤ 128 ∧ F.U ≤ 2 ^ 64 ∧ F.L < 2 ^ 16 := by
  obtain ⟨a, b, c, d, e⟩ := h.out; exact ⟨by omega, b, c, d, e⟩
theorem size_party (i : Party F.G) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le ranges.2.2.1)
theorem size_set (s : Finset (Party F.G)) : (code s).size ≤ 385 :=
  (size_fn (b := 2) fun i => Small.out _).trans (by have := (ranges (F := F)).2.2.1; change F.N * 3 + 1 ≤ _; omega)
theorem size_row [Data α] {f : Party F.G → α} (e : ∀ i, (code (f i)).size ≤ b) : (code f).size ≤ 128 * (b + 1) + 1 :=
  (size_fn e).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ ranges.2.2.1))
theorem size_digs (f : Party F.G → Dig) : (code f).size ≤ 65921 := size_row fun i => dig_size _
theorem size_turns (f : Party F.G → ZMod 512) : (code f).size ≤ 1409 := size_row (b := 10) fun i => size_nat (k := 9) (ZMod.val_lt _)
instance (priority := 1100) : Sized (.num F.N) 9 := sized_num' (ranges.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.G.N) 9 := sized_num' (ranges.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.T) 9 := sized_num' ((ranges.2.1.trans ranges.2.2.1).trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.U) 66 := sized_num' (ranges.2.2.2.1.trans_lt (by decide))
/-- The entry of a row, from the code of the row. -/
theorem ev_entry [Data α] {f : Party F.G → α} {i : Party F.G} (p : Ev E v f asCode c m) (p' : Ev E v i asCode c' m') :
    Ev E v (f i) asCode (Range.nth c c') (m + m' + 1811) := (Range.ev_nth (N := 128) ranges.2.2.1 p (sized_of_code p' (size_party i))).le (by omega)
theorem ev_mem {s : Finset (Party F.G)} {i : Party F.G} (p : Ev E v s asCode c m) (p' : Ev E v i asCode c' m') :
    Ev E v (i ∈ s) (sized 2) (Range.nth c c') (m + m' + 1811) :=
  (ev_entry (f := fun j => decide (j ∈ s)) (p.as fun _ u => u) p').as fun w u => by
    obtain rfl : w = code (decide (i ∈ s)) := u
    exact ⟨by by_cases e : i ∈ s <;> simp [code, e], Small.out _⟩
variable (F) in
theorem corrupt_made : Made 5000 fun c => ∀ E v, Ev E v F.C asSet c 5000 := by
  have n := (ranges (F := F)).2.2.1
  have s := settled_spec (F.C.map Fin.valEmbedding) 127
  rw [wd_eq] at s
  refine ⟨settledCode (F.C.map Fin.valEmbedding) 127, fun E v => ⟨_, _, run_quote E v _, fun i => (s.1 i.val).trans (congrArg code (propext ?_)),
    s.2.trans (by norm_num [size_log])⟩, (size_quote _).trans_le (s.2.trans (by norm_num [size_log]))⟩
  have := i.isLt
  simp [Fin.val_inj]; omega
theorem ev_corrupt {l : Party F.G} (h' : Ev E v l asCode c m) : Ev E v (l ∈ F.G.C) (sized 2) (ap .get (corrupt_made F).code c) (m + 5018) :=
  (evMem (h := (corrupt_made F).spec E v) (h' := sized_of_code h' (size_party l))).le (by omega)
variable (F) in
/-- The number of members, from the code of the set. -/
theorem card_made : Made 200 fun c => ∀ E (s : Finset (Party F.G)), Ev E (code s) #s (upto 128) c 30000 := by
  have n := (ranges (F := F)).2.2.1
  apply Exists.intro
  refine ⟨fun E s => ?_, ?_⟩
  · exact ((ev_load (f := fun j => decide (j ∈ s)) (N := 128) n (ev_id rfl)).comp fun t ht =>
      (evCount (E := E) (v := t) (g := fun j => j ∈ s) (d := fun _ => ⟨inferInstance⟩) (hn := up_num n) (h := fun ⟨i, _, ok⟩ =>
        (ev_get (Short.ev_fst ht) (ev_snd ok)).as (r' := sized 2) fun w u => by
          obtain rfl : w = code (decide (i ∈ s)) := u
          exact ⟨by by_cases e : i ∈ s <;> simp [code, e], Small.out _⟩)).as (r' := upto 128) (e' := #s) fun _ u => by simpa using u).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_card {s : Finset (Party F.G)} (p : Ev E v s asCode c m) : Ev E v #s (sized 9) (.comp (card_made F).code c) (m + 30001) :=
  (p.comp fun w u => u ▸ ((card_made F).spec E s).as (r' := sized 9) fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 8) (u.2.trans_lt (by decide))⟩).le (by omega)
theorem ev_enough {s : Finset (Party F.G)} (p : Ev E v s asCode c m) :
    Ev E v (F.G.T ≤ #s) (sized 2) (.ite (ap .sub (.num F.T) (.comp (card_made F).code c)) (.num 0) (.num 1)) (m + 30040) :=
  (ev_le (Range.ev_num F.T 8 (show F.T < 2 ^ 8 by have := ranges (F := F); omega)) (ev_card p)).le (by omega)
theorem key_size {y : Key F.G} {w : Val} (p : keyed' W n y w) (hn : n < 2 ^ 67) : (code y).size ≤ big W := by
  obtain ⟨-, a, b, -, -, -, -, c⟩ := p
  have := size_party y.i; have := dig_size y.kid; have : (code y.made).size ≤ 2 := Small.out _; have := cover_size y.body; have := cover_size y.sum
  have : (code y.done).size ≤ W + 2 ^ 14 + 262 := by
    cases e : y.done with
    | none => exact Nat.le_add_left 1 _ |>.trans (by omega : W + 2 ^ 14 + 1 ≤ _)
    | some d => have := b d e; have := tag_size d.2; change 2 + ((code d.1).size + (code d.2).size + 1) + 1 ≤ _; omega
  have : (code y.checked).size ≤ 2 := Small.out _
  have : (code y.budget).size ≤ 128 * (141 + 1) + 1 := size_fn fun j => size_nat (k := 140) ((c j).trans_lt (by omega))
  have : (code y.nu).size ≤ 514 + 3 := size_some dig_size
  change (code y.toOpening).size + ((code y.i).size + ((code y.kid).size + ((code y.made).size + ((code y.body).size + ((code y.sum).size + ((code y.done).size +
    ((code y.checked).size + ((code y.budget).size + (code y.nu).size + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ 2 * W + 2 ^ 19
  omega
theorem opening_parts (e : Opening G) : (code e.grp).size + (code e.D).size + (code e.ds).size + (code e.salt).size + (code e.terms).size + 4 = (code e).size := by
  change _ = (code e.grp).size + ((code e.D).size + ((code e.ds).size + ((code e.salt).size + (code e.terms).size + 1) + 1) + 1) + 1; omega
theorem vouch_size {y : Key F.G} {w : Val} (p : keyed' W n y w) {pk : Bytes} (e : (code pk).size ≤ W + 2 ^ 14) : (code (y.vouch pk)).size ≤ 2 * W + 2 ^ 15 := by
  have := p.2.1; have := opening_parts (F := F) y.toOpening; have := size_set y.D; have := dig_size y.kid
  change (code y.D).size + ((code y.kid).size + ((code pk).size + (code y.terms).size + 1) + 1) + 1 ≤ _; omega
omit h

/-! ## Tuples, keys and the public states -/
theorem ev_put (k : ℕ) {x : α} {y : β} (p : Ev E v x r c m) (p' : Ev E v y r' c' m') :
    Ev E v (x, y) (fun z w => ∃ u u', w = setVal k u u' ∧ r z.1 u ∧ r' z.2 u') (.comp (setAt k) (.pair c c')) (m + m' + 10 * k + 7) :=
  ((p.two p').comp (m' := 10 * k + 5) fun _ ⟨u, u', e, a, b⟩ => e ▸ ⟨_, _, run_setAt E u' k u, ⟨u, u', rfl, a, b⟩, le_rfl⟩).le (by omega)
/-- The tail of a tuple. -/
def tail : ℕ → Code | 0 => .id | k + 1 => .comp (tail k) .snd
instance {k : ℕ} : Sized (tail k) (2 * k + 1) := ⟨by induction k with | zero => rfl | succ k ih => simp only [tail, Code.size]; omega⟩
/-- On (a tuple, a value): the tuple with the value as its tail from place `k` on. -/
def setTail : ℕ → Code | 0 => .snd | k + 1 => .pair (.comp .fst .fst) (.comp (setTail k) (.pair (.comp .snd .fst) .snd))
instance {k : ℕ} : Sized (setTail k) (10 * k + 1) := ⟨by induction k with | zero => rfl | succ k ih => simp only [setTail, Code.size]; omega⟩
def tailVal : ℕ → Val → Val → Val | 0, _, x => x | k + 1, u, x => pair u.fst (tailVal k u.snd x)
theorem run_setTail (E : Library) (x : Val) : ∀ k u, run E (setTail k) (pair u x) = pure (tailVal k u x, 10 * k + 1)
  | 0, _ => rfl
  | k + 1, u => by
    change Prog.bind (Prog.bind (run E (setTail k) (pair u.snd x)) _) _ = _
    rw [run_setTail E x k]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
section
variable {y : Key G} (p : Ev E v y asCode c m)
include p
theorem key_opening : Ev E v y.toOpening asCode (.comp (nth 0) c) (m + 2) := ev_nth 0 p fun _ u => by subst u; rfl
theorem key_grp : Ev E v y.grp asCode (.comp (nth 0) (.comp (nth 0) c)) (m + 4) := ev_nth 0 (key_opening p) fun _ u => by subst u; rfl
theorem key_set : Ev E v y.D asCode (.comp (nth 1) (.comp (nth 0) c)) (m + 6) := ev_nth 1 (key_opening p) fun _ u => by subst u; rfl
theorem key_ds : Ev E v y.ds asCode (.comp (nth 2) (.comp (nth 0) c)) (m + 8) := ev_nth 2 (key_opening p) fun _ u => by subst u; rfl
theorem key_terms : Ev E v y.terms asCode (.comp (tail 4) (.comp (nth 0) c)) (m + 12) :=
  (key_opening p).comp (m' := 9) fun _ u => by subst u; exact ⟨_, _, rfl, rfl, le_rfl⟩
theorem key_party : Ev E v y.i asCode (.comp (nth 1) c) (m + 4) := ev_nth 1 p fun _ u => by subst u; rfl
theorem key_kid : Ev E v y.kid asCode (.comp (nth 2) c) (m + 6) := ev_nth 2 p fun _ u => by subst u; rfl
theorem key_made : Ev E v (y.made = true) (sized 2) (.comp (nth 3) c) (m + 8) := ev_nth 3 p fun _ u => by
  subst u; change sized 2 _ (code y.made); cases y.made <;> exact ⟨by simp [code], by decide⟩
theorem key_body : Ev E v y.body asCode (.comp (nth 4) c) (m + 10) := ev_nth 4 p fun _ u => by subst u; rfl
theorem key_sum : Ev E v y.sum asCode (.comp (nth 5) c) (m + 12) := ev_nth 5 p fun _ u => by subst u; rfl
theorem key_done : Ev E v y.done (opt asCode) (.comp (nth 6) c) (m + 14) := ev_nth 6 p fun _ u => by
  subst u; change opt asCode _ (code y.done); cases y.done; exacts [rfl, ⟨rfl, rfl⟩]
theorem key_checked : Ev E v (y.checked = true) (sized 2) (.comp (nth 7) c) (m + 16) := ev_nth 7 p fun _ u => by
  subst u; change sized 2 _ (code y.checked); cases y.checked <;> exact ⟨by simp [code], by decide⟩
theorem key_budget : Ev E v y.budget asCode (.comp (nth 8) c) (m + 18) := ev_nth 8 p fun _ u => by subst u; rfl
theorem key_nu : Ev E v y.nu (opt asCode) (.comp (tail 9) c) (m + 20) := p.comp (m' := 19) fun _ u => by
  subst u; exact ⟨code y.nu, _, rfl, by cases y.nu; exacts [rfl, ⟨rfl, rfl⟩], le_rfl⟩
theorem key_vouch {pk : Bytes} (p' : Ev E v pk asCode c' m') : Ev E v (y.vouch pk) asCode (.pair (.comp (nth 1) (.comp (nth 0) c)) (.pair (.comp (nth 2) c)
    (.pair c' (.comp (tail 4) (.comp (nth 0) c))))) (3 * m + m' + 27) :=
  ((code_pair (key_set p) (code_pair (key_kid p) (code_pair p' (key_terms p)))).as (e' := y.vouch pk) (r' := asCode) fun _ u => u).le (by omega)
theorem set_done {d} (p' : Ev E v d asCode c' m') : Ev E v { y with done := d } asCode (.comp (setAt 6) (.pair c c')) (m + m' + 67) :=
  (ev_put 6 p p').as fun _ ⟨_, _, e, a, b⟩ => by subst a b; exact e
theorem set_checked {d} (p' : Ev E v d asCode c' m') : Ev E v { y with checked := d } asCode (.comp (setAt 7) (.pair c c')) (m + m' + 77) :=
  (ev_put 7 p p').as fun _ ⟨_, _, e, a, b⟩ => by subst a b; exact e
theorem set_budget {d} (p' : Ev E v d asCode c' m') : Ev E v { y with budget := d } asCode (.comp (setAt 8) (.pair c c')) (m + m' + 87) :=
  (ev_put 8 p p').as fun _ ⟨_, _, e, a, b⟩ => by subst a b; exact e
theorem set_nu {d} (p' : Ev E v d asCode c' m') : Ev E v { y with nu := d } asCode (.comp (setTail 9) (.pair c c')) (m + m' + 93) :=
  ((p.two p').comp (m' := 91) fun _ ⟨_, _, e, a, b⟩ => by
    subst e a b; exact ⟨tailVal 9 (code y) (code d), _, run_setTail E _ 9 _, rfl, le_rfl⟩).le (by omega)
end
theorem table_mono [Data α] {r₁ r₂ : Rep β} {f : α → Option β} {w : Val} (e : ∀ x u, r₁ x u → r₂ x u) (h : table (maybe r₁) f w) : table (maybe r₂) f w := fun a => by
  have := h a; cases o : f a <;> rw [o] at this; exacts [this, ⟨this.1, e _ _ this.2⟩]
theorem GoodKey.mono {y : Key G} (h : GoodKey n y) (e : n ≤ n') : GoodKey n' y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j => (h.2.2.2.2 j).trans (Nat.mul_le_mul_right _ (by omega))⟩
theorem keyed_mono {y : Key G} {w : Val} (h : keyed' W n y w) (e : n ≤ n') : keyed' W n' y w := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono e⟩
variable {s : Mem G} {u x : Val}
theorem Holds.mono (h : Holds W n s u) (e : n ≤ n') : Holds W n' s u :=
  { h with next := ⟨h.next.1, h.next.2.trans e⟩, keys := table_mono (fun _ _ p => keyed_mono p e) h.keys, count := ⟨h.count.1, h.count.2.trans e⟩
           revealed := ⟨h.revealed.1, h.revealed.2.trans e⟩ }
theorem Holds.unread (h : Holds W n s u) (a b c) : Holds W n { s with sums := a, charged := b, loose := c } u := { h with }
theorem Grown.rfl : Grown s s := ⟨List.suffix_refl _, List.suffix_refl _⟩
section
variable (p : Ev E v s (memory W n) c m)
include p
theorem mem_up (e : n ≤ n') : Ev E v s (memory W n') c m := p.as fun _ u => u.mono e
theorem mem_next (hn : n < 2 ^ 66) : Ev E v s.next (fun x w => sized 67 x w ∧ x ≤ n) (.comp (nth 0) c) (m + 2) :=
  ev_nth 0 p fun _ u => ⟨⟨u.next.1, u.next.1 ▸ size_nat (u.next.2.trans_lt hn)⟩, u.next.2⟩
theorem mem_offer {o : ℕ} (p' : Ev E v o (sized b) c' m') : Ev E v (s.offers o) (opt fun a u => sized (big W) a u ∧ a.grp.length ≤ 64 ∧ a.i ∉ G.C)
    (ap .get (.comp (nth 1) c) c') (m + m' + 2 * b + 6) := ((ev_get (ev_nth 1 p fun _ u => u.offers) p').as fun _ => opt_maybe).le (by omega)
theorem mem_key {o : ℕ} (p' : Ev E v o (sized b) c' m') : Ev E v (s.keys o) (opt (keyed' W n)) (ap .get (.comp (nth 2) c) c') (m + m' + 2 * b + 8) :=
  ((ev_get (ev_nth 2 p fun _ u => u.keys) p').as fun _ => opt_maybe).le (by omega)
theorem mem_token {o : ℕ} (p' : Ev E v o (sized b) c' m') : Ev E v (s.tokens o) (opt fun a u => sized (big W) a u ∧ ∀ ct ∈ a.bound, ct.mu.length = 64)
    (ap .get (.comp (nth 3) c) c') (m + m' + 2 * b + 10) := ((ev_get (ev_nth 3 p fun _ u => u.tokens) p').as fun _ => opt_maybe).le (by omega)
/-- The number for the next state goes up by one. -/
theorem put_next (hn : n < 2 ^ 66) : Ev E v { s with next := s.next + 1 } (memory W (n + 1)) (.comp (setAt 0) (.pair c (ap .add (.comp (nth 0) c) (.num 1)))) (2 * m + 100) := by
  have a := (mem_next p hn).as (r' := sized 67) fun _ u => u.1
  have b := Range.ev_num (E := E) (v := v) 1 1 (by decide)
  have d : Ev E v (s.next + 1) (sized _) _ _ := inferInstance
  exact ((ev_put 0 p d).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x.mono (Nat.le_succ n) with next := ⟨y.1, Nat.succ_le_succ x.next.2⟩ }).le (by omega)
theorem put_offer {o : ℕ} {a : Option (Offer G)} (p' : Ev E v o (sized b) c' m')
    (p'' : Ev E v a (maybe fun a u => sized (big W) a u ∧ a.grp.length ≤ 64 ∧ a.i ∉ G.C) c'' m'') :
    Ev E v { s with offers := update s.offers o a } (memory W n) (.comp (setAt 1) (.pair c (ap .put (.comp (nth 1) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 30) :=
  ((ev_put 1 p (ev_update (ev_nth 1 p fun _ u => u.offers) p' p'')).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with offers := y }).le (by omega)
theorem put_key {o : ℕ} {a : Key G} (p' : Ev E v o (sized b) c' m') (p'' : Ev E v a (keyed' W n) c'' m'') :
    Ev E v { s with keys := update s.keys o (some a) } (memory W n) (.comp (setAt 2) (.pair c (ap .put (.comp (nth 2) c) (.pair c' (.pair (.num 1) c''))))) (2 * m + m' + m'' + 2 * b + 45) :=
  ((ev_put 2 p (ev_update (ev_nth 2 p fun _ u => u.keys) p' (p''.tag (r' := maybe (keyed' W n)) (y := some a) 1 fun _ u => ⟨rfl, u⟩))).as
    fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with keys := y }).le (by simp; omega)
theorem put_token {o : ℕ} {a : Option (Token G)} (p' : Ev E v o (sized b) c' m')
    (p'' : Ev E v a (maybe fun a u => sized (big W) a u ∧ ∀ ct ∈ a.bound, ct.mu.length = 64) c'' m'') :
    Ev E v { s with tokens := update s.tokens o a } (memory W n) (.comp (setAt 3) (.pair c (ap .put (.comp (nth 3) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 50) :=
  ((ev_put 3 p (ev_update (ev_nth 3 p fun _ u => u.tokens) p' p'')).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with tokens := y }).le (by omega)
theorem put_finished {y} (p' : Ev E v y (sized b) c' m') : Ev E v { s with finished := y :: s.finished } (memory W n)
    (.comp (setAt 8) (.pair c (ap .put (.comp (nth 8) c) (.pair c' (.num 1))))) (2 * m + m' + 2 * b + 120) :=
  ((ev_put 8 p ((ev_nth 8 p fun _ u => u.finished).insert (s' := y :: s.finished) p' (by simp))).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with finished := y }).le (by omega)
theorem put_answered {y} (p' : Ev E v y (sized b) c' m') : Ev E v { s with answered := y :: s.answered } (memory W n)
    (.comp (setAt 14) (.pair c (ap .put (.comp (nth 14) c) (.pair c' (.num 1))))) (2 * m + m' + 2 * b + 190) :=
  ((ev_put 14 p ((ev_nth 14 p fun _ u => u.answered).insert (s' := y :: s.answered) p' (by simp))).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with answered := y }).le (by omega)
theorem put_invited {y} (p' : Ev E v y (sized b) c' m') : Ev E v { s with invited := y :: s.invited } (memory W n)
    (.comp (setAt 15) (.pair c (ap .put (.comp (nth 15) c) (.pair c' (.num 1))))) (2 * m + m' + 2 * b + 200) :=
  ((ev_put 15 p ((ev_nth 15 p fun _ u => u.invited).insert (s' := y :: s.invited) p' (by simp))).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with invited := y }).le (by omega)
theorem put_given {y} (p' : Ev E v y (sized b) c' m') : Ev E v { s with given := y :: s.given } (memory W n)
    (.comp (setAt 16) (.pair c (ap .put (.comp (nth 16) c) (.pair c' (.num 1))))) (2 * m + m' + 2 * b + 210) :=
  ((ev_put 16 p ((ev_nth 16 p fun _ u => u.given).insert (s' := y :: s.given) p' (by simp))).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with given := y }).le (by omega)
end
/-- What a step leaves: the reply, the public states, which are `s₀` after a refusal, and the secret state. -/
def ends [Data α] (W n : ℕ) (T : ℕ → Mem G → Rep σ) (s₀ : Mem G) : Rep (Option (α × Mem G) × σ) := fun y z =>
  sized (2 ^ 23) (y.1.map (·.1)) z.fst ∧ memory W (n + 1) (y.1.elim s₀ (·.2)) z.snd.fst ∧ T (n + 1) (y.1.elim s₀ (·.2)) y.2 z.snd.snd
theorem ends_no [Data α] {T : ℕ → Mem G → Rep σ} (p : Ev lib v s (memory W (n + 1)) c m) {t : σ} {w : Val} (ht : T (n + 1) s t w) :
    Ev lib (pair v w) ((none : Option (α × Mem G)), t) (ends W n T s) (.pair (.num 0) (.pair (.comp c .fst) .snd)) (m + 6) := by
  obtain ⟨u, j, e, a, l⟩ := (ev_left p w).out
  exact ⟨pair (num 0) (pair u w), 1 + (j + 1 + 1) + 1, by simp only [run] at e ⊢; rw [e]; rfl, ⟨⟨rfl, (by decide : 1 ≤ 2 ^ 23)⟩, a, ht⟩, by omega⟩
theorem ends_yes [Data α] {T : ℕ → Mem G → Rep σ} {y : α} {s₀} (p : Ev lib v y (sized b) c m) (hb : b + 3 ≤ 2 ^ 23) (p' : Ev lib v s (memory W (n + 1)) c' m')
    {t : σ} {w : Val} (ht : T (n + 1) s t w) :
    Ev lib (pair v w) (some (y, s), t) (ends W n T s₀) (.pair (.pair (.num 1) (.comp c .fst)) (.pair (.comp c' .fst) .snd)) (m + m' + 11) := by
  obtain ⟨u, j, e, a, l⟩ := (ev_left p w).out; obtain ⟨u', j', e', a', l'⟩ := (ev_left p' w).out
  exact ⟨pair (pair (num 1) u) (pair u' w), 2 + j + 1 + (j' + 1 + 1) + 1, by simp only [run] at e e' ⊢; rw [e, e']; rfl,
    ⟨⟨by rw [a.1]; rfl, (size_tag le_rfl a.2).trans hb⟩, a', ht⟩, by omega⟩
/-- From the act on the secret state to the step. The context is (the code of the call, the world, the public states). -/
theorem step_of {d : _root_.Flurry.Code G σ R} {T : ℕ → Mem G → Rep σ} {a : Rho × Mat} {x : Call G} (hx : Tame x) {u v w t}
    (p : Ac J (pair (code x) (pair u v)) (T n s) (inner d a.1 a.2 s x) (ends W n T (s.refused x)) c m) (ht : T n s t w) :
    Ex lib 0 J (pair (code x) (pair u (pair v w))) ((_root_.Flurry.step d a.1 a.2 x).run (s, t))
      (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ T (n + 1) y.2.1 y.2.2 z.snd.snd)
      (.comp c (.pair (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd)))) (m + 18) := by
  rw [step_run]
  refine ⟨((p t w ht).after (k := 17) rfl).out.left _ fun y z g e => ⟨⟨?_, e.1.2⟩, e.2⟩⟩
  cases x <;> first | exact hx.elim | exact e.1.1
end Cost.Flurry
