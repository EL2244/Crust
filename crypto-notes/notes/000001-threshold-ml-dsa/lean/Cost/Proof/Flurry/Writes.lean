import Cost.Proof.Flurry.Hashes
import Flurry.Proof.Rows
/-! # Flurry on the machine: writes to the public states, and the form of a step -/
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
open Cost.Nilas (size_fn size_nat dig_size code_pair code_some code_of_sized sized_of_code ex_pure)
open Cost.Range (rd sized_num' up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update size_some loaded stored)
variable {G : Setting} {F : Form} {Q σ α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n B W φ φ' : ℕ}
  {S : Rep σ} {r : Rep α} {s : Mem G}

/-- A match on an option inside an act. -/
theorem ac_elim {o : Option α} {x : Act σ R β} {f : α → Act σ R β} {T : Rep (Option β × σ)} (p : Ev lib v o (opt r) c m) (no : o = none → Ac J v S x T c' m')
    (yes : ∀ y u, r y u → o = some y → Ac J (pair v u) S (f y) T c'' m'') :
    Ac J v S (o.elim x f) T (.comp (.ite (.comp .fst (.comp .snd .fst)) (.comp c'' (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst))) .snd))
      (.comp c' (.pair (.comp .fst .fst) .snd))) (.pair (.pair .fst (.comp c .fst)) .snd)) (m + max m' m'' + 30) :=
  (ac_let (m' := max m' m'' + 20) p fun u e t w ht => by
    cases o with
    | none => exact (ex_zero (k := 5) ((show u.fst = num 0 from e) ▸ rfl) ((no rfl t w ht).after (k := 5) rfl)).mono (fun _ _ => id) (by omega)
    | some y => exact (ex_pos (w := num 1) (k := 5) (e.1 ▸ rfl) (by simp) ((yes y _ e.2 rfl t w ht).after (k := 11) rfl)).mono (fun _ _ => id) (by omega)).le (by omega)

/-- The rules for a sequence, with the costs of both branches added. -/
theorem Ac.next {p : Act σ R α} {f : α → Act σ R β} {T : Rep (Option β × σ)} {S' : Rep σ} {c₀ n' n₀} (h : Ac J v S p (both (opt r) S') c n)
    (yes : ∀ a u, r a u → Ac J (pair v u) S' (f a) T c' n') (no : ∀ s w, S' s w → Ev lib (pair v w) (none, s) T c₀ n₀) :
    Ac J v S (p >>= f) T (bindCode c c' c₀) (n + n' + n₀ + 30) := (h.bind yes no).le (by omega)
theorem Ac.next' {p : Act σ R α} {f : α → Act σ R β} {P : Rep (Option α × σ)} {T : Rep (Option β × σ)} {c₀ n' n₀} (h : Ac J v S p P c n)
    (yes : ∀ a s z, P (some a, s) z → z.fst.fst = num 1 ∧ Ex lib 0 J (pair (pair v z.fst.snd) z.snd) ((f a).run s) T c' n')
    (no : ∀ s z, P (none, s) z → z.fst.fst = num 0 ∧ Ev lib (pair v z.snd) (none, s) T c₀ n₀) :
    Ac J v S (p >>= f) T (bindCode c c' c₀) (n + n' + n₀ + 30) := (h.bind' yes no).le (by omega)

/-! ## Writes to the public states -/
theorem seen_cons (y : Party G × Dig × Opening G) (kid : Dig) : seen { s with opened := y :: s.opened } kid = if kid = y.2.1 then
    some (if seen s kid = none ∨ seen s kid = some (some y.2.2) then some y.2.2 else none) else seen s kid := by
  unfold seen
  split_ifs with e u u
  · subst e
    simp only [List.find?_cons, decide_true, Option.map_some, List.forall_mem_cons, forall_const, true_and, Option.some.injEq, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    intro x hx ex
    rcases u with u | u
    · simpa [ex] using List.find?_eq_none.1 (Option.map_eq_none_iff.1 u) x hx
    · obtain ⟨z, -, l⟩ := Option.map_eq_some_iff.1 u
      split_ifs at l with w
      exact (w x hx ex).trans (Option.some.inj l)
  · subst e
    simp only [List.find?_cons, decide_true, Option.map_some, List.forall_mem_cons, forall_const, true_and, Option.some.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
    intro w
    cases l : s.opened.find? (·.2.1 = y.2.1) with
    | none => exact u (.inl (by rw [l]; rfl))
    | some z =>
      have z₁ := List.mem_of_find?_eq_some l; have z₂ : z.2.1 = y.2.1 := by simpa using List.find?_some l
      exact u (.inr (by rw [l, Option.map_some, if_pos fun x hx ex => (w x hx ex).trans (w z z₁ z₂).symm, w z z₁ z₂]))
  · simp [List.find?_cons, Ne.symm e]
section
variable (p : Ev E v s (memory W n) c m)
include p
theorem put_named {i : Party G} {x : Party G → PairKey} (p' : Ev E v i (sized b) c' m') (p'' : Ev E v x asCode c'' m'') :
    Ev E v (s.afterName i x) (memory W n) (.comp (setAt 4) (.pair c (ap .put (.comp (nth 4) c) (.pair c' c'')))) (2 * m + m' + m'' + 2 * b + 60) :=
  ((ev_put 4 p (ev_update (ev_nth 4 p fun _ u => u.named) p' (p''.as (r' := zeroOr) fun _ u => .inr u))).as fun _ ⟨u, u', e, x, y⟩ => e ▸ { x with named := y }).le (by omega)
theorem put_vouched {y : Party G × Vouch G} (p' : Ev E v y (sized b) c' m') (hb : b + 3 ≤ big W) : Ev E v { s with vouched := y :: s.vouched } (memory W n)
    (.comp (setAt 9) (.pair (.comp (setAt 10) (.pair c (ap .put (.comp (nth 10) c) (.pair (.comp .snd c') (.num 1))))) (.pair (.num 1) c'))) (2 * m + 2 * m' + 2 * b + 250) := by
  have a : Ev E v y.2 (sized b) (.comp .snd c') (m' + 1 + 1) := p'.comp fun _ u => ⟨code y.2, _, u.1 ▸ rfl, ⟨rfl, le_trans (by rw [size_two]; omega) p'.bound⟩, le_rfl⟩
  have t := ev_update (ev_nth 10 p fun _ u => u.backs) a ((ev_true trivial).as (r' := asCode) fun _ u => u.1)
  refine ((ev_put 9 (ev_put 10 p t) (p'.tag (y := some y) (r' := sized (big W)) 1 fun u q => ⟨by rw [q.1]; rfl, (size_tag le_rfl q.2).trans hb⟩)).as ?_).le (by simp; omega)
  rintro _ ⟨_, z, rfl, ⟨u, u', rfl, x, t⟩, l⟩
  refine { x with head := l, backs := fun r => (t r).trans (congrArg code (propext ?_)) }
  dsimp only
  by_cases e : r = y.2
  · subst e; simp [Mem.Backs]; exact ⟨y.1, .inl rfl⟩
  · rw [update_of_ne e]; exact ⟨fun ⟨j, l⟩ => ⟨j, .tail _ l⟩, fun ⟨j, l⟩ => ⟨j, (List.mem_cons.1 l).resolve_left fun q => e (congrArg Prod.snd q)⟩⟩
end
/-- On (the public states, the code of a party, a key id and an opening). -/
theorem opened_made : Made 400 fun c => ∀ (G : Setting) E W n (s : Mem G) u (y : Party G × Dig × Opening G), n < 2 ^ 66 → memory W n s u → (code y.1).size ≤ 8 →
    (code y.2.2).size ≤ W + 2 ^ 10 → Ev E (pair u (code y)) { s with opened := y :: s.opened } (memory W (n + 1)) c (2 * big W + 5000) := by
  apply Exists.intro
  refine ⟨fun G E W n s u y hn p l l' => ?_, ?_⟩
  · let v := pair u (code y)
    have ms : Ev E v s (memory W n) .fst 1 := rd _ _ p
    have kid : Ev E v y.2.1 (sized 514) (.comp .fst (.comp .snd .snd)) 5 := rd _ _ ⟨rfl, dig_size _⟩
    have key : Ev E v (y.1, y.2.1) (sized 523) (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))) 9 :=
      rd _ _ ⟨rfl, by have := dig_size y.2.1; change (code y.1).size + (code y.2.1).size + 1 ≤ _; omega⟩
    have one : Ev E v (some (some y.2.2)) (sized (big W)) (.pair (.num 1) (.pair (.num 1) (.comp .snd (.comp .snd .snd)))) 11 :=
      rd _ _ ⟨rfl, by change 2 + (2 + (code y.2.2).size + 1) + 1 ≤ 2 * W + 2 ^ 19; omega⟩
    have cnt : Ev E v s.opened.length (sized 67) _ _ := ev_nth 5 ms fun _ q => ⟨q.count.1, q.count.1 ▸ size_nat (q.count.2.trans_lt hn)⟩
    have b := Range.ev_num (E := E) (v := v) 1 1 (by decide)
    have cnt' : Ev E v (s.opened.length + 1) (sized _) _ _ := inferInstance
    have set := ev_update (ev_nth 6 ms fun _ q => q.opened) key ((ev_true trivial).as (r' := asCode) fun _ q => q.1)
    have old := ev_get (ev_nth 7 ms fun _ q => q.seen) kid
    have t₁ := Range.ev_none (code_of_sized old); have t₂ := ev_same (p := seen s y.2.1 = some (some y.2.2)) old one ⟨code_inj, congrArg _⟩
    have t : Ev E v (seen s y.2.1 = none ∨ seen s y.2.1 = some (some y.2.2)) (sized 2) _ _ := inferInstance
    have new := Ev.branch (e := some (if seen s y.2.1 = none ∨ seen s y.2.1 = some (some y.2.2) then some y.2.2 else none)) (r := sized (big W)) t (fun _ => test_zero)
      (fun e => by rw [if_pos e]; exact one) fun e => by
        rw [if_neg e]; exact rd (.pair (.num 1) (.num 0)) 4 ⟨rfl, by change 4 ≤ 2 * W + 2 ^ 19; omega⟩
    refine ((ev_put 5 (ev_put 6 (ev_put 7 ms (ev_update (ev_nth 7 ms fun _ q => q.seen) kid new)) set) cnt').as ?_).le (by
      conv_lhs => simp
      omega)
    rintro _ ⟨_, z₁, rfl, ⟨_, z₂, rfl, ⟨u, z₃, rfl, x, h₃⟩, h₂⟩, h₁⟩
    refine { x.mono (Nat.le_succ n) with count := ⟨h₁.1, Nat.succ_le_succ x.count.2⟩, opened := fun k => (h₂ k).trans (congrArg code (propext ?_)), seen := fun k => ?_ }
    · dsimp only
      by_cases e : k = (y.1, y.2.1)
      · subst e; simp only [update_self, true_iff]; exact ⟨y.2.2, .head _⟩
      · rw [update_of_ne e]
        exact ⟨fun ⟨o, l⟩ => ⟨o, .tail _ l⟩, fun ⟨o, l⟩ => ⟨o, (List.mem_cons.1 l).resolve_left fun q => e (by rw [← q])⟩⟩
    · have := h₃ k
      dsimp only at this
      rw [seen_cons]
      by_cases e : k = y.2.1
      · subst e; rw [if_pos rfl]; rwa [update_self] at this
      · rw [if_neg e]; rwa [update_of_ne e] at this
  · exact Sized.out.trans (by decide +kernel)
variable [h : Fine F]
include h
theorem budget_le (D : ℕ) : (F.G.row D).B < 2 ^ 21 := by
  have : ∀ e ∈ Rows.table, e.large < 2 ^ 21 ∧ e.small < 2 ^ 21 := by decide
  have := this _ (Rows.entry_mem D)
  change (if F.large then (Rows.entry D).large else (Rows.entry D).small) < _
  split_ifs; exacts [this.1, this.2]
theorem initial_le (D : ℕ) : initial F.G.T (F.G.row D).B D < 2 ^ 53 := (Nat.div_le_self ..).trans_lt (by have := budget_le (F := F) D; omega)
variable (F) in
/-- The first budgets of a maker, from the code of the set of makers. -/
theorem initial_made : Made 8000 fun c => ∀ E (D : Finset (Party F.G)), Ev E (code D) (fun _ : Fin 128 => initial F.G.T (F.G.row #D).B #D) asCode c 100000 := by
  let f (D : Fin 129) : ℕ := initial F.G.T (F.G.row D).B D
  have sz : (code f).size ≤ 129 * (54 + 1) + 1 := size_fn fun D => size_nat (initial_le D)
  have : Sized (quote (code f)) 7096 := ⟨(size_quote _).trans_le sz⟩
  apply Exists.intro
  refine ⟨fun E D => ?_, ?_⟩
  · have l : #D < 129 := Nat.lt_succ_of_le ((card_le_univ D).trans ((Fintype.card_fin _).trans_le (ranges (F := F)).2.2.1))
    have a := Range.ev_nth (E := E) (v := code D) (f := f) (i := ⟨#D, l⟩) (N := 129) le_rfl ⟨_, _, run_quote E _ _, rfl, sz⟩ ((ev_card (ev_id rfl)).as fun _ => id)
    exact (a.comp fun w e => ev_store (N := 128) le_rfl (evTable (N := 128) (hn := up_num le_rfl) (s := fun _ => asCode) (f := fun _ : Fin 128 => f ⟨#D, l⟩)
      (h := fun i => Short.ev_fst e))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The steps -/
variable (F) in
/-- The code plays the calls that `X` names, from the context (the code of the call, the world, the public states). -/
def Plays (k : Codes) (X : Call F.G → Prop) (c : Code) : Prop :=
  ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) T W η φ φ', Parts d J T k W η φ φ' →
  ∀ n (a : Rho × Mat) u s v x, n < 2 ^ 66 → X x → Tame x → (code x).size ≤ W → world a u → memory W n s v →
    Ac J (pair (code x) (pair u v)) (T n s) (inner d a.1 a.2 s x) (ends W n T (s.refused x)) c (stepFee F.N W η φ φ' - 2 ^ 11)
omit h
variable {d : _root_.Flurry.Code G σ R} {T : ℕ → Mem G → Rep σ} {k : Codes} {η : ℕ → ℕ}
theorem stop [Data α] (P : Parts d J T k W η φ φ') (p : Ev lib v s (memory W n) c m) (t : σ) (w : Val) (ht : T n s t w) :
    Ev lib (pair v w) ((none : Option (α × Mem G)), t) (ends W n T s) (.pair (.num 0) (.pair (.comp c .fst) .snd)) (m + 6) :=
  ends_no (mem_up p (Nat.le_succ n)) (P.mono _ _ _ _ _ _ ht (Nat.le_succ n) .rfl)
theorem go [Data α] (P : Parts d J T k W η φ φ') {y : α} {s' s₀} (p : Ev lib v y (sized b) c m) (hb : b + 3 ≤ 2 ^ 23) (p' : Ev lib v s' (memory W (n + 1)) c' m')
    (e : Grown s s' := by exact ⟨List.suffix_refl _, List.suffix_refl _⟩) :
    Ac J v (T n s) (pure (y, s')) (ends W n T s₀) (.pair (.pair (.num 1) (.comp c .fst)) (.pair (.comp c' .fst) .snd)) (m + m' + 11) :=
  ac_done fun t w ht => ends_yes p hb p' (P.mono _ _ _ _ _ _ ht (Nat.le_succ n) e)
theorem unit : Ev E v () (sized 1) (.num 0) 1 := rd _ _ ⟨rfl, le_rfl⟩
theorem tagged [Data α] {t : ℕ} {x : α} (e : (code (t, x)).size ≤ W) : (code x).size ≤ W := le_trans (by rw [size_two]; omega) e
theorem left_le [Data α] [Data β] {x : α} {y : β} (e : (code (x, y)).size ≤ W) : (code x).size ≤ W := le_trans (by rw [size_two]; omega) e
include h
theorem fee_ge (N W η φ φ') : φ + N * φ' + (4 * N + 16) * η (2 * big W) + 2 ^ 33 + 2 ^ 9 * big W + 2 ^ 10 * W ≤ stepFee N W η φ φ' - 2 ^ 11 := by
  have := Nat.mul_le_mul_right (big W) (show 2 ^ 10 ≤ 2 ^ 10 * (N + 1) by omega)
  have : big W = 2 * W + 2 ^ 19 := rfl
  unfold stepFee; generalize big W = x at *; generalize η _ = y; omega
theorem ev_all {ok : Party F.G → Prop} {t : Val} (p : table (sized 10) ok t) : Ev E (pair v t) (∀ j, ok j) (sized 2)
    (upToBy (.num F.N) (.num 1) (.ite .snd (.comp (ap .get (.comp .snd .fst) .snd) .fst) (.num 0))) 20000 := by
  have hn := up_num (E := E) (v := pair v t) (ranges (F := F)).2.2.1
  have h (i : Held (sized (wd 128) : Rep (Fin F.N))) := ev_get (E := E) (v := pair (pair v t) i.w) (rd (.comp .snd .fst) 3 p) (ev_snd i.ok)
  exact (evAll (hn := hn) (h := h)).le (by decide +kernel)
end Cost.Flurry
