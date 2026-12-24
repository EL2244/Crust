import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingRep
/-! # The solver reads a point and logs it -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open Counted.Kem (Asked)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open MoulinMajority.Adaptive.Code (table.put table.get)
open Query (earlier)
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ c₄ : Code} {a b j p m m' m'' m₃ m₄ β f f' f'' : ℕ} {s : Keys G} {key y : Bytes}

theorem ends_made : Made 400 fun g => ∀ E b y u, sized b y u → Ev E u (ends y) tailR g (17 * b + b / 16 + 2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E b y u h => ?_, ?_⟩
  · have : Has (sized b) y u := ⟨h⟩
    have short (v) (z : Bytes) {c m} (h : Ev E v (z.drop (z.length - 1568)) (sized b) c m) : Ev E v (z.rtake 1568) (sized 12546) c m :=
      h.as fun _ q => sized_pack.2 ⟨q.1, by simp [List.rtake]; omega⟩
    have := Query.size_le b
    have A : ∀ z : Held (sized b : Rep Bytes), Ev E (pair u z.w) (y.rtake 1568, z.a.rtake 1568) tailR _ _ :=
      fun z => evBoth (short _ y Ev.want) (short _ z.a Ev.want)
    exact (Ev.keep (x := y.take (y.length - 1571)) Ev.wantCode fun t q => A ⟨_, t, q⟩).le (by simp +ground only [wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
def aim (f : Bytes × Bytes → Option (ℕ × ℕ)) (key : Bytes) (t : Tails) : Bytes ⊕ ℕ := (earlier (f (key, t.1)) (f (key, t.2))).elim (.inl key) .inr
theorem aim_made : Made 400 fun g => ∀ E a (f : Bytes × Bytes → Option (ℕ × ℕ)) key (t : Tails) u u' u'', table (maybe (Cost.both cnt cnt)) f u →
    sized a key u' → tailR t u'' → Ev E (pair (pair u u') u'') (aim f key t) (either (sized a) cnt) g (4 * a + 51200) := by
  apply Exists.intro; refine ⟨fun E a f key t u u' u'' h h' h'' => ?_, ?_⟩
  · have : Has (table (maybe (Cost.both cnt cnt))) f u := ⟨h⟩
    have : Has (sized a) key u' := ⟨h'⟩
    have : Has tailR t u'' := ⟨h''⟩
    exact Ev.mono (r := either (sized _) (sized _)) (by unfold aim earlier; infer_instance) (fun _ q => by simpa using q) (by omega)
  · exact Sized.out.trans (by decide +kernel)
section
variable (h : Ev E v s (keys j p) c m)
include h
theorem ev_seeds : Ev E v s.1.seeds (table (sized 514)) (.comp (.comp .fst .fst) c) (m + 3 + 1) := h.comp fun _ q => ⟨_, _, rfl, q.2.1.1, le_rfl⟩
theorem ev_made : Ev E v s.1.made madeAt (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ q => q.2.2.1
theorem ev_shown : Ev E v s.1.shown (shownAt s.1.made) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ q => q.2.2.2.2.1
theorem ev_caps : Ev E v (capAt s.1.made) (table (maybe capR)) (.comp (placeCode 1) (.comp (placeCode 1) c)) (m + 8) := (ev_made h).place 1 fun _ q => q.2.1
theorem ev_stop : Ev E v s.2.2.2 (sized 2) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ q => q.2.2.2.2.2.2
/-- The key or the number under which a call in the open reads. -/
theorem ev_point (h' : Ev E v key (sized a) c' m') (h'' : Ev E v (ends y) tailR c'' m'') : Ev E v (s.1.point true key y).1 (either (sized a) cnt)
    (.comp aim_made.code (.pair (.pair (.comp (placeCode 2) (.comp (placeCode 3) c)) c') c'')) (m + m' + m'' + 4 * a + 51300) :=
  point_eq key y ▸ (((((ev_shown h).place 2 fun _ q => q.2.2).two h').two h'').comp fun _ ⟨_, _, e, ⟨_, _, e', q, q'⟩, q''⟩ =>
    e ▸ e' ▸ aim_made.spec E a _ key _ _ _ _ q q' q'').le (by omega)
end
theorem under_made : Made 700 fun g => ∀ E G j p (s : Keys G) n y t u u', keys j p s t → cnt n u → tailR (ends y) u' →
    Ev E (pair (pair t u) u') (s.1.under true n y).1 (either (sized 258) cnt) g 54000 := by
  apply Exists.intro; refine ⟨fun E G j p s n y t u u' h h' h'' => ?_, ?_⟩
  · have T : Ev E (pair (pair t u) u') s (keys j p) (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have N : Ev E (pair (pair t u) u') n cnt (.comp .snd .fst) 3 := ⟨_, _, rfl, h', le_rfl⟩
    have S := evMem (h := (ev_shown T).place 0 fun _ q => q.1) (h' := N)
    have K : Ev E (pair (pair t u) u') (s.1.made[n]?.elim [] (·.key)) (sized 258) _ _ :=
      (Ev.caseOption (r' := sized 258) (fun o : Option (Cap G) => o.elim ([] : Bytes) (·.2.2.2)) (table.get (ev_caps T) N) (evCode (e := ([] : Bytes)))
        fun z => evCode (e := z.a.2.2.2)).as fun _ q => by
        unfold capAt at q; cases e : s.1.made[n]? <;> rw [e] at q <;> exact q
    refine' (S.branch (fun _ => test_zero) (fun e => ?ga) fun e => ?gb).le ?gc
    case ga => rw [Ring.under, if_neg (by simp [e])]; exact ev_point T K (ev_snd h'')
    case gb => rw [Ring.under, if_pos (by simp [e])]; exact (N.tag 1 fun _ q => ⟨rfl, q⟩)
    case gc => norm_num [size_lit]
  · exact Sized.out.trans (by decide +kernel)
/-- The state after a read of the point x, whatever list d of tried ciphertexts the ring then has. -/
theorem log_made : Made 200 fun g => ∀ E G a j p (s : Keys G) (x : PairPoint) d t u u', keys j p s t → s.2.2.2 = false → either (sized a) cnt x.1 u →
    tailR (ends x.2) u' → Ev E (pair (pair t u) u') ({ s.1 with tried := d }, s.2.1, x :: s.2.2.1, false) (keys (j + 1) (p + final)) g (8 * a + a / 64 + 400) := by
  apply Exists.intro; refine ⟨fun E G a j p s x d t u u' h e h' h'' => ?_, ?_⟩
  · have T (i) : Ev E (pair (pair t u) u') () (fun _ w => w = place i t) (.comp (placeCode i) (.comp .fst .fst)) (3 + (2 * i + 1) + 1) :=
      (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (pair t u) u') () (fun _ w => w = t) (.comp .fst .fst) 3).place i fun _ q => congrArg _ q
    have := Query.size_le a
    have K : Ev E (pair (pair t u) u') (x.1.map (·.take 33) id) (either (sized 266) cnt) _ _ :=
      Ev.caseSum (Sum.map (·.take 33) id) (⟨_, _, rfl, h', le_rfl⟩ : Ev E _ x.1 _ (.comp .snd .fst) 3)
        (fun z => (Ev.wantCode (e := z.a.take 33)).tag 0 fun _ q => ⟨rfl, q⟩) fun z => (ev_snd z.ok).tag 1 fun _ q => ⟨rfl, q⟩
    refine (Adaptive.Code.ev_six (T 0) (T 1) (T 2) (T 3) ((evBoth K (ev_snd h'')).two (T 4)) (T 5) ?_).le (by simp +ground only [wd_eq]; omega)
    rintro _ _ _ _ _ _ rfl rfl rfl rfl ⟨_, _, rfl, q, rfl⟩ rfl
    exact ⟨⟨⟨h.1.1.few.trans (Nat.le_succ j), h.1.1.shown, h.1.1.down⟩, by have := h.1.2; simp only [List.length_cons, Nat.succ_mul]; exact (Nat.add_assoc ..).ge.trans (Nat.add_le_add_right this _)⟩,
      h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, many.cons q h.2.2.2.2.2.1, e ▸ h.2.2.2.2.2.2⟩
  · exact Sized.out.trans (by decide +kernel)
abbrev cellCode (c c' : Code) : Code := onTag c (.pair (.num 0) (.pair (.num 2) (.pair .snd (.pair (.num 1) (.comp c' .fst)))))
  (.pair (.num 1) (.pair (.num 0) (.pair .snd (.pair (.num 1) (.comp c' .fst)))))
theorem ev_cell {x : PairPoint} (h : Ev E v x.1 (either (sized a) cnt) c m) (h' : Ev E v x.2 (sized b) c' m') :
    Ev E v (pointCell x) (sized (max a 301 + b + 11)) (cellCode c c') (m + m' + 32) :=
  (Ev.caseSum (fun e => pointCell (e, x.2)) h
    (fun z => (evPair (ev_num 0 1) (evPair (ev_num 2 3) (evPair (ev_snd z.ok) (evPair (ev_num 1 2) h'.inRound)))).as
      fun _ q => And.intro q.1 (q.2.trans (by omega)))
    fun z => (evPair (ev_num 1 2) (evPair (ev_num 0 1) (evPair (ev_snd z.ok) (evPair (ev_num 1 2) h'.inRound)))).as
      fun _ q => And.intro q.1 (q.2.trans (by omega))).le (by omega)
abbrev low (β f f' f'' : ℕ) := asking (gamePort f) (cellPort β f' f'')
theorem ex_cell {i : Bool} {x : PairPoint} (h : Ev E v i (sized 2) c m) (h' : Ev E v (pointCell x) (sized b) c' m')
    (l : b ≤ if i then 2 ^ 15 else big β + 2 ^ 13) : Cost.Ex E δ (low β f f' f'') v (ringOut i (.inr x)) (if i then stream else heads)
      (.comp .ask (.pair (.num 1) (.pair c c'))) (m + m' + b + (if i then f' else f'') + 12) := by
  have key : Cost.Ex E δ (low β f f' f'') v (call (.inr (i, pointCell x))) ((low β f f' f'').reply (.inr (i, pointCell x))) _ _ :=
    asked (s := b + 6) (f := if i then f' else f'') (evPair (ev_num 1 2) (evPair h h')) fun _ q => by
      obtain ⟨_, _, -, u, -⟩ := h'.out
      exact ⟨⟨_, congrArg _ q.1, rfl, (u.1 ▸ u.2).trans l⟩, q.2.trans (by omega), le_rfl⟩
  obtain ⟨_ | _, y⟩ := x <;> cases i <;> exact exLe key (by omega)
/-- A read of the point x, from the state, the flag, the key or number of x, the tails and the input. -/
theorem read_made : Made 400 fun g => ∀ E δ β f f' f'' G a b j p (s : Keys G) i (x : PairPoint) d t u₀ u₁ u₂ u₃, keys j p s t → s.2.2.2 = false →
    sized 2 i u₀ → either (sized a) cnt x.1 u₁ → tailR (ends x.2) u₂ → sized b x.2 u₃ → max a 301 + b + 11 ≤ (if i then 2 ^ 15 else big β + 2 ^ 13) →
    Cost.Ex E δ (low β f f' f'') (pair (pair (pair t u₁) u₂) (pair u₀ u₃))
      ((fun u => (u, { s.1 with tried := d }, s.2.1, x :: s.2.2.1, false)) <$> ringOut i (.inr x))
      (Cost.both (if i then stream else heads) (keys (j + 1) (p + final))) g (10 * a + b + (if i then f' else f'') + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E δ β f f' f'' G a b j p s i x d t u₀ u₁ u₂ u₃ h e h₀ h₁ h₂ h₃ l => ?_, ?_⟩
  · refine exLe (exMap (ex_cell (⟨_, _, rfl, h₀, le_rfl⟩ : Ev E _ i _ (.comp .fst .snd) 3)
      (ev_cell (⟨_, _, rfl, h₁, le_rfl⟩ : Ev E _ x.1 _ (.comp .snd (.comp .fst .fst)) 5) (⟨_, _, rfl, h₃, le_rfl⟩ : Ev E _ x.2 _ (.comp .snd .snd) 3)) l)
      fun z => evBoth (ev_snd z.ok) (((log_made.spec E G a j p s x d t u₁ u₂ h e h₁ h₂).inRound).inRound)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver

