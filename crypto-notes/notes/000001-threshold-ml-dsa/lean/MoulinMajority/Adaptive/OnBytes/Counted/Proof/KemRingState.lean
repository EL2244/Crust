import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingRead
/-! # The solver adds an encapsulation, and a host falls -/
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
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {j p m m' n : ℕ} {s : Keys G} {l : List (Capsule G)} {x : Capsule G} {h : Party G}

theorem ev_succ (h : Ev E v n cnt c m) (e : n < 2 ^ 299) : Ev E v (n + 1) cnt (ap .add c (.num 1)) (m + 310) :=
  ((inferInstance : Ev E v (n + 1) _ _ _).as fun _ q => And.intro q.1 (q.1 ▸ Counted.Programs.size_le_of_lt (d := 300) (by omega))).le (by omega)
theorem ev_cons {d : List ℕ} (h : Ev E v n cnt c m) (h' : Ev E v d (listOf cnt) c' m') : Ev E v (n :: d) (listOf cnt) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, q, q'⟩ => e ▸ many.cons q q'
theorem find_push {q : Capsule G → Bool} : (l ++ [x]).findIdx? q = if q x then some ((l.findIdx? q).getD l.length) else l.findIdx? q := by
  rw [List.findIdx?_append]; cases l.findIdx? q <;> cases e : q x <;> simp [e]
theorem count_push {q : Capsule G → Bool} : (l ++ [x]).countP q = if q x then l.countP q + 1 else l.countP q := by cases e : q x <;> simp [e]
theorem apart {α γ : Type} {a : α} {b : γ} {z : α × γ} {d} (g : z ≠ (a, b)) : ¬ @decide (a = z.1 ∧ b = z.2) d = true :=
  fun o => g (Prod.ext (of_decide_eq_true o).1.symm (of_decide_eq_true o).2.symm)
theorem twice_push : (¬ (l.map (·.ct)).Nodup ∨ ¬ withCt l x.ct = none) ↔ ¬ ((l ++ [x]).map (·.ct)).Nodup := by
  simp [withCt, List.nodup_append]; tauto
abbrev fullR : Rep (Capsule G) := fun x => Cost.both seat (Cost.both seat (Cost.both (sized (2 ^ 14)) (Cost.both (sized 258) (sized 258))))
  (x.sender, x.host, x.ct, x.key, x.coins)
theorem more_made : Made 700 fun g => ∀ E G (l : List (Capsule G)) x t u, madeAt l t → fullR x u → l.length < 2 ^ 299 →
    Ev E (pair t u) (l ++ [x]) madeAt g 180000 := by
  apply Exists.intro; refine ⟨fun E G l x t u h h' e => ?_, ?_⟩
  · have T : Ev E (pair t u) l madeAt .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have A : Ev E (pair t u) x.sender seat (.comp .fst .snd) 3 := ⟨_, _, rfl, h'.1, le_rfl⟩
    have B : Ev E (pair t u) x.host seat (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, h'.2.1, le_rfl⟩
    have C : Ev E (pair t u) x.ct (sized (2 ^ 14)) (.comp (placeCode 2) .snd) 7 := ⟨_, _, rfl, h'.2.2.1, le_rfl⟩
    have K : Ev E (pair t u) x.key (sized 258) (.comp (placeCode 3) .snd) 9 := ⟨_, _, rfl, h'.2.2.2.1, le_rfl⟩
    have O : Ev E (pair t u) x.coins (sized 258) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) .snd) 9 := ⟨_, _, rfl, h'.2.2.2.2, le_rfl⟩
    have L := T.place 0 fun _ q => q.1
    have N := T.place 3 fun _ q => q.2.2.2.1
    have F := T.place 4 fun _ q => q.2.2.2.2.1
    have W := T.place 5 fun _ q => q.2.2.2.2.2.1
    have D := T.place 6 fun _ q => q.2.2.2.2.2.2.1
    have S := T.place 7 fun _ q => q.2.2.2.2.2.2.2
    have off {z : ℕ} (e : z ≠ l.length) : (l ++ [x])[z]? = l[z]? := by
      rw [List.getElem?_append]; split_ifs with g; exacts [rfl, by rw [List.getElem?_eq_none (l := l) (by omega), List.getElem?_eq_none (by simp; omega)]]
    have F' := table.get F (evPair B C)
    have W' := table.get W C
    have a₁ := table.put (f' := capAt (l ++ [x])) (T.place 1 fun _ q => q.2.1) L (Ev.want (e := some (x.sender, x.host, x.ct, x.key)) (r := maybe capR))
      (by simp [capAt]) fun z g => by rw [capAt, off g, capAt]
    have a₂ := table.put (f' := coinsAt (l ++ [x])) (T.place 2 fun _ q => q.2.2.1) L
      (Ev.want (e := some (x.sender, x.coins)) (r := maybe (Cost.both seat (sized 258)))) (by simp [coinsAt]) fun z g => by rw [coinsAt, off g, coinsAt]
    have a₃ := table.put (f' := sentTo (l ++ [x])) N (evPair A B) (ev_succ (table.get N (evPair A B)) (List.countP_le_length.trans_lt e))
      (count_push.trans (if_pos (decide_eq_true ⟨rfl, rfl⟩))) fun z g => count_push.trans (if_neg (apart g))
    have a₄ := table.put (f' := gotBy (l ++ [x])) F (evPair B C) (Ev.want (e := some ((gotBy l (x.host, x.ct)).getD l.length)) (r := maybe (sized (max 301 301))))
      (find_push.trans (if_pos (decide_eq_true ⟨rfl, rfl⟩))) fun z g => find_push.trans (if_neg (apart g))
    have a₅ := table.put (f' := withCt (l ++ [x])) W C (Ev.want (e := some ((withCt l x.ct).getD l.length)) (r := maybe (sized (max 301 301))))
      (find_push.trans (if_pos (decide_eq_true rfl))) fun z g => find_push.trans (if_neg fun o => g (of_decide_eq_true o).symm)
    have a₆ := (Ev.want (E := E) (v := pair t u) (e := ¬ (l.map (·.ct)).Nodup ∨ ¬ withCt l x.ct = none) (r := sized 2)).test twice_push
    have a₇ := table.put (f' := fun h => (endsOf (l ++ [x]) h).reverse) (table.put (f' := fun h => if h = x.host then l.length :: (endsOf l h).reverse
      else (endsOf l h).reverse) S B (ev_cons L (table.get S B)) (if_pos rfl) fun _ g => if_neg g) A (ev_cons L (table.get S A))
      (by simp [ends_push]) fun z g => by by_cases o : z = x.host <;> simp [ends_push, g.symm, o, eq_comm]
    exact (((ev_succ L e).two (a₁.two (a₂.two (a₃.two (a₄.two (a₅.two (a₆.two (a₇.two Counted.Programs.evEnd)))))))).as (by
      rintro _ ⟨_, _, rfl, q₀, _, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃, _, _, rfl, q₄, _, _, rfl, q₅, _, _, rfl, q₆, _, _, rfl, q₇, -⟩
      exact ⟨List.length_append ▸ q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩)).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
section
variable {t u : Val}
theorem ev_part (i : ℕ) : Ev E (pair t u) () (fun _ w => w = place i t) (.comp (placeCode i) .fst) (2 * i + 3) :=
  evAfter (n := 2 * i + 1) (k := 1) ⟨_, _, Adaptive.Code.run_place i t, rfl, le_rfl⟩ rfl
theorem push_made : Made 800 fun g => ∀ E G j p (s : Keys G) x t u, keys j p s t → s.2.2.2 = false → fullR x u → j < 2 ^ 299 → x.sender ∉ s.1.down →
    x.host ∉ s.1.down → Ev E (pair t u) ({ s.1 with made := s.1.made ++ [x] }, s.2.1, s.2.2.1, false) (keys (j + 1) (p + 2 * visit)) g 180100 := by
  apply Exists.intro; refine ⟨fun E G j p s x t u h e h' l a a' => ?_, ?_⟩
  · refine (Adaptive.Code.ev_six (ev_part 0) (Adaptive.Code.use2 (ev_part 1) (ev_snd h') fun _ _ q q' =>
      q ▸ more_made.spec E G _ x _ _ h.2.2.1 q' (h.1.1.few.trans_lt l)) (ev_part 2) (ev_part 3) (ev_part 4) (ev_part 5) ?_).le (by norm_num)
    rintro _ _ _ _ _ _ rfl q rfl rfl rfl rfl
    have g := h.1.1
    refine ⟨⟨⟨by simpa using g.few, ⟨g.shown.1, fun n o => by have := g.shown.2 n o; simp; omega⟩, fun i o n ⟨y, b, b'⟩ => ?_⟩, ?_⟩, h.2.1, q, h.2.2.2.1,
      ⟨h.2.2.2.2.1.1, h.2.2.2.2.1.2.1, firstAt_push g.shown.2 ▸ h.2.2.2.2.1.2.2⟩, h.2.2.2.2.2.1.le (h.2.2.2.2.2.1.1.trans (Nat.le_succ j)), e ▸ h.2.2.2.2.2.2⟩
    · rcases lt_or_ge n s.1.made.length with d | d
      · exact g.down i o n ⟨y, by rwa [Option.mem_def, List.getElem?_append_left d] at b, b'⟩
      · rw [Option.mem_def, List.getElem?_append_right d] at b
        obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? b)
        exact b'.elim (fun d => absurd (d ▸ o) a) fun d => absurd (d ▸ o) a'
    · have := h.1.2
      rw [owed, count_push, count_push, if_pos (decide_eq_true a), if_pos (decide_eq_true a')]
      exact le_of_eq_of_le (by rw [owed]; ring) (Nat.add_le_add_right this _)
  · exact Sized.out.trans (by decide +kernel)
theorem show_made : Made 300 fun g => ∀ E G (l : List (Capsule G)) sh n x a t u, table (maybe capR) (capAt l) a → shownAt l sh t → cnt n u →
    l[n]? = some x → sh.length < 2 ^ 299 → Ev E (pair (pair a t) u) (sh ++ [n]) (shownAt l) g 70000 := by
  apply Exists.intro; refine ⟨fun E G l sh n x a t u h₀ h h' e b => ?_, ?_⟩
  · have T : Ev E (pair (pair a t) u) sh (shownAt l) (.comp .snd .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have N : Ev E (pair (pair a t) u) n cnt .snd 1 := ev_snd h'
    have X := table.get (⟨_, _, rfl, h₀, le_rfl⟩ : Ev E (pair (pair a t) u) _ _ (.comp .fst .fst) 3) N
    rw [capAt, e] at X
    have K : Ev E (pair (pair a t) u) (x.key, x.ct) (sized (258 + 2 ^ 14 + 1)) _ _ := X.comp fun w q => evPair
      (⟨_, _, rfl, q.2.2.2.2, le_rfl⟩ : Ev E w x.key _ (.comp .snd (.comp .snd (.comp .snd .snd))) 7)
      (⟨_, _, rfl, q.2.2.2.1, le_rfl⟩ : Ev E w x.ct _ (.comp (placeCode 2) .snd) 7)
    have L := T.place 1 fun _ q => q.2.1
    have F := T.place 2 fun _ q => q.2.2
    have F' := table.get F K
    have P := table.put (f' := firstAt l (sh ++ [n])) F K (Ev.want (e := some ((firstAt l sh (x.key, x.ct)).getD (n, sh.length)))
      (r := maybe (Cost.both (sized (max 301 301)) (sized (max 301 301))))) (by rw [firstAt_show e, if_pos rfl]) fun z g => by rw [firstAt_show e, if_neg g]
    exact ((Adaptive.Code.ev_three ((T.place 0 fun _ q => q.1).insert (s' := sh ++ [n]) N (by simp [or_comm])) (ev_succ L b) P).as (by
      rintro _ ⟨_, _, _, rfl, q, q', q''⟩; exact ⟨q, List.length_append ▸ q', q''⟩)).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
end
def fallen (r : Ring G) (h : Party G) : Ring G :=
  { r with down := r.down ++ [h], shown := r.shown ++ (List.range r.made.length).filter fun n => n ∉ r.shown ∧ Ends r.made h n }
theorem Good.fall {r : Ring G} (g : Good j r) : Good j (fallen r h) := by
  refine ⟨g.few, ⟨List.nodup_append.2 ⟨g.shown.1, List.nodup_range.filter _, fun a o b o' e => ?_⟩, fun n o => ?_⟩, fun i o n e => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at o'; exact o'.2.1 (e ▸ o)
  · exact (List.mem_append.1 o).elim (g.shown.2 n) fun o => List.mem_range.1 (List.mem_filter.1 o).1
  · by_cases d : n ∈ r.shown
    · exact List.mem_append_left _ d
    · obtain rfl : i = h := List.mem_singleton.1 ((List.mem_append.1 o).resolve_left fun o => d (g.down i o n e))
      obtain ⟨y, b, -⟩ := id e
      exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 b).1, decide_eq_true ⟨d, e⟩⟩)
/-- The shown encapsulations after the first fall of h. -/
theorem shows_made : Made 600 fun g => ∀ E G j p (s : Keys G) h t u, keys j p s t → seat h u → j < 2 ^ 290 →
    Ev E (pair t u) (fallen s.1 h).shown (shownAt s.1.made) g ((endsOf s.1.made h).length * visit + 600) := by
  apply Exists.intro; refine ⟨fun E G j p s h t u q q' b => ?_, ?_⟩
  · have T : Ev E (pair t u) s (keys j p) .fst 1 := ⟨_, _, rfl, q, le_rfl⟩
    have A := table.get ((ev_made T).place 7 fun _ q => q.2.2.2.2.2.2.2) (ev_snd q')
    have A : Ev E (pair t u) (endsOf s.1.made h).reverse (many cnt (endsOf s.1.made h).length) _ _ := A.as fun _ q => q.le (by simp)
    have few : (endsOf s.1.made h).length ≤ j := ((List.length_filter_le ..).trans_eq List.length_range).trans q.1.1.few
    have := Nat.size_le.2 (few.trans_lt b)
    have := q.1.1.short
    have B := Ev.walk (e := (fallen s.1 h).shown) (s₁ := shownAt s.1.made) (fun d => shownAt s.1.made (s.1.shown ++ d.filter (· ∉ s.1.shown)))
      (List.reverse_reverse (endsOf s.1.made h) ▸ (inferInstance : Ev E _ (endsOf s.1.made h).reverse.reverse _ _ _)) (ev_shown T) (fun _ g => by simpa using g)
      (fun d y d' e a w o g => (evMem (h := ((ev_shown T).place 0 fun _ q => q.1).inRound.inRound) (h' := ev_snd o)).branch (fun _ => test_zero)
        (fun i => (Ev.soFar g).as fun _ g => by simpa [i] using g) fun i => by
          obtain ⟨x, z, -⟩ : Ends s.1.made h y := of_decide_eq_true (List.mem_filter.1 (show y ∈ endsOf s.1.made h by simp [e])).2
          have : d.length ≤ j := le_trans (by simp [e]) few
          have := List.length_filter_le (· ∉ s.1.shown) d
          exact ((((ev_caps T).inRound.inRound.two (Ev.soFar g)).two (ev_snd o)).comp fun _ ⟨_, _, e₁, ⟨_, _, e₂, a₁, a₂⟩, a₃⟩ => e₁ ▸ e₂ ▸
            show_made.spec E G _ _ y x _ _ _ a₁ a₂ a₃ z (by rw [List.length_append]; omega)).as fun _ g => by simpa [i] using g)
      fun _ g => by simpa only [fallen, endsOf, List.filter_filter, Bool.decide_and] using g
    refine B.le ?_
    have key {n a b : ℕ} (e : a + b ≤ visit) : n * a + n * b ≤ n * visit := (Nat.mul_add ..).ge.trans (Nat.mul_le_mul_left n e)
    have := key (n := (endsOf s.1.made h).length) (a := 5 + (endsOf s.1.made h).length.size + 23) (b := 70641 + (endsOf s.1.made h).length.size + 23)
      (by unfold visit; omega)
    conv_lhs => norm_num
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem fall_made : Made 900 fun g => ∀ E G j p (s : Keys G) h t u, keys j p s t → s.2.2.2 = false → seat h u → j < 2 ^ 290 → ∃ n ≤ p,
    Ev E (pair t u) ((s.1.seeds h, fun n => (s.1.made[n]?.filter (·.sender = h)).elim [] (·.coins)), fallen s.1 h, s.2.1, s.2.2.1, false)
      (Cost.both (ringReply (true, .fall h)) (keys j (p - n))) g (n + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun E G j p s h t u q e q' b => ⟨if h ∈ s.1.down then 0 else (endsOf s.1.made h).length * visit, ?_, ?_⟩, ?_⟩
  · split_ifs with d
    exacts [Nat.zero_le _, (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (owed_fall d []))).trans ((Nat.le_add_right ..).trans q.1.2)]
  · have T : Ev E (pair t u) s (keys j p) .fst 1 := ⟨_, _, rfl, q, le_rfl⟩
    have D : Ev E (pair t u) s.1.down asSet _ _ := T.place 2 fun _ q => q.2.2.2.1
    have R : Ev E (pair t u) (s.1.seeds h, fun n => (s.1.made[n]?.filter (·.sender = h)).elim [] (·.coins)) (ringReply (true, .fall h)) _ _ :=
      evBoth (table.get (ev_seeds T) (ev_snd q')) ((ev_made T).place 2 fun _ q => ⟨_, q.2.2.1, fun n => by
          unfold coinsAt; dsimp only; cases s.1.made[n]?; exacts [rfl, by simp only [Option.filter, Option.map]; split_ifs <;> rfl]⟩)
    have S : Ev E (pair t u) (fallen s.1 h).shown (shownAt s.1.made) _ _ :=
      (evMem (h := D) (h' := ev_snd q')).branch (m'' := (if h ∈ s.1.down then 0 else (endsOf s.1.made h).length * visit) + 600) (fun _ => test_zero)
        (fun d => (ev_shown T).as fun _ g => by
          rw [fallen, List.filter_eq_nil_iff.2 fun n _ o => (of_decide_eq_true o).1 (q.1.1.down h d n (of_decide_eq_true o).2), List.append_nil]; exact g)
        fun d => (shows_made.spec E G j p s h t u q q' b).le (by rw [if_neg d])
    refine (evBoth R (Adaptive.Code.ev_six (ev_part 0) (ev_part 1) (D.insert (s' := s.1.down ++ [h]) (ev_snd q') (by simp [or_comm])) S (ev_part 4)
      (ev_part 5) ?_)).le (by omega)
    rintro _ _ _ _ _ _ rfl rfl a a' rfl rfl
    refine ⟨⟨q.1.1.fall, ?_⟩, q.2.1, q.2.2.1, a, a', q.2.2.2.2.2.1, e ▸ q.2.2.2.2.2.2⟩
    refine Nat.le_sub_of_add_le (le_trans ?_ q.1.2)
    rw [Nat.add_right_comm]
    refine Nat.add_le_add_right ?_ _
    split_ifs with d
    · have sub (a : Party G) (o : decide (a ∉ s.1.down ++ [h]) = true) : decide (a ∉ s.1.down) = true :=
        decide_eq_true fun i => of_decide_eq_true o (List.mem_append_left _ i)
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right _ (add_le_add (List.countP_mono_left fun _ _ => sub _) (List.countP_mono_left fun _ _ => sub _))
    · exact (Nat.add_mul ..).ge.trans (Nat.mul_le_mul_right _ (owed_fall d _))
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
