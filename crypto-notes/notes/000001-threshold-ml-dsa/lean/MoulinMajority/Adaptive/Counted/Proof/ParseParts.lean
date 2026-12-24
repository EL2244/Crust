import MoulinMajority.Adaptive.Counted.Proof.ShowSaid
/-! # Written lists, loaded into tables -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Words
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {α X Y Z : Type} {E : Library} {v : Val} {c q : Code} {b k m n s N : ℕ}

theorem put_size {t x y : Val} (hx : x.size ≤ b) : (t.put x.path y).size ≤ t.size + 4 * b + y.size := by
  have := size_put y x.path t; have := length_path x; omega
abbrev placesCode (c : Code) : Code := .comp .snd (walk c (.pair (.num 0) (.num 0)) (.pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1))
  (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd .fst)) .snd))))
/-- A list as a table on its places. -/
theorem ev_places {l : List α} {r : Cost.Rep α} {x : α} [t : Narrow' r s] [z : Blank r x] [hk : Bits N k] (h : Ev E v l (many r N) c m) :
    Ev E v (fun i => l.getD i x) (fits (N * (4 * k + s) + 1) (table r)) (placesCode c) (m + N * (4 * k + 50) + 21) := by
  have hN : N.size + 1 ≤ k := wd_eq N ▸ hk.out
  refine (Ev.comp (m' := 1) (e := ()) (r := fun _ u => fits (N * (4 * k + s) + 1) (table r) (fun i => l.getD i x) u.snd)
    (h.walk (x := ()) (s₀ := fun _ u => u = pair (num 0) (num 0)) (m' := 3) (m'' := 3 * k + 27)
      (fun d u => ∃ o, u = pair (num d.length) o ∧ fits (d.length * (4 * k + s) + 1) (table r) (fun i => d.getD i x) o) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun _ e => ⟨_, e, fun _ => (get_zero _).symm ▸ z.out, by simp [Val.size]⟩) (fun d y _ e u _ p ⟨o, e', g⟩ => ?_)
      fun _ ⟨_, e, g⟩ => e ▸ ⟨g.1, g.2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long))⟩) fun _ g => ⟨_, _, rfl, g, le_rfl⟩).le
    (by have := Nat.mul_le_mul_left N (show 3 * k + 27 + N.size + 23 ≤ 4 * k + 50 by omega); omega)
  have hd := Nat.size_le_size (done_lt e h.long).le
  subst e'
  refine ⟨pair (num (d.length + 1)) (o.put (num d.length).path u), _, rfl, ⟨o.put (num d.length).path u, by simp, fun i => ?_, ?_⟩,
    by simp only [Val.fst, Val.snd, Val.nat, Val.size, Nat.size_one]; omega⟩
  · show r ((d ++ [y]).getD i x) ((o.put (num d.length).path u).get (num i).path)
    rw [get_put]; split_ifs with e
    · rw [Val.num.inj e]; simpa using p
    · have : r (d.getD i x) (o.get (num i).path) := g.1 i
      rcases lt_or_gt_of_ne fun e' : i = d.length => e (e' ▸ rfl) with l | l
      · rwa [List.getD_append _ _ _ _ l]
      · rw [List.getD_eq_default _ _ (show (d ++ [y]).length ≤ i by simpa using l)]; rwa [List.getD_eq_default _ _ l.le] at this
  · have := put_size (t := o) (x := num d.length) (y := u) (b := k) (by simp only [Val.size]; omega); have := g.2; have := t.out _ _ p
    simp only [List.length_append, List.length_singleton, Nat.add_mul] at *; omega
abbrev lookupCode (c q : Code) : Code :=
  walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (.num 0) (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.comp q (.comp .snd .snd))))
/-- A list of keys with values as a table, where the first value for a key counts. -/
theorem ev_lookup [Data X] [i : Inj X] {d : BEq X} [LawfulBEq X] {L : List (X × Y)} {g : Y → Z} {x : Z} {r : Cost.Rep Y} {ρ : Cost.Rep Z}
    [t : Narrow' ρ s] [z : Blank ρ x] (h : Ev E v L (many (Cost.both (sized b) r) k) c m) (hq : ∀ y u, r y u → Ev E u (g y) ρ q n) :
    Ev E v (fun j => (L.lookup j).elim x g) (fits (k * (4 * b + s) + 1) (table ρ)) (lookupCode c q) (m + 34 + k * (n + 2 * b + 2 * k.size + 70)) := by
  have R : Ev E v L.reverse _ _ _ := inferInstance
  refine (R.walk (fun d u => fits (d.length * (4 * b + s) + 1) (table ρ) (fun j => (d.reverse.lookup j).elim x g) u)
    (m'' := n + 2 * b + 14) evEnd (fun _ p => p ▸ ⟨fun _ => (get_zero _).symm ▸ z.out, by simp [Val.size]⟩) (fun d y l e u t' p p' => ?_)
    fun _ p => ?_).le (by ring_nf; omega)
  · have A : Ev E (pair (pair v t') u) y.1 (sized b) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have B : Ev E (pair (pair v t') u) y.2 r (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    refine ((Ev.soFar p').op .put (k := 2 * b) (A.two (B.comp (hq _))) ?_).le (by omega)
    rintro o _ z ⟨_, x, rfl, ⟨rfl, hy⟩, z'⟩
    dsimp only at hy
    refine ⟨⟨fun j => ?_, ?_⟩, by simp only [Op.run, Val.fst]; omega⟩
    · simp only [Op.run, Val.fst, Val.snd, get_put, i.out.eq_iff, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [show y = (y.1, y.2) from rfl, List.lookup_cons]
      split_ifs with e
      · simpa [e] using z'
      · simpa [beq_false_of_ne e] using z.1 j
    · have := put_size (t := o) (y := x) hy; have := z.2; have := t.out _ _ z'
      simp only [Op.run, Val.fst, Val.snd, List.length_append, List.length_singleton, Nat.add_mul]; omega
  · rw [List.reverse_reverse, List.length_reverse] at p
    exact ⟨p.1, p.2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long))⟩

/-- The value's own code, where P holds. -/
def coded [Data α] (P : α → Prop) : Cost.Rep α := fun x w => w = code x ∧ P x
theorem many_given [Data X] [Data Y] [h : Cost.Small X b] {L : List (X × Y)} {P : Y → Prop} (e : L.length ≤ k) (e' : ∀ y ∈ L, P y.2) :
    many (Cost.both (sized b) (coded P)) k L (code L) := (many_code fun y m => ⟨⟨rfl, h.out _⟩, rfl, e' y m⟩).le e
theorem elim_getD (o : Option Y) (x : Y) (g : Y → Z) : g (o.getD x) = o.elim (g x) g := by cases o <;> rfl
theorem ev_vector {l : List Twin} [Bits N k] (e : l.length ≤ N) : Ev E (code l) (Counted.vector l) (fits (N * (4 * k + 70) + 1) (table twin))
    (placesCode .id) (1 + N * (4 * k + 50) + 21) :=
  (ev_places (r := fits 70 twin) (x := 0) (ev_id ((many_code fun x _ => ⟨twin_code x, size_twin x⟩).le e))).as fun _ u => ⟨fun i => (u.1 i).1, u.2⟩
theorem vector_made : Made 128 fun c => ∀ E (l : List Twin) u, coded (·.length ≤ 2 ^ 22) l u → Ev E u (Counted.vector l) vals c (2 ^ 30) :=
  ⟨_, fun E l _ ⟨e, h⟩ => by
    subst e
    exact (ev_vector h).mono (fun _ u => ⟨⟨u.1, u.2.trans (by decide)⟩, fun i g => List.getD_eq_default _ _ (h.trans g)⟩) (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem arc_made : Made 256 fun c => ∀ E (l : Counted.Strand) u, coded Counted.Strand.Tidy l u → Ev E u l.read arc c (39 * 2 ^ 29) :=
  ⟨_, fun E l _ ⟨e, h⟩ => by
    subst e
    refine ((ev_lookup (x := 0) (g := fun y (i : Fin (2 ^ 21)) => Counted.vector y i) (ρ := fits (2 ^ 29) (table twin)) (q := placesCode .id) (n := 2 ^ 29)
      (ev_id (many_given (P := (·.length ≤ 2 ^ 21)) h.1 h.2)) fun y _ ⟨e, p⟩ => ?_).as fun _ u => ⟨fun j => ?_, u.2.trans (by decide)⟩).le (by decide +kernel)
    · subst e; exact ((ev_vector p).as fun _ u => ⟨fun i => u.1 i, u.2.trans (by decide)⟩).le (by decide)
    · exact (congrArg (table twin · _) (elim_getD (l.lookup j) [] fun y (i : Fin (2 ^ 21)) => Counted.vector y i)).mpr (u.1 j).1,
    Sized.out.trans (by decide +kernel)⟩
theorem arcs_made : Made 1024 fun c => ∀ E (y : Counted.Strand × Counted.Strand) u, coded (fun y => y.1.Tidy ∧ y.2.Tidy) y u →
    Ev E u (some (y.1.read, y.2.read)) (maybe arcs) c (39 * 2 ^ 30 + 8) :=
  ⟨.pair (.num 1) (.pair (.comp arc_made.code .fst) (.comp arc_made.code .snd)), fun E y _ ⟨e, h⟩ => e ▸
    (((Ev.comp (m := 1) ⟨_, _, rfl, ⟨rfl, h.1⟩, le_rfl⟩ (arc_made.spec E y.1)).two (Ev.comp (m := 1) ⟨_, _, rfl, ⟨rfl, h.2⟩, le_rfl⟩ (arc_made.spec E y.2))).tag 1
      fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨rfl, ⟨p, p'⟩, Nat.succ_le_succ (Nat.add_le_add p.2 p'.2)⟩).le (by simp only [sizes]; omega),
    Sized.out.trans (by decide +kernel)⟩

variable [Fair G]
theorem ev_given {L : List (Party G × Y)} {g : Y → Z} {x : Y} {r : Cost.Rep Y} {ρ : Cost.Rep Z} [Narrow' ρ s] [Blank ρ (g x)]
    (h : Ev E v L (many (Cost.both seat r) 256) c m) (hq : ∀ y u, r y u → Ev E u (g y) ρ q n) (hs : s ≤ 2 ^ 30) :
    Ev E v (fun j => g (Counted.given x L j)) (sparse (g x) ρ) (.pair (toSetCode (walk (walk c (.num 0) (.pair (atCell (.comp .fst .snd)) (.comp .snd .fst)))
      (.num 0) (.pair .snd (.comp .snd .fst)))) (lookupCode c q)) (2 * m + 256 * n + 2 ^ 29) := by
  have S : Ev E v (L.map (·.1)) (many seat 256) _ _ := inferInstance
  refine (((S.toParties ((List.toFinset_card_le _).trans S.long)).two (ev_lookup (x := g x) h hq)).as ?_).le (by simp only [sizes]; omega)
  rintro _ ⟨u, u', rfl, p, p'⟩
  refine ⟨?_, _, p, fun j => (congrArg (ρ · _) (elim_getD (L.lookup j) x g)).mpr (p'.1 j), fun j e => ?_⟩
  · have : u.size ≤ 2 ^ 17 := Narrow'.out _ _ p
    have := p'.2; simp only [Val.size]; omega
  · show g ((L.lookup j).getD x) = _
    rw [List.lookup_eq_none_iff.2 fun y m => by simpa using fun e' : j = y.1 => e (by simpa [e'] using ⟨y.2, m⟩)]; rfl
omit [Fair G]
theorem entries_made : Made 2048 fun c => ∀ (G : Setup) [Fair G] E (l : List (Party G × List Twin)), Counted.Entries l →
    Ev E (code l) (fun j => Counted.vector (Counted.given [] l j)) (sparse 0 vals) c (2 ^ 38 + 2 ^ 30) :=
  ⟨_, fun G _ E l h => have : Blank vals (Counted.vector []) := inferInstanceAs (Blank vals 0)
    (ev_given (ev_id (many_given h.1 h.2)) (vector_made.spec E) le_rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
instance : Narrow' nonce (2 ^ 21 + 1) := ⟨fun x w h => by
  cases x with
  | inl i => have := size_le_of_lt h.2; rw [h.1]; change 2 + (code i).size + 1 ≤ _; omega
  | inr n => rw [h.1]; exact Nat.succ_le_succ h.2⟩
theorem nonces_made : Made 2048 fun c => ∀ (G : Setup) [Fair G] E (l : List (Party G × (ℕ ⊕ ℕ))), l.length ≤ 256 →
    (∀ y ∈ l, y.2.elim (· < 2 ^ 256) (· < 2 ^ 512)) → Ev E (code l) (Counted.given (.inr 0) l) (sparse (.inr 0) nonce) c (2 ^ 30) :=
  ⟨_, fun G _ E l h h' => have : Blank nonce (id (.inr 0)) := ⟨rfl, by simp⟩
    (ev_given (g := id) (q := .ite .fst .snd (.pair (.num 1) .snd)) (n := 6) (ev_id (many_given h h')) (fun y _ ⟨e, p⟩ => by
      subst e
      cases y with
      | inl i => exact ⟨_, _, run_else (m := 1) (n := 4) rfl rfl, ⟨rfl, p.trans (by decide)⟩, le_rfl⟩
      | inr i => exact ⟨_, _, run_then (m := 1) (n := 1) rfl (by simp [code, Val.fst]) rfl, ⟨rfl, (Nat.size_le.2 p).trans (by decide)⟩, by omega⟩)
      (by decide)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem thin_made : Made 256 fun g => ∀ (G : Setup) [Fair G] E (f : Party G → Vals) w, sparse 0 vals f w → Ev E w f (mostly vals) g (2 ^ 19) :=
  ⟨_, fun G _ E f w ⟨_, S, p, q, o⟩ => (evMostly (x := 0) (evSort (h := (⟨_, _, rfl, p, le_rfl⟩ : Ev E w S seatSet .fst 1)))
    (fun z _ => table.get (f := f) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, q, le_rfl⟩ (ev_snd z.ok))
      Ev.blank (fun j e => o j (by simpa using e)) le_rfl).le (by decide), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Words
