import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}

structure Guess where (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes)
structure Ghost where (flag : Bool) (guesses : List Guess)
abbrev Made := ℕ × Dig × ℕ × Bytes × Dig
abbrev Input := ℕ × Dig × ℕ × Bytes
def Made.input (e : Made) : Input := (e.1, e.2.1, e.2.2.1, e.2.2.2.1)
def Made.mac (e : Made) : Dig := e.2.2.2.2
def hit (m m' : List Made) (gh : Ghost) : Bool := match m' with
  | e :: rest => decide (rest = m ∧ e.input ∉ m.map Made.input ∧
      (e.mac ∈ m.map Made.mac ∨ e.mac ∈ gh.guesses.map (·.b.2)))
  | [] => false
def gidOf : Abroad G → Over G → Dig | .corrupt gid, _ => gid | .foreign .., o => o.far.headD 0
def guessOf : Call T → Over G → Option Guess
  | .reload k _ q b, o => some ⟨k, (o.near.head?.map (·.1)).getD 0, number q, b, []⟩
  | .other h w (.unshut j b tail), o => some ⟨h.getRight?.getD 0, gidOf w o, j, b, tail⟩
  | _, _ => none
def Ghost.next (gh : Ghost) (x : Call T) (o o' : Over G) : Ghost :=
  ⟨gh.flag || hit o.made o'.made gh, (guessOf x o').toList ++ gh.guesses⟩

abbrev Tab3 (T : Signer G) := (z : Z3 T) → V3 T z
def macAt (g : Tab3 T) (i : Input) : Dig := g (.inl (.fresh i.1 (.mac i.2.1 i.2.2.1 i.2.2.2)))
def boxAt (g : Tab3 T) (k : ℕ) (d : Dig) : B (32 * G.width) := g (.inl (.fresh k (.box d)))
def Guess.input (g : Tab3 T) (u : Guess) : Input := (u.k, u.gid, u.j, xorBytes u.b.1 (boxAt g u.k u.b.2).bytes ++ u.tail)
def Rec (g : Tab3 T) (m : List Made) : Prop := ∀ e ∈ m, macAt g e.input = e.mac
def Apart (m : List Made) : Prop := ∀ e ∈ m, ∀ e' ∈ m, e.mac = e'.mac → e.input = e'.input
def Doomed (g : Tab3 T) (m : List Made) (u : Guess) : Prop := u.input g ∉ m.map Made.input ∧ macAt g (u.input g) = u.b.2
def Settled (g : Tab3 T) (o : Over G) (gh : Ghost) : Prop := gh.flag = true ∨ ∃ u ∈ gh.guesses, Doomed g o.made u

variable [M : Caps]
abbrev St (T : Signer G) := (Over G × Still.State T) × Ghost
def first3 (lv : ℕ) (T : Signer G) (c : Win) : Prog (Z3 T) (V3 T) ((Party G → Option G.W.identity.VK) × Over G × Still.State T) :=
  second (seedFirst T c) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> ((moves lv T).first y.1).serve down y.2
def last3 (lv : ℕ) (T : Signer G) (c : Win) (a : Forgery G) (s : Over G × Still.State T) : Prog (Z3 T) (V3 T) Bool :=
  ((moves lv T).last a s.1).serve down s.2 >>= fun r => second (seedLast T c r.1 r.2)
theorem flat_on (lv : ℕ) (T : Signer G) (c : Win) :
    flat lv T c = Game.on law3 (first3 lv T c) (Law.nest (moves lv T).host down) (last3 lv T c) := rfl
def firstG (T : Signer G) (c : Win) : Prog (Z3 T) (V3 T) ((Party G → Option G.W.identity.VK) × St T) :=
  (fun y => (y.1, y.2, (⟨false, []⟩ : Ghost))) <$> first3 6 T c
def hostG (x : Call T) (s : St T) : Prog (Z3 T) (V3 T) (x.Reply × St T) :=
  (fun r => (r.1, r.2, s.2.next x s.1.1 r.2.1)) <$> Law.nest (moves 6 T).host down x s.1
omit M in
def opens (m : List Made) : List Guess → Prog (Z3 T) (V3 T) (List (Input × Dig))
  | [] => pure []
  | u :: l => do
    let y : B (32 * G.width) ← call (Sum.inl (Spot.fresh u.k (.box u.b.2)))
    let i : Input := (u.k, u.gid, u.j, xorBytes u.b.1 y.bytes ++ u.tail)
    (fun r => if i ∈ m.map Made.input then r else (i, u.b.2) :: r) <$> opens m l
omit M in
def tests (l : List (Input × Dig)) : List Input → Prog (Z3 T) (V3 T) Bool
  | [] => pure false
  | i :: is => do
    let v : Dig ← call (Sum.inl (Spot.fresh i.1 (.mac i.2.1 i.2.2.1 i.2.2.2)))
    if (i, v) ∈ l then pure true else tests l is
omit M in
def bad (s : St T) : Prog (Z3 T) (V3 T) Bool :=
  if s.2.flag then pure true else do let l ← opens (T := T) s.1.1.made s.2.guesses; tests l (l.map (·.1)).dedup

omit M in
theorem fixed_opens (g : Tab3 T) (m : List Made) (l : List Guess) : fixed g (opens (T := T) m l) =
    PMF.pure (l.filterMap fun u => if u.input g ∈ m.map Made.input then none else some (u.input g, u.b.2)) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    show fixed g ((fun r => if u.input g ∈ m.map Made.input then r else (u.input g, u.b.2) :: r) <$> opens m l) = _
    rw [fixed_map, ih, PMF.pure_map, List.filterMap_cons]
    by_cases h : u.input g ∈ m.map Made.input <;> simp only [h, ↓reduceIte]
omit M in
theorem fixed_tests (g : Tab3 T) (l : List (Input × Dig)) (is : List Input) :
    fixed g (tests (T := T) l is) = PMF.pure (decide (∃ i ∈ is, (i, macAt g i) ∈ l)) := by
  induction is with
  | nil => simp [tests]; rfl
  | cons i is ih =>
    show fixed g (if (i, macAt g i) ∈ l then pure true else tests l is) = _
    split_ifs with h
    · simp only [fixed_pure, List.mem_cons, exists_eq_or_imp, h, true_or, decide_true]
    · simp only [ih, List.mem_cons, exists_eq_or_imp, h, false_or]
omit M in
theorem won_bad (g : Tab3 T) (s : St T) (w : Settled g s.1.1 s.2) : fixed g (bad s) = PMF.pure true := by
  unfold bad
  split_ifs with f
  · rfl
  obtain ⟨u, hu, d⟩ := w.resolve_left (by simpa using f)
  rw [fixed_bind, fixed_opens, PMF.pure_bind, fixed_tests]
  congr 1; simp only [decide_eq_true_eq]
  refine ⟨u.input g, List.mem_dedup.2 ?_, ?_⟩
  · refine List.mem_map.2 ⟨(u.input g, u.b.2), List.mem_filterMap.2 ⟨u, hu, by simp [d.1]⟩, rfl⟩
  · rw [d.2]; exact List.mem_filterMap.2 ⟨u, hu, by simp [d.1]⟩

omit M in
theorem countable3 (hc : ∀ x, Countable (T.A x)) (z : Z3 T) : Countable (V3 T z) := by
  rcases z with s | (o | c)
  · cases s <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · rcases o with x | _ | x | _
    · cases x <;> first | infer_instance | (rename_i y; cases y <;> infer_instance)
    · infer_instance
    · exact hc x
    · infer_instance
  · cases c <;> first | infer_instance | (rename_i st _; cases st <;> infer_instance) |
      (rename_i x; cases x <;> infer_instance)
theorem record_le (T : Signer G) (c : Win) (hc : ∀ x, Countable (T.A x))
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Game.on law3 (firstG T c) hostG fun a s => last3 6 T c a s.1).chance A ≤ (flat 6 T c).chance A := by
  have := countable3 hc
  rw [flat_on]
  refine on_le law3 (fun _ (s : St T) t => s.1 = t) (fun g F F' le => ?_) (fun g x s t F F' e le => ?_)
    (fun g a s t e => by rw [e]) A
  · rw [firstG, fixed_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · rw [hostG, fixed_map, avg_map, e]; exact avg_le_avg fun r _ => le _ _ _ rfl
end Rime.Estimates.Repair.Moves.MacHop
