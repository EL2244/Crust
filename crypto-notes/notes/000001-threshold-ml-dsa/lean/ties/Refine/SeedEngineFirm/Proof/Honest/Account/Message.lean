import Refine.SeedEngineFirm.Proof.Honest.Account.Answer
/-! # The message of a prover and its tail -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account
variable {β : Type → Type} {s : Shape} {y : Book}

/-- A loop whose steps are functions of coins that read the state. -/
theorem seq_ok {σ κ : Type} [Inhabited κ] {f : σ → ℕ → Tried σ} {g : ℕ → σ → Tried κ} {F : ℕ → σ → κ → σ} (h : ∀ c l, f c l = F l c <$> g l c) {n : ℕ} {c c' : σ}
    (e : ((List.range n).foldlM f c).run = some (.ok c')) : ∃ (S : ℕ → σ) (z : ℕ → κ), S 0 = c ∧ (∀ l, S (l + 1) = F l (S l) (z l)) ∧
      (∀ l < n, (g l (S l)).run = some (.ok (z l))) ∧ c' = S n := by
  let got (x : Tried κ) : κ := match x.run with | some (.ok a) => a | _ => default
  let S : ℕ → σ := Nat.rec c fun l u => F l u (got (g l u))
  refine ⟨S, fun l => got (g l (S l)), rfl, fun _ => rfl, ?_⟩
  induction n generalizing c' with
  | zero => exact ⟨nofun, (pure_ok.1 e).symm⟩
  | succ n ih =>
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, bind_ok, h, map_ok] at e
    obtain ⟨_, e1, a, e2, rfl⟩ := e
    obtain ⟨h1, rfl⟩ := ih (by simpa only [← h] using e1)
    have : got (g n (S n)) = a := by simp only [got, e2]
    exact ⟨fun l hl => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim (h1 l) fun c => by simp only [c, this, e2], by rw [← this]⟩

/-- The vectors of what f gives in each ring. -/
def vecsOf (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Six β) : List Vec :=
  asList (inTurn (M := Id) (γ := fun _ => Vec) (fun C i y => C.wrap (f C i y)) x)
theorem part_codes (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Six β) (u : List Fs) {n : List ℕ} (hn : n.length = 7)
    (h0 : u.length = n[0]!) (h : Both (fun C i p _ => (f C i p).length = n[1 + i]!) x x) :
    HasAll (inputRings.zip n) (.ten u :: vecsOf f x) ∧ encode 2 .Short (.ten u) ++ bytesOf f x = codes (inputRings.zip n) (.ten u :: vecsOf f x) := by
  match n, hn with
  | [_, _, _, _, _, _, _], _ =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.imp (Q := fun C i p _ => (accountRings[i]! ∈ inputRings ∧
      (C.wrap (f C i p)).Has accountRings[i]! _) ∧ C.whole = accountRings[i]!) fun C i p _ _ k e => ⟨⟨k.mem.1, e ▸ k.has _⟩, k.whole⟩
    refine ⟨.cons ⟨by simp [inputRings], rfl, h0⟩ (.cons a1.1 (.cons a2.1 (.cons a3.1 (.cons a4.1 (.cons a5.1 (.cons a6.1 .nil)))))), ?_⟩
    simp only [bytesOf, inTurn, asList, a4.2, a5.2]
    rfl
theorem vecs_at (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Six β) :
    Both (fun C i p _ => C.values (vecsOf f x)[i]! = f C i p) x x :=
  Both.imp (P := fun C i p _ => (vecsOf f x)[i]! = C.wrap (f C i p)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ _ _ _ k e => by rw [e, k.back]
theorem part_length {c : List ℕ} {v} (h : HasAll (inputRings.zip c) v) : (codes (inputRings.zip c) v).length = partBytes c := by
  rw [(h.back []).1, partBytes, List.map_zip_eq_zipWith]; rfl

/-- What the prover sends: the inputs less masks, the values of a level less masks, and x. -/
def less {R : Type} [CommRing R] (C : Checks R) (a : List R) (b : Vec) : List R := List.zipWith (· - ·) a (C.values b)
def valuesAt (s : Shape) (l : ℕ) {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) : List R :=
  if l < s.blocks[i]!.length then p.values C (s.blocks[i]!)[l]! else []
def lastOf (s : Shape) {R : Type} [CommRing R] (_ : Checks R) (i : ℕ) (p : Check.Parts R) : List R := if s.blocks[i]! = [] then [] else [p.xw.getD 0 0]
def inputBytes (y : Book) (μ : ℕ → Vec) : Bytes :=
  encode 2 .Short (.ten (List.zipWith (· - ·) y.shortInner (μ 0).ss)) ++ bytesOf (fun C i e => less C e (μ (1 + i))) y.inner
def levelBytes (s : Shape) (μ : ℕ → Vec) (l : ℕ) (c : Six Check.Parts) : Bytes := bytesOf (fun C i p => less C (valuesAt s l C i p) (s.kept μ l i)) c
def sentAt (s : Shape) (μ : ℕ → Vec) (l : ℕ) {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) : List R :=
  if l < s.levels then less C (valuesAt s l C i p) (s.kept μ l i) else lastOf s C i p
theorem sent_level {μ l} (h : l < s.levels) (c) : bytesOf (sentAt s μ l) c = levelBytes s μ l c := by
  show bytesOf (fun C i p => if l < s.levels then _ else _) _ = _
  simp only [h, if_true, levelBytes]
theorem sent_last (μ c) : bytesOf (sentAt s μ s.levels) c = bytesOf (lastOf s) c := by
  show bytesOf (fun C i p => if s.levels < s.levels then _ else _) _ = _
  simp only [lt_irrefl, if_false]
theorem proved_ok {aes k kid case own shadow message sm} (e : (proved aes k kid case own shadow).run = some (.ok (message, sm))) :
    ∃ s, shapeOf own.book = some s ∧ shadow.j = own.j ∧ shadow.owner = none ∧ case.length ≤ 2 ^ 18 ∧
    let st := statementOf kid case shadow; let μ := maskOf aes k own.j st s.asks; let y := own.book.add shadow.book
    let y' := y.enter y.shortInner y.inner
    y'.Zero ∧ ∃ w, weights (dims y') (coinsAfter (nextDigest st (inputBytes y μ))) = some w ∧
    ∃ (c : ℕ → Six Check.Parts) (h : ℕ → Bytes) (z : ℕ → Six fun R => R), h 0 = nextDigest st (inputBytes y μ) ∧
      (∀ l, c l = after s (fun l i => (vecsOf (valuesAt s l) (c l))[i]!) z l (first y' w (sixOf (s.last μ))) ∧ h (l + 1) = nextDigest (h l) (levelBytes s μ l (c l))) ∧
      (∀ l < s.levels, (coins (l < s.blocks[·]!.length) true (h (l + 1))).run = some (.ok (z l))) ∧
      message = (inputBytes y μ :: (List.range (s.levels + 1)).map fun l => bytesOf (sentAt s μ l) (c l)).flatten ∧
      ∃ tail, (tailOf kid case shadow s message).run = some (.ok tail) ∧ sm = summaryOf kid case tail := by
  unfold proved at e
  simp only [bind_ok, lift_ok, lift_run, guard_ok, Option.filter_eq_some_iff, decide_eq_true_eq, not_not, weighed_ok, pure_ok, Prod.mk.injEq] at e
  obtain ⟨s, ⟨h1, -, -, h2, h3, -, -, h4⟩, h5, _, ⟨w, h6, rfl⟩, u, h7, tail, h8, rfl, rfl⟩ := e
  refine ⟨s, h1, h2, h3, h4, h5, w, h6, ?_⟩
  generalize maskOf aes k own.j (statementOf kid case shadow) s.asks = μ at *
  obtain ⟨S, z, s0, s1, s2, rfl⟩ := seq_ok (g := fun l u => coins (l < s.blocks[·]!.length) true (nextDigest u.2.1 (levelBytes s μ l u.1)))
    (F := fun l u z => (two (fun C i p z => if l < s.blocks[i]!.length then
      p.next C (s.blocks[i]!)[l]! false (C.values (vecsOf (valuesAt s l) u.1)[i]!) z else p) u.1 z,
      nextDigest u.2.1 (levelBytes s μ l u.1), u.2.2 ++ levelBytes s μ l u.1)) (fun u l => by rw [folded_eq, ← map_eq_pure_bind, Functor.map_map]; rfl) h7
  refine ⟨fun l => (S l).1, fun l => (S l).2.1, z, congrArg (·.2.1) s0, fun l => ⟨?_, congrArg (·.2.1) (s1 l)⟩,
    fun l hl => by simp only [s1]; exact s2 l hl, ?_, tail, h8, rfl⟩
  · dsimp only
    induction l with
    | zero => rw [s0]; rfl
    | succ l ih => rw [after_succ, ← ih, s1]
  · have (n : ℕ) : (S n).2.2 = inputBytes (own.book.add shadow.book) μ ++ ((List.range n).map fun l => levelBytes s μ l (S l).1).flatten := by
      induction n with
      | zero => rw [s0]; exact (List.append_nil _).symm
      | succ n ih => rw [s1, List.range_succ, List.map_append, List.flatten_append, ← List.append_assoc, ← ih]; simp
    rw [List.range_succ, List.map_append, List.map_congr_left fun l hl => sent_level (List.mem_range.1 hl) _, List.map_singleton, sent_last]
    simp only [this, List.cons_append, List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil, List.append_assoc]
    rfl

theorem tailOf_ok {kid case p message tail} : (tailOf kid case p s message).run = some (.ok tail) ↔
    let st := statementOf kid case p; let parts := cutParts s.parts message; let h := (parts.scanl nextDigest st).tail
    ∃ all, ((s.parts.zip parts).mapM fun a => vectorsIn (inputRings.zip a.1) a.2) = some all ∧ let v (l i : ℕ) := (all[l]!)[1 + i]!
    ∃ ends, (core s (p.book.enter ((all[0]!)[0]!).ss (sixOf (v 0))) (fun i => .zero accountRings[i]! 1) (fun l => v (1 + l)) (v (s.levels + 1)) true
      h[0]! (fun l => h[1 + l]!) h[s.levels + 1]! fun i y => encode 2 accountRings[i]! (v (s.levels + 1) i) ++ encode 2 accountRings[i]! y).run = some (.ok ends) ∧
      tail = s.head p.j ++ rowsName p ++ st ++ h.flatten ++ ends := by
  simp only [tailOf, core, bind_ok, lift_run, lift_ok, pure_ok]
  refine exists_congr fun all => and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨a, h1, b, h2, c, h3, rfl⟩
    exact ⟨c, ⟨a, h1, b, h2, h3⟩, rfl⟩
  · rintro ⟨c, ⟨a, h1, b, h2, h3⟩, rfl⟩
    exact ⟨a, h1, b, h2, c, h3, rfl⟩
/-- Parts that hold these vectors read back. -/
theorem parts_back {c : List (List ℕ)} {v : List (List Vec)} {parts : List Bytes}
    (h : List.Forall₂ (fun c a => HasAll (inputRings.zip c) a.1 ∧ a.2 = codes (inputRings.zip c) a.1) c (v.zip parts)) (hl : v.length = parts.length) (rest : Bytes) :
    cutParts c (parts.flatten ++ rest) = parts ∧ parts.flatten.length = (c.map partBytes).sum ∧
      ((c.zip parts).mapM fun a => vectorsIn (inputRings.zip a.1) a.2) = some v := by
  induction c generalizing v parts with
  | nil =>
    rcases v with _ | _ <;> rcases parts with _ | _ <;> simp_all [cutParts]
  | cons a c ih =>
    rcases v with _ | ⟨x, v⟩ <;> rcases parts with _ | ⟨b, parts⟩ <;> simp only [List.zip_cons_cons, List.forall₂_cons, List.zip_nil_left,
      List.zip_nil_right, List.forall₂_nil_right_iff, reduceCtorEq] at h
    obtain ⟨⟨h1, rfl⟩, h2⟩ := h
    obtain ⟨e1, e2, e3⟩ := ih h2 (by simpa using hl)
    have := (h1.back []).2
    rw [List.append_nil] at this
    simp only [cutParts, List.flatten_cons, List.append_assoc, List.take_left' (part_length h1), List.drop_left' (part_length h1), e1, List.length_append,
      part_length h1, e2, List.map_cons, List.sum_cons, List.zip_cons_cons, List.mapM_cons, this, e3, true_and]
    rfl

end Refine.SeedEngineFirm.Honest.Account
