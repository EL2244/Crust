import Graupel.Proof.Top.MirPlan
import Graupel.Proof.TwoRealMain
open Graupel.Proof
/-! # Graupel: the ideal game and the game over the store on one family of tables

Each oracle of the ideal game is a cell of the game over the store. A commitment's cell there holds both streams, and
the ideal game reads the one that its oracle gives. A cell of pads holds four fields, and a pad of the ideal game reads
the field of its value. The gate and the keys of pairs whose input names another pair are the layer's own cells. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## Byte strings -/
theorem flatMap_eq {α β : Type} {k : ℕ} {g g' : α → List β} (hg : ∀ a, (g a).length = k) (hg' : ∀ a, (g' a).length = k) :
    ∀ {l : List α}, l.flatMap g = l.flatMap g' → ∀ a ∈ l, g a = g' a
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((hg a).trans (hg' a).symm)
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [h1, flatMap_eq hg hg' h2 b hb]
theorem flatMap_inj {α β : Type} {k : ℕ} {f : α → List β} (hk : ∀ a, (f a).length = k) (pos : 0 < k) (hf : Injective f) :
    ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l = l'
  | [], [], _ => rfl
  | [], a :: l, h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; have := congrArg List.length h; simp [hk] at this; omega
  | a :: l, [], h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; have := congrArg List.length h; simp [hk] at this; omega
  | a :: l, a' :: l', h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((hk a).trans (hk a').symm)
    rw [hf h1, flatMap_inj hk pos hf h2]
theorem ofFn_digest (d : Digest) : (List.ofFn d).length = 64 := List.length_ofFn
def entry' (c : Option Digest) : List (Fin 256) := c.elim (0 :: List.ofFn (0 : Digest)) fun c => 1 :: List.ofFn c
theorem entry_length (c : Option Digest) : (entry' c).length = 65 := by cases c <;> simp [entry']
theorem entry_inj : Injective entry' := by
  rintro (_ | c) (_ | c') h <;> simp only [entry', Option.elim, List.cons.injEq] at h
  · rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact congrArg some (List.ofFn_injective h.2)
theorem coinPrefix_eq (tid : Digest) (L : ByParty Digest) :
    coinPrefix tid L = List.ofFn tid ++ (List.finRange 128).flatMap fun j => entry' (L j) := rfl
theorem tau_inj {tid tid' : Digest} {L L' : ByParty Digest} {p p' : List Digest}
    (h : coinPrefix tid L ++ p.flatMap List.ofFn = coinPrefix tid' L' ++ p'.flatMap List.ofFn) : tid = tid' ∧ L = L' ∧ p = p' := by
  have len (tid : Digest) (L : ByParty Digest) : (coinPrefix tid L).length = 64 + 128 * 65 := by
    rw [coinPrefix_eq, List.length_append, List.length_ofFn, List.length_flatMap]
    simp [entry_length]
  obtain ⟨h1, h2⟩ := List.append_inj h ((len tid L).trans (len tid' L').symm)
  rw [coinPrefix_eq, coinPrefix_eq] at h1
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp)
  refine ⟨List.ofFn_injective h3, funext fun j => entry_inj (flatMap_eq (g := fun j => entry' (L j)) (g' := fun j => entry' (L' j)) (fun _ => entry_length _) (fun _ => entry_length _) h4 j (List.mem_finRange j)),
    flatMap_inj ofFn_digest (by norm_num) List.ofFn_injective h2⟩

/-! ## The cells -/
/-- The family of cells of the game over the store. -/
abbrev Joint := (stored F T N C).Z
variable {F T N C}
def topCell (z : Sign.Top) : Joint F T N C := .inr (.inr (.inl (.inl (.inl z))))
def stemCell (st : Up.Stem) (s : Seed) : Joint F T N C := .inr (.inr (.inl (.inl (.inr (st, s)))))
def Masked.field : Masked → Up.Field | .w => .w | .value => .l | .lock => .lock | .response => .z
def padName (m : Masked) (x : Context) : Up.PadName := (m.field, x.view, x.attempt, x.ciphertexts)
def padCell (i j : Party) (m : Masked) (x : Context) : Joint F T N C := .inr (.inr (.inl (.inr (((0, 0), padName m x), i, j))))
/-- The field of a cell of pads that a pad of the value m reads. -/
def Masked.read : (m : Masked) → Up.Pads → m.Pad | .w, p => p.1 | .value, p => p.2.1 | .lock, p => p.2.2.1 | .response, p => p.2.2.2
variable (F T N C)
def place : Cell → Joint F T N C
  | .inl (.H x) => topCell (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => topCell (.inr (.a ρ))
  | .inl (.halvesSk s) => topCell (.inr (.main s))
  | .inl (.halvesOk s) => topCell (.inr (.sub s))
  | .inl (.coinCommit tid i o) => stemCell (.coin tid i) o
  | .inl (.coin tid L p) => topCell (.inl (.inr (.tau (coinPrefix tid L ++ p.flatMap List.ofFn))))
  | .inl (.blockId c b) => topCell (.inl (.inr (.name c b)))
  | .inl (.streams s) => topCell (.inl (.inr (.gen s)))
  | .inl (.wCommit rid a i o) => stemCell (.w rid a i) o
  | .inl (.gate v i κ a) => .inl (.inl (.gate v i κ a))
  | .inl (.lockMatrix rid a c tag) => topCell (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | .inl (.zMask rid a i uk) => topCell (.inl (.inl (.inl (.hide (rid, a) i uk))))
  | .inr ((i, j), .pad i' j' m x) => if i = i' ∧ j = j' then padCell i j m x else .inl (.inr ((i, j), .pad i' j' m x))
  | .inr c => .inl (.inr c)
def reading : (z : Cell) → (stored F T N C).V (place F T N C z) → Cell.Ans z
  | .inl (.H _), y => y
  | .inl (.expandA _), y => y
  | .inl (.halvesSk _), y => y
  | .inl (.halvesOk _), y => y
  | .inl (.coinCommit ..), y => (y.1, y.2.1)
  | .inl (.coin ..), y => y
  | .inl (.blockId ..), y => y
  | .inl (.streams _), y => y
  | .inl (.wCommit ..), y => (y.1, y.2.2)
  | .inl (.gate ..), y => y
  | .inl (.lockMatrix ..), y => y
  | .inl (.zMask ..), y => y
  | .inr ((i, j), .pad i' j' m _), y => if h : i = i' ∧ j = j' then m.read (cast (congrArg (stored F T N C).V (if_pos h)) y)
      else cast (congrArg (stored F T N C).V (if_neg h)) y
  | .inr (_, .gate ..), y => y
  | .inr (_, .coins ..), y => y

theorem unif_fst' {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  ext a
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_sum (s := Finset.univ) (by simp)]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun x : α × β => a = x.1).card = Fintype.card β := by
    rw [show (Finset.univ.filter fun x : α × β => a = x.1) = ({a} : Finset α) ×ˢ Finset.univ by ext ⟨x, y⟩; simp [eq_comm]]
    simp
  rw [this, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, mul_right_comm, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem unif_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a h => by simp [PMF.uniformOfFintype_apply]; rintro rfl; simp at h]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_snd' {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β := by
  rw [show (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β from rfl, ← PMF.map_comp, unif_equiv, unif_fst']
theorem map_cast {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {a b : Z} (e : a = b) :
    (ν a).map (cast (congrArg V e)) = ν b := by subst e; exact PMF.map_id _
set_option maxRecDepth 20000 in
theorem place_law (z : Cell) : ((stored F T N C).ν (place F T N C z)).map (reading F T N C z) = Cell.dist z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨⟨i, j⟩, (⟨i', j', m, x⟩ | _ | _)⟩
  all_goals try exact PMF.map_id _
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.1)) = unif (Digest × Digest)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.1)) = Prod.fst ∘ (Equiv.prodAssoc _ _ _).symm from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
  · show (unif (Digest × Digest × Rounded)).map (fun y => (y.1, y.2.2)) = unif (Digest × Rounded)
    rw [show (fun y : Digest × Digest × Rounded => (y.1, y.2.2)) = Prod.fst ∘
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm) from rfl,
      ← PMF.map_comp, unif_equiv, unif_fst']
  · by_cases h : i = i' ∧ j = j'
    · have e : place F T N C (.inr ((i, j), .pad i' j' m x)) = padCell i j m x := if_pos h
      rw [show reading F T N C (.inr ((i, j), .pad i' j' m x)) = m.read ∘ cast (congrArg (stored F T N C).V e) from
        funext fun y => dif_pos h, ← PMF.map_comp]
      refine (congrArg (PMF.map m.read) (map_cast (stored F T N C).ν e)).trans ?_
      cases m
      · exact unif_fst'
      · show (unif Up.Pads).map (Prod.fst ∘ Prod.snd) = unif ValueShare
        rw [← PMF.map_comp, unif_snd', unif_fst']
      · show (unif Up.Pads).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) = unif LockShare
        rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_fst']
      · show (unif Up.Pads).map (Prod.snd ∘ Prod.snd ∘ Prod.snd) = unif ResponseShare
        rw [← PMF.map_comp, ← PMF.map_comp, unif_snd', unif_snd', unif_snd']
    · have e : place F T N C (.inr ((i, j), .pad i' j' m x)) = .inl (.inr ((i, j), .pad i' j' m x)) := if_neg h
      rw [show reading F T N C (.inr ((i, j), .pad i' j' m x)) = cast (congrArg (stored F T N C).V e) from
        funext fun y => dif_neg h]
      exact map_cast (stored F T N C).ν e
def Masked.ofField : Up.Field → Masked | .w => .w | .l => .value | .lock => .lock | .z => .response
theorem ofField_field (m : Masked) : Masked.ofField m.field = m := by cases m <;> rfl
/-- The cell of the ideal game at a cell of the game over the store, if any. -/
def back : Joint F T N C → Option Cell
  | .inl (.inl (.gate v i κ a)) => some (.inl (.gate v i κ a))
  | .inl (.inr c) => some (.inr c)
  | .inr (.inr (.inl (.inl (.inl (.inl (.inl (.inl (.h x)))))))) => some (.inl (.H x))
  | .inr (.inr (.inl (.inl (.inl (.inl (.inl (.inl (.hide (rid, a) i uk)))))))) => some (.inl (.zMask rid a i uk))
  | .inr (.inr (.inl (.inl (.inl (.inl (.inl (.inr ⟨((rid, a), c), tag⟩))))))) => some (.inl (.lockMatrix rid a c tag))
  | .inr (.inr (.inl (.inl (.inl (.inl (.inr (.tau y))))))) =>
      if h : ∃ q : Digest × ByParty Digest × List Digest, y = coinPrefix q.1 q.2.1 ++ q.2.2.flatMap List.ofFn then
        some (.inl (.coin h.choose.1 h.choose.2.1 h.choose.2.2)) else none
  | .inr (.inr (.inl (.inl (.inl (.inl (.inr (.name c b))))))) => some (.inl (.blockId c b))
  | .inr (.inr (.inl (.inl (.inl (.inl (.inr (.gen s))))))) => some (.inl (.streams s))
  | .inr (.inr (.inl (.inl (.inl (.inr (.a ρ)))))) => some (.inl (.expandA ρ))
  | .inr (.inr (.inl (.inl (.inl (.inr (.main s)))))) => some (.inl (.halvesSk s))
  | .inr (.inr (.inl (.inl (.inl (.inr (.sub s)))))) => some (.inl (.halvesOk s))
  | .inr (.inr (.inl (.inl (.inr (.coin tid i, o))))) => some (.inl (.coinCommit tid i o))
  | .inr (.inr (.inl (.inl (.inr (.w rid a i, o))))) => some (.inl (.wCommit rid a i o))
  | .inr (.inr (.inl (.inr (((t, r), (f, v, a, h)), i, j)))) =>
      if t = 0 ∧ r = 0 then some (.inr ((i, j), .pad i j (Masked.ofField f) ⟨v, a, h⟩)) else none
  | _ => none
theorem back_place (z : Cell) : back F T N C (place F T N C z) = some z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨⟨i, j⟩, (⟨i', j', m, x⟩ | _ | _)⟩
  case inl.coin tid L p =>
    have h : ∃ q : Digest × ByParty Digest × List Digest, coinPrefix tid L ++ p.flatMap List.ofFn =
      coinPrefix q.1 q.2.1 ++ q.2.2.flatMap List.ofFn := ⟨(tid, L, p), rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h]
    obtain ⟨e1, e2, e3⟩ := tau_inj h.choose_spec
    rw [← e1, ← e2, ← e3]
  case inr.pad =>
    by_cases c : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := c
      have e : place F T N C (.inr ((i, j), .pad i j m x)) = padCell i j m x := if_pos ⟨rfl, rfl⟩
      rw [e]
      refine (if_pos (e := (none : Option Cell)) (⟨rfl, rfl⟩ : (0 : ℕ) = 0 ∧ (0 : Digest) = 0)).trans ?_
      rw [ofField_field]
    · have e : place F T N C (.inr ((i, j), .pad i' j' m x)) = .inl (.inr ((i, j), .pad i' j' m x)) := if_neg c
      rw [e]; rfl
  all_goals rfl
theorem place_inj : Injective (place F T N C) := fun a b h =>
  Option.some.inj ((back_place F T N C a).symm.trans (h ▸ back_place F T N C b))

theorem countable_joint : ∀ z : Joint F T N C, Countable ((stored F T N C).V z) := by
  rintro ((z | ⟨_, c⟩) | e | ((z | c) | c) | c)
  · exact (by cases z <;> infer_instance : Countable (Oracle.Ans z))
  · exact (by rcases c with ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩ <;> (try cases m) <;> (try cases u) <;> infer_instance :
      Countable (PrfInput.Ans c))
  · cases e
  · exact (by rcases z with ((z | z) | z) | z <;> (try cases z) <;> infer_instance : Countable (Sign.Top.Ans engine.toEngine z))
  · exact (inferInstance : Countable (Commit.Value (Up.seals caps engine.toEngine)))
  · exact (inferInstance : Countable Up.Pads)
  · exact (inferInstance : Countable (Two.Whole.Point (setup E T N C)))

/-! ## One family for both games -/
def leftPart : Up.Part (ideal F T N .opened C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
/-- The box's own rows are long. -/
def longRows : Prog (Joint F T N C) (stored F T N C).V Bool :=
  (fun κ => decide (¬ (rosters E T N C).Short κ κ.table)) <$>
    (Two.Up.start engine).via fun z => (fun v => v) <$> call (topCell (F := F) (T := T) (N := N) (C := C) z)
theorem longRows_le : (lazy (stored F T N C).ν (longRows F T N C) fun _ => none) true ≤ .ofReal (2 ^ (-1248 : ℝ)) := by
  have e := Hop.Moment.tables.1 _ _ _ _ _ (Sign.Top.dist engine.toEngine) (stored F T N C).ν
    (fun z => topCell (F := F) (T := T) (N := N) (C := C) z) (fun _ v => v) (Two.Up.start engine)
    (fun a b h => by cases h; rfl) fun _ => PMF.map_id _
  refine (congrArg (· true) ((lazy_map ..).trans (congrArg (PMF.map _) e))).trans_le ?_
  refine le_trans (le_of_eq ?_) (Two.Actual.sizes _ _ _ _ T N C (rosters E T N C) rfl)
  refine (PMF.map_apply ..).trans ?_
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun κ => by by_cases h : (rosters E T N C).Short κ κ.table <;> simp [h, Set.indicator, Two.Actual.keys]
theorem chance_le (A : Adversary F T N)
    (h : ∀ g, ((ideal F T N .opened C true).fix ((leftPart F T N C).pull g)).worth A ≤ ((stored F T N C).fix g).worth A +
      fixed g (longRows F T N C) true) :
    (ideal F T N .opened C true).chance A ≤ (stored F T N C).chance A + 2 ^ (-1248 : ℝ) := by
  have := countable_joint F T N C
  refine (Up.compare (leftPart F T N C) (Up.Part.self _) A A (longRows F T N C) h).trans (add_le_add le_rfl ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)
end Graupel
