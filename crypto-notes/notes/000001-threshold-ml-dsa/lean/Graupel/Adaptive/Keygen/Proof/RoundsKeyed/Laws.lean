import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Early
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # All rounds under keys: the two games on one program -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Keyed (Keeps keeps_all pairOf kindOf renamed halves law_left ro_right)
open Net (Seat Base)
open Rounds (Joint moves)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} (K : Keys m)
  (s : Crs (Base N))

/-! ## One move of Rounds -/
def pot : (x : Rounds.Below (joint J m)) → MoulinUnaided.EngineWire.Tosses.State ((joint J m).plan ∅) →
    Prog (Inner J m) (Inner.Ans J m) (x.Ans × MoulinUnaided.EngineWire.Tosses.State ((joint J m).plan ∅))
  | .inl z, t => (·, t) <$> call z | .inr x, t => sample (MoulinUnaided.EngineWire.Tosses.host true x t)
theorem inner_eq (x u) : inner T J m loads F n s x u = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
    ((Rounds.tracked n (Rounds.own T _ F s) x u.1.1).serve (Rounds.below T _ loads F) u.1.2).serve pot u.2 := rfl
def Tidy (u : Book (N := N) m × Stage T J m F) : Prop :=
  u.2.1.1.2 = u.1.fallen ∧ Settled K u.1.fallen u.2.1.2 ∧ Tied K u.1.fallen u.1 u.2.1.1.1
variable {K}
theorem stays_pot {α : Type} {P : α → Prop} {p : Prog (Rounds.Below (joint J m)) (Rounds.Below.Ans _) α}
    (h : Stays (Sum.elim (fun z => Neat K (.inl z)) fun _ => True) P p) (z) : Stays (fun z => Neat K (.inl z)) (P ·.1) (p.serve pot z) :=
  (h.serve (I := fun _ => True) (fun x _ g _ => by cases x; exacts [⟨g, fun _ => trivial⟩, fun _ _ => trivial]) trivial).mono fun _ e => e.1
theorem stays_cells {α : Type} {P : α → Prop} {p : Wire.Code (joint J m).late α} (h : Keeps (Tidied K) P p) :
    Stays (Sum.elim (fun z => Neat K (.inl z)) fun _ => True) P (Rounds.cells _ p) := (stays h).via fun _ g => ⟨g, fun _ => trivial⟩
theorem stays_inner {x} (nf : ∀ j, x ≠ .late (.fall j)) {u : Stage T J m F} {P} (t : Settled K u.1.1.2 u.1.2)
    (h : Stays (Calm K u.1.1.2) P (moves n (Rounds.own T (joint J m) F s) u.1.1.2 x u.1.1.1)) : Stays (fun z => Neat K (.inl z))
      (fun r => P (r.1, r.2.1.1.1) ∧ r.2.1.1.2 = u.1.1.2 ∧ Settled K u.1.1.2 r.2.1.2) (inner T J m loads F n s x u) := by
  rw [inner_eq]
  have h' : Stays (Calm K u.1.1.2) (fun r => P (r.1, r.2.1) ∧ r.2.2 = u.1.1.2) (Rounds.tracked n (Rounds.own T (joint J m) F s) x u.1.1) := by
    refine h.map fun r e => ⟨e, ?_⟩
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl (nf _)
  refine (stays_pot (h'.serve (I := Settled K u.1.1.2) (fun y v g t => ?_) t) _).map fun _ e => ⟨e.1.1, e.1.2, e.2⟩
  rcases y with y | z | z
  · by_cases seat : ∃ j x, y = .seat j x
    · obtain ⟨j, x, rfl⟩ := seat
      refine ⟨fun i => ?_, t.2⟩
      dsimp only
      by_cases q : i = j
      · rw [q, update_self]; exact t.1 j
      · rw [update_of_ne q]; exact t.1 i
    · have e : Rounds.below T _ loads F (.inl y) v = Rounds.cells _ (Wire.answer (joint J m).late T N loads F (.inl y) v) := by
        cases y <;> first | rfl | exact absurd ⟨_, _, rfl⟩ seat
      rw [e]; exact stays_cells (keeps_later t y g)
  · exact ⟨g, fun _ => t⟩
  · exact ⟨trivial, fun _ => t⟩
theorem cells_pot {α : Type} (p : Wire.Code (joint J m).late α) (z) : (Rounds.cells _ p).serve pot z =
    (·, z) <$> p.via fun z => call (R := Inner.Ans J m) (.inl z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem inner_fall (j) (u : Stage T J m F) : inner T J m loads F n s (.late (.fall j)) u =
    (fun r => (r.1, ((u.1.1.1, if r.1.isSome then insert j u.1.1.2 else u.1.1.2), r.2), u.2)) <$>
      (Wire.answer (joint J m).late T N loads F (.inl (.fall j)) u.1.2).via fun z => call (R := Inner.Ans J m) (.inl z) := by
  simp only [inner_eq, Rounds.tracked, moves, Rounds.own, serve_map, serve_call, Rounds.below, cells_pot, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => by rcases r with ⟨_ | _, _⟩ <;> rfl)
theorem inner_look {z : Wire.Secret (joint J m).late} {u : Stage T J m F} (e : Wire.Shown (fallen T N F u.1.2.2.2.2.1) z) :
    inner T J m loads F n s (.late (.look z)) u = .ask (.inl (.inr (.inr z))) fun y => .ret (some y, u) := by
  simp only [inner_eq, Rounds.tracked, moves, Rounds.own, serve_map, serve_call, Rounds.below, cells_pot, Functor.map_map, Wire.answer, if_pos e]
  rfl
theorem inner_tag {z : Rounds.Tag (joint J m)} (e : z.2.2.1 ≠ z.2.2.2.1) (u : Stage T J m F) :
    inner T J m loads F n s (.look z) u = .ask (.inr z) fun y => .ret (some y, u) := by
  simp only [inner_eq, Rounds.tracked, moves, if_pos e]; rfl

/-! ## The program -/
variable (T J m F) in
abbrev Asks (Z : Type) (V : Z → Type) := Prog (Rounds.Move T (joint J m) F ⊕ Z) (Two (Rounds.Move.Ans T _ F) V)
variable (J m) in
abbrev Cells (Z : Type) (V : Z → Type) := Prog (Inner J m ⊕ Z) (Two (Inner.Ans J m) V)
section
variable {Z : Type} {V : Z → Type}
variable (loads n) in
def beside : (x : Rounds.Move T (joint J m) F ⊕ Z) → Stage T J m F → Cells J m Z V (Two (Rounds.Move.Ans T _ F) V x × Stage T J m F)
  | .inl x, u => up J m (inner T J m loads F n s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)
variable (c) in
def ending (f : Forgery types) (u : Stage T J m F) : Prog (Inner J m) (Inner.Ans J m) Prop :=
  (((∃ i, (u.1.2.2.1 i).round = 32) ∧ ·) <$> Wire.onAsk _ (onQuery ((model F T N).forged 4 (c.new T N F u.1.2.2.2.2.2) f u.1.2.2.2.2.1))).via
    fun z => call (Sum.inl z)
theorem played_eq (X : Crs (Base N) → Asks T J m F Z V (Forgery types)) : played T J m loads F c n X = Moulin.Engine.draws Moulin.Engine.crs >>= fun s =>
    (X s).serve (beside loads n s) (.start T J m F) >>= fun r => up J m (ending c r.1 r.2) := rfl
variable (loads n) in
def layered (h : (x : Call T J m F) → Book (N := N) m → Asks T J m F Z V (x.Ans × Book (N := N) m)) (x : Call T J m F) (u : Book (N := N) m × Stage T J m F) :
    Cells J m Z V (x.Ans × Book (N := N) m × Stage T J m F) := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (beside loads n s) u.2
variable (loads c n) in
def body (h : (x : Call T J m F) → Book (N := N) m → Asks T J m F Z V (x.Ans × Book (N := N) m)) (A : Adversary T J m F) : Cells J m Z V Prop :=
  (A s).serve (layered loads n s h) (Book.start m, Stage.start T J m F) >>= fun r => up J m (ending c r.1 r.2.2)
theorem played_body (h) (A : Adversary T J m F) : played T J m loads F c n (fun s => (Prod.fst <$> (A s).serve h (Book.start m) : Asks T J m F Z V _)) =
    Moulin.Engine.draws Moulin.Engine.crs >>= fun s => body loads c n s h A := by
  rw [played_eq]
  refine congrArg _ (funext fun s => ?_)
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  rfl
theorem serve_move (x u) : (call (Sum.inl x) : Asks T J m F Z V _).serve (beside loads n s) u = up J m (inner T J m loads F n s x u) := serve_call ..
theorem serve_side (z : Z) (u) : (call (Sum.inr z) : Asks T J m F Z V _).serve (beside loads n s) u = (·, u) <$> call (Sum.inr z) := serve_call ..
end
variable (K)
def keyed : (x : Call T J m F) → Book (N := N) m → Asks T J m F (Spot N) Spot.Ans (x.Ans × Book (N := N) m) := passing K (fun x => call (Sum.inl x))
  (fun _ k x => call (Sum.inr (Sum.inl (Sum.inl (k, J.late.hashed x))))) (fun _ k d => call (Sum.inr (Sum.inl (Sum.inr (k, (label J m d).2)))))
  fun _ k y => call (Sum.inr (Sum.inr (k, hashed J y)))
def name (C : Finset Party) (p : Party × Party) (k : Key) : Naming m :=
  if e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k then .inl e.2.choose else .inr k
def pairCell (C : Finset Party) (k : Key) (x : Keygen.Links.Input J.late.Name J.late.Hist) : Wire.Secret (joint J m).late :=
  .inl ((name K C (pairOf x) k, if (name K C (pairOf x) k).isLeft then pairOf x else (pairOf x).swap), x)
def tagCell (C : Finset Party) (k : Key) (y : Echoing N (Net.Digest N)) : Rounds.Tag (joint J m) :=
  ((name K C (between y) k, min y.2.1 y.2.2.1, max y.2.1 y.2.2.1), y)
def looks : (x : Call T J m F) → Book (N := N) m → Asks T J m F Own (fun _ => Coins) (x.Ans × Book (N := N) m) := passing K (fun x => call (Sum.inl x))
  (fun C k x => (fun y : Option Lines => y.getD 0) <$> call (Sum.inl (Rounds.Move.late (J := joint J m) (.look (pairCell K C k x)))))
  (fun C k d => if (label J m d).2.1 ∈ C ∧ K.2 (label J m d).2.1 (label J m d).1 = k then
    (·.getD 0) <$> call (Sum.inl (Rounds.Move.late (J := joint J m) (.look (.inr d)))) else call (Sum.inr (k, (label J m d).2)))
  fun C k y => (·.getD 0) <$> call (Sum.inl (Rounds.Move.look (J := joint J m) (tagCell K C k y)))
theorem looking_eq (A : Adversary T J m F) : looking T J m F K A = fun s => Prod.fst <$> (A s).serve (looks K) (Book.start m) := rfl
/-- A call of the oracle at a key that no fall has shown. -/
def Hit (x : Call T J m F) (C : Finset Party) : Prop := match x with
  | .pair k y => ¬ ((pairOf y).1 ∈ C ∨ (pairOf y).2 ∈ C) ∧ ∃ b, K.1 (pairOf y) b = k
  | .own k d => (label J m d).2.1 ∉ C ∧ K.2 (label J m d).2.1 (label J m d).1 = k
  | .tag k y => ¬ ((between y).1 ∈ C ∨ (between y).2 ∈ C) ∧ ∃ b, K.1 (between y) b = k
  | _ => False
variable {K}
theorem name_key (C p k) : (name K C p k).elim (K.1 p) id = k := by
  by_cases e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k
  exacts [(congrArg _ (dif_pos e)).trans e.2.choose_spec, congrArg _ (dif_neg e)]
theorem name_cases (C p k) : ((p.1 ∈ C ∨ p.2 ∈ C) ∧ (name K C p k).isLeft) ∨
    name K C p k = .inr k ∧ ¬ ((p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k) := by
  by_cases e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, K.1 p b = k
  exacts [.inl ⟨e.1, congrArg Sum.isLeft (dif_pos e)⟩, .inr ⟨dif_neg e, e⟩]
theorem shown_pair {C k} {x : Keygen.Links.Input J.late.Name J.late.Hist} (ne : x.1 ≠ x.2.1) : Wire.Shown C (pairCell K C k x) := by
  unfold pairCell
  rcases name_cases (K := K) C (pairOf x) k with ⟨a, l⟩ | ⟨e, -⟩
  · rw [if_pos l]; exact .inr a
  · rw [e]; exact .inl (min_lt_max.2 ne)
theorem shown_own {C} {d : (joint J m).late.Drawn J.late.Hist} (e : (label J m d).2.1 ∈ C) : Wire.Shown (Λ := (joint J m).late) C (.inr d) := by
  cases d <;> exact e
theorem kind_label (d : (joint J m).late.Drawn J.late.Hist) : kindOf (label J m d).2.2.2 = (label J m d).1 := by cases d <;> rfl
/-- A call keeps the order, and it reads neat cells unless it hits a key. -/
theorem stays_looks (x : Call T J m F) {u} (t : Tidy K u) :
    Stays (fun z => Hit K x u.1.fallen ∨ Neat K z) (fun r => Tidy K r.2) (layered loads n s (looks K) x u) := by
  obtain ⟨b, u⟩ := u
  obtain ⟨same, settled, tied⟩ := t
  dsimp only at same settled tied
  have lift {α : Type} {P : α → Prop} {p} (h : Stays (fun z => Neat K (.inl z)) P p) :
      Stays (fun z => Hit K x b.fallen ∨ Neat K z) P (up (V := fun _ : Own => Coins) J m p) := h.via fun _ g => ⟨.inr g, fun _ => trivial⟩
  have go (y) (nf : ∀ j, y ≠ .late (.fall j)) (f : y.Ans T _ F → Book (N := N) m) (keep : ∀ r, (f r).fallen = b.fallen)
      (h : Stays (Calm K b.fallen) (fun r => Tied K b.fallen (f r.1) r.2) (moves n (Rounds.own T (joint J m) F s) b.fallen y u.1.1.1)) :
      Stays (fun z => Hit K x b.fallen ∨ Neat K z) (fun r => Tidy K (r.1.2, r.2))
        (((fun r => (r, f r)) <$> call (Sum.inl y) : Asks T J m F Own (fun _ => Coins) _).serve (beside loads n s) u) := by
    rw [serve_map, serve_move]
    refine (lift (stays_inner s nf (same ▸ settled) (same ▸ h))).map fun r e => ?_
    rw [same] at e
    exact ⟨e.2.1.trans (keep _).symm, (keep _).symm ▸ e.2.2, (keep _).symm ▸ e.1⟩
  have still : Tidy K (b, u) := ⟨same, settled, tied⟩
  unfold layered looks
  refine Stays.map (P := fun r => Tidy K (r.1.2, r.2)) ?_ fun _ => id
  cases x with
  | move x =>
    rcases x with (x | x | x | ⟨i, ⟨x, y, z, _⟩ | ⟨x, y, z⟩⟩ | x | x | ⟨j, x⟩) | j | ⟨j, i, ns⟩ | ⟨j, i, r, x, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
    · exact go (.late (.move x)) nofun (fun _ => b) (fun _ => rfl) ⟨trivial, fun _ => tied⟩
    · exact go (.late (.stream x)) nofun (fun _ => b) (fun _ => rfl) ⟨trivial, fun _ => tied⟩
    · exact go (.late (.hash x)) nofun (fun _ => b) (fun _ => rfl) ⟨trivial, fun _ => tied⟩
    · exact go (.late (.order i _)) nofun (fun _ => b) (fun _ => rfl) (stays_order tied s i x y z)
    · exact go (.late (.order i (.reply x y z))) nofun (fun _ => b) (fun _ => rfl) ⟨trivial, fun _ => tied⟩
    · exact still
    · exact still
    · exact go (.late (.seat j x)) nofun (fun _ => b) (fun _ => rfl) tied
    · exact go (.start j) nofun (fun _ => b) (fun _ => rfl) (stays_start tied s j)
    · exact go (.begin j i ns) nofun (fun _ => b) (fun _ => rfl) (stays_begin tied s j i ns)
    · exact go (.reply j i r x t _) nofun (fun y => if y.isSome ∧ b.named j i = none then { b with named := (update b.named j
        (update (b.named j) i (proper K b.fallen j.party names))) } else b) (fun _ => by split_ifs <;> rfl)
        (stays_reply tied s j i r x t (sound_proper _ _))
    · exact go (.pass j i t) nofun (fun y => if y then { b with went := update b.went j.party ((b.named j i).getD default) } else b)
        (fun _ => by split_ifs <;> rfl) (stays_pass tied s j i t)
    · exact go (.hash x) nofun (fun _ => b) (fun _ => rfl) ⟨trivial, fun _ => tied⟩
    · exact still
    · exact go (.tape j) nofun (fun _ => b) (fun _ => rfl) tied
    · exact go (.opening x j) nofun (fun _ => b) (fun _ => rfl) (.ite (fun _ => ⟨trivial, fun _ => tied⟩) fun _ => tied)
  | fall j =>
    rw [passing, serve_map, serve_move, inner_fall]
    refine (lift (((stays (keeps_fall settled j)).via (G' := fun z => Neat K (.inl z))
      (g := fun z => call (R := Inner.Ans J m) (.inl z)) fun _ g => ⟨g, fun _ => trivial⟩).map (P' := fun r => Tidy K
      ((r.1.elim b fun _ => { b with fallen := insert j b.fallen }), r.2)) ?_)).map ?_
    · rintro ⟨_ | y, v⟩ e
      exacts [⟨same, e, tied⟩, ⟨congrArg (insert j) same, e, tied.mono (subset_insert ..) rfl rfl⟩]
    · rintro ⟨_ | y, v⟩ e <;> exact e
  | pair k y =>
    rw [passing, serve_map, serve_ite]
    split_ifs with ne
    · exact still
    erw [serve_map, serve_move, inner_look s (settled.2.2 ▸ shown_pair ne)]
    refine ⟨or_iff_not_imp_left.2 fun no => ?_, fun _ => still⟩
    rcases name_cases (K := K) b.fallen (pairOf y) k with ⟨-, l⟩ | ⟨e, q⟩
    · exact .inl ⟨l, if_pos l⟩
    · exact .inr ⟨k, e, by rw [e]; rfl, fun a d => no ⟨fun l => q ⟨l, a, d⟩, a, d⟩⟩
  | own k d =>
    rw [passing, serve_map, serve_ite]
    split_ifs with e
    · rw [serve_map, serve_move, inner_look s (settled.2.2 ▸ shown_own e.1)]; exact ⟨.inr trivial, fun _ => still⟩
    · rw [serve_side]
      refine ⟨or_iff_not_imp_left.2 fun no d' => ?_, fun _ => still⟩
      rw [kind_label] at d'
      exact no ⟨fun l => e ⟨l, d'⟩, d'⟩
  | tag k y =>
    rw [passing, serve_map, serve_ite]
    split_ifs with ne
    · exact still
    rw [serve_map, serve_move, inner_tag s ne]
    refine ⟨or_iff_not_imp_left.2 fun no => ⟨rfl, ?_⟩, fun _ => still⟩
    rcases name_cases (K := K) b.fallen (between y) k with ⟨-, l⟩ | ⟨e, q⟩
    exacts [.inl l, .inr ⟨k, e, fun a d => no ⟨fun l => q ⟨l, a, d⟩, a, d⟩⟩]
theorem tidy_start : Tidy K (Book.start m, Stage.start T J m F) :=
  ⟨rfl, ⟨fun _ => rfl, fun _ => ⟨notMem_empty _, fun _ => (if_neg (notMem_empty _)).mpr (by rfl)⟩, One.fallen_first.symm⟩,
    fun _ _ _ => .inl rfl, nofun, fun _ _ => .inl rfl, nofun, nofun⟩
end Graupel.Adaptive.Keygen.RoundsKeyed
