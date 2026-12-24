import MoulinHelped.Sealed.Keys.Proof.FlowingShape
/-! # Run keys of key runs and seeds of wide integers as names of a box -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

abbrev Name (G : Setup) := (Option (Handle G) × Dig × Pr G) ⊕ Party G × Source × Dig
abbrev Rest (G : Setup) := Pr G ⊕ Unit
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two (fun _ => PairStreams) fun _ => Fin 4 → Stream
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws (fun _ => unif _) fun _ => unif _
abbrev BoxAt (G : Setup) := Hop.Keyed.Cell Dig (Name G) (Rest G) ⊕ At G
abbrev Boxed (G : Setup) : BoxAt G → Type := Many.Low Dig (Name G) (Rest.Ans G) (Below G)
abbrev boxedLaw (G : Setup) : (z : BoxAt G) → PMF (Boxed G z) := Many.lowLaw (restLaw G) (belowLaw G)
/-- The reads over the cells of the box. -/
def mixed (late : Bool) : (a : Read G) → Prog (BoxAt G) (Boxed G) a.Ans
  | .cell (.inl (.inl (.base (.streams rk a b)))) => .ask (.inl (.base rk (.inl (a, b)))) .ret
  | .cell (.inl (.inr (.base (.wide y)))) => .ask (.inl (.base y (.inr ()))) .ret
  | .cell z => .ask (.inr z) .ret
  | .run h rid p _ => .ask (.inr (.inl (.inr (.run h rid p)))) .ret
  | .seeds i u th => .ask (.inr (.inl (.inl (.seeds i u th)))) .ret
  | .pad h v p _ => .ask (.inr (.inl (.inr (.pad h v p)))) .ret
  | .flow h rid a b _ => Many.low (N := Dig) (K := Name G) (Y := Rest.Ans G) (V := Below G) late (.inl (.eval (.inl (h, rid, pairOf a b)) (.inl (a, b))))
  | .wide i u th => Many.low (N := Dig) (K := Name G) (Y := Rest.Ans G) (V := Below G) late (.inl (.eval (.inr (i, u, th)) (.inr ())))
theorem cell_cases (z : At G) : (∃ rk a b, z = .inl (.inl (.base (.streams rk a b)))) ∨ (∃ y, z = .inl (.inr (.base (.wide y)))) ∨
    under' z = false ∧ ∀ late, mixed late (.cell z) = .ask (.inr z) .ret := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x with
      | streams rk a b => exact .inl ⟨rk, a, b, rfl⟩
      | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
    | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
  · cases c with
    | base x => cases x with
      | wide y => exact .inr (.inl ⟨y, rfl⟩)
      | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
    | _ => exact .inr (.inr ⟨rfl, fun _ => rfl⟩)
  · exact .inr (.inr ⟨rfl, fun _ => rfl⟩)

inductive First (G : Setup)
  | side (z : At G) | streams (rk : Dig) (a b : Party G) | wide (y : Dig) | run (h : Option (Handle G)) (rid : Dig) (p : Pr G)
  | seed (i : Party G) (u : Source) (th : Dig)
/-- The value by which a cell serves one kind of run. -/
def tagOf : At G → Option Dig | .inl (.inr (.run _ rid _)) => some rid | .inl (.inl (.seeds _ _ th)) => some th | _ => none
theorem head_law : (unif (Fin 64 → Dig)).map (· 0) = unif Dig := by
  ext y
  have := avg_unif_set (X := Fin 64 → Dig) (Y := Dig) (· 0) (fun x y => update x 0 y) (fun _ _ => update_self ..) (fun _ _ => by simp)
    fun x => PMF.pure (x 0) y
  have e (p : PMF Dig) : avg p (fun v => PMF.pure v y) = p y := (PMF.bind_apply ..).symm.trans (by rw [PMF.bind_pure])
  rw [← e, avg_map]
  refine this.trans ?_
  simp only [update_self, e]; exact avg_const ..
def firstLinks (G : Setup) : Links (G := G) (belowLaw G) (boxedLaw G) where
  ι := First G
  e | .side z => z | .streams rk a b => .inl (.inl (.base (.streams rk a b))) | .wide y => .inl (.inr (.base (.wide y)))
    | .run h rid p => .inl (.inr (.run h rid p)) | .seed i u th => .inl (.inl (.seeds i u th))
  e' | .side z => .inr z | .streams rk a b => .inl (.base rk (.inl (a, b))) | .wide y => .inl (.base y (.inr ()))
     | .run h rid p => .inl (.name (.inl (h, rid, p))) | .seed i u th => .inl (.name (.inr (i, u, th)))
  c | .side _ | .streams .. | .wide _ | .run .. => fun y => y | .seed .. => (· 0)
  law | .side _ | .streams .. | .wide _ | .run .. => PMF.map_id _ | .seed .. => head_law
  S b | .side z => under' z = false ∧ ∀ x ∈ tagOf z, (x, true) ∉ b.kinds | .streams .. | .wide _ => True
      | .run _ x _ | .seed _ _ x => (x, true) ∈ b.kinds
  U b z := ∃ x ∈ tagOf z, (x, true) ∉ b.kinds ∧ (x, false) ∉ b.kinds
  U' b | .inl (.name (.inl (_, x, _))) | .inl (.name (.inr (_, _, x))) => (x, true) ∉ b.kinds | _ => False
  inj b i j u w e := by
    rcases e with e | e
    · cases i <;> cases j <;> cases e <;> first | rfl | exact (Bool.false_ne_true (Eq.symm u.1)).elim | exact (Bool.false_ne_true (Eq.symm w.1)).elim | exact absurd w (u.2 _ rfl) | exact absurd u (w.2 _ rfl)
    · cases i <;> cases j <;> cases e <;> rfl
theorem first_false (b : Book G) (x : Dig) (names) : (firstLinks G).Grows b { b.note x false with names := names } := by
  have e (y : Dig) : (y, true) ∈ (x, false) :: b.kinds ↔ (y, true) ∈ b.kinds := by simp
  refine ⟨fun i m => .inl ?_, fun z ⟨y, m, u, w⟩ => ⟨y, m, mt (e y).2 u, fun c => w (.tail _ c)⟩, fun z m => ?_⟩
  · cases i
    exacts [⟨m.1, fun y u => mt (e y).2 (m.2 y u)⟩, trivial, trivial, (e _).1 m, (e _).1 m]
  · rcases z with (_ | _ | (⟨_, y, _⟩ | ⟨_, _, y⟩)) | _
    exacts [m, m, mt (e y).2 m, mt (e y).2 m, m]
theorem first_true (b : Book G) {x : Dig} (h : (x, false) ∉ b.kinds) (truth offs) :
    (firstLinks G).Grows b { b.note x true with truth := truth, offs := offs } := by
  have new (y : Dig) (m : (y, true) ∈ (x, true) :: b.kinds) : (y, true) ∈ b.kinds ∨ ((y, true) ∉ b.kinds ∧ (y, false) ∉ b.kinds) ∧ (y, true) ∉ b.kinds := by
    by_cases c : (y, true) ∈ b.kinds
    · exact .inl c
    · cases (List.mem_cons.1 m).resolve_right c; exact .inr ⟨⟨c, h⟩, c⟩
  refine ⟨fun i m => ?_, fun z ⟨y, m, u, w⟩ => ⟨y, m, fun c => u (.tail _ c), fun c => w (.tail _ c)⟩, fun z m => ?_⟩
  · cases i
    exacts [.inl ⟨m.1, fun y u c => m.2 y u (.tail _ c)⟩, .inl trivial, .inl trivial, (new _ m).imp_right fun w => ⟨⟨_, rfl, w.1⟩, w.2⟩,
      (new _ m).imp_right fun w => ⟨⟨_, rfl, w.1⟩, w.2⟩]
  · rcases z with (_ | _ | (⟨_, y, _⟩ | ⟨_, _, y⟩)) | _
    exacts [m, m, fun c => m (.tail _ c), fun c => m (.tail _ c), m]
theorem first_lay (b : Book G) (l) : (firstLinks G).Grows b { b with lanes := l } :=
  ⟨fun i m => .inl (by cases i <;> exact m), fun _ m => m, fun z m => by rcases z with (_ | _ | (⟨_, y, _⟩ | ⟨_, _, y⟩)) | _ <;> exact m⟩
theorem tag_none {z : At G} (h : ¬ Special z) : tagOf z = none := by
  rcases z with (c | c) | z
  · cases c <;> first | rfl | exact absurd trivial h
  · cases c <;> first | rfl | exact absurd trivial h
  · rfl
theorem before_le (B) : (skeletal (belowLaw G) before).chance B ≤ (skeletal (boxedLaw G) (mixed false)).chance B := by
  refine simulated (I := (firstLinks G).Holds) (fun b z n T T' K K' d i h => ?_) (fun b b' T T' m i => ?_) (fun b a b' f T T' K K' d i h => ?_)
    (fun b h' v p _ T T' K K' d i h => i.read (.side (.inl (.inr (.pad h' v p)))) ⟨rfl, nofun⟩ (fun ⟨_, m, _⟩ => nomatch m) id h) (Links.start _) B
  · rcases cell_cases z with ⟨rk, a, b', rfl⟩ | ⟨y, rfl⟩ | ⟨u, e⟩
    · exact i.read (.streams rk a b') trivial nofun id h
    · exact i.read (.wide y) trivial nofun id h
    · rw [e]; exact i.read (.side z) ⟨u, by rw [tag_none n]; nofun⟩ (fun ⟨_, m, _⟩ => nomatch (tag_none n).symm.trans m) id h
  · cases m with
    | same => exact i
    | name rid p h => exact i.grow (first_false ..)
    | note rid c => exact i.grow (first_true b c _ _)
    | lay l => exact i.grow (first_lay ..)
  have still {x} (c : (x, true) ∉ b.kinds) : (x, true) ∉ (x, false) :: b.kinds := by simpa using c
  cases f with
  | seeds j u th c =>
    exact (i.grow (first_false b th _)).read (.side (.inl (.inl (.seeds j u th)))) ⟨rfl, fun _ e => by cases e; exact still c⟩
      (fun ⟨_, e, _, w⟩ => by cases e; exact w (.head _)) id h
  | run h' rid p c =>
    exact (i.grow (first_false b rid _)).read (.side (.inl (.inr (.run h' rid p)))) ⟨rfl, fun _ e => by cases e; exact still c⟩
      (fun ⟨_, e, _, w⟩ => by cases e; exact w (.head _)) id h
  | sure h' rid x y c | off h' rid x y c =>
    exact (i.grow (first_true b c _ _)).read (.run h' rid (pairOf x y)) (.head _) (fun ⟨_, e, w, _⟩ => by cases e; exact w (.head _)) (fun w => w (.head _))
      fun v T T' i => i.read (.streams v x y) trivial nofun id h
  | wide j u th c =>
    exact (i.grow (first_true b c _ _)).read (.seed j u th) (.head _) (fun ⟨_, e, w, _⟩ => by cases e; exact w (.head _)) (fun w => w (.head _))
      fun v T T' i => i.read (.wide (v 0)) trivial nofun id h
end MoulinHelped.Sealed.Keys.Flow
