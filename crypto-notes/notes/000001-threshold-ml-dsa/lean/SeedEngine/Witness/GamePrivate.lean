import SeedEngine.Witness.GameShown
import SeedEngine.Proof.Game.MendHides
import SeedEngine.Proof.Game.MendPaper
/-! # Hidden private values on the small setting

The premises of `HidesPrivate` can be met by an input of holder 1, who lies outside `C⁺`. An address on the wire of the input breaks
`Program.Guards`, and a note that shows the private value breaks the claim if `Program.Blind` is dropped. -/
noncomputable section
namespace SeedEngine.Witness.Private
open Common Finset Function Classical Setting Proof.Promise Small
open Shown (Plays code law_ne plays_pure plays_call plays_at)

/-- The program with one input of holder 1. Its wire is the output, with or without an address. -/
@[reducible] def input (tag : Option Bool) : G.Program := prog {0, 1, 2} Role.input.get none fun _ => some ⟨inputWire, tag, {1}⟩

/-- The choice of the values 0 and 1 for holder 1. -/
def choice (x : Name) : G.Choice := ⟨1, x, fun b => b.toNat⟩

theorem blind (tag) (a a' : Z) : (input tag).Blind 1 a a' := ⟨trivial, trivial, fun _ _ _ => ⟨nofun, fun _ _ => rfl⟩⟩

theorem good (tag) : (input tag).Good (matching (input tag)) (profile fun _ => input tag) :=
  good_input (Subset.refl _) _ fun _ _ k => by cases k; exact ⟨rfl, Subset.refl _⟩

/-- **The premises can be met.** The program is sealed and meets all rules, the choice of unlike values is fair, and the program
guards private values. So no program that reads no result tells the two values apart. -/
theorem hidden : (input none).Sealed ∧ (input none).Good (matching (input none)) (profile fun _ => input none) ∧
    (input none).Guards (matching (input none)) ∧
    (∀ x, (choice x).Fair (profile fun _ => input none) ∧ (choice x).a false ≠ (choice x).a true) ∧
    ∀ (α : Type) (A : G.Choosing α), A.Calls (fun | .inl (.inl (.result ..)) => true | _ => false) 0 →
      (func (profile fun _ => input none) matching).law (A.via (picking (profile fun _ => input none) false)) =
        (func (profile fun _ => input none) matching).law (A.via (picking (profile fun _ => input none) true)) := by
  have guards : (input none).Guards (matching (input none)) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩
  refine ⟨sealed, good _, guards, fun x => ⟨⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide,
    fun y k => by cases k; exact ⟨fun _ => trivial, blind none ..⟩⟩, by simp [choice]⟩, fun α A hA => ?_⟩
  exact Proof.Game.hidesPrivate_of Proof.Game.paperForm G (Subset.refl _) _ _ (fun x y k => by cases k; exact good _) α A
    (.inr ⟨hA.of_le fun c k => by rcases c with (c | c) | c <;> first | exact k | (cases c <;> exact k),
      fun x y k => by cases k; exact guards⟩)

/-- With an address on the wire of the input, the premise `Program.Guards` fails. This says nothing on whether the claim
fails. `Witness.GameUnguarded` shows that it fails without the premise. -/
theorem unguarded : ¬ (input (some true)).Guards (matching (input (some true))) := fun k => by
  let h : G.Hand := ⟨0, fun _ _ => none, 0, 0⟩
  have := (k sealed h h 0 (update 0 1 1) 0 1 ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ l => l.elim⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl (fun j => by
    by_cases e : j = 1
    · subst e
      exact .inr ⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, blind ..⟩
    · exact .inl (update_of_ne e ..).symm) le_rfl (by rintro p (⟨_, _, _, e⟩ | ⟨_, _, e⟩) <;> cases e)).2 () true _ rfl rfl
  rw [inputWire, wire_none, wire_none] at this
  erw [run_input (r := 0), run_input (r := 0)] at this
  simp at this

/-! ## A note shows a private value -/

/-- The program in which holder 1 notes its private value. -/
@[reducible] def noted : G.Program := prog {0, 1, 2} (.note 1 fun o _ _ => o.priv) none fun _ => none

theorem noted_rows (c o W v l) : noted.row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Program.Linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem noted_good : noted.Good (matching noted) (profile fun _ => noted) := by
  have s := shape (T := {0, 1, 2}) (ρ := .input) (a := none) (out := fun _ => none) (Subset.refl _) (fun _ => noted) nofun
  have no : ¬ noted.Matched () := id
  have sealed : noted.Sealed := fun _ => trivial
  have same : ∀ h h', (matching noted).Alike h h' → h = h' := fun h h' k => by
    rw [matching, if_neg no] at k
    exact hand_ext (known_ext k.1 k.2.1) k.2.2.1 k.2.2.2
  refine ⟨{ preparers := s.preparers, places := s.places, depth := s.depth, claims := s.claims, outputs := nofun, link := s.link
            dealers := fun _ h => absurd h (notMem_empty _), sides := fun ι => ι.2.elim, wide := s.wide, narrow := s.narrow
            rowed := s.rowed, lines := s.lines, blocks := s.blocks
            folds := fun c o W v σ => by
              rw [if_neg (by simp [Program.Folds])]
              exact .inl (by simp [Program.entries, noted_rows]) },
    fun c W v _ b _ l _ => by simp [noted_rows, Row.value], fun _ _ _ c => c.elim, fun t => ?_,
    fun _ _ _ _ _ _ _ _ k => absurd k no, ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_,
    fun k => absurd sealed k, fun k => absurd k not_nonempty_empty⟩
  · rw [matching, if_neg no]
    exact ⟨fun b k _ => by simpa [pick] using k, fun m => ⟨t G.plus, by simp [pick], fun p k => absurd k no⟩⟩
  · obtain rfl := same _ _ k
    exact ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => (by cases k), fun _ _ _ _ _ _ _ k => (by cases k), by simp, by simp, by simp⟩
  · obtain rfl := same _ _ k
    simp

/-- A choice is taken if the party lies outside `C⁺`, the program is sealed and both values are allowed. -/
def loosely {G : Setting} [G.Chosen] (X : G.Profile) (b : Bool) :
    (c : G.Both ⊕ G.Choice) → Prog G.Both (Both.Ans G) (Two (Both.Ans G) (fun _ => Option (G.Dg × ℕ)) c)
  | .inl c => call c
  | .inr c => if c.i ∉ G.plus.1 ∧ ∀ y, X.parse c.x = some y → y.prog.Sealed ∧ ∀ k, y.prog.allowed c.i (c.a k) then
      call (R := Both.Ans G) (.inl (.start c.i c.x (c.a b))) else pure none

/-- The claim `HidesPrivate` before a pass, with no premise on notes and private terms. -/
def HidesUnblind : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : G.Choosing α),
    A.Calls (fun | .inl (.inr (.judge _ _ (some _))) => true | _ => false) 0 →
      (func X M).law (A.via (loosely X false)) = (func X M).law (A.via (loosely X true))

/-- A call that is handed on. -/
abbrev on' (c : G.Both) : G.Choosing (Both.Ans G c) := call (R := Two (Both.Ans G) fun _ => Option (G.Dg × ℕ)) (.inl c)

/-- Holders 1 and 2 join, and holder 1 enters its round. The result says that its note is zero. -/
def noting : G.Choosing Prop := do
  let _ ← on' (.inr (.fix 0))
  let a : Option Dg ← on' (.inl (.draw 1))
  let a' : Option Dg ← on' (.inl (.draw 2))
  let _ ← call (R := Two (Both.Ans G) fun _ => Option (G.Dg × ℕ)) (.inr (choice (Shown.request a a')))
  let _ ← on' (.inl (.start 2 (Shown.request a a') 0))
  let _ ← on' (.inr (.go 1 1))
  let _ ← on' (.inl (.give 1 1 fun _ => ()))
  let τ : G.Replies ← on' (.inr (.enter 1 1 0 0))
  pure (τ () = 0)

/-- The record of the batch, and the state of the functionality after the salts. -/
def record (x : Name) (priv : Fin 4 → Option Z) : G.Record :=
  ⟨x, ⟨noted, x.salt, fun _ _ => x.source⟩, 0, 0, priv, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩

def state (t : Dg → Z) (salt : Fin 4 → Option Dg) (stand : Fin 4 → ℕ → G.Stand) (records : Dg → Option G.Record) : G.Func :=
  { first (G := G) t with known := some 0, count := update (update 0 1 1) 2 1, salt := salt, stand := stand, records := records }

theorem noting_plays (b : Bool) (t : Dg → Z) : Plays (profile fun _ => noted) matching
    (noting.via (loosely (profile fun _ => noted) b)) (first t) (fun _ => none) fun a _ _ => a ↔ (b.toNat : Z) = 0 := by
  have fair (x) : (choice x).i ∉ G.plus.1 ∧ ∀ y, (profile fun _ => noted).parse (choice x).x = some y →
      y.prog.Sealed ∧ ∀ k, y.prog.allowed (choice x).i ((choice x).a k) :=
    ⟨show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide, fun y k => by cases k; exact ⟨fun _ => trivial, fun _ => trivial⟩⟩
  simp only [noting, on', via_bind, via_call, loosely, if_pos (fair _)]
  refine plays_pure () rfl (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a
  refine plays_call ?_
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a'
  obtain ⟨x, hx, h₁, h₂⟩ : ∃ x, Shown.request (some a) (some a') = x ∧ x.salt 1 = a ∧ x.salt 2 = a' :=
    ⟨_, rfl, by simp [Shown.request], by simp [Shown.request]⟩
  have c₁ : (update (update 0 1 1) 2 1 : Fin 4 → ℕ) 1 = 1 := by simp
  have c₂ : (update (update 0 1 1) 2 1 : Fin 4 → ℕ) 2 = 1 := by simp
  have stood (u : Fin 4 → G.Store) : u = fun _ _ _ => none := funext fun _ => funext fun _ => funext fun l => l.elim
  refine ends_pure.2 ?_
  dsimp only [Function.comp]
  rw [hx]
  refine plays_at (state t (update (update (fun _ => none) 1 (some a)) 2 (some a')) (fun _ _ => .idle) fun _ => none)
    (by rw [stood (update _ _ _)]; rfl) (plays_call ?_)
  simp only [code, user, choice]
  rw [if_pos ⟨by simp, by simp [state, h₁], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid T₁ k₁ _
  refine ends_pure.2 ?_
  erw [if_pos (by exact ⟨rfl, rfl⟩)]
  refine plays_at (state t (update (update (update (fun _ => none) 1 (some a)) 2 (some a')) 1 none)
    (put (G := G) (fun _ _ => .idle) 1 1 (.joined rid))
    (update (fun _ => none) rid (some (record x (update (fun _ => none) 1 (some (b.toNat : Z)))))))
    (by simp only [state, c₁, Func.note, record]; congr) (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by simp, by simp [state, h₂], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid' T₂ k₂ g₂
  obtain rfl := g₂.eq k₁ k₂
  refine ends_pure.2 ?_
  simp only [state, update_self, Option.getD_some]
  rw [if_pos ⟨rfl, by simp [record]⟩]
  obtain ⟨priv, hp⟩ : ∃ priv : Fin 4 → Option Z, priv = update (update (fun _ => none) 1 (some (b.toNat : Z))) 2 (some 0) :=
    ⟨_, rfl⟩
  have joined : (record x priv).Joined := fun j _ hj => by fin_cases j <;> simp [hp, record] at *
  have one : (record x priv).priv 1 = some (b.toNat : Z) := by simp [hp, record]
  refine plays_at (state t (update (update (update (update (fun _ => none) 1 (some a)) 2 (some a')) 1 none) 2 none)
    (put (G := G) (put (G := G) (fun _ _ => .idle) 1 1 (.joined rid')) 2 1 (.joined rid'))
    (update (fun _ => none) rid' (some (record x priv)))) (by simp only [state, Func.note, update_idem, c₂, hp]; rfl) ?_
  refine plays_pure () (by simp only [code, adversary, state, put_ne (G := G) _ _ (by decide : ¬ ((1 : Fin 4) = 2 ∧ 1 = 1)), put_self,
    update_self, if_pos joined]; rfl) (plays_pure () rfl (plays_call ?_))
  simp only [code, adversary, put_self, update_self, one]
  rw [if_pos ⟨by simp [record], by simp [record], by simp [record]⟩]
  intro u
  show (_ : Z) = 0 ↔ _
  simp [Record.enter, record, Program.own]

/-- **A note shows the private value.** -/
theorem note_shows : ¬ HidesUnblind := fun h => by
  refine law_ne (E := id) (fun t => (noting_plays false t).mono fun _ _ _ k => k.2 (by simp))
    (fun t => (noting_plays true t).mono fun _ _ _ k e => by simpa using k.1 e)
    (h G (Subset.refl _) (profile fun _ => noted) matching (fun x y k => by cases k; exact noted_good) Prop noting
      (by simp [noting, on', Prog.Calls, call, bind, Prog.bind, pure]))

end SeedEngine.Witness.Private
