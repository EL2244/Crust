import MoulinCores.Proof.Wire.Built.Requests
import MoulinCores.Proof.Wire.OuterGame

/-! # The public term in the second kind -/
noncomputable section
namespace MoulinCores.Wire.Built
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (N : Counts) (key : Key)

theorem note_book (W : Desk R) (named marks B) (x : Call p) (r : x.Reply) : (W.note named marks B x r).1.book = B := by
  cases x with
  | act n x => cases x <;> cases r <;> rfl
  | _ => rfl
/-- The requests after a move of the model. -/
theorem move_requests (x named marks) (s : State (R := R)) :
    Ends (fun o => o.2.1.book.requests = proposed s.1.book.requests x) (Wire.move C C' N key (.call x named marks) s) := by
  obtain ⟨W, V, y⟩ := s
  rw [move_call]
  split_ifs with h
  · refine (Ends.seq_iff _ _).2 (((First.Ends.goes_of_ends (key := key) (step_requests C N x W.book) V).ends hashWith).mono fun o e => ?_)
    have b := note_book W named marks o.1.2 x o.1.1
    dsimp only
    rcases target o.1.2 _ with _ | ⟨⟨j, l⟩, r⟩
    · exact (congrArg Book.requests b).trans e
    · exact (Ends.map_iff _ _).2 (Ends.all (fun _ => (congrArg Book.requests b).trans e) _)
  · cases x with
    | propose r => exact (h trivial).elim
    | _ => exact rfl

abbrev Notes (p : Profile) := List (Request p) × (Name → Vec 6 Fq)
def ask (x : Bytes ⊕ Move R) : Player R (Two (fun _ => Out) Move.Reply x) := call (R := Two (fun _ => Out) (Move.Reply (R := R))) x
def relayCall (named : ℕ → R.Holds) (marks : R.Marks) (u : Notes p) (x : Call p) : Player R ((x.Reply × Option (Message R)) × Notes p) :=
  (fun o : x.Reply × Option (Message R) => ((o.1, o.2.map (strip (proposed u.1 x) u.2 x)), proposed u.1 x, moves u.2 x o.1)) <$>
    ask (.inr (.call x (fun i => inFirst (named i)) marks))
def relayHost : (x : Bytes ⊕ Move R) → Notes p → Player R (Two (fun _ => Out) Move.Reply x × Notes p)
  | .inr (.call (.act n (.tell i j ψ D)) named marks), u => relayCall named marks u (.act n (.tell i j (ψ + u.2 (n, i)) D))
  | .inr (.call x named marks), u => relayCall named marks u x
  | x, u => (·, u) <$> ask x
theorem translate_eq (A : Player R α) : translate A = Prod.fst <$> A.serve relayHost ([], 0) := by
  rw [translate]
  refine congrArg (fun g => Prod.fst <$> Prog.serve g A (([], 0) : Notes p)) (funext₂ ?_)
  rintro (z | z | ⟨x, named, marks⟩) ⟨q, μ⟩
  iterate 2 rfl
  cases x with
  | act n x => cases x <;> rfl
  | _ => rfl
def builtHost : (x : Bytes ⊕ Move R) → State (R := R) × (Name → Vec 6 Fq) →
    With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × State (R := R) × (Name → Vec 6 Fq))
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move C C' N key x s
theorem game_eq' (A : Player R (Bytes × Sig)) : game C C' N A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (A.serve (builtHost C C' N key) (({}, {}, 0), 0)) >>= fun r => verdictOn key (r.1, r.2.1) := by
  rw [game]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (x | x) s <;> rfl
  · rw [verdictOn, ← bind_pure_comp]

def abs (t : Notes p × State (R := R)) : State (R := R) × (Name → Vec 6 Fq) := (t.2, t.1.2)
theorem call_step (named marks) (x : Call p) (t : Notes p × State (R := R)) (h : t.1.1 = t.2.1.book.requests) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (relayCall named marks t.1 x).serve (wireHost C C' N key) t.2
    ((fun r => (r.1, abs r.2)) <$> c).Same ((fun o => ((o.1.1, o.1.2.map (strip o.2.1.book.requests t.1.2 x)), o.2, moves t.1.2 x o.1.1)) <$>
      Wire.move C C' N key (.call x (fun i => inFirst (named i)) marks) t.2) ∧ Ends (fun r => r.2.1.1 = r.2.2.1.book.requests) c := by
  have en := move_requests C C' N key x (fun i => inFirst (named i)) marks t.2
  simp only [relayCall, ask, serve_map, serve_call, wireHost, Functor.map_map, abs]
  refine ⟨?_, (Ends.map_iff _ _).2 (en.mono fun o e => by rw [h]; exact e.symm)⟩
  simp only [map_eq_pure_bind]
  exact en.same fun o e => .of_eq (by rw [h, e])
theorem step (x : Bytes ⊕ Move R) (t : Notes p × State (R := R)) (h : t.1.1 = t.2.1.book.requests) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (relayHost x t.1).serve (wireHost C C' N key) t.2
    ((fun r => (r.1, abs r.2)) <$> c).Same (builtHost C C' N key x (abs t)) ∧ Ends (fun r => r.2.1.1 = r.2.2.1.book.requests) c := by
  rcases x with z | z | ⟨x, named, marks⟩
  · simp only [relayHost, ask, serve_map, serve_call, wireHost, builtHost, Functor.map_map]
    exact ⟨.refl _, (Ends.map_iff _ _).2 (Ends.all (fun _ => h) _)⟩
  · simp only [relayHost, ask, serve_map, serve_call, wireHost, builtHost, Functor.map_map, abs, move]
    refine ⟨.refl _, (Ends.map_iff _ _).2 ?_⟩
    simp only [Wire.move]
    split_ifs
    · exact (Ends.map_iff _ _).2 (Ends.all (fun _ => h) _)
    · exact h
  · cases x with
    | act n x =>
      cases x with
      | tell i j ψ D => exact call_step C C' N key named marks (.act n (.tell i j (ψ + t.1.2 (n, i)) D)) t h
      | _ => exact call_step C C' N key named marks (.act n _) t h
    | _ => exact call_step C C' N key named marks _ t h

theorem same (A : Player R (Bytes × Sig)) : (Wire.game C C' N (translate A)).Same (game C C' N A) := by
  rw [game_eq, game_eq', translate_eq]
  refine Prog.Same.right _ fun key => ?_
  have := serve_abs_inv abs (fun t : Notes p × State (R := R) => t.1.1 = t.2.1.book.requests) (step C C' N key) A (([], 0), {}, {}, 0) rfl
  have := Prog.Same.left (Prog.Same.map (Prog.Same.serve this (keeps Table.law) fun _ => none) Prod.fst) fun r => verdictOn key (r.1, r.2.1)
  refine Prog.Same.trans (.of_eq ?_) this
  rw [serve_map, serve_serve_pair]
  simp only [aside, serve_map, Functor.map_map, bind_map_left, abs]

theorem costs_translate {c : Bytes ⊕ Move R → ℕ} (h : ∀ x named marks x' named', c (.inr (.call x' named' marks)) ≤ c (.inr (.call x named marks)))
    {A : Player R α} {n} (hA : Costs c A n) : Costs c (translate A) n := by
  rw [translate_eq]
  refine Costs.map (Costs.serve ?_ hA _)
  rintro (z | z | ⟨x, named, marks⟩) u
  iterate 2 exact (Costs.call le_rfl).map
  cases x with
  | act n x => cases x <;> exact (Costs.call (h ..)).map
  | _ => exact (Costs.call (h ..)).map

theorem translates : Translates := fun _ _ C C' N A => ⟨by rw [← World.rom_pr, ← World.rom_pr]; exact ((same C C' N A).pr _).symm, fun _ _ _ hA =>
  ⟨costs_iff.1 (costs_translate (fun _ _ _ _ _ => le_rfl) (costs_iff.2 hA.1)), costs_iff.1 (costs_translate (fun _ _ _ _ _ => le_rfl) (costs_iff.2 hA.2.1)),
    costs_iff.1 (costs_translate (fun _ _ _ _ _ => le_rfl) (costs_iff.2 hA.2.2))⟩⟩

end MoulinCores.Wire.Built
