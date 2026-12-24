import SeedEngine.Proof.PlainSeparates
import SeedEngine.Proof.PlainRun

/-! # Profiles with the rings of bits and residues only

A program whose rows lie in the rings of bits and residues needs no further ring. It keeps all rules if the ways into further
rings and their folds are left out. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting Proof.Plain

variable {G : Setting} [G.Chosen] (P : G.Program)

/-- The ways into the rings of bits and residues. -/
def twoWays : (s : G.S) → (c : G.Rg) → Option ((G.kind s).Into (G.ring c))
  | _, .more _ => none
  | s, c => P.into s c

/-- The program with no way into a further ring, and no fold there. It tests the rings of its profile. -/
def narrowed : G.Program := { P with into := twoWays P, blocks := fun | .more _ => [] | c => P.blocks c, rings := none }

/-- The profile of these programs, which tests no further ring. -/
def narrow (X : G.Profile) : G.Profile :=
  { X with
    parse := fun x => (X.parse x).map fun y => { y with prog := narrowed y.prog }
    used := {c | ∀ r, c ≠ .more r}
    rowed := {c | ∀ r, c ≠ .more r} }

theorem narrowed_run (h x named r) : (narrowed P).run h x named r = P.run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [run_succ, run_succ, ih]
    rfl

theorem narrowed_row {c} (hc : ∀ r, c ≠ .more r) (o W v l) : (narrowed P).row c o W v l = P.row c o W v l := by
  cases c with
  | more r => exact absurd rfl (hc r)
  | _ => cases l <;> rfl

theorem narrowed_more (r o W v l) : (narrowed P).row (.more r) o W v l = ⟨[], 0⟩ :=
  row_of_not_lies (fun h => by cases l <;> first | (cases h.2; done) | cases h.1) o W v

theorem narrowed_entries {c} (hc : ∀ r, c ≠ .more r) (o W v s) : (narrowed P).entries c o W v s = P.entries c o W v s := by
  simp only [Program.entries, narrowed_row P hc]
  rfl

theorem narrowed_products {c} (hc : ∀ r, c ≠ .more r) (o W v s) : (narrowed P).products c o W v s = P.products c o W v s := by
  simp only [Program.products, narrowed_entries P hc]
  rfl

theorem narrowed_none (r o W v s) : (narrowed P).entries (.more r) o W v s = [] :=
  List.flatMap_eq_nil_iff.2 fun l _ => by rw [narrowed_more]; rfl

variable {P} {X : G.Profile} {M : G.Matching}

theorem shape_narrowed (h : P.Shape X) (hp : ∀ p, (narrowed P).Checks (G.sort p)) (hc : ∀ c, (narrowed P).Checks (G.claimSort c)) :
    (narrowed P).Shape (narrow X) :=
  { h with
    places := fun p => ⟨by
      have := (h.places p).1
      unfold Program.Fitted at this ⊢
      rw [show (narrowed P).role p = P.role p from rfl]
      cases hr : P.role p <;> rw [hr] at this <;> first | exact ⟨this.1, this.2.1, this.2.2.1, hp p⟩ | exact this, (h.places p).2⟩
    claims := fun c j φ e => ⟨(h.claims c j φ e).1, (h.claims c j φ e).2.1, hc c⟩
    link := fun e => ⟨(h.link e).1, (h.link e).2.1, by simp [narrow], by simp [narrow]⟩
    rowed := fun s c e => by cases c <;> first | cases e | simp [narrow]
    blocks := fun c => by
      cases c with
      | more r => exact ⟨Nat.zero_le _, nofun, fun e => absurd rfl e⟩
      | _ => exact ⟨(h.blocks _).1, (h.blocks _).2.1, fun _ => by simp [narrow]⟩
    folds := fun c o W v s => by
      cases c with
      | more r =>
        rw [if_neg fun e => e rfl]
        exact .inl (narrowed_none P r o W v s)
      | _ =>
        rw [narrowed_entries P (by exact nofun), narrowed_products P (by exact nofun)]
        exact h.folds _ o W v s
    rings := nofun
    joins := fun c o W v s => by
      cases c with
      | more r =>
        rw [Program.products, narrowed_none]
        cases (narrowed P).joins (.more r) s <;> simp [JoinedProduct.on, Function.comp_def]
      | _ =>
        rw [narrowed_entries P (by exact nofun), narrowed_products P (by exact nofun)]
        exact h.joins _ o W v s }

theorem good_narrowed (h : P.Good M X) (hp : ∀ p, (narrowed P).Checks (G.sort p))
    (hc : ∀ c, (narrowed P).Checks (G.claimSort c)) : (narrowed P).Good M (narrow X) :=
  { h with
    shape := shape_narrowed h.shape hp hc
    separates := fun c W v hv a hs l hl => by
      by_cases e : ∀ r, c ≠ .more r
      · simp only [narrowed_row P e] at hs ⊢
        exact h.separates c W v hv a hs l hl
      · obtain ⟨r, rfl⟩ : ∃ r, c = .more r := by simpa using e
        rw [narrowed_more]
        simp [Row.value]
    cancels := fun a b x named r => by
      rw [narrowed_run, narrowed_run]
      exact h.cancels a b x named r }

/-- The premises on a profile carry over. -/
theorem narrow_ok {M : G.Program → G.Matching} (h : X.Ok M) (hc : ∀ x y, X.parse x = some y →
    (∀ p, (narrowed y.prog).Checks (G.sort p)) ∧ ∀ c, (narrowed y.prog).Checks (G.claimSort c)) : ∃ M', (narrow X).Ok M' := by
  refine ⟨fun P => @epsilon _ ⟨M P⟩ fun N => P.Good N (narrow X), fun x y hy => ?_, h.two, ⟨.two, by simp [narrow]⟩, Subset.rfl⟩
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨epsilon_spec (p := fun N => (narrowed y.prog).Good N (narrow X)) ⟨_, good_narrowed (h.good x y e).1 (hc x y e).1 (hc x y e).2⟩,
    (h.good x y e).2⟩

end SeedEngine.Witness
