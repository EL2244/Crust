import ExactSeeds.Robust.Statement.Parties
import ExactSeeds.Proof.RulesBase
/-! The order of acts keeps what the side behind it keeps. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Approval
open Classical Finset Function Common Engine
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_any {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (p : Prog Q R α) : Leaves P (f <$> p) :=
  leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun a _ => h a
/-- An invariant that a host keeps off the barred calls holds at the end of each run with no barred call. -/
theorem leaves_serve_off {I : σ → Prop} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {bar : Q' → Bool}
    (hI : ∀ x s, bar x = false → I s → Leaves (fun y => I y.2) (h x s)) {p : Prog Q' R' α} (hb : p.Calls bar 0) {s : σ} (hs : I s) :
    Leaves (fun y => I y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b (hb b) hs
  | ask x _ ih => exact leaves_bind (hI x s (by simpa using hb.1) hs) fun a ha => ih a.1 (by simpa using hb.2 a.1) ha
theorem leaves_served {P : α → Prop} {p : Prog Q' R' α} (hp : Leaves P p) (h : (x : Q') → σ → Prog Q R (R' x × σ)) (s : σ) :
    Leaves (fun y => P y.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) s
  | ask x _ ih => exact leaves_then fun a => ih a.1 (hp a.1) a.2
theorem leaves_aside {P : α → Prop} (ν : (z : Q') → PMF (R' z)) {p : Prog (Q ⊕ Q') (Two R R') α} (hp : Leaves P p) :
    Leaves P (aside ν p) := leaves_map (leaves_served hp _ _) fun _ => id
end General

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {I : τ → Prop}
  {ok : Fin Γ.N → Bytes → Prop} {side : G.Side ρ Q R τ}
variable (ok) in
/-- The ask is no approval, or one that passes the test. -/
def Allows : Robust.Ask Γ ρ → Prop | .approve i m => ok i m | _ => True
variable (I ok side) in
/-- Each part of the side keeps the invariant, the rules on all asks but approvals that fail the test. -/
structure Keeps : Prop where
  rules : ∀ y x, Allows ok y → I x → Leaves (fun r => I r.2) (side.rules y x)
  sends : ∀ m i u l x, I x → Leaves (fun r => I r.2) (side.sends m i u l x)
  commits : ∀ m i u y x, I x → Leaves (fun r => I r.2) (side.commits m i u y x)
  reveals : ∀ i g root x, I x → Leaves (fun r => I r.2) (side.reveals i g root x)
  passes : ∀ i g E x, I x → Leaves (fun r => I r.2) (side.passes i g E x)
  proves : ∀ m i st S x, I x → Leaves (fun r => I r.2) (side.proves m i st S x)
  answers : ∀ m i y sm x, I x → Leaves (fun r => I r.2) (side.answers m i y sm x)
variable (K : Keeps I ok side)
include K
theorem Keeps.closes {m i au n x} (h : I x) : Leaves (fun r => I r.2.2) (closes side m i au n x) := by
  unfold Engine.closes
  refine leaves_map (P := I) ?_ fun _ => id
  split
  · exact h
  · exact leaves_map (K.rules _ _ trivial h) fun _ => id
theorem Keeps.speaks {pk m i n u l root x} (h : I x) : Leaves (fun r => I r.2.2) (speaks pk side m i n u l root x) := by
  unfold Engine.speaks
  refine leaves_bind (K.sends _ _ _ _ _ h) fun r hr => ?_
  dsimp only
  split
  · refine leaves_bind (K.reveals _ _ _ _ hr) fun z hz => ?_
    split
    · exact hz
    · exact K.closes hz
  · refine leaves_bind (P := fun z : Option G.Dg × τ => I z.2) ?_ fun z hz => hz
    cases u.check pk.2 with
    | none => exact hr
    | some y => exact K.commits _ _ _ _ _ hr
theorem Keeps.fold {i n} (l : List Reply) {s : Robust.Answer ρ × τ} (h : I s.2) :
    Leaves (fun r => I r.2) (l.foldlM (fun s z => side.rules (.reply i n z) s.2) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons z l ih => rw [List.foldlM_cons]; exact leaves_bind (K.rules _ _ trivial h) fun _ => ih
theorem Keeps.takes {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk m i n u e root x} (h : I x) :
    Leaves (fun r => I r.2.2) (takes oracle hash pk side m i n u e root x) := by
  unfold Engine.takes
  refine leaves_then fun y => ?_
  split
  · exact K.closes h
  · split
    · dsimp only
      split
      · exact K.closes h
      · exact K.speaks h
    · refine leaves_then fun ch => ?_
      dsimp only
      split
      · exact K.closes h
      · refine leaves_bind (K.fold _ h) fun l hl => ?_
        split
        · exact hl
        · exact K.speaks hl
theorem Keeps.front (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out)
    (pk : Online.Key) (x) (s : G.Mem ρ × τ) (hx : ∀ y, x = .inr (.plain y) → Allows ok y) (h : I s.2) :
    Leaves (fun r => I r.2.2) (front up oracle hash pk side x s) := by
  obtain ⟨m, s⟩ := s
  rcases x with (y | z) | ask
  · exact leaves_any (fun _ => by exact h) _
  · exact leaves_any (fun _ => by exact h) _
  cases ask with
  | fix known key => simp only [Engine.front]; split_ifs <;> exact h
  | plain ask =>
    have a := hx ask rfl
    cases ask <;> simp only [Engine.front] <;> first | exact leaves_map (K.rules _ _ a h) fun _ => id | exact h
  | offer y =>
    simp only [Engine.front]; split_ifs
    · exact h
    · exact leaves_any (fun _ => by exact h) _
  | go g =>
    simp only [Engine.front]; split
    · refine leaves_bind (K.rules _ _ trivial h) fun r hr => ?_
      split <;> exact hr
    · exact h
  | verdict i b pass points =>
    simp only [Engine.front]
    refine leaves_bind (K.rules _ _ trivial h) fun r hr => ?_
    split <;> exact hr
  | start i r l =>
    unfold Engine.front; dsimp only
    split
    · refine leaves_bind (K.rules _ _ trivial h) fun r hr => ?_
      split
      · exact leaves_then fun g => K.speaks hr
      · exact hr
    · exact h
  | audit i l =>
    unfold Engine.front; dsimp only
    split
    · refine leaves_bind (K.rules _ _ trivial h) fun r hr => ?_
      split
      · exact leaves_then fun g => K.speaks hr
      · exact hr
    · exact h
  | reply i au n e root list =>
    unfold Engine.front; dsimp only
    split
    · split
      · refine leaves_bind (P := fun z => I z.2) ?_ fun z hz => ?_
        · cases list with
          | none => exact h
          | some E => exact K.passes _ _ _ _ h
        · split
          · exact K.closes hz
          · split
            · exact hz
            · exact K.takes hz
      · exact K.takes h
    · exact h
  | account j l =>
    unfold Engine.front; dsimp only
    split
    · refine leaves_then fun st => ?_
      split
      · exact h
      · refine leaves_bind (K.proves _ _ _ _ _ h) fun z hz => ?_
        split
        · exact leaves_then fun _ => hz
        · exact hz
    · exact h
  | answer l y =>
    unfold Engine.front; dsimp only
    split
    · refine leaves_then fun sm => ?_
      split
      · exact leaves_map (K.answers _ _ _ _ _ h) fun _ => id
      · exact h
    · exact h
end ExactSeeds.Robust.Proof.Approval
