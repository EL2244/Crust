import Graupel.Adaptive.Keygen.Witness.NetSpec
import MoulinUnaided.Proof.EngineWitness.EnterHop
/-! # Listed coins give the steps of a party again -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common
open Moulin.Engine (Setup Got PartyProg)
open MoulinUnaided.Engine.Witness.Enter (Hops)
open Shared.Circuit.Stock (lawH)
variable {G : Setup} {α : Type}

/-! ## The listed steps are the steps -/
theorem listing_law (p : Coin.P α) : ∀ c, (listing p c).map Prod.fst = lawH 0 p := by
  induction p with
  | ret a => exact fun c => PMF.pure_map ..
  | coin n k ih => exact fun c => (PMF.map_bind ..).trans (congrArg _ (funext fun i => ih i _))
  | ask x k ih => exact fun c => ih 0 c
theorem advance_of_hops {p : PartyProg G α} {r} (h : Hops p r) : ∀ c, ∃ c', (r, c') ∈ (advance p c).support := by
  induction h with
  | ret a => exact fun c => ⟨c, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | coin i _ ih =>
    exact fun c => (ih (i :: c)).imp fun _ m => (PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, m⟩
  | @draw l k r z hz _ ih =>
    intro c
    obtain ⟨⟨_, c₁⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 (listing_law l.built c ▸ hz : z ∈ ((listing l.built c).map Prod.fst).support)
    exact (ih c₁).imp fun _ m' => (PMF.mem_support_bind_iff ..).2 ⟨_, m, m'⟩
  | fly m k => exact fun c => ⟨c, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem hops_of_advance {p : PartyProg G α} : ∀ {c y}, y ∈ (advance p c).support → Hops p y.1 := by
  induction p with
  | ret a => intro c y h; cases (PMF.mem_support_pure_iff ..).1 h; exact .ret a
  | coin n k ih => intro c y h; obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .coin i (ih i h)
  | ask x k ih =>
    intro c y h
    cases x with
    | draw l =>
      obtain ⟨z, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      exact .draw z.1 (show _ ∈ (lawH 0 l.built).support from listing_law l.built c ▸ (PMF.mem_support_map_iff ..).2 ⟨z, m, rfl⟩) (ih _ h)
    | send m => cases (PMF.mem_support_pure_iff ..).1 h; exact .fly m k

/-! ## Reading the list -/
theorem reread_listing {p : Coin.P α} : ∀ {c y}, y ∈ (listing p c).support →
    ∃ l, y.2 = l.reverse ++ c ∧ ∀ rest, reread p (l ++ rest) = some (y.1, rest) := by
  induction p with
  | ret a => intro c y h; cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨[], rfl, fun _ => rfl⟩
  | coin n k ih =>
    intro c y h
    obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨l, e, r⟩ := ih i h
    exact ⟨i :: l, by simp [e], fun rest => (dif_pos i.2).trans (r rest)⟩
  | ask x k ih => intro c y h; exact ih 0 h
/-- The coins l lead the program p to the stop r, whatever follows them. -/
def Leads (p : PartyProg G α) (l : List ℕ) (r : Stop G α) : Prop := ∀ rest, resume p (l ++ rest) = some (r, rest)
theorem resume_advance {p : PartyProg G α} : ∀ {c y}, y ∈ (advance p c).support → ∃ l, y.2 = l.reverse ++ c ∧ Leads p l y.1 := by
  induction p with
  | ret a => intro c y h; cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨[], rfl, fun _ => rfl⟩
  | coin n k ih =>
    intro c y h
    obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨l, e, r⟩ := ih i h
    exact ⟨i :: l, by simp [e], fun rest => (dif_pos i.2).trans (r rest)⟩
  | ask x k ih =>
    intro c y h
    cases x with
    | draw d =>
      obtain ⟨z, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨l, e, r⟩ := reread_listing m
      obtain ⟨l', e', r'⟩ := ih _ h
      refine ⟨l ++ l', by simp [e', e], fun rest => ?_⟩
      rw [resume, List.append_assoc, r]
      exact r' rest
    | send m => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨[], rfl, fun _ => rfl⟩
/-- The same through the replies xs. -/
def Traced (p : PartyProg G α) (l : List ℕ) : List (Got G) → Stop G α → Prop
  | [], r => Leads p l r
  | x :: xs, r => ∃ l₁ l₂ m k, l = l₁ ++ l₂ ∧ Leads p l₁ (.inr (m, k)) ∧ Traced (k x) l₂ xs r
theorem Traced.replay : ∀ {xs} {p : PartyProg G α} {l r}, Traced p l xs r → replay p l xs = some r
  | [], p, l, r, h => by rw [Control.replay, ← l.append_nil, h []]; rfl
  | x :: xs, p, _, r, ⟨l₁, l₂, m, k, rfl, h, h'⟩ => by rw [Control.replay, h l₂]; exact h'.replay
theorem Traced.snoc : ∀ {xs} {p : PartyProg G α} {l m k}, Traced p l xs (.inr (m, k)) → ∀ {x l' r}, Leads (k x) l' r →
    Traced p (l ++ l') (xs ++ [x]) r
  | [], _, l, m, k, h, _, l', _, h' => ⟨l, l', m, k, rfl, h, h'⟩
  | _ :: _, _, _, _, _, ⟨l₁, l₂, m, k, rfl, h, t⟩, _, l', _, h' => ⟨l₁, l₂ ++ l', m, k, List.append_assoc .., h, t.snoc h'⟩
end Graupel.Adaptive.Keygen.Net.Control
