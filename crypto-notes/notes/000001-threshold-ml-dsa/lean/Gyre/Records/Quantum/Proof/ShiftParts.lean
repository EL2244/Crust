import Gyre.Records.Quantum.Proof.ShiftTest
import Gyre.Records.Quantum.Proof.ShiftFacts
/-! # Parts of honest code that read hidden values, in the two runs

A member's tags, a dealer's check of tags and a member's share of a pad read keys that the shift may move. The invariant says
that these keys are the dealers' keys, so each read is exact and the two runs read alike. The gifts of a resharing are read under
keys that are tied. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column

namespace Sim
variable {T T' : Table p π} {z z' : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
  {P : Book p.N π → Log p π → Prop}
theorem dmapM {ι : Type} {f' : ι → Code p π β} {f : ι → Code p π α} (L : List ι) {R : β → α → Prop}
    (h : ∀ i ∈ L, Sim T T' z z' ν inlaid m m' P (f' i) (f i) fun a' a b l => R a' a ∧ P b l) :
    Sim T T' z z' ν inlaid m m' P (L.mapM f') (L.mapM f) fun v' v b l => List.Forall₂ R v' v ∧ P b l := by
  induction L with
  | nil => exact Sim.pure fun b l hb => ⟨.nil, hb⟩
  | cons a L ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun a₁' a₁ b l ⟨r0, hb⟩ => ?_
    refine ((ih fun i hi => h i (List.mem_cons_of_mem _ hi)).mono (fun b₁ l₁ (e : b₁ = b ∧ l₁ = l) => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q).bind
      fun v' v b₂ l₂ ⟨rv, hb₂⟩ => Sim.pure fun b₃ l₃ (e : b₃ = b₂ ∧ l₃ = l₂) => ⟨.cons r0 rv, e.1 ▸ e.2 ▸ hb₂⟩
theorem dfoldlM {ι : Type} {f' : β → ι → Code p π β} {f : β → ι → Code p π β} (L : List ι) (a₀ : β)
    (h : ∀ a, ∀ i ∈ L, Sim T T' z z' ν inlaid m m' P (f' a i) (f a i) fun a' a b l => a' = a ∧ P b l) :
    Sim T T' z z' ν inlaid m m' P (L.foldlM f' a₀) (L.foldlM f a₀) fun a' a b l => a' = a ∧ P b l := by
  induction L generalizing a₀ with
  | nil => exact Sim.pure fun b l hb => ⟨rfl, hb⟩
  | cons i L ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    refine (h a₀ i List.mem_cons_self).bind fun a₁' a₁ b l ⟨e, hb⟩ => ?_
    subst e
    exact (ih a₁' fun a j hj => h a j (List.mem_cons_of_mem _ hj)).mono (fun b₁ l₁ (e : b₁ = b ∧ l₁ = l) => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q
end Sim

variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l₀ : Log p π} {P : Book p.N π → Log p π → Prop}
/-- The key is the dealer's key at an address that honest code sees, or the address is not seen and the shift moves no key there. -/
def Fits (δ : Shift p π) (T : Table p π) (m : Mem p π) (k : Key) (sid : Digest) (i l : ℕ) : Prop :=
  (Sees m sid i l ∧ T.keys (sid, i) l = k) ∨ (¬ Sees m sid i l ∧ δ.D sid i l = 0)
theorem Fits.exact {k sid i l} (h : Fits δ T m k sid i l) (hD : δ.D sid i l ≠ 0) : Sees m sid i l ∧ T.keys (sid, i) l = k :=
  h.resolve_right fun e => hD e.2
/-- A tag on a key that fits. -/
theorem sim_tagAt (hR : δ.Still m) {sid : Digest} {i l : ℕ} {k : Key} (y : Digest) (ex : Fits δ T m k sid i l) :
    SimS δ z₀ T u f ν inlaid m P (do Typed.ask (.tag (← Typed.ask (.tagKey (k + δ.D sid i l) sid i l)) sid i l y))
      (do Typed.ask (.tag (← Typed.ask (.tagKey k sid i l)) sid i l y)) fun a' a bk l => a' = a ∧ Any bk l := by
  refine relB (askR (x' := .tagKey (k + δ.D sid i l) sid i l) (x := .tagKey k sid i l)
    (R := fun a' a => a' = a + (if Sees m sid i l ∧ T.keys (sid, i) l = k then δ.dt (sid, i) l else 0) ∧
      a = rd T (withU z₀ u) ν inlaid m (.tagKey k sid i l)) trivial trivial ⟨rd_move_tagKey hR rfl ex.exact, rfl⟩) fun tk' tk ⟨e, etk⟩ => ?_
  refine askR (x' := .tag tk' sid i l y) (x := .tag tk sid i l y) (R := fun a' a => a' = a ∧ True) trivial trivial ⟨rd_move_tag hR ?_, trivial⟩
  rcases ex with h | h
  · exact .inl ⟨h.1, by rw [etk, rd_tagKey, if_pos h, h.2], by rw [e, if_pos h]⟩
  · exact .inr ⟨by rw [e, if_neg fun a => h.1 a.1, add_zero], h.1⟩
/-- A pad between two members, on keys that fit. -/
theorem sim_padAt (hR : δ.Still m) {sid d : Digest} {i j b : ℕ} {k₁ k₂ : Key} (hb : b < p.N + 1) (h₁ : Sees m sid j i ∧ T.keys (sid, j) i = k₁)
    (h₂ : (i ≠ j ∧ Sees m sid i j ∧ T.keys (sid, i) j = k₂) ∨ (¬ Sees m sid i j ∧ δ.D sid i j = 0 ∧ δ.dh (sid, j) i = 0)) {g : Long → α} :
    SimS δ z₀ T u f ν inlaid m P
      (do let a ← Typed.ask (.half (k₁ + δ.D sid j i) sid j i)
          let c ← Typed.ask (.half (k₂ + δ.D sid i j) sid i j)
          let y ← Typed.ask (.pad (a + c) sid (min i j) (max i j) d b)
          pure (g y))
      (do let a ← Typed.ask (.half k₁ sid j i)
          let c ← Typed.ask (.half k₂ sid i j)
          let y ← Typed.ask (.pad (a + c) sid (min i j) (max i j) d b)
          pure (g y)) fun a' a bk l => a' = a ∧ Any bk l := by
  refine relB (askR (x' := .half (k₁ + δ.D sid j i) sid j i) (x := .half k₁ sid j i)
    (R := fun a' a => a' = a + δ.dh (sid, j) i ∧ a = T.pv (.half (T.keys (sid, j) i) sid j i)) trivial trivial
    ⟨by rw [rd_move_half hR rfl fun _ => h₁, if_pos h₁], by rw [rd_half, if_pos h₁, h₁.2]⟩) fun a' a ⟨e₁, v₁⟩ => ?_
  rcases h₂ with ⟨ne, h₂⟩ | ⟨n, hD, hh⟩
  · refine relB (askR (x' := .half (k₂ + δ.D sid i j) sid i j) (x := .half k₂ sid i j)
      (R := fun a' a => a' = a + δ.dh (sid, i) j ∧ a = T.pv (.half (T.keys (sid, i) j) sid i j)) trivial trivial
      ⟨by rw [rd_move_half hR rfl fun _ => h₂, if_pos h₂], by rw [rd_half, if_pos h₂, h₂.2]⟩) fun c' c ⟨e₂, v₂⟩ => ?_
    refine relB (askR (x' := .pad (a' + c') sid (min i j) (max i j) d b) (x := .pad (a + c) sid (min i j) (max i j) d b) (R := Eq) trivial trivial
      (rd_move_pad hR (.inl ?_))) fun y' y e => Sim.pure fun _ _ _ => ⟨by rw [e], trivial⟩
    unfold Table.padKey
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h, ← v₁, ← v₂, e₁, e₂]
      exact ⟨⟨hb, ne, h₂.1, h₁.1⟩, add_comm _ _, by abel⟩
    · rw [min_eq_right h, max_eq_left h, ← v₁, ← v₂, e₁, e₂]
      exact ⟨⟨hb, ne.symm, h₁.1, h₂.1⟩, rfl, by abel⟩
  · refine relB (askR (x' := .half (k₂ + δ.D sid i j) sid i j) (x := .half k₂ sid i j) (R := Eq) trivial trivial
      (by rw [rd_move_half hR rfl fun h => (h hD).elim, if_neg fun a => n a.1, add_zero])) fun c' c e₂ => ?_
    refine relB (askR (x' := .pad (a' + c') sid (min i j) (max i j) d b) (x := .pad (a + c) sid (min i j) (max i j) d b) (R := Eq) trivial trivial
      (rd_move_pad hR (.inr ⟨by rw [e₁, e₂, hh, add_zero], fun h => n ?_⟩))) fun y' y e => Sim.pure fun _ _ _ => ⟨by rw [e], trivial⟩
    rcases le_total i j with q | q
    · rw [min_eq_left q, max_eq_right q] at h; exact h.1
    · rw [min_eq_right q, max_eq_left q] at h; exact h.2
/-- The encapsulations of a giver, tied by whether they are links. -/
theorem sim_reach (hA : Apart z₀) (σ : Drawn p π) (x : Proc p π) :
    SimS δ z₀ T u f ν inlaid m P (reach σ x) (reach σ x) fun r' r _ _ => r' = none ∧ r = none ∨ ∃ v' v, r' = some v' ∧ r = some v ∧
      ∀ j, TiedO δ z₀ u (Finds σ x.duty.purpose (x.duty.next.keys j)) (v' j) (v j) ∧ ((v j).isSome → j ∈ x.duty.next.com.members) := by
  unfold reach
  refine Sim.map (across (Q := fun j r' r => TiedO δ z₀ u (Finds σ x.duty.purpose (x.duty.next.keys j)) r' r ∧
    (r.isSome → j ∈ x.duty.next.com.members)) fun j => Sim.ite (fun h => ?_) fun _ => Sim.pure fun _ _ _ => ⟨.inl ⟨rfl, rfl⟩, nofun⟩)
    fun v' v _ _ q => ?_
  · exact (sim_linkTo hA _ _ _ _ _ _).mono (fun _ _ q => q) fun _ _ _ _ q => ⟨q, fun _ => h⟩
  · have e (j) : v' j = none ↔ v j = none := by rw [← Option.not_isSome_iff_eq_none, (q j).1.isSome, Option.not_isSome_iff_eq_none]
    simp only [e]
    split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, q⟩
/-- The parcels of a giver. -/
theorem sim_gifts (hin : ¬ inlaid) {s : Party p → Prop} {v' v : Party p → Option (π.kem.CT × Key)} {sid V : Digest} {i : ℕ} {c : Party p → ℕ}
    (h : ∀ j, TiedO δ z₀ u (s j) (v' j) (v j)) (hf : ∀ j, (v j).isSome → ∀ ct, f ct (c j) ↔ s j) {g : Party p → π.kem.CT → Long → Option α} :
    SimS δ z₀ T u f ν inlaid m P
      (each p.N fun l => (v' l).elim (pure none) fun e => g l e.1 <$> Typed.ask (.give e.2 e.1 sid V i (c l)))
      (each p.N fun l => (v l).elim (pure none) fun e => g l e.1 <$> Typed.ask (.give e.2 e.1 sid V i (c l)))
      fun a' a bk l => a' = a ∧ Any bk l := by
  refine acrossE fun l => ?_
  rcases h l with ⟨e', e⟩ | ⟨ct, K', K, e', e, q⟩
  · rw [e', e]; exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
  · have := hf l (by rw [e]; rfl) ct
    rw [e', e]
    exact eqM (askR (x' := .give K' ct sid V i (c l)) (x := .give K ct sid V i (c l)) (R := fun a' a => a' = a ∧ True) trivial trivial
      ⟨rd_move_give hin q this, trivial⟩) fun _ _ _ => ⟨rfl, trivial⟩

variable [Inhabited π.kem.EK] (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hc : ¬ Clash l₀) (hL : δ.Live m) {n : ℕ} {x : Proc p π}
  {b : Batch p π} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b)
include S hc hL hx hb
/-- A key that a member holds fits. -/
theorem Sound.fits {i : Party p} {k : Key} (hk : x.keys i = some k) : Fits δ T m k b.sid (x.num i) (x.num x.party) := by
  have F := S.procs n x hx
  have hi := F.within b hb i (F.keyed b hb i (by rw [hk]; rfl)).1
  by_cases h : i ∈ p.C
  · exact .inr ⟨fun e => S.undealt hx hb hc hi h e.2, S.corrupt_dealer hx hb hL hi h _⟩
  · exact .inl (S.member_keys hx hb hc h hk)
/-- A member's tags. -/
theorem sim_tagsOn (y : Digest) :
    SimS δ z₀ T u f ν inlaid m P (tagsOn (δ.proc x) b.sid y) (tagsOn x b.sid y) fun t' t bk l => t' = t ∧ Any bk l := by
  unfold tagsOn
  rw [δ.proc_of_some hb]
  refine acrossE fun l => ?_
  dsimp only [Proc.num]
  cases hk : x.keys l with
  | none => exact Sim.pure fun _ _ hp => ⟨rfl, hp⟩
  | some k =>
    simp only [Option.map_some, Option.elim_some]
    exact eqM (sim_tagAt hL.2.2 y (S.fits hc hL hx hb hk)) fun _ _ _ => ⟨rfl, trivial⟩
omit hc in
/-- A dealer's check of its members' tags. -/
theorem sim_valid (y : Party p → Digest) (τ : Proofs p π) :
    SimS δ z₀ T u f ν inlaid m P (valid enc (δ.proc x) b y τ) (valid enc x b y τ) fun v' v bk l => v' = v ∧ Any bk l := by
  unfold valid
  rw [δ.proc_of_some hb]
  dsimp only [Proc.num]
  refine eqM (acrossE fun i => Sim.ite (fun _ => Sim.pure fun _ _ hp => ⟨rfl, hp⟩) fun hi => ?_) fun _ _ _ => ⟨rfl, trivial⟩
  replace hi : (b.M i).isSome := by simpa [Option.isSome_iff_ne_none] using hi
  split
  · rw [if_pos hi]
    exact eqM (sim_tagAt hL.2.2 (y i) (.inl (S.own_keys hx hb hi))) fun _ _ _ => ⟨rfl, trivial⟩
  · exact plainE (PlainC.check ..)
  · exact Sim.pure fun _ _ hp => ⟨rfl, hp⟩
/-- A member's share of the pads of a group. -/
theorem sim_part {G : Finset (Party p)} (hG : ∀ i ∈ G, i ≠ x.party → ∃ k, x.keys i = some k) {k : ℕ} (hk : k < p.N + 1) (d : Digest)
    (a : List Fq) :
    SimS δ z₀ T u f ν inlaid m Any (part (δ.proc x) b.sid d G k a) (part x b.sid d G k a) fun r' r bk l => r' = r ∧ Any bk l := by
  have F := S.procs n x hx
  unfold part
  rw [δ.proc_of_some hb]
  dsimp only [Proc.num]
  refine Sim.dfoldlM _ _ fun acc i hi => ?_
  have hi' : i ∈ G.erase x.party := Finset.mem_toList.1 hi
  have hij : i ≠ x.party := Finset.ne_of_mem_erase hi'
  obtain ⟨ki, hki⟩ := hG i (Finset.mem_of_mem_erase hi') hij
  have hM := (F.keyed b hb i (by rw [hki]; rfl)).1
  have hm := F.within b hb i hM
  rw [hki, if_pos hM, Option.map_some, Option.getD_some, Option.getD_some]
  refine sim_padAt hL.2.2 hk (S.own_keys hx hb hM) ?_
  by_cases h : i ∈ p.C
  · exact .inr ⟨fun e => S.undealt hx hb hc hm h e.2, S.corrupt_dealer hx hb hL hm h _,
      not_not.1 fun e => hL.1 (b.sid, x.num x.party) _ (.inr (.inr e)) (S.shown_corrupt hx hb hm h)⟩
  · exact .inl ⟨fun e => hij (num_injOn F.task.who.ok hm F.member e), S.member_keys hx hb hc h hki⟩
end Gyre.Records.Typed.Lifted
