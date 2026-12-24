import MoulinUnaided.Proof.Whole.Channels.LateWitSignGate
import MoulinUnaided.Proof.Whole.Channels.LateWitSignLow
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredRound
open MoulinUnaided.Whole.BaseLayer
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset Function MoulinUnaided.Join
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits)
open MoulinUnaided.Whole.DigestLayer (later)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (mv Next Same nil)
variable {G : Setup} {k : Kit G} {p : Plan k} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {X₀ X : Board k}
  {OK : (y : Box.Ora) → y.Ans} {OG : Point (E G) → Val (E G)} {s : Engine.Crs (E G)} {z : (W G).K.σ} {cs : List (Common (E G))}
  {L : Seen G} {x : Item G} {key : StoredShare}

variable (p cs) in
def Told (L : Seen G) (X : Board k) (l : Party G → List ℕ) : Prop :=
  ∀ i ∈ p.all, ∀ e ∈ later p.t i L.length, ⟨i, .inr e, p.aft cs L, l i⟩ ∈ X.b.sent
variable (B : Base p dr X₀)
include B
theorem round {l A T R Q lg nt} (h : Past p X₀ X cs L) (hx : request x = none)
    (seen : ∀ j ∈ p.all, ((inside z).place X₀.b.gates.length j).seen = L) (hA : ∀ j, (A j).seen = x :: L)
    (told : Told p cs L X (MoulinUnaided.Whole.BaseLayer.listed x)) (step : ∀ j ∈ p.all, ∀ D z', j ∉ D → Round X₀.b.gates.length A T R Q lg nt z z' D →
      ∃ z'', NetsAt OK X₀.b.gates.length j x z' (l j) z'' ∧ Round X₀.b.gates.length A T R Q lg nt z z'' (insert j D)) :
    ∃ X' z', Goes K dr OK OG s z X z' X' ∧ Past p X₀ X' cs (x :: L) ∧ Round X₀.b.gates.length A T R Q lg nt z z' p.all ∧
      Told p cs (x :: L) X' l := by
  have same {i j} (hi : i ∈ p.all) (hj : j ∈ p.all) (n) : later p.t i n = later p.t j n := by
    unfold later
    rw [if_neg (not_not.2 (all_old h.batch ▸ hi)), if_neg (not_not.2 (all_old h.batch ▸ hj))]
  have all (D : Finset (Party G)) (hD : D ⊆ p.all) : ∃ X' z', Goes K dr OK OG s z X z' X' ∧ Past p X₀ X' cs (x :: L) ∧
      Round X₀.b.gates.length A T R Q lg nt z z' D ∧ X.b.sent ⊆ X'.b.sent ∧
        ∀ j ∈ D, ∀ e ∈ later p.t j (L.length + 1), ⟨j, .inr e, p.aft cs (x :: L), l j⟩ ∈ X'.b.sent := by
    induction D using Finset.induction_on with
    | empty => exact ⟨X, z, .refl, h.more (List.suffix_cons _ _), .start, List.Subset.refl _, nofun⟩
    | insert j D hj ih =>
      obtain ⟨X₁, z₁, q, B₁, r₁, a1, a3⟩ := ih ((subset_insert _ _).trans hD)
      have ho := hD (mem_insert_self _ _)
      obtain ⟨z₂, ⟨a, sh, n1, n2, n3⟩, r₂⟩ := step j ho D z₁ hj r₁
      obtain ⟨X₂, q', B₂, b1, b3⟩ := net_passes (K := K) (OG := OG) (s := s) B B₁ ho hx ((congrArg _ (r₁.next.off hj)).trans (seen j ho))
        ((congrArg _ (r₂.next.at (mem_insert_self _ _))).trans (hA j)) n1 n2
        fun e he i hi => a1 (told i (mem_erase.1 hi).2 e (same ho (mem_erase.1 hi).2 _ ▸ he))
      exact ⟨X₂, z₂, q.tail q', B₂, r₂, List.Subset.trans a1 b1, fun i hi => (mem_insert.1 hi).elim (· ▸ n3 ▸ b3) fun hi e he =>
        b1 (a3 i hi e he)⟩
  obtain ⟨X', z', q, B', r', -, a3⟩ := all _ Subset.rfl
  exact ⟨X', z', q, B', r', a3⟩
attribute [local irreducible] pledge Bits.list opening in
theorem entry_passes {kr : Party G → KeyRows} {pool : Party G → Pool} {d dw} (a : Mv Fp) (h : Past p X₀ X cs [])
    (hu : (inside z).runs[X₀.b.gates.length]? = some (.batch p.t.old key))
    (hm : ∀ j ∈ p.all, (inside z).place X₀.b.gates.length j = ⟨[], .entered (kr j) (pool j)⟩) (hσ : ∑ j ∈ p.t.old, (kr j).sigma d = 0) :
    ∃ L X' z', L.length = 3 ∧ Goes K dr OK OG s z X z' X' ∧ Past p X₀ X' cs L ∧ Same (inside z) (inside z') ∧
      ∀ j ∈ p.all, (inside z').place X₀.b.gates.length j = ⟨L, .serving d dw (pool j)⟩ := by
  have old := all_old h.batch
  have all : p.all \ G.C = p.all := B.honest.sdiff_eq_left
  set r := X₀.b.gates.length
  let σ (j : Party G) := (kr j).sigma d
  let c : Listing G := ⟨0, pledge z.1 σ⟩
  let o : Listing G := ⟨σ, fun _ => Bits.list 0⟩
  let L₁ : Seen G := [.sums d dw a]
  obtain ⟨X₁, z₁, p₁, B₁, r₁, e₁⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z) (x := .sums d dw a) (l := pledge z.1 σ)
    (A := fun j => ⟨L₁, .coms 0 (σ j) (.serve d dw (pool j))⟩) (T := fun j => [(j, r, L₁, none)]) (R := nil) (Q := nil)
    (lg := fun j => [(j, r, L₁, pledge z.1 σ j)]) (nt := fun j => (σ j, 0)) B h rfl (fun j hj => congrArg _ (hm j hj)) (fun _ => rfl)
    (fun i hi e he => by
      have bt := h.batch
      have := old ▸ hi
      obtain ⟨⟨_ | _ | _⟩, _⟩ := p <;> first | cases bt; done | cases (if_neg (not_not.2 this)).symm.trans he)
    fun j hj D ⟨K', log, n, q⟩ hD r => by
      obtain rfl : K' = z.1 := r.key.1
      refine ⟨_, nets_entered (B.free hj) ((r.fresh hD).run hu) ((r.fresh hD).self.trans (hm j hj)) rfl, r.step fun i => ?_⟩
      simp only [update_self, update_apply]
  have n₁ := all.symm ▸ r₁.next
  obtain ⟨X₂, z₂, p₂, B₂, r₂, e₂⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z₁) (x := .coms c)
    (l := fun j => opening (σ j) (Bits.list 0))
    (A := fun j => ⟨.coms c :: L₁, .opens 0 c (.serve d dw (pool j))⟩) (T := fun j => [(j, r, .coms c :: L₁, some (σ j))]) (R := nil)
    (Q := nil) (lg := fun j => [(j, r, .coms c :: L₁, Bits.list 0)]) (nt := z₁.2.2.1.2 r) B B₁ rfl
    (fun j hj => congrArg _ (r₁.next.at hj)) (fun _ => rfl) e₁ fun j hj D ⟨K', log, n, q⟩ hD r =>
      ⟨_, nets_coms (B.free hj) ((r.fresh hD).run (r₁.next.run hu)) ((r.fresh hD).self.trans (r₁.next.at hj))
        ((r.fresh hD).tagged (old ▸ n₁.tagged fun _ _ => List.mem_singleton_self _))
        ((r.notes j).trans ((ite_self _).trans ((r₁.notes j).trans (if_pos hj)))) fun i hi =>
          r.log _ (.inl (r₁.log _ (.inr ⟨i, old ▸ (mem_sdiff.1 hi).1, List.mem_singleton_self _⟩))), r.still⟩
  have n₂ := all.symm ▸ r₂.next
  have e₃ : Told p cs (.coms c :: L₁) X₂ (MoulinUnaided.Whole.BaseLayer.listed (.opens o 0)) := by
    rw [show MoulinUnaided.Whole.BaseLayer.listed (.opens o 0) = fun j => opening (σ j) (Bits.list 0) from funext fun _ => by simp only [MoulinUnaided.Whole.BaseLayer.listed, o]]
    exact e₂
  let L₃ : Seen G := .opens o 0 :: .coms c :: L₁
  obtain ⟨X₃, z₃, p₃, B₃, r₃, -⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z₂) (x := .opens o 0) (L := .coms c :: L₁) (l := fun _ => [])
    (A := fun j => ⟨L₃, .serving d dw (pool j)⟩) (T := nil) (R := nil) (Q := nil) (lg := nil) (nt := z₂.2.2.1.2 r) B B₂ rfl
    (fun j hj => congrArg _ (r₂.next.at hj)) (fun _ => rfl) e₃ fun j hj D ⟨K', log, n, q⟩ hD r => by
      obtain rfl : K' = z.1 := r.key.1.trans (r₂.key.1.trans r₁.key.1)
      exact ⟨_, nets_opens (m := .quiet) (B.free hj) ((r.fresh hD).run (r₂.next.run (r₁.next.run hu)))
        ((r.fresh hD).self.trans (r₂.next.at hj)) ((r.fresh hD).tagged (old ▸ n₂.tagged fun _ _ => List.mem_singleton_self _))
        hσ (fun i hi => r.log _ (.inl (r₂.log _ (.inr ⟨i, old ▸ (mem_sdiff.1 hi).1, List.mem_singleton_self _⟩))))
        fun _ _ => .ret _, r.still⟩
  exact ⟨L₃, X₃, z₃, rfl, (p₁.trans p₂).trans p₃, B₃, (r₁.next.same.trans r₂.next.same).trans r₃.next.same, fun j hj => r₃.next.at hj⟩
end Moulin.Proof.Late.Wit.Later
