import MoulinUnaided.Proof.Box.CalmKeyRun
import MoulinUnaided.Proof.Box.KeyJoinTest
import MoulinUnaided.Proof.EngineWitness.PathEnter
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredHand
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredKey
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredLow
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredRound
import MoulinUnaided.Proof.Whole.Committees.PlayLowGate
open Common MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
section
open Classical Finset Function MoulinUnaided.Join
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits)
open MoulinUnaided.Whole.DigestLayer (later)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (mv Next nil step_made)
variable {G : Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
  {sl : Party G → Party G → Slot k.N} {OK : (y : (W G).K.Z) → (W G).K.V y}
  {OG : Point (E G) → Val (E G)} {s : Engine.Crs (E G)} {cs : List (Common (E G))} {L : Seen G} {X : Board k} {z : (W G).K.σ}
  {x : Item G} {u : Run G}

variable (hN : NetPasses) (g : Good k ρ₀ dr sl)
include hN g
theorem round {l A T R Q lg nt} (B : Beyond k ρ₀ dr sl cs L X) (hx : request x = none)
    (seen : ∀ j ∈ G.on ρ₀, ((inside z).place 0 j).seen = L) (hA : ∀ j, (A j).seen = x :: L)
    (told : Echoed k ρ₀ cs L X (MoulinUnaided.Whole.BaseLayer.listed x)) (named : Titled k ρ₀ cs L X)
    (step : ∀ j ∈ G.on ρ₀, ∀ D z', j ∉ D → Round 0 A T R Q lg nt z z' D →
      ∃ z'', NetsAt OK 0 j x z' (l j) z'' ∧ Round 0 A T R Q lg nt z z'' (insert j D)) :
    ∃ X' z', Goes K dr OK OG s z X z' X' ∧ Beyond k ρ₀ dr sl cs (x :: L) X' ∧ Round 0 A T R Q lg nt z z' (G.on ρ₀) ∧
      Echoed k ρ₀ cs (x :: L) X' l ∧ Titled k ρ₀ cs (x :: L) X' := by
  have all (D : Finset (Party G)) (hD : D ⊆ G.on ρ₀) : ∃ X' z', Goes K dr OK OG s z X z' X' ∧ Beyond k ρ₀ dr sl cs (x :: L) X' ∧
      Round 0 A T R Q lg nt z z' D ∧ X.b.sent ⊆ X'.b.sent ∧ X.b.names ⊆ X'.b.names ∧ ∀ j ∈ D,
        (∀ e ∈ later (task (G := G) ρ₀) j (L.length + 1), ⟨j, .inr e, after k ρ₀ cs (x :: L), l j⟩ ∈ X'.b.sent) ∧
        (L.length = 6 → (j, (stack k idle).made [task ρ₀] 0 (x :: L), after k ρ₀ cs (x :: L)) ∈ X'.b.names) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨X, z, .refl, B.more (List.suffix_cons _ _), .start, List.Subset.refl _, List.Subset.refl _, nofun⟩
    | insert j D hj ih =>
      obtain ⟨X₁, z₁, p, B₁, r₁, a1, a2, a3⟩ := ih ((subset_insert _ _).trans hD)
      have ho := hD (mem_insert_self _ _)
      obtain ⟨z₂, n, r₂⟩ := step j ho D z₁ hj r₁
      obtain ⟨X₂, q, B₂, b1, b2, b3⟩ := hN G k ρ₀ K dr sl OK OG s cs L X₁ j x z₁ (l j) z₂ g B₁ ho hx
        ((congrArg _ (r₁.next.off hj)).trans (seen j ho)) ((congrArg _ (r₂.next.at (mem_insert_self _ _))).trans (hA j)) n
        fun e he i hi => a1 (told i (mem_erase.1 hi).2 e (later_old ho (mem_erase.1 hi).2 _ ▸ he))
      refine ⟨X₂, z₂, p.tail q, B₂, r₂, List.Subset.trans a1 b1, List.Subset.trans a2 b2, fun i hi => (mem_insert.1 hi).elim (· ▸ b3) fun hi =>
        ⟨fun e he => b1 ((a3 i hi).1 e he), fun e => b2 ((a3 i hi).2 e)⟩⟩
  obtain ⟨X', z', p, B', r', -, a2, a3⟩ := all _ Subset.rfl
  refine ⟨X', z', p, B', r', fun i hi => (a3 i hi).1, fun L' sf len j hj => ?_⟩
  rcases List.suffix_cons_iff.1 sf with rfl | sf
  exacts [(a3 j hj).2 (by simpa using len), a2 (named L' sf len j hj)]
omit hN in
theorem Good.apart : Disjoint (G.on ρ₀) G.C := g.honest.mono_left subset_union_left
omit hN in
theorem Good.all : G.on ρ₀ \ G.C = G.on ρ₀ := g.apart.sdiff_eq_left
theorem reveal {ls : Party G → Lines} {σ₀ : Party G → F} {kk : Party G → Then G} {y yq yq'} {m : Party G → Msg}
    {A : Seen G → Party G → PartyRun G} {T : Seen G → Party G → List (Tag G)} {R} (B : Beyond k ρ₀ dr sl cs L X)
    (hL : L.length = 1 ∨ L.length = 4) (hu : (inside z).runs[0]? = some u) (hP : u.parties = G.on ρ₀)
    (hm : ∀ j ∈ G.on ρ₀, (inside z).place 0 j = ⟨L, .sums (ls j) (σ₀ j) (kk j)⟩)
    (hσ : ∑ j ∈ G.on ρ₀, (σ₀ j + (ls j).sigma y) = 0) (hA : ∀ L' j, (A L' j).seen = L')
    (said : ∀ j, MoulinUnaided.Whole.BaseLayer.said ((m j, none), []) = []) (next : ∀ L', ∀ j ∈ G.on ρ₀, ∀ s' : State G, s'.held = (inside z).held →
      Walk OK (s'.after 0 j u L' y yq ((kk j).took yq')) (some (m j, mv s' 0 j (A L' j) (T L' j) (R j) []))) :
    ∃ c o X' z', ∃ T' : Party G → List (Tag G), let L' := .opens o yq :: .coms c :: .opened y yq' :: L
      Goes K dr OK OG s z X z' X' ∧ Beyond k ρ₀ dr sl cs L' X' ∧ z'.2.2.2.pads = z.2.2.2.pads ∧
      Next (inside z) (inside z') 0 (G.on ρ₀) (A L') (fun j => T L' j ++ T' j) R nil ∧
      Echoed k ρ₀ cs L' X' (fun _ => []) ∧ Titled k ρ₀ cs L' X' := by
  have free {j} (hj : j ∈ G.on ρ₀) : j ∉ G.C := disjoint_left.1 g.apart hj
  let σ (j : Party G) := σ₀ j + (ls j).sigma y
  let c : Listing G := ⟨0, pledge z.1 σ⟩
  let o : Listing G := ⟨σ, fun _ => Bits.list 0⟩
  let L₁ := .opened y yq' :: L
  obtain ⟨X₁, z₁, p₁, B₁, r₁, e₁, t₁⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z) (x := .opened y yq') (l := pledge z.1 σ)
    (A := fun j => ⟨L₁, .coms y (σ j) ((kk j).took yq')⟩) (T := fun j => [(j, 0, L₁, none)]) (R := nil) (Q := nil)
    (lg := fun j => [(j, 0, L₁, pledge z.1 σ j)]) (nt := fun j => (σ j, 0)) hN g B rfl (fun j hj => congrArg _ (hm j hj))
    (fun _ => rfl) (echoed_none (.inr hL)) (fun L' sf len => by have := sf.length_le; omega) fun j hj D ⟨K', log, n, p⟩ hD r => by
      obtain rfl : K' = z.1 := r.key.1
      refine ⟨_, nets_opened (free hj) ((r.fresh hD).run hu) ((r.fresh hD).self.trans (hm j hj)) rfl, r.step fun i => ?_⟩
      simp only [update_self, update_apply]
  have n₁ := g.all.symm ▸ r₁.next
  obtain ⟨X₂, z₂, p₂, B₂, r₂, e₂, t₂⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z₁) (x := .coms c)
    (l := fun j => opening (σ j) (Bits.list 0))
    (A := fun j => ⟨.coms c :: L₁, .opens y c ((kk j).took yq')⟩) (T := fun j => [(j, 0, .coms c :: L₁, some (σ j))]) (R := nil) (Q := nil)
    (lg := fun j => [(j, 0, .coms c :: L₁, Bits.list 0)]) (nt := z₁.2.2.1.2 0) hN g B₁ rfl (fun j hj => congrArg _ (r₁.next.at hj))
    (fun _ => rfl) e₁ t₁ fun j hj D ⟨K', log, n, p⟩ hD r =>
      ⟨_, nets_coms (free hj) ((r.fresh hD).run (r₁.next.run hu)) ((r.fresh hD).self.trans (r₁.next.at hj))
        (hP ▸ (r.fresh hD).tagged (n₁.tagged fun _ _ => List.mem_singleton_self _))
        ((r.notes j).trans ((ite_self _).trans ((r₁.notes j).trans (if_pos hj)))) fun i hi =>
          r.log _ (.inl (r₁.log _ (.inr ⟨i, hP ▸ (mem_sdiff.1 hi).1, List.mem_singleton_self _⟩))), r.still⟩
  have n₂ := g.all.symm ▸ r₂.next
  let L₃ := .opens o yq :: .coms c :: L₁
  obtain ⟨X₃, z₃, p₃, B₃, r₃, e₃, t₃⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z₂) (x := .opens o yq)
    (l := fun _ => []) (A := A L₃) (T := T L₃) (R := R) (Q := nil) (lg := nil) (nt := z₂.2.2.1.2 0) hN g B₂ rfl
    (fun j hj => congrArg _ (r₂.next.at hj)) (hA _) e₂ t₂ fun j hj D ⟨K', log, n, p⟩ hD r => by
      obtain rfl : K' = z.1 := r.key.1.trans (r₂.key.1.trans r₁.key.1)
      refine ⟨_, said j ▸ nets_opens (free hj) ((r.fresh hD).run (r₂.next.run (r₁.next.run hu)))
        ((r.fresh hD).self.trans (r₂.next.at hj)) (hP ▸ (r.fresh hD).tagged (n₂.tagged fun _ _ => List.mem_singleton_self _))
        (hP ▸ hσ) (fun i hi => r.log _ (.inl (r₂.log _ (.inr ⟨i, hP ▸ (mem_sdiff.1 hi).1, List.mem_singleton_self _⟩))))
        fun s' e => next _ j hj s' (e.trans (r.next.same.held.trans (r₂.next.same.held.trans r₁.next.same.held))), r.still⟩
  exact ⟨c, o, X₃, z₃, _, (p₁.trans p₂).trans p₃, B₃, r₃.key.2.trans (r₂.key.2.trans r₁.key.2),
    by simpa only [List.append_nil, List.append_assoc] using (r₁.next.trans r₂.next).trans r₃.next, e₃, t₃⟩
end
section
open Classical Finset Function MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Calm
open MoulinUnaided.Box.Wit (mv Next Same nil step_made spread lift valW valT valT_bits teeOf_valT)
variable {G : Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
  {sl : Party G → Party G → Slot k.N} {OK : (y : Box.Ora) → y.Ans}
  {OG : Point (E G) → Val (E G)} {s : Engine.Crs (E G)} {cs : List (Common (E G))} {X : Board k} {z : (W G).K.σ}
  {rid : Dig} {f : Party G → Option First} {κ : Pair} {qm : Quotient} {ω : Fin 4 → Fin 3 → Fp} {w : Mv ℤ}

attribute [local irreducible] valW valT omegaOf teeOf tieOf teeLines omegaLines MoulinUnaided.Box.listed Lines.sigma shifted bitSum
theorem key_steps (hN : NetPasses) (g : Good k ρ₀ dr sl) (hG : G.Ok) (ne : (G.on ρ₀).Nonempty)
    (b : Calm.Born (inside z) 0 0 ρ₀ rid f κ qm ω w) (hk : InRange κ)
    (yes : Lives (bits (G.cls ρ₀).row κ) (Proof.opened (OK (.a (rhoOf (omegaOf (valW ω))))) κ qm))
    (nw : NoWrap κ.1 (OK (.tie rid (omegaOf (valW ω)))) w) (B : Beyond k ρ₀ dr sl cs [] X) :
    ∃ L X' z' key no a, Goes K dr OK OG s z X z' X' ∧ Beyond k ρ₀ dr sl cs L X' ∧ z'.2.2.2.pads = z.2.2.2.pads ∧
      Wrote ρ₀ OK (inside z) (inside z') key κ ∧ recOf no = key ∧
      no = invFun recOf ⟨0, 0, ρ₀, rhoOf (omegaOf (valW ω)), reduced (Proof.opened (OK (.a (rhoOf (omegaOf (valW ω))))) κ qm), 0, κ.1 - w.1⟩ ∧
      ∀ j ∈ G.on ρ₀, (j, no, a) ∈ X'.b.names := by
  have hC := g.apart
  have free {j} (hj : j ∈ G.on ρ₀) : j ∉ G.C := disjoint_left.1 hC hj
  obtain ⟨mb, d, dw, mo, te, M, T, hm, -⟩ := b.rows
  let u : Run G := .keygen 0 ρ₀ rid
  let rho := rhoOf (omegaOf (valW ω))
  let γ := OK (.tie rid (omegaOf (valW ω)))
  let dq := shifted ((modP κ).1 - (lift w).1) 0
  let db := spread mb - (lift w).2
  let x₀ : Item G := .sums d dw (((modP κ).1, spread mb) - lift w)
  obtain ⟨X₀, z₀, p₀, B₀, r₀, -, -⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z) (x := x₀) (l := fun _ => [])
    (A := fun j => ⟨[x₀], .sums (omegaLines (mo j).ω) 0 (.rho dq db (mo j).tie (te j))⟩) (T := nil) (R := nil) (Q := nil)
    (lg := nil) (nt := z.2.2.1.2 0) hN g B rfl (fun j hj => congrArg _ (hm j (g.all.symm ▸ hj))) (fun _ => rfl)
    (echoed_none (.inl rfl)) (fun L' sf len => by have := sf.length_le; simp [len] at this) fun j hj D ⟨K', log, n, p⟩ hD r =>
      have e := (r.fresh hD).self.trans (hm j (g.all.symm ▸ hj))
      ⟨_, nets_sums (free hj) ((r.fresh hD).run b.run) (congrArg _ e) (walk_of (step_made e)), r.still⟩
  have h₀ := r₀.next.same.held
  let lt (j : Party G) := teeLines (mo j).tie (te j) (OK (.a rho)) γ db
  obtain ⟨c₁, o₁, X₁, z₁, T₁, p₁, B₁, q₁, n₁, -, -⟩ := reveal (K := K) (OK := OK) (OG := OG) (s := s) (y := valW ω) (yq := 0) (yq' := 0)
    (m := fun j => .lines ((lt j).sent j u) (MoulinUnaided.Box.listed γ ((inside z).held 0 j).2))
    (A := fun L j => ⟨L, .sums (lt j) 0 (.tee rho γ dq 0)⟩) (T := fun _ => nil) (R := nil) hN g B₀ (.inl rfl) (r₀.next.run b.run) rfl
    (fun j hj => r₀.next.at hj) ((sum_congr rfl fun _ _ => zero_add _).trans
      (g.all ▸ ((M.omegas ne).sums_apart (u := u) hC rfl fun _ => none).2)) (fun _ _ => rfl) (fun _ => rfl) fun L j hj s' e => by
      rw [← e.trans h₀]
      exact .ask (.ask (.ret _))
  have h₁ := n₁.same.held.trans h₀
  let y := valT (weighed γ (modP κ).1 + (lift w).2) (bitSum (bits (G.cls ρ₀).row κ)) (Proof.opened (OK (.a rho)) κ qm)
  let key : StoredShare := ⟨0, 0, ρ₀, rho, reduced (Proof.opened (OK (.a rho)) κ qm), 0, κ.1 - w.1⟩
  obtain ⟨c₂, o₂, X₂, z₂, T₂, p₂, B₂, q₂, n₂, e₂, t₂⟩ := reveal (K := K) (OK := OK) (OG := OG) (s := s) (y := y) (yq := 0)
    (yq' := fun j => MoulinUnaided.Box.listed γ ((inside z).held 0 j).2) (m := fun _ => .quiet) (A := fun L _ => ⟨L, .stored key⟩)
    (T := fun L j => [(j, 0, L, none)]) (R := fun j => [(j, key)]) hN g B₁ (.inr rfl) (n₁.run (r₀.next.run b.run)) rfl
    (fun j hj => n₁.at hj) ((sum_congr rfl fun _ _ => zero_add _).trans
      (g.all ▸ ((M.tees (g := γ) T ne (OK (.a rho)) (lift w).2).sums_apart (u := u) hC rfl fun _ => none).2))
    (fun _ _ => rfl) (fun _ => rfl) fun L j hj s' e => walk_of (by
      rw [Then.took, show dq = _ from nw.shifted (add_zero _), State.after, if_pos ⟨(valT_bits ..).trans ((bitSum_eq _).2 yes.1),
        by rw [teeOf_valT]; exact yes.2, nw.moved_apart (u := u) hC b.heldQ (fun _ _ => rfl) (by rw [e, h₁])⟩, teeOf_valT]
      rfl)
  have t₃ := (g.all.symm ▸ n₂).tagged (x := fun _ => none) fun _ _ => List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨X₃, z₃, p₃, B₃, r₃, -, named⟩ := round (K := K) (OK := OK) (OG := OG) (s := s) (z := z₂) (x := .echo) (l := fun _ => [])
    (A := fun _ => ⟨.echo :: _, .done⟩) (T := nil) (R := nil) (Q := fun j => [(j, key)]) (lg := nil) (nt := z₂.2.2.1.2 0) hN g B₂ rfl
    (fun j hj => congrArg _ (n₂.at hj)) (fun _ => rfl) e₂ t₂ fun j hj D ⟨K', log, n, p⟩ hD r =>
      ⟨_, nets_echo (free hj) ((r.fresh hD).run (n₂.run (n₁.run (r₀.next.run b.run)))) ((r.fresh hD).self.trans (n₂.at hj))
        ((r.fresh hD).tagged t₃), r.still⟩
  have n := ((r₀.next.trans n₁).trans n₂).trans r₃.next
  obtain ⟨tk, c⟩ := b.heldP
  refine ⟨_, X₃, z₃, key, _, _, ((p₀.trans p₁).trans p₂).trans p₃, B₃, r₃.key.2.trans (q₂.trans (q₁.trans r₀.key.2)),
    ⟨n.same, ⟨⟨fun j hj => (n.recs _).2 (.inr ⟨j, (mem_sdiff.1 hj).1, by simp⟩), hk, tested' _ _ hk yes.1,
      (reduces _ _ _ hk yes.2).symm, ⟨tk, c.congr rfl fun j _ => ?_⟩, (b.heldQ.sq hG κ).congr rfl fun j _ => ?_⟩,
      fun j hj => (n.reports _).2 (.inr ⟨j, hj, by simp⟩)⟩, ⟨rfl, rfl⟩, fun x hx => ((n.recs x).1 hx).imp_right ?_,
      fun x hx => ((n.reports x).1 hx).imp_right ?_⟩, ?_, ?_, named _ (List.suffix_cons _ _) rfl⟩
  · rw [State.sh, n.same.held]; exact add_zero _
  · rw [State.sq, n.same.held]
  · rintro ⟨j, -, h⟩; simp only [List.nil_append, List.append_nil, List.mem_singleton] at h; rw [h]
  · rintro ⟨j, -, h⟩; simp only [List.append_nil, List.mem_singleton] at h; rw [h]
  · refine (invFun_eq ((exists_surjective_nat StoredShare).choose_spec _)).trans ?_
    show (⟨0, 0, ρ₀, rho, reduced (teeOf y), 0, dq⟩ : StoredShare) = key
    rw [teeOf_valT, show dq = _ from nw.shifted (add_zero _)]
  · refine congrArg (invFun recOf) (?_ : (⟨0, 0, ρ₀, rho, reduced (teeOf y), 0, dq⟩ : StoredShare) = key)
    rw [teeOf_valT, show dq = _ from nw.shifted (add_zero _)]
end
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open Moulin.Proof.Late.Wit.Later
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {cs : List (Common (E G))} {L : List (Item G)} {X : Board k}

theorem base_on {t : Engine.Task (E G)} {a pv cap no} (g : Good k ρ₀ dr sl) (B : Beyond k ρ₀ dr sl cs L X) (ht : t.Ok)
    (hno : MoulinUnaided.Whole.DigestLayer.number t = some no) (run : (recOf no).run = 0) (sub : t.old ⊆ (task (G := G) ρ₀).old) (ne : t.old.Nonempty)
    (apart : Disjoint t.new (task (G := G) ρ₀).old) (hC : Disjoint t.new G.C) (hR : t.to.isSome → 1 < G.coins)
    (room : (seatsOf (G := G) ρ₀).length + #(t.old ∪ t.new) ≤ k.nb) (names : ∀ j ∈ t.old, (j, no, a) ∈ X.b.names) :
    Base (planOn k ρ₀ dr sl t a pv cap) dr X := by
  let p := planOn k ρ₀ dr sl t a pv cap
  have hon : Disjoint (t.old ∪ t.new) G.C :=
    disjoint_union_left.2 ⟨(g.honest.mono_left subset_union_left).mono_left sub, hC⟩
  have free {j} (hj : j ∈ t.old ∪ t.new) : j ∉ G.C := disjoint_left.1 hon hj
  have kind : t ≠ task ρ₀ := by rintro rfl; cases hno
  have new : rid k ρ₀ ≠ p.rd := fun e => by
    have := congrArg (·.1.kind) e
    obtain ⟨_ | _ | _⟩ := t <;> cases hno <;> cases this
  have rec' : (net k idle).record t = some 0 := by obtain ⟨_ | _ | _⟩ := t <;> cases hno <;> exact congrArg some run
  have seen (c : ℕ) (b : Engine.Run (E G)) (hb : X.w.runs[c]? = some b) : (seatsOf ρ₀)[c]? = some b.party ∧ b.dg = (task ρ₀, cs) := by
    have l : c < (seatsOf (G := G) ρ₀).length := B.world.1 ▸ (List.getElem?_eq_some_iff.1 hb).1
    have := B.world.2 c _ (List.getElem?_eq_getElem l)
    rw [MoulinUnaided.Whole.LatticeCommit.seenOf, List.getElem?_map, hb] at this
    obtain ⟨e1, e2, -⟩ : b.party = _ ∧ b.dg = _ ∧ _ := by simpa using this
    exact ⟨e1 ▸ List.getElem?_eq_getElem l, e2⟩
  have slot {j i} (hj : j ∈ t.old ∪ t.new) (hi : i ∈ t.old ∪ t.new) (n : i ≠ j) :
      p.sl j i = ⟨⟨(j, i), free hj, free hi, n.symm⟩, ⟨0, cap j i⟩⟩ := dif_pos _
  have both {j i} (hj : j ∈ t.old ∪ t.new) (hi : i ∈ (t.old ∪ t.new).erase j) (h : ¬ Keyed t j i) : j ∈ t.old ∧ i ∈ t.old := by
    have := fun c => h ⟨(mem_erase.1 hi).1, (mem_erase.1 hi).2, c⟩
    exact ⟨(mem_union.1 hj).resolve_right fun c => this (.inr c), (mem_union.1 (mem_erase.1 hi).2).resolve_right fun c => this (.inl c)⟩
  refine ⟨ht, hon, (congrArg (_ + ·) (Enter.At.seats_length t)).trans_le room,
    by obtain ⟨_ | _ | _⟩ := t; exacts [(by decide : 2 < 21), (by decide : 2 < 15), (by decide : 2 < 9)], ⟨g.key, fun s => (g.ct s).1⟩,
    fun b hb c hc n => ?_, ⟨B.world.1, by rw [B.runs, List.length_map]; rfl, B.coins.1⟩, fun b hb e => ?_, fun h => ?_,
    fun c hc => (B.passed c hc).trans_eq B.world.1, ⟨B.kept, fun x hx e => kind (e.symm.trans (B.coins.2 x hx))⟩, fun y hy => ?_,
    ⟨beyondClean _ _ _ _ _ _ _ _ B, B.gates.2⟩, ⟨fun b hb => ?_, fun b hb => ?_, fun c e => ?_, fun c l => ?_⟩, B.out,
    fun j => B.rings _ j new.symm, fun no' hn j hj => ?_, fun no' hn j hj => ?_, fun j hj i hi => ?_⟩
  · have sy : Keyed t b c ↔ Keyed t c b := ⟨fun h => ⟨n, hb, h.2.2.symm⟩, fun h => ⟨n.symm, hc, h.2.2.symm⟩⟩
    by_cases h : Keyed t b c
    · refine (if_pos h).trans (Eq.trans ?_ (if_pos (sy.1 h)).symm)
      refine pairs_hold _ _ _ _ _ _ (p.sl b c) (p.sl c b) _ ?_ ?_ fun z => (g.ct z).2 <;> rw [slot hb hc n.symm, slot hc hb n] <;> rfl
    · obtain ⟨o1, o2⟩ := both hb (mem_erase.2 ⟨n.symm, hc⟩) h
      exact (if_neg h).trans ((g.sym b (mem_all.2 (sub o1)) c (mem_all.2 (sub o2)) n).trans (if_neg (mt sy.2 h)).symm)
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    exact kind (e.symm.trans (congrArg Prod.fst (seen c b hc).2))
  · refine lt_of_le_of_lt ?_ (hR h)
    have e : X.w.runs.map (·.party) = seatsOf ρ₀ := List.ext_getElem? fun c => by
      rw [List.getElem?_map]
      rcases hb : X.w.runs[c]? with _ | b
      · exact (List.getElem?_eq_none (B.world.1 ▸ List.getElem?_eq_none_iff.1 hb)).symm
      · exact (seen c b hb).1.symm
    rcases hh : (honest (task (G := G) ρ₀).old).head? with _ | h
    · refine (List.countP_eq_zero.2 fun b hb e => ?_).trans_le (Nat.zero_le _)
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
      have := (of_decide_eq_true e).1
      rw [Run.Leads, (seen c b hc).2, hh] at this
      cases this
    refine (List.countP_mono_left (q := fun b => b.party == h) fun b hb e => ?_).trans ?_
    · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
      have := (of_decide_eq_true e).1
      rw [Run.Leads, (seen c b hc).2, hh] at this
      exact beq_iff_eq.2 (Option.some.inj this).symm
    · have := List.nodup_iff_count_le_one.1 (Enter.seats_nodup (task (G := G) ρ₀)) h
      rw [show Enter.seats (task (G := G) ρ₀) = _ from e.symm, List.count, List.countP_map] at this
      exact this
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 (B.runs ▸ hy)
    exact zero_piece
  · obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := B.held b hb <;> exact new
  · obtain rfl := List.mem_singleton.1 (B.gates.1 ▸ hb); exact new
  · rw [(B.rids c).1, (B.rids c).2] at e
    split at e
    exacts [new (Option.some.inj e), nomatch e]
  · have := (B.rids c).2.trans (if_neg (not_lt.2 l))
    exact ⟨(B.rids c).1.trans this, this⟩
  · cases hno.symm.trans hn
    by_cases ho : j ∈ t.old
    · exact ⟨_, names j ho, rfl, rfl, fun _ => rfl⟩
    · exact ⟨_, names _ ne.choose_spec, rfl, rfl, fun h => absurd h ho⟩
  · cases rec'.symm.trans hn; exact (B.record j (sub hj)).1
  by_cases h : Keyed t j i
  · refine (if_pos h).mpr ⟨?_, if_pos h⟩
    have u : X.u.used j i = 0 := B.used j i (h.2.2.elim (fun c => .inr (disjoint_left.1 apart c)) fun c => .inl (disjoint_left.1 apart c))
    rw [slot hj h.2.1 h.1, Notes.slot, dif_pos ⟨⟨free hj, free h.2.1, h.1.symm⟩, u ▸ cap j i⟩]
    simp only [u]
  · obtain ⟨o1, o2⟩ := both hj hi h
    have q := B.keys j (sub o1) i (mem_erase.2 ⟨(mem_erase.1 hi).1, mem_all.2 (sub o2)⟩)
    have ek : X.u.key (.inr 0) j i = X.u.key (.inl (rid k ρ₀)) j i := by rw [Notes.key, (B.record j (sub o1)).2, Notes.key]
    exact (if_neg h).mpr ⟨0, rec', ek ▸ q.1, ek ▸ q.2.trans (congrArg _ (if_neg h).symm)⟩
end Moulin.Proof.Late.Wit.Few
