import MoulinUnaided.Proof.Whole.Committees.PlayLift
import MoulinUnaided.Proof.Whole.Committees.PlayLowStep
import MoulinUnaided.Proof.Whole.Committees.PlayPlan
open Common Moulin.Proof MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Committees.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board inside zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Over (Site Level)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)
open Moulin.Proof.Late.Wit (seatsOf began)
open Moulin.Proof.Late.Wit.Few (Fair Keeps)
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open MoulinUnaided.Engine.Shared.Carry (Reads)
open MoulinUnaided.Whole.KeyStore (Covered)
variable {G : Box.Setup} {α : Type} (π : Plan G α) (b : Bytes)

structure Good [Unfixed] : Prop where
  fair : ∃ w v, π.dr = .of π.k.K w v ∧ Late.Wit.Few.Fair (late π.link) π.ρ π.dr
  table : π.OK = table49 ∧ π.str = strOf Wit.cells G
  block : π.b₀.1 = 0 ∧ ∀ t : Moulin.Engine.Task (E G), t.old ⊆ G.on π.ρ → Engine.Shared.Carry.Reads (Parts.Layouts.rules G π.k.nb) π.b₀ π.str t
  covered : KeyStore.Covered (G := eng G) (π.s.D π.l) false π.ρ
  fits : π.Fits
  opens : ∃ y, Opens π.d b π.ρ y ∧ Three π [] (π.at (zero 0) (empty _)) y
variable {π b}
variable (π) in
def Shape (L : List (Started (E G))) : Prop := ∃ l, L = (seatsOf π.ρ).map (began (late π.link) π.ρ) ++ l ∧ ∀ y ∈ l, ∃ P no n N,
  (P ⊆ G.on π.ρ ∧ y.seat ∈ P) ∧ y.task = ⟨.batch P π.ρ no n⟩ ∧
  y.named = DigestLayer.named (Late.stack (late π.link) Late.Wit.idle) y.task (N, 0)

def order (ρ : ℕ) (j i : Box.Party G) : ℕ := ((seatsOf ρ).take ((seatsOf ρ).idxOf j)).countP (Keyed (task (G := G) ρ) · i)
theorem fits_of {L} (sh : Shape π L) (apart : Disjoint (G.on π.ρ) G.C) (size : #(G.on π.ρ) ≤ 256 ∧ #(G.on π.ρ) ≤ π.k.N.cap)
    (host : ∀ i ∈ G.on π.ρ, Wit.hosts π.d.pk π.ρ π.keys i = some (π.H i))
    (keys : ∀ i, π.d.pk (π.H i) = π.dr.pk (π.N₀.host i) ∧ π.d.sk (π.H i) = π.dr.sk (π.N₀.host i))
    (inj : ∀ i ∈ G.on π.ρ, ∀ i' ∈ G.on π.ρ, π.H i = π.H i' → i = i') (route : π.s.route 0 π.ρ = some π.l)
    (table : ∀ (s : Pairwise.Slot π.N₀) (m : Fin π.k.N.cap), m.val = order π.ρ s.sender s.receiver →
      π.d.table (π.H s.receiver, m) = π.dr.table s) : Plan.Fits { π with L := L } := by
  obtain ⟨l, rfl, hl⟩ := sh
  have len : (seatsOf (G := G) π.ρ).length = #(G.on π.ρ) := Late.Wit.Few.seats_len
  refine ⟨apart, fun i hi => ⟨host i hi, keys i⟩, inj, size.1, fun y hy => ?_, route, fun c y hy s hs k => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨(union_self _).le, by rintro _ ⟨⟩; rfl, fun _ _ => rfl⟩
    · obtain ⟨P, no, n, N, ⟨sub, -⟩, e, e'⟩ := hl y hy
      rw [e', e]
      refine ⟨(union_empty _).le.trans sub, nofun, fun name q => ?_⟩
      simp only [DigestLayer.named, DigestLayer.Named.mk.injEq] at q ⊢
      simp [q]
  by_cases lt : c < (seatsOf (G := G) π.ρ).length
  · have e : y = began (late π.link) π.ρ (seatsOf π.ρ)[c] := by
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_eq_getElem lt] at hy
      exact (Option.some.inj hy).symm
    have o : order π.ρ s.sender s.receiver = Lines.Over.sent ((seatsOf π.ρ).map (began (late π.link) π.ρ) ++ l) c s.receiver := by
      rw [order, hs, e, Lines.Over.sent, List.take_append_of_le_length (by simpa using lt.le), ← List.map_take, List.countP_map,
        show (began (late π.link) π.ρ (seatsOf π.ρ)[c]).seat = (seatsOf π.ρ)[c] from rfl, List.Nodup.idxOf_getElem (xs := seatsOf π.ρ) (Enter.seats_nodup (task π.ρ))]
      rfl
    have small : order π.ρ s.sender s.receiver < π.k.N.cap := by
      rw [o]
      exact ((List.countP_le_length.trans (List.length_take_le ..)).trans_lt (len ▸ lt)).trans_le size.2
    exact ⟨⟨_, small⟩, o, table s _ rfl⟩
  · rw [List.getElem?_append_right (by simpa using not_lt.1 lt)] at hy
    obtain ⟨P, no, n, N, -, e, -⟩ := hl y (List.mem_of_getElem? hy)
    rw [e] at k
    exact (k.2.2.elim (notMem_empty _) (notMem_empty _)).elim
end MoulinUnaided.Whole.Committees.Play
