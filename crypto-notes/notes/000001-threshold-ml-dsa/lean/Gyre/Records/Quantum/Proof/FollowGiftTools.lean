import Gyre.Records.Quantum.Proof.Facts
import Gyre.Reshare.Proof.Program
import Gyre.Reshare.Proof.Pick
import Gyre.Engine.Proof.Safe
/-! # Programs of resharings, slices and numbers -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives}
namespace Moving
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- A resharing sends its shares after two echoes, locked, in slices of full length. It opens nothing. -/
theorem place_tell {x : Proc p π} {a cs} (hj : x.duty.job = .reshare a cs) {V} (hs : x.seen = some V) {v k} (h : (place Γ H E x).1 = .tell v k) :
    V.rest = [.echoed, .echoed] ∧ (place Γ H E x).2 = true ∧ ∀ j : Party p, (slice v j).length = 1280 := by
  unfold place at h ⊢
  rw [hs] at h ⊢
  cases hb : x.batch with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Proc.plan, Duty.kind, hj, Reshare.program_reshare] at h ⊢
    split_ifs at h ⊢
    · rcases Reshare.moveRest_run (Reshare.gifts x.duty.next.com x.s1 (tape x.duty.who.com V.D x.points)) V.rest with e | e | e | e
      · rw [e.2] at h; cases h
      · rw [e.2] at h; cases h
      · rw [e.2] at h ⊢; cases h
        exact ⟨e.1, rfl, fun j => by rw [Reshare.slice_gifts, Reshare.length_gift]⟩
      · rw [e.2.2.2] at h; cases h
    · rw [Plan.stop_run] at h; cases h
theorem place_show {x : Proc p π} {v note k} (h : (place Γ H E x).1 = .show v note k) (a) {cs} : x.duty.job ≠ .reshare a cs := fun hj => by
  unfold place at h
  split at h
  swap; · cases h
  rename_i V b _ _
  simp only [Proc.plan, Duty.kind, hj, Reshare.program_reshare] at h
  split_ifs at h
  · rcases Reshare.moveRest_run (Reshare.gifts x.duty.next.com x.s1 (tape x.duty.who.com V.D x.points)) V.rest with e | e | e | e
    · rw [e.2] at h; cases h
    · rw [e.2] at h; cases h
    · rw [e.2] at h; cases h
    · rw [e.2.2.2] at h; cases h
  · rw [Plan.stop_run] at h; cases h
/-- The unread counts of a task. -/
def counts : Typed.Job → Unread | .keygen n | .reshare _ n => n | .sign .. => 0
/-- Only key generation stores. -/
theorem store_keygen {x : Proc p π} {v note k o rho t s1} (h : (place Γ H E x).1 = .show v note k) (hs : k o = .store rho t s1) :
    ∃ n, x.duty.job = .keygen n := by
  cases hj : x.duty.job with
  | keygen => exact ⟨_, rfl⟩
  | reshare a => exact (place_show h a hj).elim
  | sign a w B =>
    unfold place at h
    split at h
    swap; · cases h
    rename_i V b _ _
    simp only [Proc.plan, Duty.kind, hj, program] at h
    split_ifs at h
    · have := (Engine.safe_sign (S := Fq) Γ H (x.duty.key.1, E x.duty.key.1) x.duty.key.2.1 x.s1 w
        (min B ((x.duty.rows b.M * (#V.D - x.duty.who.com.f) - 2944) / Γ.len)) (tape x.duty.who.com V.D x.points)).run V.rest
      erw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
    · rw [Plan.stop_run] at h; cases h
theorem flat_slices {v : List Fq} (hv : ∀ j : Party p, (slice v j).length = 1280) {L : List (Party p)} {l} (hl : l ∈ L) (k : Fin (5 * 256)) :
    (L.flatMap (slice v)).getD (1280 * L.idxOf l + k.val) 0 = (slice v l).getD k 0 := by
  have e := Reshare.flatMap_slice (slice v) hv L _ l (List.getElem?_idxOf hl)
  rw [← e]
  have := k.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
theorem byNumber_num {β : Type} [Zero β] {c : Committee p} (ok : c.Ok) (v : Party p → β) {l} (hl : l ∈ c.members) :
    byNumber c v (num c l) = v l := by
  unfold byNumber
  have : ((List.finRange p.N).find? fun j => j ∈ c.members ∧ num c j = num c l).isSome :=
    List.find?_isSome.2 ⟨l, List.mem_finRange l, by simp [hl]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 this
  have : j ∈ c.members ∧ num c j = num c l := by simpa using List.find?_some hj
  rw [hj, ok.2.2.2.2.1 this.1 hl (ZMod.val_injective _ this.2)]; rfl
/-- A newcomer that takes a share from a fit committee has an honest giver. -/
theorem pick_honest {c : Committee p} {J : Finset (Party p)} {v x} (fit : c.Fit) (hJ : ∀ i ∈ J, i ∈ c.members) (h : pick c J v = some x) :
    ∃ i ∈ J, i ∉ p.C := by
  obtain ⟨G, hG, n, -⟩ := Reshare.pick_some h
  by_contra q
  simp only [not_exists, not_and, not_not] at q
  have : #G ≤ #(p.C ∩ c.members) := card_le_card fun i hi => mem_inter.2 ⟨q i (hG hi), hJ i (hG hi)⟩
  unfold Committee.Fit at fit
  omega
variable [Inhabited π.kem.EK] {T : Table p π} {z : Seeds p.N π} {ν inlaid enc} {m : Mem p π} {l : Log p π} (S : Sound T z ν inlaid enc m l)
include S
/-- A process that has disclosed has halted. -/
theorem opened_halted (hν : Nonces p ν) (hc : ¬ Clash l) {x b} (hx : x ∈ m.state.procs) (hb : x.batch = some b)
    (h : (b.sid, x.num x.party) ∈ m.opened) : x.halted = true := by
  obtain ⟨y, d, e⟩ := S.closed _ h
  cases S.dealerAt_eq hν hc d ⟨.own hx hb, rfl⟩; exact e
/-- The processes of one batch have one job. -/
theorem same_job (hc : ¬ Clash l) {x b} (hx : x ∈ m.state.procs) (hb : x.batch = some b) :
    ∀ y ∈ m.state.procs, ∀ a ∈ y.batch, a.sid = b.sid → job' y.duty = job' x.duty :=
  fun _ hy _ ha e => (S.job_eq hc hy hx (S.batch_eq hc hy hx ha hb e).2).late
end Moving
end Gyre.Records.Typed.Lifted
