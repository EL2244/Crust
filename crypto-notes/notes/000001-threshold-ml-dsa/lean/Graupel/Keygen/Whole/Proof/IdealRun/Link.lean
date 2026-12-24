import Graupel.Keygen.Whole.Proof.IdealRun.Hosts
import Graupel.Keygen.Whole.Proof.IdealRun.Keys
/-! # Key generation: the relation between the run on stand-ins and the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Bridge
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open _root_.Graupel.Keygen.Whole.Order

variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-! ## Steps before and after the first store -/
section
variable {s : Run} {t t' : Answers} {i : Party} {x : Reply} {y : Option (Message ⊕ Secrets) × Run}
theorem view_last (hs : Settled T N C s t (s.at N C 31)) (hi : i ∈ honest N C) (h : s.round i = 31) : s.view i = s.at N C 31 := by
  rw [Run.view, h, hs.common 31 (by omega) le_rfl i hi]; rfl
/-- After the first store a party is idle, stops or stores. -/
theorem late (ho : Orderly T N C loads s t) (hs : Settled T N C s t (s.at N C 31)) (hb : s.stored.isSome) (hi : i ∈ honest N C)
    (h : Stepped T N C loads s i x t' y) : y = (none, s) ∨ s.round i ≠ 32 ∧ (y = (none, { s with round := update s.round i 0 }) ∨
      y = (some (.inr (s.secrets T N C i (s.at N C 31))), { s with round := update s.round i 32 })) := by
  have r := (ho.range i 31 _ (hs.common 31 (by omega) le_rfl i hi)).2.2.2
  cases h with
  | ignored => exact .inl rfl
  | failed v h => exact .inr ⟨by have := h.range; omega, .inl rfl⟩
  | stored handle keys hx hι =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hb
    have e : some (s.stored.getD (handle, keys)) = s.stored := by rw [ha]; rfl
    refine .inr ⟨by omega, .inr ?_⟩
    rw [hx, Run.note, e, view_last hs hi hι]
  | sent v u h hι => have := h.range; omega
/-- Before the first store a step gives no secrets, or it is the first store. -/
theorem early (hb : s.stored = none) (h : Stepped T N C loads s i x t' y) :
    y.2.stored = none ∧ y.1.bind Sum.getRight? = none ∨ s.round i = 31 ∧ ∃ a, y.1 = some (.inr (y.2.secrets T N C i (s.view i))) ∧
      y.2 = { s with round := update s.round i 32, stored := some a } := by
  cases h with
  | ignored => exact .inl ⟨hb, rfl⟩
  | failed => exact .inl ⟨hb, rfl⟩
  | stored handle keys hx hι => subst hx; exact .inr ⟨hι, _, rfl, rfl⟩
  | sent v u h hι => exact .inl ⟨(h.stored hι s i).trans hb, rfl⟩
theorem round_other (h : Stepped T N C loads s i x t' y) {j : Party} (hj : j ≠ i) : y.2.round j = s.round j := by
  cases h <;> simp [update_of_ne hj]
end

/-! ## The run on stand-ins -/
section
variable (T N C loads F) (w : Held) (K : Party × Party → Key)
/-- What holds at each state of the run. -/
structure Good (a : Stage T N F × Answers) : Prop where
  order : Orderly T N C loads (a.1.2.1.holding N C a.1.1 w) a.2
  early : a.1.1 = none → ∀ j, a.1.2.1.round j = 21
  keys : a.1.2.1.keys = K
  last : ∀ j, a.1.2.1.round j = 32 → j ∈ honest N C
variable {T N C loads F w K} (ho : Orders) (hf : Fit T N C) {lift : Party → RQ} {x : Call T N F ⊕ Names} {a : Stage T N F × Answers}
include ho hf
theorem Good.step (h : Good T N C loads F w K a) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x a).support, Good T N C loads F w K r.2 := fun r hr => by
  obtain ⟨o, e, -⟩ := (ho T N C loads E F hf).2.1 w lift x a h.order h.early r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have m := (moved hy).1
  refine ⟨o, e, ?_, ?_⟩ <;> dsimp only <;> generalize y.1.2.1 = n at m <;> generalize y.1.2.2.1 = s at m <;> cases m
  · exact h.keys
  · exact h.keys
  · rename_i st; exact st.fixed.2.2.1.trans h.keys
  · exact h.last
  · nofun
  · rename_i i _ _ hi st
    intro j hj
    by_cases e : j = i
    exacts [e ▸ hi, h.last j ((round_other st e).symm.trans hj)]
theorem Good.settled (h : Good T N C loads F w K a) (hb : a.1.2.1.stored.isSome) :
    Settled T N C (a.1.2.1.holding N C a.1.1 w) a.2 (a.1.2.1.at N C 31) := (ho T N C loads E F hf).2.2.2 _ _ h.order hb
/-- After the first store the view of round 31 stays. -/
theorem Good.stays (h : Good T N C loads F w K a) (hb : a.1.2.1.stored.isSome) :
    ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x a).support,
      r.2.1.2.1.stored.isSome ∧ r.2.1.2.1.at N C 31 = a.1.2.1.at N C 31 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have m := (moved hy).1
  dsimp only
  generalize y.1.2.1 = n at m; generalize y.1.2.2.1 = s at m
  cases m with
  | still => exact ⟨hb, rfl⟩
  | named => exact ⟨hb, rfl⟩
  | step i x z hi st => rcases late h.order (h.settled ho hf hb) hb hi st with rfl | ⟨-, rfl | rfl⟩ <;> exact ⟨hb, rfl⟩
end

/-! ## The relation -/
variable (T N C F) (P : Public) (κ : Made) (I : Ideal) (R : Others) (h : Digest) (x : Party → RQ) (K : Party × Party → Key)
/-- The sum of all shares. -/
abbrev total : Held := (chosenKit P κ I R).lead.whole P.coin R
/-- The state of key generation as the reduction keeps it. -/
def mirror (n : Option Names) (s : Run) : Run :=
  { s with keys := R.keys, held := n.elim 0 fun σ => handed N C σ (total P κ I R) }
/-- What party j holds once it stores on the view of round 31. -/
def will (s : Run) (j : Party) : State E := let p := s.secrets T N C j (s.at N C 31)
  ⟨{ p with share := p.share + lifted C κ j }, fun _ => .idle, fun _ => none⟩
/-- The state of signing in the ideal game before the change. -/
def dealt : Config (scheme F T N) := let k := chosenKeys P κ I
  ⟨⟨k.table, C.toList.map .corrupt⟩,
    fun i => ⟨⟨i, T, N, k.table, h, x i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, ()⟩
/-- The two states of signing, before and after the first store. -/
def Games (s : Run) (g : Config (scheme F T N)) (l : List Entry) (u : Under T N F) : Prop :=
  s.stored = none ∧ g = firstConfig T N C F ∧ l = [] ∧ u = (true, (false, chosenKeys P κ I, dealt T N C F P κ I h x K), []) ∨
  s.stored.isSome ∧ Fine P κ I.tuple R (s.at N C 31) ∧ g.log.pub = (s.at N C 31).table ∧
    ∃ g', u = (true, (true, keysAt P κ I.tuple R (s.at N C 31), g'), l) ∧ g'.log = g.log ∧
      ∀ j ∈ honest N C, g'.state j = if s.round j = 32 then g.state j else will T N C κ s j
def Tie (a : Stage T N F × Answers) (b : ((Kit × Bool × Run) × Under T N F) × Answers) : Prop :=
  a.2 = sow P b.2 ∧ b.1.1 = (chosenKit P κ I R, a.1.1.isSome, mirror N C P κ I R a.1.1 a.1.2.1) ∧
    Games T N C F P κ I R h x K a.1.2.1 a.1.2.2.1 a.1.2.2.2 b.1.2
/-- A party has stored on a view that is not fine. -/
def Spoilt (s : Run) : Prop := s.stored.isSome ∧ ¬ Fine P κ I.tuple R (s.at N C 31)

variable {T N C F P κ I R h x K}
/-- The change gives each honest party what it will store. -/
theorem change_state {s s' : Run} (hf : Fine P κ I.tuple R (s.at N C 31)) (hk : s.keys = K) (hs : s'.stored = s.stored)
    (hp : s'.points T N C = s.points T N C) {j : Party} (hj : j ∈ honest N C) :
    (((chosenKit P κ I R).change T N C s' (s.at N C 31)).config F T N C (chosenKeys P κ I) (dealt T N C F P κ I h x K)).state j =
      will T N C κ s j := by
  have c : j ∉ C := (mem_filter.1 hj).2.2
  simp only [Tamper.Change.config, Tamper.Change.state, dealt, change_table T N C s' hf, will]
  simp only [Kit.change, Tamper.Change.share, Run.secrets, hk, hs, hp, c, false_or, if_true, Option.getD_some, lifted, chosenKeys,
    add_comm (_ • _)]
  congr!
/-- The first store on a fine view meets the change. -/
theorem games_first (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) {s s' : Run} {i : Party}
    (hf : Fine P κ I.tuple R (s.at N C 31)) (hk : s.keys = K) (hs : s'.stored = s.stored) (hp : s'.points T N C = s.points T N C)
    (hb : s.stored.isSome) (hi : s.round i = 32) (ho : ∀ j ∈ honest N C, j ≠ i → s.round j ≠ 32) :
    let d := (chosenKit P κ I R).change T N C s' (s.at N C 31)
    Games T N C F P κ I R h x K s (stores (lifted C κ) (firstConfig T N C F) i (s.secrets T N C i (s.at N C 31))) []
      (true, (true, d.moved (chosenKeys P κ I), d.config F T N C (chosenKeys P κ I) (dealt T N C F P κ I h x K)), []) := by
  refine .inr ⟨hb, hf, rfl, _, by rw [change_moved T N C _ hc hI hf],
    congrArg (Log.mk (S := scheme F T N) · (C.toList.map .corrupt)) (change_table T N C s' hf), fun j hj => ?_⟩
  rw [change_state hf hk hs hp hj]
  by_cases c : j = i
  · subst c; exact ((if_pos hi).trans (stores_self ..)).symm
  · exact (if_neg (ho j hj c)).symm
end Graupel.Keygen.Whole.Bridge
