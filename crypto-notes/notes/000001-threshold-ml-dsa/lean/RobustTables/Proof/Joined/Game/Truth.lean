import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide
import RobustTables.Proof.Run.Points

/-! # Statements on values that were sent are zero on the true points -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTools (Claim)
namespace Bridge

theorem holds_iff {η K : Type} [CommRing K] (x : Claim η K) (v : η × (ℕ → K)) :
    x.Holds v ↔ ∀ q ∈ x.inner.mapIdx (fun i q => q.less i) ++ x.rows, q.eval v = 0 := by
  refine ⟨fun h q hq => ?_, fun h y hy => h y.1 (List.fst_mem_of_mem_zipIdx hy)⟩
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hq
  exact h (q, i) (List.mem_zipIdx_iff_getElem?.2 e)
/-- A statement with no input on the old wires reads the old part of the larger hand. -/
theorem sound_wider {S : J.Y.Statement} (hS : ∀ r, (S r).inner = []) {h : (J.accounting C).Hand} {e}
    (z : Checks.Sound (G := (J.Y.accounting C).toChecks) S (fun c => ((h c).1 ∘ J.old c, 0)) 0) :
    Checks.Sound (G := (J.accounting C).toChecks) (wider S) h e := fun c => by
  have := (holds_iff _ _).1 (z c)
  refine (holds_iff _ _).2 fun q hq => ?_
  simp only [wider, hS, List.map_nil, List.mapIdx_nil, List.nil_append, List.mem_map] at this hq
  obtain ⟨y, hy, rfl⟩ := hq
  have := this y hy
  simp only [Claim.wires, wider, hS, List.map_nil, List.length_nil, Nat.not_lt_zero, if_false, RobustTools.Quad.eval, List.map_map] at this ⊢
  exact this
theorem hand_old (U : Sets p.Party p.f) (W : J.World C) (j : p.Party) (c : Ring) : hand U W j c ∘ J.old c = Sworn.handOf J.Y U.1 W.1 j c := by
  cases c <;> rfl
end Bridge
open Bridge

/-- A statement with no shared factor has the rows of the plain one. -/
theorem sound_lone {S : J.toJoint.Statement} {h : (J.accounting C).Hand} {e} (z : Checks.Sound (G := (J.accounting C).toChecks) S h e) :
    Checks.Sound (G := (J.accounting C).toChecks) (flat C fun r => Groups.lone (S r)) h e := by
  rwa [flat, (Groups.firstPart (J.accounting C).toChecks).2]

theorem truth_of (rows : RunRows) : Truth := fun p X J _ _ C U w ε key a t s K j c S fine ok kept known e => by
  rcases c with c | ⟨b, r⟩
  · simp only [statedOf] at e
    split_ifs at e with told
    obtain rfl := Option.some.inj e
    obtain ⟨named, sound⟩ := (Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X J.Y C U.1 ε key a t s.1.1 j fine ok.ledger kept.old).1 c told
    refine ⟨⟨named, known, nofun⟩, fun side h hh => sound_lone (sound_wider (Sworn.Bridge.inner_nil _ c) (sound side _ _ fun r => ?_))⟩
    show (h r).1 ∘ J.old r = _
    rw [hh r, hand_old]
    rfl
  simp only [statedOf] at e
  split_ifs at e with held
  obtain rfl := Option.some.inj e
  obtain ⟨crew, first, -, G, ground, said, entry⟩ := kept.records j b r held
  obtain ⟨k, hk, ground⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 ground)
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ground
  have stands : s.1.2.1.offers b ≠ none := ho.trans_ne nofun
  have names := (kept.offers b stands).2
  have item {n} (hn : n ∈ X.attempts b) : Item.attempt n ∈ (sourcesOf (J := J.toJoint) (.inr (b, r))).1.items := List.mem_map_of_mem hn
  refine ⟨⟨⟨first, fun y hy => ?_⟩, known, fun b' hb => List.mem_singleton.1 hb ▸ stands⟩, fun side h hh => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    exact names n hn
  let W := worldOf w key a t s (sourcesOf (J := J.toJoint) (.inr (b, r))).1 (sourcesOf (J := J.toJoint) (.inr (b, r))).2 side
  have vault {n} (hn : n ∈ X.attempts b) : W.1.vault.nonces n = s.1.1.2.2.nonces n := if_pos (item hn)
  have same (u : J.R.Sight) := Run.reads (C := C) (U := U) ⟨W.2.under, k, o.1, o.2, fun n => s.1.1.1.at' (some (.attempt n))⟩
    ⟨Course.trueUnder key s.1.1.2.2, k, o.1, o.2, fun n => s.1.1.1.at' (some (.attempt n))⟩ b j u
    (fun n hn => ⟨congrArg (·.x) (vault hn), congrArg (fun y => ∑ V, y.known V + y.hidden) (vault hn), rfl⟩) rfl rfl rfl rfl
  refine ok.follows b j r h <| (rows p X J.toJoint C U ε W ⟨W.2.under, k, o.1, o.2, fun n => s.1.1.1.at' (some (.attempt n))⟩ b j r h fine ok.toOk crew
    ⟨rfl, hk, (if_pos (List.mem_singleton_self b)).trans ho, fun n hn => ⟨Sworn.Bridge.named_some _ _ _ (item hn), ?_, ?_⟩⟩ hh).2 ⟨fun y hy x _ => ?_, fun e he => ?_⟩
  · exact kept.slots n _ (Sworn.Keeping.at_named (names n hn))
  · exact (if_pos (item hn)).trans (congrArg (·.x) (vault hn)).symm
  · rw [(same y.1).1, said y hy]
    rfl
  · rw [(same r.now).2, entry e he]
    rfl

end RobustTables.Knitting
