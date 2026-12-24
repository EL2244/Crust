import Refine.SeedEngine.Statement.Online
import Refine.SeedEngine.Proof.Run.Base
/-! # A run after the message: what it takes from the calls below it -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-- The calls of check.rs on the ring f, in the words of Check.Checked. -/
def ChecksOn (P : Plan) (f : Folds) : Prop := ∀ s x, Stands P s x →
  (∀ st t i without σ j, Check.RowsThere P f x → Gives st t i → Check.batch P f x t i = some (σ, j) →
    check.Claim.batch P f s st without ⦃ c st' => Check.Claims P f 0 c σ ∧ Gives st' t j ⦄) ∧
  (∀ (l : Usize) c σ, l.val < f.blocks.val.length → Check.Claims P f l.val c σ → Check.GroupsThere P f x l.val →
    check.Claim.values c P f s l ⦃ d c' => c' = c ∧ IsVec (deg P) 1 f.ring (2 * Check.blocks f l.val - 2) d (Check.values P f x l.val σ) ⦄ ∧
    ∀ st t i r j, Check.KeptThere P f x l.val → Gives st t i → Check.foldAt P f x l.val t i σ = some (r, j) →
      check.Claim.fold c P f s l st ⦃ b c' st' => Gives st' t j ∧ match r with
        | some σ' => b = true ∧ Check.Claims P f (l.val + 1) c' σ'
        | none => b = false ∧ c' = c ⦄) ∧
  ∀ c σ, Check.Claims P f f.blocks.val.length c σ →
    (f.blocks.val ≠ [] → check.Claim.left c ⦃ d => IsVec (deg P) 1 f.ring 1 d (Check.left P x σ) ⦄) ∧
    (Check.OpenThere P f x → check.Claim.tested c P f s ⦃ d => IsVec (deg P) 1 f.ring (Check.testedCount f) d (Check.tested P f x σ) ⦄)
/-- The calls that a run makes below these files do their part on the plan P. -/
structure Serves (X : Ext) (aes : Cipher) (k : keys.Keys) (P : Plan) : Prop where
  draws : ∀ s x u (i a b : Usize) (id : Array U8 64#usize), k.terms = P.terms → a.val ≤ b.val → b.val ≤ P.regions.val.length → Stands P s x →
    draw.draw_among k P u (i, a, b) id s ⦃ s' => Stands P s' (drawnOn aes P k (bytes id.val) (Among P u i.val a.val b.val) x) ⦄
  checks : ∀ c ∈ P.checks.val, ∀ f ∈ c.folds.val, ChecksOn P f
  negates : ∀ r (rings : Slice Ring) (b : Slice U8), rings.val = ringsIn P r → b.val.length = tailBytes P r →
    run.negated rings b ⦃ o => Matches Same o (orElse .Malformed (negated rings.val (bytes b.val))) ⦄

/-- The draw of the masks of one name, from the region number a on, does its part on the plan P. -/
def DrawsMasks (X : Ext) (aes : Cipher) (k : keys.Keys) (P : Plan) : Prop :=
  ∀ s x (i a : Usize) (id : Array U8 64#usize), k.terms = P.terms → a.val ≤ P.regions.val.length → Stands P s x →
    draw.draw_among k P .RunMask (i, a, P.regions.len) id s ⦃ s' =>
      Stands P s' (drawnOn aes P k (bytes id.val) (Among P .RunMask i.val a.val P.regions.val.length) x) ⦄
theorem Serves.masks {X aes k P} (S : Serves X aes k P) : DrawsMasks X aes k P := fun s x i a id ht ha st => by
  simpa using S.draws s x .RunMask i a P.regions.len id ht (by simpa using ha) (by simp) st
/-- What the start and the growth of a run read of its plan. -/
structure Growing (P : Plan) : Prop where
  terms : Valid P.terms
  folds : P.folds.val = []
  lengths : P.nodes.val.length < cap ∧ rounds P < cap
  ready : ∀ n ∈ P.nodes.val, n.ready.val < cap
  second : ∀ w < P.nodes.val.length, ∀ a b, (node P w).op ≠ .Second a b

/-- The calls on places and seals do their part on the plan P, in the words of the machine for batches. -/
structure ServesRounds (k : keys.Keys) (P : Plan) : Prop where
  replied : ∀ r j : Usize, 1 ≤ r.val → r.val ≤ rounds P → j.val < 32 →
    Plan.replied P r j ⦃ n => n.val = repliedTo P r.val j.val + tailBytes P r.val + sumBytes P r.val j.val ⦄
  unseals : ∀ r (x : Online) (reply : Slice U8) n, x.plan = P → Drives r x → x.done < rounds P →
    reply.val.length = n + sumBytes P (x.done + 1) x.me → run.sealed.Run.unsealed r reply ⦃ o =>
      Matches (fun (a : Slice U8) b => bytes a.val = b) o (x.untagged n (bytes reply.val)) ⦄
  seals : ∀ r (x : Online) (out : alloc.vec.Vec U8), x.plan = P → Drives r x → x.On k → x.done < rounds P → out.val.length < 2 ^ 59 →
    run.sealed.Run.seal r k out ⦃ r' o => let d := x.toParty.seal k (bytes out.val)
      bytes o.val = d.1 ∧ Drives r' { x with toParty := d.2 } ⦄
  reads : ∀ r (x : Online) (reply : Slice U8) c n g, x.plan = P → Drives r x → Settled x → x.stage = .Sent →
    repliedTo P (x.done + 1) x.me ≤ reply.val.length → Chains c n g [] → run.Run.take_places r reply c ⦃ o r' c' =>
      r' = { r with store := r'.store } ∧ Stands P r'.store (x.afterReply (bytes reply.val)) ∧
      if ∃ i < (places P (x.done + 1)).length, x.openedAt (bytes reply.val) i = none then o = .Err .Malformed
      else o = .Ok () ∧ Chains c' n g (rebuilt P (x.done + 1) x.me (bytes reply.val) x.lists) ⦄
  writes : ∀ r (x : Online) a, x.plan = P → Drives r x → x.On k → x.stage = .Prepared → x.done < rounds P → x.toParty.round k = .ok a →
    run.Run.places r k ⦃ o r' => match o, a.1 with
      | .Ok u, .ok v => Same u v ∧ v.length < 2 ^ 58 ∧ a.2.lists.length = ownSize x.toParty ∧ Drives r' { x with toParty := a.2 }
      | .Err e, .error e' => e = e' ∧ run.Run.stop r' ⦃ r'' => Drives r'' x.stop ⦄
      | _, _ => False ⦄

namespace Running
variable {P : Plan} (h : Running P)
include h
theorem terms : Valid P.terms := h.plain.1.terms
theorem kind : P.folds.val = [] ∧ P.link = none ∧ P.parties.outsiders.val = 0 ∧ P.checks.val.length < cap := by
  have := h.plain.1.batch
  rwa [if_pos h.plain.2] at this
theorem parties : preparers P < 2 ^ P.terms.n.val ∧ P.parties.outsiders.val = 0 := ⟨h.plain.1.preparers_lt, h.kind.2.2.1⟩
theorem lengths : P.folds.val = [] ∧ P.nodes.val.length < cap ∧ rounds P < cap ∧ P.checks.val.length < cap ∧
    ∀ n ∈ P.nodes.val, n.ready.val < cap := ⟨h.kind.1, h.plain.1.lengths.1, h.plain.1.lengths.2.2.2.2.2.1, h.kind.2.2.2, h.ready⟩
theorem second {w : ℕ} (hw : w < P.nodes.val.length) (a b : Usize) : (node P w).op ≠ .Second a b := fun e => by
  have := (h.plain.1.nodes w hw).2.2.2.2
  rw [e] at this
  have u := h.draw.2 (region P a.val) (by rw [region, getElem!_pos P.regions.val _ this.1]; exact List.getElem_mem _)
  rcases this.2.2.2.2.2 with c | c | c <;> simp [c.1] at u
theorem growing : Growing P := ⟨h.terms, h.kind.1, ⟨h.lengths.2.1, h.lengths.2.2.1⟩, h.ready, fun _ => h.second⟩
theorem bits : checkBits P = 0 := by simp [checkBits, h.kind.1, h.plain.1.kind.1]
theorem targets : allTargets P = listed (preparers P) := by rw [allTargets, h.parties.2, Nat.or_zero]
end Running

end Refine.SeedEngine.Batch
