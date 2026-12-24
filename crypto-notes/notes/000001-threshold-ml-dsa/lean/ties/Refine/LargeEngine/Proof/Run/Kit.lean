import Refine.LargeEngine.Statement.Relay
import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Proof.Lanes
import Refine.LargeEngine.Proof.Laws
import Refine.LargeEngine.Proof.Program.Mass
import Refine.LargeEngine.Proof.Shapes
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Macs
import Refine.LargeEngine.Proof.List
import Refine.LargeEngine.Proof.Program
import Refine.LargeEngine.Proof.Layout
import Refine.LargeEngine.Proof.Informs
import Refine.LargeEngine.Proof.Weighs
import Refine.LargeEngine.Proof.Pooled
import Refine.LargeEngine.Proof.Chose
import Refine.LargeEngine.Proof.Handed
import Refine.LargeEngine.Proof.Gathered
import Refine.LargeEngine.Proof.Trios
import Refine.LargeEngine.Proof.Dealing
import Refine.LargeEngine.Proof.Merged
import Refine.LargeEngine.Proof.Ordered
import Refine.LargeEngine.Proof.Carried
import Refine.LargeEngine.Proof.Computed
import Refine.LargeEngine.Proof.OnCheck
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Folds that may stop -/
section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {σ ι : Type} {f : σ → ι → m σ} {l : List ι} {i : ℕ} {z₀ z : σ}
theorem foldlM_next (hi : i < l.length) (h : (l.take i).foldlM f z₀ = pure z) : (l.take (i + 1)).foldlM f z₀ = f z l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldlM_append, h]; simp
theorem foldlM_rest (hi : i < l.length) (h : (l.take i).foldlM f z₀ = pure z) :
    l.foldlM f z₀ = f z l[i] >>= fun y => (l.drop (i + 1)).foldlM f y := by
  conv_lhs => rw [← List.take_append_drop (i + 1) l, List.foldlM_append, foldlM_next hi h]
end
theorem foldlM_error {σ ι : Type} {f : σ → ι → Except Abort σ} {l : List ι} {i : ℕ} {z₀ z : σ} {e : Abort} (hi : i < l.length)
    (h : (l.take i).foldlM f z₀ = .ok z) (he : f z l[i] = .error e) : l.foldlM f z₀ = .error e := by
  rw [foldlM_rest hi h, he]; rfl
theorem foldlM_some {σ ι : Type} {f : σ → ι → Option σ} {l : List ι} {i : ℕ} {z₀ z y : σ} (hi : i < l.length)
    (h : (l.take i).foldlM f z₀ = some z) (hy : l.foldlM f z₀ = some y) : ∃ x, f z l[i] = some x := by
  rw [foldlM_rest hi h] at hy
  cases e : f z l[i] with
  | none => rw [e] at hy; cases hy
  | some x => exact ⟨x, rfl⟩
/-- A loop on 0..b whose turns may end it. -/
theorem exit_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (b : Usize) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, by simp, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h4) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

/-! ## States between the halves of a call -/
/-- A party after its reply and before its message. -/
structure Primed (r : run.Run) (s : Party) : Prop where
  code : IsParty r s False
  ready : s.Ready
  round : 2 ≤ s.round
  slots : stage s.plan s.round = .Blind →
    List.Forall₂ (fun x v => Sized v x.1 (s.plan.terms.slots.val * coords x.1) (degreeOf x.1)) (rowsIn s.plan) s.last
/-- The keys of the run. -/
def Serve (k : Keys) (s : Party) : Prop := Fit k ∧ k.terms = s.plan.terms ∧ k.me.val = s.me
/-- The corrections of all pools stand. -/
def HeldOk (P : Plan) (held : List (List Vector)) : Prop := held.length = P.pools.val.length ∧ ∀ k < held.length,
  List.Forall₂ (fun v x => Desk.Keeps P k x.2 v x.1) (held.getD k []) (partsOf (poolAt P k).1).zipIdx
/-- The coordinator within a round, after some calls of hand on lanes in all. -/
structure OnTable (r : relay.Relay) (d : Desk) (texts replies : List Text) (z : Table) (calls lanes : ℕ) : Prop where
  names : r.plan = d.plan ∧ bytes r.view.val = d.view ∧ r.round.val = d.round ∧ r.stopped = false
  held : List.Forall₂ (fun a b => AreData a.val b) r.held.val z.held
  fits : FitsOk d.plan.terms r.fits ∧ r.fits.val.length ≤ 17 * calls
  readers : List.Forall₂ (fun a ρ => IsMat ρ a (d.values ρ)) r.readers.val [.Bit, .Small, .Wide, .Q]
  texts : List.Forall₂ Reads texts z.texts ∧ z.texts.length = d.plan.terms.n.val
  replies : AreWritten replies z.replies ∧ z.replies.length = d.plan.terms.n.val ∧ ∀ l ∈ z.replies, l.length ≤ 2 ^ 10 * lanes
/-- What a phase of a round gives: the next table, or a refusal that leaves plan and digest. -/
def Phase (r : relay.Relay) (d : Desk) (y : Except Abort Table) (calls lanes : ℕ) (more : Table → Prop)
    (o : core.result.Result Unit Abort) (r' : relay.Relay) (texts replies : Slice Text) : Prop := match y with
  | .ok z => o = .Ok () ∧ OnTable r' d texts.val replies.val z calls lanes ∧ r'.view = r.view ∧ more z
  | .error e => o = .Err e ∧ r'.plan = r.plan ∧ r'.view = r.view

end Refine.LargeEngine
