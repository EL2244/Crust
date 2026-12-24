import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.SeedsMake
import Refine.StatelessKeygen.Proof.PartyB0
import Refine.StatelessKeygen.Proof.PartyACopies
import Refine.StatelessKeygen.Proof.SeedsTake
import Refine.StatelessKeygen.Proof.Tags
/-! # A party's steps: the form of the lemmas, and the calls that change nothing -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable {E : Setting} {x : keygen.Party} {p : Party}
theorem Holds.sigma (h : Holds E x p) : bytes x.disk.sigma.val = p.disk.σ := by rw [← h.disk.1]; rfl
theorem Holds.draw (h : Holds E x p) : x.disk.draw.val = p.disk.draw := by rw [← h.disk.1]; rfl
theorem Holds.parts (h : Holds E x p) : toParts x.disk.parts = p.disk.parts := by rw [← h.disk.1]; rfl
/-- A view reads the number, the seed and the parts of its party, and whether it holds commits. -/
theorem IsView.frame {r v} {p' : Party} (h : IsView E p r v) (e1 : p'.disk.me = p.disk.me) (e2 : p'.disk.σ = p.disk.σ)
    (e3 : p'.disk.parts = p.disk.parts) (e4 : p.disk.commits ≠ none → p'.disk.commits ≠ none := by exact id) :
    IsView E p' r v :=
  { h with
    bound := fun z => e4 (h.bound z)
    keys := by rw [Setting.pair, e1, e2, e3]; exact h.keys
    rounds := by rw [e1]; exact h.rounds }
theorem IsFinal.frame {d d' : Disk} {y f} (h : IsFinal E d y f) (e1 : d'.me = d.me) (e2 : d'.σ = d.σ)
    (e3 : d'.parts = d.parts) : IsFinal E d' y f :=
  { h with
    names := by rw [e2]; exact h.names
    pieces := by rw [e1]; exact h.pieces
    seeds := by rw [e1]; exact h.seeds
    pairs := by
      have a : E.signingPair d' f = E.signingPair d f := by funext i; rw [Setting.signingPair, e1, e2, e3]; rfl
      have b : E.pairName d' f = E.pairName d f := by funext i; rw [Setting.pairName, e1, e2, e3]; rfl
      rw [a, b]; exact h.pairs }
theorem Both.imp {α β : Type} {R S : α → β → Prop} {a b} (h : Both R a b) (f : ∀ x y, R x y → S x y) : Both S a b := by
  cases a <;> cases b <;> first | exact h | exact f _ _ h


theorem banned_spec (h : Holds E x p) : keygen.Party.banned x ⦃ b => b = true ↔ p.Banned ⦄ := by
  unfold keygen.Party.banned Party.Banned
  rw [← h.disk.1]
  have e : core.option.Option.is_none x.disk.last = true ↔ (toDisk x.disk).last = none := by
    cases e : x.disk.last <;> simp [toDisk, core.option.Option.is_none, e]
  split
  · rename_i c; simp only [spec_ok, e]; simp [toDisk, c]
  · rename_i c
    split
    · rename_i d; simp only [spec_ok, e]
      have : 0 < (toDisk x.disk).draw := by simp only [toDisk]; scalar_tac
      simp [this]
    · rename_i d
      have : ¬ 0 < (toDisk x.disk).draw := by simp only [toDisk]; scalar_tac
      have c' : ¬ (toDisk x.disk).lost = true := c
      simp [this, c']
theorem marks_spec (h : Holds E x p) : keygen.Party.marks x ⦃ r => toReply r = p.marks ∧ GoodReply r ⦄ := by
  unfold keygen.Party.marks Party.marks
  rw [← h.disk.1]
  have g := h.disk.2
  have g1 := g.mark; have g2 := g.commits; have g3 := g.last
  cases e1 : x.disk.marked <;> cases e2 : x.disk.committed <;> cases e3 : x.disk.last <;>
    simp_all [list_copy, certificate_copy, sigs_copy, replies_copy, toReply, GoodReply, toDisk, toLast, GoodLast]
theorem prior_bytes_spec (h : Holds E x p) :
    keygen.Party.prior_bytes x ⦃ v => v.val.map toHeld = p.prior ∧ v.val.length ≤ 2 ⦄ := by
  unfold keygen.Party.prior_bytes Party.prior
  rw [← h.disk.1]
  have := usize_big
  cases e1 : x.disk.marked <;> cases e2 : x.disk.committed <;>
    simp only [bytes_copy, bind_tc_ok, alloc.vec.Vec.with_capacity, toDisk, e1, e2]
  · simp
  · step as ⟨v, ev⟩; simp [ev]
  · step as ⟨v, ev⟩; simp [ev]
  · step as ⟨v, ev⟩; step as ⟨w, ew⟩; simp [ev, ew]

variable [Outside] (law : Laws E.toCalls)
include law
theorem elsewhere_spec (h : Holds E x p) (lambda) :
    keygen.Party.elsewhere x lambda ⦃ b => b = true ↔ E.Elsewhere p (bytes lambda.val) ⦄ := by
  obtain ⟨b, eb, hb⟩ := party_bound law h
  unfold keygen.Party.elsewhere Setting.Elsewhere
  rw [eb, bind_tc_ok]
  cases b with
  | none =>
    have c : p.disk.commits = none := by simpa using hb.symm
    simp [c]
  | some a =>
    obtain ⟨m, em, c⟩ : ∃ m, p.disk.commits = some m ∧ E.lambda m.1 = bytes a.val := by simpa using hb.symm
    simp [array_ne, em, c, Array.eq_iff]
theorem party_gather_spec (h : Holds E x p) (L) (d : Slice _) (f : Slice _) (prior) (hL : (toList L).Fits)
    (hv : E.ValidList (toList L)) (hd : ∀ y ∈ d.val, (toHeader y.1).Fits ∧ (toItem y.2).Fits)
    (hf : ∀ w ∈ f.val, (toForward w).Fits) : keygen.Party.gather x L d f prior ⦃ g => IsFound E (toList L) p.disk.me g
      (E.gather p.disk.σ p.disk.me p.disk.draw (toList L) (toDeals d.val) (f.val.map toForward) (prior.val.map toHeld)) ⦄ := by
  unfold keygen.Party.gather
  have := gather_spec law ⟨x.me, x.disk.draw, x.disk.sigma, x.purpose, x.ids⟩ L d f prior.deref h.purpose.1 h.purpose.2.1
    h.me_lt hL hv hd hf
  simpa only [h.me, h.sigma, h.draw, deref_val] using this

end Refine.StatelessKeygen
