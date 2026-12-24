import Refine.GlazeNamed.Proof.Game.Links
/-! # A lemma for Pool7: what an opening holds -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem opened_any {p : Pool} {m t sum} (h : p.opened O m = .ok (t, sum)) : ∃ commits, p.link = .settling t commits ∧
    ∃ x : List (F3 × Bytes), x.length = p.set.length ∧ (∀ v ∈ x, v.2.length = 32) ∧ m = x.flatMap (fun v => putF3 v.1 ++ v.2) ∧
    (∀ i < p.set.length, checkCommit O.H p.id p.set[i]! x[i]!.1 x[i]!.2 = commits[i]!) ∧ (x.map (·.1)).sum = sum := by
  unfold Pool.opened at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, h1, x, h2, _, h3, rfl, h4⟩ := h
    obtain ⟨a, -, rfl⟩ := Parse.lists_of h1
    obtain ⟨l, w, e⟩ := openings_eq h2
    exact ⟨_, ‹_›, x, l.trans a, w, e, fun i hi => by simpa [hi] using opens_all h3 i hi, h4⟩
  · exact (ex_throw.1 h).elim

end Refine.Glaze.Play
