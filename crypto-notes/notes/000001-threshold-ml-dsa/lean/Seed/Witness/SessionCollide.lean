import Seed.Witness.SessionDigestRunFour
/-! # The term Collide is needed: if all digests are equal, a false table becomes final -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Frame
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y : Type}
  (w : Frame p Pr A K G Col k) [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ} {Dg : Type}
/-- A table that names the point 0 as its one dealer. -/
def stray (s : S) (δ : Dg) : Real.Tab w Dg :=
  { s := s, run := δ, dealers := {0}, listed := ∅, coin := 0, capsule := fun _ _ => none, entry := 0 }
variable {w}
/-- No run has it as its true table. -/
theorem stray_false (h0 : ∀ s, (0 : F) ∉ p.committee s) {z : Real.Draws w Dg Y} {σ : Real.State w Dg} {s δ}
    (h : (stray w s δ, true) ∈ σ.fixed) : Real.FalseTable z σ := ⟨_, h, fun ⟨r, D, _, e⟩ => by
  have : ({0} : Finset F) = dom (p := p) r.1 D.1 := congrArg Table.dealers e
  exact h0 r.1 (mem_filter.1 (this ▸ mem_singleton_self 0 : (0 : F) ∈ dom (p := p) r.1 D.1)).1⟩

variable [Fintype Col] (w Y) (proc : F → Pr) (s : S) (M : Finset F)
/-- The parties in M run the session, and their signatures on its root are handed in for the other table. -/
def collider : Prog (Real.Call w Unit) (Real.Call.Reply Y) Unit :=
  Dig.session (τ := Real.τ w Unit) (fun π x => Prog.ask (R := Real.Call.Reply Y) (Real.Call.round π x)) proc M 0
    (p.committee s \ M = ∅) (w.base.low (2 * p.f s + 1) M) fun _ _ _ _ _ => .ask (.fix (stray w s ())) fun _ => .ret ()
variable {w proc s M}
theorem collider_play (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) (c : Real.Code w Unit) (rule real) :
    Real.play rule real (collider Y w proc s M)
      (fun _ z σ => Real.FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  obtain ⟨σ, t, m, xJ, L, x1, x2, x3, hn, -, -, -, -, -, run⟩ := Dig.session_runs (α := Unit) (j := 0) (z' := z)
    (host := fun x σ => (Real.reply z σ real (Real.step z σ rule x) x, Real.step z σ rule x)) (view := id)
    (rule := rule) (real := real) (rd := fun π x => Prog.ask (R := Real.Call.Reply Y) (Real.Call.round π x))
    (t0 := {}) hw hf
    (fun π x σ => ⟨_, rfl, fun _ _ e => Runs.ask e⟩) h c rfl
  refine ⟨_, run _ _ (Runs.ask (Runs.ret ..)), iff_true_intro ?_⟩
  have hb : σ.book = {} := hn.book
  simp only [Real.step]
  split_ifs with hc
  · exact ⟨stray_false (s := s) (δ := ()) hw.zero (by simp [hb]), by rw [hb]⟩
  · exact absurd (h.many.trans (card_le_card fun i hi => mem_filter.2 ⟨h.sub hi, h.sub hi,
      .inr ⟨proc i, (h.proc i hi).1, (h.proc i hi).2, hn.log i _ (if_pos hi)⟩⟩)) hc
end General

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop)
/-- With digests of one value, four honest parties sign a root that also serves a false table, on every draw. -/
theorem needs_collide (rule real) : Real.play rule real (collider Key (four row keyed) procOf () (pts 4))
    (fun _ z σ => Real.FalseTable z σ ∧ σ.book.corrupt = ∅) = 1 := by
  obtain ⟨a, b, c⟩ := digests_fit 4 1 3 1 (by norm_num) row keyed
  have one : Fintype.card Unit ≤ Fintype.card Digest :=
    Fintype.card_le_of_injective (fun _ => Classical.arbitrary _) fun _ _ _ => rfl
  obtain ⟨c⟩ := Real.exists_code (Dg := Unit) (small_ok 1 row keyed) a (one.trans (by convert b))
    (Nat.le_trans one (by convert c))
  exact collider_play Key (small_ok 1 row keyed) (finds_all row keyed) (team row keyed (by norm_num) le_rfl) c rule real
end Seed.Witness.Session
