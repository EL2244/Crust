import MoulinUnaided.Proof.Shared.NetNames
import MoulinUnaided.Proof.Whole.Committees.ToldBaseSide
import MoulinUnaided.Proof.Whole.Committees.WideNameLayer
import MoulinUnaided.Proof.Whole.Committees.WideNameLines
import MoulinUnaided.Whole.Digest.Handed
open Common MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Rows
open Classical MoulinUnaided.Whole.Pairwise
open Common (ofCoins Leaves)
open Common.Hop (leaves_bind leaves_true)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on wide apart wide_div wide_line eq_wide)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows (leaves_unmap)
open MoulinUnaided.Whole.DigestLayer.Handed.Side (aim_on pass_on)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {Y : Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {S : ∀ x, Lines.Reach B (Λ.σ x)} {view : ∀ x, Λ.σ x → View G It}

def Began (s : Side.St G It Λ) (c : ℕ) : Prop := ((s (.ofNat (n + 1) c)).1.1.rid (c / (n + 1))).isSome
theorem began_wide {s : Side.St G It Λ} {x k} : Began s (wide x k) ↔ ((s x).1.1.rid k).isSome := by
  have (y) (e : y = x) : ((s y).1.1.rid k).isSome ↔ ((s x).1.1.rid k).isSome := by rw [e]
  rw [Began, wide_div]; exact this _ (wide_line x k)
theorem began_update {s : Side.St G It Λ} {x} {t : Seeded.Book G It × Λ.σ x} (h : ∀ k, ((s x).1.1.rid k).isSome → (t.1.1.rid k).isSome) (c)
    (u : Began s c) : Began (Function.update s x t) c := by
  obtain ⟨y, k, rfl⟩ := eq_wide (n := n) c
  rw [began_wide] at u ⊢
  by_cases e : y = x
  · subst e; rw [Function.update_self]; exact h k u
  · rwa [Function.update_of_ne e]
theorem aim_first {C C' : Codes G It Pad Share Long} {b : Seeded.Book G It} {v y a} (ha : a ∈ aim C B Y b v y)
    (first : a.step matches .first ..) : a ∈ aim C' B Y b v y := by
  cases y <;> simp only [aim, Turn.bare, Book.aim, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at ha
  case reply c r ns held =>
    obtain ⟨y, s, rfl⟩ := ha
    by_cases d : y.2.1.2 = []
    · simp only [aim, Turn.bare, Book.aim, s, Option.map_some, if_pos d, Option.mem_def]
    · simp only [if_neg d] at first
      cases hx : Option.bind (Option.filter _ y.2.2) _ <;> rw [hx] at first
      · cases first
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
        obtain ⟨_, -, _, -, rfl⟩ := hx; cases first
  case start => cases ha; cases first
  case gate => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
  case net =>
    obtain ⟨y, -, rfl⟩ := ha
    cases hx : Option.filter _ _ <;> rw [hx] at first <;> cases first
  case relay => obtain ⟨_, -, rfl⟩ := ha; cases first
  case turn => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
  case early => obtain ⟨_, -, _, -, rfl⟩ := ha; cases first
variable {N : OnHosts.Hosts G} {A : Public N → Codes G It Pad Share Long}
variable (look : ∀ x z, (ofCoins B.look).serve (Λ.host x) z = pure (view x z, z))
include look
theorem begins (keep) : OnHosts.Begins (N := N) (Λ := game B A Y nb route Λ keep) (net B A Y Λ) (sight B A Y Λ S)
    fun z c => Began z.2.lines c := by
  have one (p x) := Seeded.begins (I := Unit) (A := A p) (S := Y) (nb := nb) (Λ := Λ.at x) (B := on B (S x)) (look x)
  have line (p x) (y : Seeded.Call B) (s : All G It Λ) :
      Leaves (fun r => ∀ c, Began s.lines c → Began (Function.update s.lines x (r.1.2, r.2)) c)
        ((ofCoins (Seeded.layer (A p) B Y nb y (s.lines x).1)).serve (Λ.host x) (s.lines x).2) := by
    refine leaves_imp (P := fun r => ∀ c, ((s.lines x).1.1.rid c).isSome → (r.1.2.1.rid c).isSome) ?_ fun _ e => began_update e
    cases y with
    | pass y off => rw [pass_on _ (S x)]; exact leaves_unmap ((one p x).host (.pass y off) (s.lines x))
    | book => exact leaves_unmap ((one p x).host .book (s.lines x))
    | free y => exact leaves_unmap ((one p x).host (.free y) (s.lines x))
  refine ⟨fun y z => ?_, fun y t j π r z => ?_, fun y m z => ?_⟩
  · refine leaves_bind (P := fun r : _ × All G It Λ => ∀ c, Began z.2.lines c → Began r.2.lines c) ?_ fun _ e => e
    cases y with
    | pass x y off =>
      simp only [host]
      split_ifs
      · exact leaves_bind (leaves_bind (line z.1 x (.pass y off) z.2)
          (P' := fun r : _ × All G It Λ => ∀ c, Began z.2.lines c → Began r.2.lines c) fun _ e => e) fun _ e => e
      · exact fun _ => id
    | book x =>
      simp only [host]
      split_ifs
      exacts [fun _ => id, leaves_bind (line z.1 x .book z.2) fun _ e => e]
    | free y => exact leaves_bind (line z.1 0 (.free y) z.2) fun _ e => e
    | drop x => exact fun _ => id
  · rcases y with ⟨x, _ | y⟩
    exacts [fun _ => id, began_update fun c => (one z.1 x).refit y t j π r (z.2.lines x) c]
  obtain ⟨x, _ | y⟩ := y
  · exact nofun
  let v : View G It := if x ∈ z.2.ended then ⟨[], fun _ _ => [], []⟩ else view x (z.2.lines x).2
  have e : (ofCoins ((net B A Y Λ).aim (x, some y) m)).serve (game B A Y nb route Λ keep).host z =
      pure (((aim (A m) B Y (z.2.lines x).1 v y).map fun a => ⟨wide x a.run, a.seat, apart x a.task, a.step⟩), z) := by
    show Prog.bind (_ <$> host B A Y nb route Λ Λ.host z.1 (.book x) z.2) _ = _
    simp only [host, v]
    split_ifs
    · rfl
    show Prog.bind (_ <$> _ <$> (ofCoins (_ <$> B.look)).serve _ _) _ = _
    erw [ofCoins_map, Law.serve_bind, look]
    exact congrArg (fun t => Prog.ret (_, z.1, (⟨z.2.born, z.2.ended, t⟩ : All G It Λ))) (Function.update_eq_self ..)
  rw [e]
  intro a₀ h₀ first
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h₀
  replace first : a.step matches .first .. := by revert first; dsimp only; cases a.step <;> exact id
  let Good (d : Done (chained G It Pad Share Long)) (s : All G It Λ) : Prop :=
    (∃ n e u, d = .echo n e u) → ¬ Began z.2.lines (wide x a.run) ∧ Began s.lines (wide x a.run)
  refine leaves_bind (P := fun q : (Call.pass (B := B) (Λ := Λ) x y 0).Reply × Public N × All G It Λ => Good q.1.2 q.2.2)
    (leaves_bind (P := fun q : (Call.pass (B := B) (Λ := Λ) x y 0).Reply × All G It Λ => Good q.1.2 q.2) ?_ fun _ e => e) fun _ e => e
  simp only [host]
  split_ifs with go
  swap
  · exact nofun
  have e₁ : (ofCoins ((Seeded.net (I := Unit) (A z.1) Y (on B (S x))).aim y ())).serve (Seeded.game (A z.1) Y nb (Λ.at x) (on B (S x))).host
      (z.2.lines x) = pure (aim (A z.1) (on B (S x)) Y (z.2.lines x).1 (view x (z.2.lines x).2) y, z.2.lines x) := by
    show Prog.bind (_ <$> (ofCoins (_ <$> B.look)).serve _ _) _ = _
    erw [ofCoins_map, Law.serve_bind, look]; rfl
  have d := (e₁ ▸ (one z.1 x).once y () (z.2.lines x) :) a (by
    rw [aim_on]; simp only [v, if_neg go.1] at ha; exact aim_first ha first) (by revert first; cases a.step <;> exact id)
  rw [pass_on _ (S x)]
  refine leaves_bind (leaves_bind (leaves_unmap (leaves_unmap d)) (P' := fun q : (Seeded.Call.pass (B := B) y 0).Reply × All G It Λ =>
    Good q.1.2 q.2) fun q e h => ?_) fun q e h => e ?_
  · refine ⟨fun u => (e h).1 (began_wide.1 u), began_wide.2 ?_⟩
    dsimp only
    rw [Function.update_self]; exact (e h).2
  · revert h
    dsimp only
    cases q.1.2 <;> first | exact id | exact nofun
end MoulinUnaided.Whole.DigestLayer.Handed.Rows
