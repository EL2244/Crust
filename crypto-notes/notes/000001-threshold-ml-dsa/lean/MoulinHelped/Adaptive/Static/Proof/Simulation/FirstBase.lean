-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstBase`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkFirst
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

def Due.plain (D : Due G) (no of : ℕ) (v : Party G → OutputShares) : Crowd G :=
  ⟨no, of, D.base, D.told, fun j => fill D.base.task j (D.key j) (D.raw j + v j)⟩
theorem crowd_plain (hk : a.transcript.task.slots = 0) : (w.due a κ s).crowd = (w.due a κ s).plain := by
  funext no of v; rw [Due.crowd, Transcript.after_plain (d := (w.due a κ s).base) hk]; rfl
theorem drew_of_plain (hk : a.transcript.task.slots = 0) {l l' : List KeyState} {v v' : Party G → OutputShares}
    (h : let D := w.due a κ s; let no := w.committed.length; let C := D.plain no (w.of no) v
      (∃ aim π, ∃ u : Party G → Vals, v = w.added a κ aim π + fun j => Pi.single .wideMask (u j)) ∧ Widens a.transcript.task no l l' ∧
        ∃ γ, Hides g w s C γ 0 l' ∧ ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt,
          fill C.t j (D.key j - vanishing C.t.committee j • C.t.boxKey l') (D.raw j + v' j) = C.E j - γ j) : Drew g w s a κ l l' v v' := by
  unfold Drew
  dsimp only
  rw [crowd_plain hk]
  exact h
theorem boxKey_after (t : Task G) : t.afterCommit.boxKey = t.boxKey := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
theorem cut_boxKey (l : List KeyState) (of : ℕ) : cut (2944, 1280) (boxKey l of) = boxKey l of := by
  unfold boxKey
  cases l[of]? with
  | none => exact map_zero (cutL _)
  | some k => exact cut_cut ..
theorem first_facts (firsts : Firsts) (hG : G.Ok) (W : Well w₀ g s ds) (ps : w₀.Passing s.takes w a κ I)
    (hn : w₀.committed.lookup I = none) : a.transcript.task.Ok ∧ (w.due a κ s).base.sid = some I ∧ (∃ n ∈ w.index a.transcript, n < G.maxRuns) ∧
      w.committed.countP (·.1.1.cap.1 = a.transcript.task.cap.1) < a.transcript.task.cap.2 := by
  have sane := ps.sane
  rw [hn, if_neg (by simp)] at sane
  have owes : w.Owes ds := by
    unfold World.Owes; rw [ps.grows.passed]
    exact W.owes.imp fun D y h => ⟨h.1, ps.grows.pays D h.2⟩
  obtain ⟨h1, -, h3, h4, -⟩ := firsts G w ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
  obtain ⟨y, hy, hr, pay⟩ := (h1 0).get (List.getElem?_concat_length ..)
  rw [owes.length, World.with, List.getElem?_concat_length] at hy
  obtain rfl := Option.some.inj hy
  exact ⟨pay.ok, hr, h3, h4⟩
theorem crowd_mem (W : Well w₀ g s ds) (hp : w.committed = w₀.committed) (v) :
    (w.due a κ s).crowd w.committed.length (w.of w.committed.length) v ∈ (w.with I v).crowds (ds ++ [w.due a κ s]) := by
  rw [crowds_with (hp ▸ W.owes.length)]; simp
theorem quiet_of {w₁ : World G} {C : Crowd G} (W : Well w₀ g s ds) {ds'} (R : Well w₁ g s ds') (mem : C ∈ w₁.crowds ds')
    (hn : C.no = ds.length) (j d) (tg : s.Tagged j d) : ¬ C.Under d := fun un => by
  obtain ⟨b, hb, -, nb, -⟩ := R.tidy.has_run (crowd_at mem) tg un
  obtain ⟨C', hC', -⟩ := W.tidy.runs b hb
  have := (List.getElem?_eq_some_iff.1 hC').1
  rw [crowds_length, nb, hn] at this
  exact lt_irrefl _ this
theorem hidesTest_new {C : Crowd G} {γ : Party G → OutputShares} {K σ : Vals} (fresh : ∀ k ≠ 0, ¬ s.Drawn C.no k)
    (quiet : ∀ j d, s.Tagged j d → ¬ C.Under d) (test : ∀ j ∈ C.t.testers, γ j .tagTest = vanishing (G.committee j) j • σ)
    (calm : ∀ e < 6, element σ e = 0) (coin : element σ C.coinAt = 0) : HidesTest s C γ K σ where
  test := test
  calm e he := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    exacts [calm _ (by decide), calm _ (by decide), calm _ (by decide), calm _ (by decide), coin]
  early _ := ⟨calm _ (by decide), calm _ (by decide)⟩
  key h := absurd h (fresh 3 (by decide))
  gap h := absurd h (fresh 4 (by decide))
  sent j d tg un := absurd un (quiet j d tg)
end MoulinHelped.Adaptive
