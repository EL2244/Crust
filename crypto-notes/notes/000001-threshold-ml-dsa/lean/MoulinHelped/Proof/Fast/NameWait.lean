import MoulinHelped.Proof.Blame.LateDoor
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
namespace Fast.Name
variable {G : Setup}

def Waiting (fr : Frame G) (j : Party G) (c : ℕ) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (m : CoordRuns G) (s : State G) : Prop :=
  c ∈ m.online ∧ (∃ a, s.runs[c]? = some a ∧ a.party = j ∧ ∀ y ∈ fr, y.2.1.past.length < a.transcript.past.length) ∧
    s.fast.waits.lookup c = some k
def Going (fr : Frame G) (j : Party G) (c : ℕ) (p : PostCommit G Unit) (x : Response G) (m : CoordRuns G) (s : State G) : Prop := match p with
  | .send _ k => (∃ b, x = .sent b) ∧ Waiting fr j c k m s
  | _ => x = .quiet
def Went (g : Oracles) (o : Party G → OutputShares) (fr : Frame G) (j : Party G) (new : Bool) (p : PostCommit G Unit) (c : ℕ) (x : Response G)
    (m : CoordRuns G) (s : State G) : Prop :=
  (new ∧ x = .quiet) ∨ (Framed o j fr m s ∧ Going fr j c (p.run g) x m s)
variable {g : Oracles} {o : Party G → OutputShares} {fr : Frame G} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}
  {j : Party G}

theorem Waiting.keep {K : ℕ → Prop} {c k} (h : s.Spares K s') (le : m.online ⊆ m'.online) (hK : K c) (h₀ : Waiting fr j c k m s) :
    Waiting fr j c k m' s' := by
  obtain ⟨hc, ⟨a, ha, h1, h2⟩, hw⟩ := h₀
  exact ⟨le hc, ⟨a, h.get hK ha, h1, h2⟩, (h.2.2 c (List.getElem?_eq_some_iff.1 ha).1 hK).trans hw⟩
theorem Waiting.other {c k c₀} {a₀ : OnlineRun G} (h : s.Spares (· ≠ c₀) s') (le : m.online ⊆ m'.online) (ha : s.runs[c₀]? = some a₀)
    (hj : a₀.party ≠ j) (h₀ : Waiting fr j c k m s) : Waiting fr j c k m' s' := by
  refine h₀.keep h le fun e => ?_
  obtain ⟨-, ⟨a, ha', h1, -⟩, -⟩ := h₀
  rw [e, ha] at ha'; cases ha'; exact hj h1
theorem Going.other {c p x c₀} {a₀ : OnlineRun G} (h : s.Spares (· ≠ c₀) s') (le : m.online ⊆ m'.online) (ha : s.runs[c₀]? = some a₀)
    (hj : a₀.party ≠ j) (h₀ : Going fr j c p x m s) : Going fr j c p x m' s' := by
  cases p with
  | send f k => exact ⟨h₀.1, h₀.2.other h le ha hj⟩
  | _ => exact h₀
theorem Went.other {new p c x c₀} {a₀ : OnlineRun G} (h : s.Spares (· ≠ c₀) s') (le : m.online ⊆ m'.online) (ha : s.runs[c₀]? = some a₀)
    (hj : a₀.party ≠ j) (h₀ : Went g o fr j new p c x m s) : Went g o fr j new p c x m' s' :=
  h₀.imp_right fun ⟨hF, hg⟩ => ⟨hF.other h le ha hj, hg.other h le ha hj⟩
theorem Going.free {c p x} (h₀ : Going fr j c p x m z.2.1) (hf : Free (strict G g) m z z') (le : m.Le m') : Going fr j c p x m' z'.2.1 := by
  cases p with
  | send f k => exact ⟨h₀.1, h₀.2.keep (spares_free hf) le.2.1 h₀.2.1⟩
  | _ => exact h₀
theorem Went.free {new p c x} (h₀ : Went g o fr j new p c x m z.2.1) (hf : Free (strict G g) m z z') (le : m.Le m') :
    Went g o fr j new p c x m' z'.2.1 :=
  h₀.imp_right fun ⟨hF, hg⟩ => ⟨hF.keep (spares_free hf) le.2.1 fun _ _ h => h, hg.free hf le⟩
theorem Going.quiet {c p x} (h : Going fr j c p x m s) (hp : ∀ f k, p ≠ .send f k) : x = .quiet := by
  cases p with
  | send f k => exact absurd rfl (hp f k)
  | _ => exact h
theorem Pool.Covers.of_left {p q : ReadyBatch} (h : p.Covers q) (ts : List ℕ) : (p.left ts).Covers q := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun τ hτ => ?_⟩
  simp only [ReadyBatch.left] at hτ ⊢
  split_ifs at hτ ⊢
  · exact absurd rfl hτ
  · exact h.2.2.2 τ hτ

theorem brief_went {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) (ha : s.runs[c]? = some a) (hj : a.party = j)
    (hl : ∀ y ∈ fr, y.2.1.past.length < a.transcript.past.length) (hc : c ∈ m.online) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, Going fr j c (p.run g) u.1 m u.2 := by
  induction p generalizing s a with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle, ha, Option.elim] at hu
    simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
    exact ih (z.at g) (by rw [(served_spec a z _).1]; exact ha) hj hl u hu
  | send f k =>
    intro u hu
    rw [State.fastSettle, ha, Option.elim, fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨e1, -, -, e4⟩ := padded_keeps a f x s r hr
    have lt : c < r.2.runs.length := by rw [e1]; exact (List.getElem?_eq_some_iff.1 ha).1
    exact ⟨⟨_, rfl⟩, hc, ⟨_, List.getElem?_set_self lt, hj, hl⟩, by simp [List.lookup]⟩
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (.done b) s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; rfl
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x .fail s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; rfl

end Fast.Name
end MoulinHelped
