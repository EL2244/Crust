import Common.Laws
import ExactSeeds.Joined.Statement.Keys
/-! # What counts as signed, as given, as an attempt and as a win under many keys -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Moves
open Classical Finset Function Common Setup Suite
open Shares (Engine)
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H)

/-- A message is signed only under a request on it that names the full number of approvers, and that each honest party of its set has run. -/
theorem signed_by_all (st : J.State) (m) (h : st.Signed C m) : ∃ r : G.Named, r.msg = m ∧ #r.S = Γ.approvers ∧
    ∀ j ∈ (if Γ.fixed then r.S else r.O), j ∉ C → ∃ x, st.Ran j r x :=
  let ⟨r, a, _, b, c, _⟩ := h; ⟨r, a, b, fun j x y => c j (mem_sdiff.2 ⟨x, y⟩)⟩
/-- A batch that one party alone has started counts no attempt if a second honest party prepares it. -/
theorem lone_start (st : J.State) (i : G.H) (h : ∀ j ≠ i, (st.party j).books = []) (two : ∀ y, ∃ j ∈ J.preparers y \ C, j ≠ i) : st.attempts C = 0 := by
  refine sum_eq_zero fun x _ => ?_
  cases J.order x with
  | none => rfl
  | some y =>
    obtain ⟨j, a, b⟩ := two y
    exact if_neg fun e => by simpa [h j b] using e j a
/-- **The win.** One honest holder of the key suffices, the cap may be reached, the ordinary game reads the forged message alone and the strong game the forged pair alone. -/
theorem wins (cap strong m) (kid : S.Kid) (st msg σ i) (hi : i ∉ C) (k : m.keys i kid ≠ none)
    (v : accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) msg σ = pure True) (c : st.attempts C ≤ cap)
    (new : if strong then ¬ st.GivenOn H C kid.pk (fun i => (m.keys i kid).getD 0) msg σ else ¬ st.Signed C msg) : Wins H C cap strong m kid st msg σ :=
  ⟨⟨i, hi, k⟩, v, c, new⟩
/-- A given signature has the commitment hash of one of the run's challenges. -/
theorem given_hash (pk key) (st : J.State) (m σ) (h : st.GivenOn H C pk key m σ) : ∃ i ∉ C, ∃ u ∈ (st.party i).mind.runs, ∃ c b,
    Protocol.challenges Γ (LowerBounds.Exact.fixedHash H) pk u.req u.view = pure c ∧ σ.ct = (c b).1 :=
  let ⟨i, a, u, b, c, n, _, _, e, _, _, f⟩ := h; ⟨i, a, u, b, c, n, e, f ▸ rfl⟩
/-- A party shows what it sends in a run, and in a batch that it has joined each message that the engine forms on a reply, unless it stops. -/
theorem messages {ρ} (m) (a s streams) (st : J.State) (i b e B) (j : (st.party i).mind.joined b = some true) (k : (st.party i).books[b]? = some B) :
    Setup.Answer.of J (ρ := ρ) (.sent m) = .sent m ∧
    Setup.host H C a s streams (.inr (.round i b e)) st = Setup.engine (.reply (J.holder i) B.run e ()) >>= fun y =>
      if y matches .stop then ends H C a s st i b B none else pure (.batch y, st) := by
  refine ⟨rfl, ?_⟩
  simp only [Setup.host, if_pos j, k, Option.elim_some]
  congr! with y
  cases y <;> simp
variable {Q τ : Type} {R : Q → Type} (engine : (c : S.E.Call) → Prog Q R (SeedEngine.Setting.Call.Ans S.E c))
  (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ))
/-- An ask under a key that is taken shows its answer, and each run of key generation that the engine starts is kept. -/
theorem answers (m : S.Memory) (w kid x i y) : (m.Takes C kid x → Prod.fst <$> Suite.host engine C below (.inr (.under kid x)) (m, w) =
      (fun y => some y.1) <$> below kid (fun i => (m.keys i kid).getD 0) x w) ∧
    Leaves (fun r => r.1 matches .refused ∨ (r.2.1.runs i).length = (m.runs i).length + 1) (Suite.host engine C below (.inr (.start i y)) (m, w)) := by
  constructor
  · intro h
    simp only [Suite.host, if_pos h, Functor.map_map]
  · simp only [Suite.host]
    induction engine (.start (S.holder i) y ()) with
    | ret o => cases o; exacts [.inl rfl, .inr (by simp)]
    | draw _ _ ih | ask _ _ ih => exact ih
end ExactSeeds.Joined.Witness.Moves
