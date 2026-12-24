import KeyMoves.Proof.RowsOfCells
import KeyMoves.Proof.LeadFrames

/-! # A true run stays true when the course goes on -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s : State T} {tr tr' : List (State T)}
  {p q n : ℕ} {r : Run T} {K old new : Com T} {sh : Sheet T} {low : T.A → Cell T} {M : T.A → T.A → Cell T}

/-- An honest hash is listed only after its cell was bound. -/
theorem Trace.listed_bound (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h5 : 5 ≤ r.step) :
    ∀ y ∈ r.seals, ∀ z ∈ y.2, ∀ salt, z.2 = .honest salt → salt ∈ st.bound.map Prod.fst := by
  obtain ⟨s₀, x, s₁, pre, r₀, r₁, i, -, next, run, lo, hi⟩ := h.crossed a (i := 4) (by omega)
  cases next <;> dsimp only at hi <;> try omega
  rename_i sent _ _
  rw [(h.grows ⟨s₁, i.new, run⟩ a h5).five le_rfl]
  exact fun y hy z hz salt e => ((h.before i.old).bound.map _).subset (sent y hy z hz salt e)
/-- Each role of a run that has passed had taken its deal by then. -/
theorem Trace.dealt_early (hH : Injective D.H) (h : Trace D C k tr') (sub : tr <:+ tr') (a : Was tr p n r) (e : r.Rows old new) (h8 : 8 ≤ r.step) {l r'}
    (b : Dealt tr' r.rid l r') : ∃ r₀, Dealt tr r.rid l r₀ ∧ r'.mask = r₀.mask ∧ r'.row = r₀.row := by
  have h₀ := h.suffix sub (by obtain ⟨s, hs, -⟩ := a; exact List.ne_nil_of_mem hs)
  obtain ⟨-, -, who, hw, -⟩ := h₀.passed hH a e h8
  obtain ⟨q, m, w, s4, rid, rfl⟩ := id b
  have a' := a.within sub.subset
  obtain ⟨t, -, -, me, -⟩ := (h.fine w).task (by omega)
  obtain ⟨w₀, me₀, s7, rid₀, -⟩ := hw r'.me (by rwa [Run.cast, ← h.same_sets hH w a' (by omega) (by omega) rid])
    (by have := (h.fine w).good; rwa [Run.Good, (h.same_rid hH w a' (by omega) (by omega) rid).1] at this)
  have d : Dealt tr r.rid r'.me _ := ⟨_, _, w₀, by omega, rid₀, me₀⟩
  obtain ⟨x, -, y⟩ := h.dealt_same hH (d.within sub.subset) b
  exact ⟨_, d, x, y⟩
theorem TrueRun.later (hH : Injective D.H) (h : Trace D C k tr') (sub : tr <:+ tr') (a : Was tr p n r) (e : r.Rows old new) (h8 : 8 ≤ r.step)
    (z : TrueRun D tr r old new low M) : TrueRun D tr' r old new low M := by
  refine { z with mask := fun i r' b => ?_, row := fun j r' b => ?_, cells := fun sh seals s hs j u salt c meets => ?_ }
  · obtain ⟨r₀, d, x, -⟩ := h.dealt_early hH sub a e h8 b; rw [x]; exact z.mask i r₀ d
  · obtain ⟨r₀, d, -, x⟩ := h.dealt_early hH sub a e h8 b; rw [x]; exact z.row j r₀ d
  rcases tr with _ | ⟨st, tr⟩
  · obtain ⟨s, hs, -⟩ := a; cases hs
  rcases tr' with _ | ⟨st', tr'⟩
  · cases hs
  refine z.cells sh seals st (.head _) j u salt c ?_
  simp only [Sheet.meets, decide_eq_true_eq] at meets ⊢
  obtain ⟨y, hy, m⟩ := meets
  refine ⟨y, hy, m.imp_left fun ⟨e₁, e₂⟩ => ⟨e₁, ?_⟩⟩
  obtain ⟨l, e₃, e₄⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨⟨_, c'⟩, hc, rfl⟩ := List.mem_map.1 ((h.suffix sub (by simp)).listed_bound a (by omega) _ (seals ▸ mem_of_lookup e₃) _ (mem_of_lookup e₄) salt e₁)
  rwa [h.bound_one hH ((h.before hs).bound.subset e₂) ((h.before (sub.subset (.head _))).bound.subset hc)]
theorem TrueSheet.later (hH : Injective D.H) (h : Trace D C k tr') (sub : tr <:+ tr') (z : TrueSheet D tr K sh q n r low M) :
    TrueSheet D tr' K sh q n r low M :=
  { z with was := z.was.within sub.subset, good := z.good.later hH h sub z.was z.rows (by have := z.step; omega) }
/-- A sharing under the name of a sheet has a row and this sheet. -/
theorem Trace.sheet_row (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {x} (e : (s.place p).rows.lookup (D.H (.sheet sh)) = some x) :
    ∃ v row, x = ⟨v, some (row, sh)⟩ := by
  obtain ⟨_, _, G, -, -, -, ⟨-, -, b, -, e', -⟩ | ⟨row, sh', e', -⟩⟩ := h.rows_stored hH hs (mem_of_lookup e)
  · cases hH e'
  · obtain ⟨a, rfl⟩ := Prod.mk.inj e'
    cases hH a; exact ⟨_, _, rfl⟩

end KeyMoves
