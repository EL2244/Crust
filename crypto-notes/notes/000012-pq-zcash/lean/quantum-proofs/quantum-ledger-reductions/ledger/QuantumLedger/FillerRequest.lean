import QuantumLedger.DummySearch
set_option linter.unusedSimpArgs false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}
/-- The request "fillers, w = v" on the notes zs. -/
def sweep (n : ℕ) (rest : P.Rest) (θ : P.K) (cap lmax : ℕ) (zs : List P.InR) (ow : ℕ → Ow W P.S) (rv : ℕ → P.K)
    (ent : ℕ → P.Ent) : P.Req :=
  ⟨n, 0, rest, θ, (zs.map (·.v)).sum, cap, lmax, fun i => zs[i]?, fun j => .fill (ow j) (rv j) (ent j)⟩
theorem sweep_ok {n rest θ cap lmax} {zs : List P.InR} {ow rv ent} (two : 2 ≤ n) (top : n ≤ 16)
    (fit : ∀ z ∈ zs, z.v < 2 ^ 51 ∧ z.a ≤ P.top ∧ z.j < 256) (few : zs.length ≤ n)
    (v : (zs.map (·.v)).sum < 2 ^ 51) (c : cap ≤ (zs.map (·.v)).sum) (lm : lmax < 2 ^ 56) :
    (sweep n rest θ cap lmax zs ow rv ent).Ok := by
  have s : ∑ i ∈ Finset.range n, zs[i]?.elim 0 (·.v) = (zs.map (·.v)).sum := by
    rw [← TapeTheorems.Ledger.sum_index]
    exact (Finset.sum_subset (Finset.range_mono few) fun i _ h => by rw [List.getElem?_eq_none (by simpa using h)]; rfl).symm
  refine ⟨two, top, c, v, lm, by simp [sweep], fun i _ z hz => fit z (List.mem_of_getElem? hz), fun _ _ => by simp [sweep, Out.v], ?_⟩
  · simp only [sweep, Req.vin, s, Out.v]; simp
/-- Off Dev, a live note is listed in no entry whose m is mined. -/
theorem live_unlisted {A : ℕ → P.Acct} {lg : Log P} {ch named} (nd : ¬ Dev A lg ch named) {o} (ho : o ∈ named)
    (lv : Live ch o) {b r} (hr : (b, r) ∈ lg) {x} (hx : x ∈ ch) (em : P.tid (r.sd (A b)) = P.tid x.f.sd) {j} (hj : j < r.n) :
    (r.plan (A b)).c j ≠ some o.cm := fun c => nd ⟨x, hx, _, hr, em.symm, by
  by_cases e : x.f.sd = r.sd (A b)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨o, ho, j, by rw [e]; exact hj, Or.inl ⟨c, Or.inr lv⟩⟩)))
  · exact Or.inl e⟩
/-- What Scan credits is a leaf of the chain, in range. -/
theorem scan_sound {A : P.Acct} {ch : List P.Mined} {z} (h : z ∈ A.scan ch) :
    z.v < 2 ^ 51 ∧ ∃ β, (A.op z).cm ∈ notes ch β := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  have := of_decide_eq_true (List.mem_filter.mp h).2
  exact ⟨this.1, _, mem_notes.mpr ⟨x, hx, rfl, List.mem_of_getElem? this.2⟩⟩
end BindingLedger.Par
