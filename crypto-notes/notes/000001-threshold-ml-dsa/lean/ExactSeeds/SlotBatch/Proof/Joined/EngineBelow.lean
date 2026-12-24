import ExactSeeds.SlotBatch.Proof.Joined.EngineTwin
/-! # The answers of the game with ideal batches to an offer, a go and a spoil -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)
open SlotRuns.Engine (front parties memory)
open ExactSeeds.Proof.Reduce (Draws)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : Ideal J h} {T : Tape G}

theorem under_draws {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q} {u : σ} {t : τ} {l : PMF (R c × σ)} (d : Draws (k c u) l) :
    under g k c (u, t) = l.map fun r => (r.1, r.2, t) := by
  unfold under; rw [d _ g t, lawWith_sample, PMF.map_comp]; rfl

theorem below_offer (y : G.Offer (rule J h)) (hk : x.1.known ≠ none) :
    lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.offer y)) (x, T, ()) =
      (unif G.Dg).map fun g => (.digest g, (x.1.offer g y, x.2), T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := (unif G.Dg).map fun g => (.digest g, x.1.offer g y, x.2)), PMF.map_comp]; · rfl
  simp only [front, if_neg hk]
  exact (Draws.sample _).map _

/-- The ideal game after batch `b` has gone on under the digest `g` with the wires `v`. -/
def gone (x : Ideal J h) (g : G.Dg) (b : ℕ) (B : Protocol.Batch Γ.N) (v : Held (rule J h)) : Ideal J h :=
  ({ x.1 with digest := update x.1.digest b (some g) }, { x.2 with
    batches := x.2.batches.set b { B with going := true }, count := x.2.count + B.req.attempts.length
    owner := fun y => if y ∈ Protocol.partsOf B.req .kept then some (b, (Protocol.partsOf B.req .kept).idxOf y) else x.2.owner y
    values := v })
theorem below_go {g : G.Dg} {y : G.Offer (rule J h)} {B : Protocol.Batch Γ.N} (hy : x.1.offers g = some y)
    (hB : x.2.batches[y.b]? = some B) (ok : B.going = false ∧ #B.req.prep = Γ.M ∧
      (∀ j ∈ B.req.prep, j ∉ C → (x.2.party j).joined y.b ≠ none) ∧ x.2.count + B.req.attempts.length ≤ cap ∧
      ∀ g k, 0 ≤ y.named g k ∧ y.named g k ≤ Γ.f * 1023) :
    lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.go g)) (x, T, ()) =
      (goLaw (rule J h) Γ.σ a.2 y.b B.req y.z y.named x.2.values).map fun v => (.plain .done, gone x g y.b B v, T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := (goLaw (rule J h) Γ.σ a.2 y.b B.req y.z y.named x.2.values).map
    fun v => (.plain .done, gone x g y.b B v)), PMF.map_comp]; · rfl
  simp only [front, hy, parties, memory, Protocol.host, hB, if_pos ok, bind_assoc, pure_bind]
  exact (draws_go _ _ _ _ _ _ _ _ s).bind fun v => Draws.pure _

/-- The ideal game after batch `b` is spoiled. -/
def spoilt (x : Ideal J h) (b : ℕ) (r : BatchReq Γ.N) : Ideal J h :=
  (x.1, { x.2 with batches := x.2.batches.set b ⟨r, true, true, false⟩ })
theorem below_spoil {b : ℕ} {r : BatchReq Γ.N} (hB : x.2.batches[b]? = some ⟨r, true, false, false⟩) :
    lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.plain (.spoil b))) (x, T, ()) =
      .pure (.plain (.spoils (x.2.values.spoils b)), spoilt x b r, T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := .pure (.plain (.spoils (x.2.values.spoils b)), spoilt x b r)), PMF.pure_map]
  simp only [front, parties, memory, Protocol.host, hB, trueValues, pure_bind, map_pure]
  exact Draws.pure _
end ExactSeeds.SlotBatch.Joined.Proof.Backs
