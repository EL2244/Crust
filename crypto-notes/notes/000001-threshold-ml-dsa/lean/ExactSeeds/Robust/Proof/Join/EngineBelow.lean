import ExactSeeds.Robust.Proof.Join.Rel
import ExactSeeds.SlotBatch.Proof.Joined.EngineGone
import ExactSeeds.SlotBatch.Proof.Joined.TidySafe
/-! # The answers of the game with ideal batches to an offer, a go and a spoil -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof (Safe)
open SlotBatch.Joined.Proof.Backs (Twin coupled_support under_draws goLaw draws_go)
open Engine (front parties memory)
open ExactSeeds.Proof.Reduce (Draws)

/-- One program under two hosts that stay side by side on the calls that it can make. -/
theorem twin_serves {Q Q' α σ σ' τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q') → τ → PMF (R' x × τ)} {P : Q → Prop}
    {k : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)} {k' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {Inv : σ → σ' → τ → Prop}
    (hk : ∀ x s s' t, P x → Inv s s' t → Twin g (fun a b t => a.1 = b.1 ∧ Inv a.2 b.2 t) (k x s) (k' x s') t)
    {q : Prog Q R α} (hq : Safe P (fun _ => True) q) {s : σ} {s' : σ'} {t : τ} (hs : Inv s s' t) :
    Twin g (fun a b t => a.1 = b.1 ∧ Inv a.2 b.2 t) (q.serve k s) (q.serve k' s') t := by
  induction q using Prog.induction_do generalizing s s' t with
  | hp a => exact .pure ⟨rfl, hs⟩
  | hs β l f ih =>
    rw [serve_seq, serve_seq, serve_sample, serve_sample]
    have one : Twin g (fun a b u => (a = b ∧ u = t) ∧ a ∈ l.support) (sample l) (sample l) t :=
      coupled_support (Twin.sample (g := g) l (Rel := fun a b u => a = b ∧ u = t) fun _ => ⟨rfl, rfl⟩) fun a ha => by
        rwa [(Draws.sample l).law] at ha
    refine Twin.bind (Rel := fun a b u => a.1 = b.1 ∧ a.1 ∈ l.support ∧ Inv a.2 b.2 u) (.map (one.mono ?_)) ?_
    · rintro a _ _ ⟨⟨rfl, rfl⟩, m⟩; exact ⟨rfl, m, hs⟩
    · rintro ⟨a, s₁⟩ ⟨b, s₂⟩ u ⟨rfl, m, i⟩
      exact ih a (hq a m) i
  | hc x f ih =>
    rw [serve_seq, serve_seq, serve_call, serve_call]
    refine (hk x s s' t hq.1 hs).bind ?_
    rintro ⟨a, s₁⟩ ⟨b, s₂⟩ u ⟨rfl, i⟩
    exact ih a (hq.2 a) i

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : Ideal J h} {T : Tape G}

theorem below_offer (y : G.Offer (rule J h)) (hk : x.1.known ≠ none) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.offer y)) (x, T, ()) =
      (unif G.Dg).map fun g => (.digest g, (x.1.offer g y, x.2), T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := (unif G.Dg).map fun g => (.digest g, x.1.offer g y, x.2)), PMF.map_comp]; · rfl
  simp only [front, if_neg hk]
  exact (Draws.sample _).map _

/-- The ideal game after batch `b` has gone on under the digest `g` with the wires `v`. -/
def gone (x : Ideal J h) (g : G.Dg) (b : ℕ) (B : Protocol.Batch Γ.N) (v : Held (rule J h)) : Ideal J h :=
  ({ x.1 with digest := update x.1.digest b (some g) }, { x.2.1 with
    batches := x.2.1.batches.set b { B with going := true }, count := x.2.1.count + B.req.attempts.length
    owner := fun y => if y ∈ Protocol.partsOf B.req .kept then some (b, (Protocol.partsOf B.req .kept).idxOf y) else x.2.1.owner y
    values := v }, x.2.2)
theorem below_go {g : G.Dg} {y : G.Offer (rule J h)} {B : Protocol.Batch Γ.N} (hy : x.1.offers g = some y)
    (hB : x.2.1.batches[y.b]? = some B) (ok : B.going = false ∧ 2 * Γ.f + 1 ≤ #B.req.prep ∧
      (∀ j ∈ B.req.prep, j ∉ G.corrupt → (x.2.1.party j).joined y.b ≠ none) ∧ x.2.1.count + B.req.attempts.length ≤ cap ∧
      ∀ g k, 0 ≤ y.named g k ∧ y.named g k ≤ Γ.f * 1023) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.go g)) (x, T, ()) =
      (goLaw (rule J h) Γ.σ a.2 y.b B.req y.z y.named x.2.1.values).map fun v => (.plain .done, gone x g y.b B v, T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := (goLaw (rule J h) Γ.σ a.2 y.b B.req y.z y.named x.2.1.values).map
    fun v => (.plain .done, gone x g y.b B v)), PMF.map_comp]; · rfl
  simp only [front, hy, parties, memory, Robust.host, hB, if_pos ok, bind_assoc, pure_bind, map_bind, map_pure]
  exact (draws_go _ _ _ _ _ _ _ _ s).bind fun v => Draws.pure _

/-- The ideal game after batch `b` is spoiled. -/
def spoilt (x : Ideal J h) (b : ℕ) (r : BatchReq Γ.N) : Ideal J h :=
  (x.1, { x.2.1 with batches := x.2.1.batches.set b ⟨r, true, true, false⟩ }, x.2.2)
theorem below_spoil {b : ℕ} {r : BatchReq Γ.N} (hB : x.2.1.batches[b]? = some ⟨r, true, false, false⟩) :
    lawWith (below J h H E cap a s hid) (ask J h (.plain H E) (.plain (.spoil b))) (x, T, ()) =
      .pure (.plain (.spoils (x.2.1.values.spoils b)), spoilt x b r, T, ()) := by
  unfold ask below
  rw [lawWith_call, under_draws (l := .pure (.plain (.spoils (x.2.1.values.spoils b)), spoilt x b r)), PMF.pure_map]
  simp only [front, parties, memory, Robust.host, hB, trueValues, pure_bind, map_pure]
  exact Draws.pure _
end ExactSeeds.Robust.Join.Proof.Backs
