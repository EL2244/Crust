import ExactSeeds.Proof.BatchGoLaw
import ExactSeeds.Proof.BatchPass
/-! # The steps in which a batch begins and goes on -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {pk : Online.Key} {s : Pair}
  {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)} {t : Late Δ}

theorem tied_begin (law : BatchLaw) (hG : G.Sound) (h : Inv pk.1.2 t) {b : ℕ} {r : BatchReq Γ.N} (hr : t.d.reqs[b]? = some r)
    (p : Δ.Pieces) (new : t.d.note b = none) (old : ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ b → t.d.gone x.1) :
    Tied pk.1.2 g t (fun v => (circuits W Γ Δ C cap pk s).start b r (t.store v) >>= fun st =>
        opening (circuits W Γ Δ C cap pk s) t.d st ⟨pk.1.2, b, r, p, fun _ => none, .blank⟩)
      ((served W Γ Δ C cap pk s).start b r (t.os, t.st) >>= fun st =>
        opening (served W Γ Δ C cap pk s) t.d st ⟨pk.1.2, b, r, p, fun _ => none, .blank⟩) := fun F F' hF e => by
  let z : Note Δ := ⟨pk.1.2, b, r, p, fun _ => none, .blank⟩
  let s₀ := z.start (heldParts t.st.values r)
  let next (o : Opened) : Late Δ := { t with
    d := { t.d with note := update t.d.note b (some { z with seen := o.upTo z.Has }) }, os := update t.os b (some o) }
  have hb : ¬ t.d.gone b := fun c => h.gone b c new
  have lt : b < t.d.reqs.length := (List.getElem?_eq_some_iff.1 hr).1
  have none' : t.coord b = none := by simp [Late.coord, new]
  have inv (o) (ho : o ∈ (openings G r).support) : Inv pk.1.2 (next o) := by
    refine ⟨h.reqs, fun i x c => ?_, fun i c => ?_, h.tops⟩
    · by_cases c' : i = b
      · subst c'
        obtain rfl : { z with seen := o.upTo z.Has } = x := by simpa [next] using c
        exact ⟨rfl, rfl, hr, old, o, update_self .., ho, rfl, nofun, fun c => (c rfl).elim⟩
      · have n := h.note i x (by simpa [next, update_of_ne c'] using c)
        obtain ⟨o', a, m⟩ := n.opened
        exact ⟨n.A, n.index, n.req, n.carried, o', (update_of_ne c' ..).trans a, m⟩
    · have : i ≠ b := fun e => hb (e ▸ c)
      simpa [next, update_of_ne this] using h.gone i c
  have first (o) (φ : Hid Δ → ℝ≥0∞) : mean (next o).hid φ = mean (after s₀ o) fun y => mean (Δ.rest r) fun κ =>
      mean t.hid fun v => φ (update v b (some (y.2, κ))) := by
    have c : (next o).coord b = some (hiddenLaw z t.st.values o) := by simp [Late.coord, next, hb]; rfl
    rw [Late.hid, mean_redo_first lt c, hiddenLaw, mean_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [mean_map]
    refine congrArg _ (funext fun κ => ?_)
    rw [Late.hid, mean_redo_update none']
    refine congrArg (mean · φ) (redo_congr _ fun i _ => ?_)
    by_cases c' : i = b
    · rw [c', update_self, none']
    · simp only [Late.coord, next, update_of_ne c']
  trans mean (draw G r) fun ξ => mean (Δ.rest r) fun κ => mean t.hid fun v =>
    F ((.inr ((openedBy s₀ ξ).upTo z.Has), (next (openedBy s₀ ξ)).d, t.store (update v b (some (ξ, κ)))), e)
  · simp only [circuits, bind_assoc, pure_bind, mean_lawWith_sample_seq, opening, mean_lawWith_pure]
    rw [mean_comm]
    refine congrArg _ (funext fun ξ => (mean_comm ..).trans (congrArg _ (funext fun κ => congrArg _ (funext fun v => ?_))))
    have : (z.run (heldParts t.st.values r) ξ κ).opened.upTo z.Has = (openedBy s₀ ξ).upTo z.Has :=
      upTo_eq hG fun F c => (c rfl).elim
    simp only [Late.store, lifted, update_self, Option.elim_some]
    exact congrArg (fun o => F ((.inr o, { t.d with note := update t.d.note b (some { z with seen := o }) }, _), e)) this
  · refine (mean_after law hG s₀ fun o _ ξ => mean (Δ.rest r) fun κ => mean t.hid fun v =>
      F ((.inr (o.upTo z.Has), (next o).d, t.store (update v b (some (ξ, κ)))), e)).trans ?_
    simp only [served, below, simulator, serve_map, serve_sample, Functor.map_map, bind_map_left, mean_lawWith_sample_seq,
      opening, mean_lawWith_pure, update_self, Option.getD_some]
    exact mean_congr _ fun o ho => (first o fun v => F ((.inr (o.upTo z.Has), (next o).d, t.store v), e)).symm.trans
      (hF _ (next o) e (inv o ho))

/-- The state in which batch `b` has gone on. -/
def went {τ : Type} (st : State Γ.N τ) (b : ℕ) (B : Protocol.Batch Γ.N) (y : τ) : State Γ.N τ := { st with
  batches := st.batches.set b { B with going := true }, count := st.count + B.req.attempts.length
  owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x, values := y }
/-- The test for a batch to go on. -/
def Ready (C : Finset (Fin Γ.N)) (cap : ℕ) {τ : Type} (st : State Γ.N τ) (b : ℕ) (B : Protocol.Batch Γ.N) (named : ℕ → Vec 6 ℤ) :
    Prop := B.going = false ∧ #B.req.prep = Γ.M ∧ (∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) ∧
  st.count + B.req.attempts.length ≤ cap ∧ ∀ g k, 0 ≤ named g k ∧ named g k ≤ Γ.f * 1023
theorem host_go {ρ : Rule} {τ : Type} (v : Values W.Q W.R Γ.N ρ τ) {st : State Γ.N τ} {b : ℕ} {B : Protocol.Batch Γ.N}
    (h : st.batches[b]? = some B) (z named) : host Γ ρ C cap (fun y => call (R := W.R) y) W.hash pk v (.inr (.go b z named)) st =
      if Ready C cap st b B named then v.go b B.req z named st.values >>= fun y => pure (.done, went st b B y)
      else pure (.refused, st) := by
  simp only [host, h]
  exact if_congr Iff.rfl rfl rfl
theorem heldParts_put {b i : ℕ} {r r' : BatchReq Γ.N} (old : ∀ k, ∀ x ∈ partsOf r' k, x.1 ≠ i → x.1 ≠ b) (h : Held Δ.rule)
    (A k f named g ω ζ) : carried i r' (heldParts (put G.slots A h b r k f named g ω ζ) r') = carried i r' (heldParts h r') := by
  funext a t
  refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
  have m : r'.attempts.getD a default ∈ r'.attempts := by
    rw [List.getD_eq_getElem _ _ c.1]; exact List.getElem_mem _
  have := c.2
  unfold heldParts join put here
  dsimp only
  split_ifs at this ⊢ with c₁ c₂ c₃
  exacts [(old .kept _ (List.mem_map_of_mem m) this c₂).elim, rfl, (old .fresh _ (List.mem_map_of_mem m) this c₃).elim, rfl]

/-- What follows once a batch has gone on. -/
def closing {σ : Type} (back : Back Δ W.R W.R σ) (d : Desk Δ) (b : ℕ) (spoil : Bool) (s : σ) : W.Prog (Shown Δ × Desk Δ × σ) :=
  if spoil then passing back { d with gone := update d.gone b true } s (.spoil b)
  else pure (.inl .done, { d with gone := update d.gone b true }, s)
theorem going_circuits (d : Desk Δ) {st : State Γ.N (Store Δ)} {z : Note Δ} {B : Protocol.Batch Γ.N}
    (hB : st.batches[z.b]? = some B) (spoil : Bool) : going (circuits W Γ Δ C cap pk s) d st z spoil =
      if Ready C cap st z.b B (Δ.known z.pieces).named then
        (circuitValues Δ pk.1.2 s).go z.b B.req (z, z.seen) (Δ.known z.pieces).named st.values >>= fun y =>
          closing (circuits W Γ Δ C cap pk s) d z.b spoil (went st z.b B y) else pure (.inl .refused, d, st) := by
  refine (congrArg (· >>= _) (host_go (pk := pk) (circuitValues Δ pk.1.2 s) hB (z, z.seen) _)).trans ?_
  rw [apply_ite (· >>= _), bind_assoc]
  exact if_congr Iff.rfl (congrArg _ (funext fun y => if_pos rfl)) (if_neg nofun)
theorem going_served (d : Desk Δ) (os) {st : State Γ.N (Held Δ.rule)} {z : Note Δ} {B : Protocol.Batch Γ.N}
    (hB : st.batches[z.b]? = some B) (spoil : Bool) : going (served W Γ Δ C cap pk s) d (os, st) z spoil =
      if Ready C cap st z.b B (Δ.known z.pieces).named then
        (trueValues Γ.N Δ.rule G.slots pk.1.2 s).go z.b B.req (z, (os z.b).getD .blank) (Δ.known z.pieces).named st.values >>=
          fun y => closing (served W Γ Δ C cap pk s) d z.b spoil (os, went st z.b B y) else pure (.inl .refused, d, os, st) := by
  refine (congrArg (· >>= _) (served_go W Γ Δ C cap pk s z.b (z, z.seen) _ os st)).trans ?_
  rw [bind_map_left]
  refine (congrArg (· >>= _) (host_go (pk := pk) (trueValues Γ.N Δ.rule G.slots pk.1.2 s) hB (z, (os z.b).getD .blank) _)).trans ?_
  rw [apply_ite (· >>= _), bind_assoc]
  exact if_congr Iff.rfl (congrArg _ (funext fun y => if_pos rfl)) (if_neg nofun)
end ExactSeeds.Proof.Batch
