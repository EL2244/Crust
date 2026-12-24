import Ml87.Nilas.Proof.UHandsCommit
import Ml87.Nilas.Proof.Steps.LateAnswer
-- A copy of `Nilas.Proof.UHandsPads` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: tools for the moves of run `u` that read pads -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α : Type}
  {n u : ℕ} {dL dR : Desk P I U} {tL tR : Signers P} {rL rR : Run I.PK P.b} {g : Table P I}

/-- Each written cell is known. -/
def CellsKnown (b : Box P U) : Prop := ∀ x n dg pd, b.cells (x, n) = some (dg, pd) → ⟨x, dg, pd⟩ ∈ b.known
theorem follows_pure {ρ : Type} {y y' : ρ × Desk P I U × Signers P} (e : y.1 = y'.1)
    (h : y.2.1.flag = .lost ∨ Good n y'.2 ∨ Same n u γ y.2.1 y'.2.1 y.2.2 y'.2.2) : Follows n u γ (.pure y) (.pure y') := by
  have := follows_map (γ := γ) (n := n) (u := u) (q := PMF.pure ()) (fL := fun _ => y) (fR := fun _ => y') fun _ _ => ⟨e, h⟩
  rwa [PMF.pure_map, PMF.pure_map] at this
theorem Follows.bind {ρ β : Type} (q : PMF β) {f f' : β → PMF (ρ × Desk P I U × Signers P)}
    (h : ∀ y ∈ q.support, Follows n u γ (f y) (f' y)) : Follows n u γ (q.bind f) (q.bind f') := fun F F' z k o H => by
  rw [avg_bind, avg_bind]; exact avg_le_avg fun y hy => h y hy F F' z k o H
/-- The two records of run `u`. -/
theorem Same.pair (R : Same n u γ dL dR tL tR) (hL : dL.s.2.runs u = some rL) : ∃ rR, dR.s.2.runs u = some rR ∧ wipe rR = wipe rL ∧
    dR.s = (dL.s.1, { dL.s.2 with runs := update dL.s.2.runs u (some rR) }) ∧ rL.p ∉ dL.s.2.corrupt ∧ dR.InGroup u ∧
    ∃ q ∈ groups n, dR.grp = some q := by
  have e := R.runU
  rw [hL] at e
  obtain ⟨rR, hR, w⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k1, k2, k3, k4⟩ := R.state
  obtain ⟨q, hq⟩ : ∃ q, dL.grp = some q := Option.ne_none_iff_exists'.1 fun c => by rw [R.early c] at hL; cases hL
  obtain ⟨gm, r, hr, eq⟩ := R.group q hq
  obtain rfl := Option.some.inj (hL.symm.trans hr)
  refine ⟨rR, hR, w, Prod.ext R.held.symm (state_ext k1.symm k2.symm (funext fun ℓ => ?_) k3.symm k4.symm), (R.alive _ hL).2,
    ⟨rR, hR, ?_⟩, q, gm, R.grp ▸ hq⟩
  · by_cases c : ℓ = u
    · subst c; exact hR.trans (update_self ℓ (some rR) dL.s.2.runs).symm
    · exact (R.runs ℓ c).symm.trans (update_of_ne c ..).symm
  · rw [← R.grp, hq, eq, show rR.p = rL.p from (congrArg Run.p w :), show rR.L = rL.L from (congrArg Run.L w :),
      show rR.i = rL.i from (congrArg Run.i w :)]
theorem leftAt_code (J : Set (Handle P U)) (p : Code I.PK P.b α) (b : Box P U) :
    leftAt g J (p.via (routeOwn P I U)) b = left g u (p.via (routeOwn P I U)) b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun x => ih x b)
  | ask x k ih =>
    refine (leftAt_bind g J (routeOwn P I U x) _ b).trans (Eq.trans ?_ (left_bind g u (routeOwn P I U x) _ b).symm)
    rw [show leftAt g J (routeOwn P I U x) b = left g u (routeOwn P I U x) b by cases x <;> rfl]
    exact congrArg _ (funext fun y => ih y.1 y.2)
/-- A step that reads no secret leaves one box on both records. -/
theorem left_both {β : Type} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b β)} {m : Except Abort β → Except Abort β}
    (hf : ∀ r, f (wipe r) = (fun x => (m x.1, wipe x.2)) <$> f r) (nd : ∀ r, NoDraw (f r)) (w : wipe rR = wipe rL) (b : Box P U) :
    ∃ L, left g u ((f rL).via (routeOwn P I U)) b = .pure (eval (seen g b.cells) (f rL), { b with lost := L }) ∧
      left g u ((f rR).via (routeOwn P I U)) b = .pure (eval (seen g b.cells) (f rR), { b with lost := L }) ∧
      (¬ L → ¬ b.lost ∧ ∀ z ∈ asked (seen g b.cells) (f rL), Clean g b z) := by
  obtain ⟨L, e, c⟩ := left_eval g u (nd rL) b
  obtain ⟨L', e', -⟩ := left_eval g u (nd rR) b
  have k := congrArg (fun r => left g u ((f r).via (routeOwn P I U)) b) w
  simp only [hf, Hop.via_map, left_map, e, e', PMF.pure_map] at k
  have := (PMF.mem_support_pure_iff ..).1 (k ▸ (PMF.mem_support_pure_iff ..).2 rfl :)
  exact ⟨L, e, e'.trans (congrArg (fun z => PMF.pure (_, z)) (congrArg Prod.snd this)), c⟩
theorem twins_put {G : State P I} {r r' : Run I.PK P.b} (w : wipe r' = wipe r) (log log')
    (h : Twins { G with runs := update G.runs u (some r'), log := log' }) : Twins { G with runs := update G.runs u (some r), log := log } := by
  have pick {ℓ q} (e : update G.runs u (some r') ℓ = some q) :
      ∃ q', update G.runs u (some r) ℓ = some q' ∧ q'.h = q.h ∧ q'.L = q.L ∧ q'.opened = q.opened := by
    by_cases c : ℓ = u
    · subst c; obtain rfl := put_some e
      exact ⟨r, update_self .., (congrArg Run.h w).symm, (congrArg Run.L w).symm, (congrArg Run.opened w).symm⟩
    · exact ⟨q, by rwa [update_of_ne c] at e ⊢, rfl, rfl, rfl⟩
  obtain ⟨ℓ, ℓ', q₁, q₂, e₁, e₂, c⟩ := h
  obtain ⟨p₁, f₁, a₁, b₁, c₁⟩ := pick e₁
  obtain ⟨p₂, f₂, a₂, b₂, c₂⟩ := pick e₂
  exact ⟨ℓ, ℓ', p₁, p₂, f₁, f₂, by rwa [a₁, a₂, b₁, b₂, c₁, c₂]⟩
theorem made_put (h : Made dL) (hL : dL.s.2.runs u = some rL) {d : Desk P I U} {r : Run I.PK P.b} (l : rL.Later r)
    (sr : d.s.2.runs = update dL.s.2.runs u (some r)) (grp : d.grp = dL.grp)
    (made : ∀ k v, d.b.made k = some v → dL.b.made k = some v) (known : ∀ e ∈ dL.b.known, e ∈ d.b.known) : Made d := by
  intro k x dg body p f m
  refine (h k x dg body p f (made k _ m)).imp (fun ⟨q, hq, ⟨q', hq', gq⟩, lab⟩ => ?_) fun ⟨w, a, c⟩ => ⟨w, a, known _ c⟩
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  by_cases c : k.1.val = u
  · obtain rfl := Option.some.inj (hL.symm.trans (c ▸ hq))
    have e : d.s.2.runs k.1.val = some r := by rw [sr, c, update_self]
    exact ⟨r, e, ⟨r, e, by rw [grp, gq, l.p, l.L, l.i]⟩, by
      rw [l.h, l.i]; exact lab.imp id fun ⟨o, ho, e⟩ => ⟨o, l.opened o ho, e⟩⟩
  · have e : d.s.2.runs k.1.val = some q := by rw [sr, update_of_ne c, hq]
    exact ⟨q, e, ⟨q, e, grp ▸ gq⟩, lab⟩
theorem used_put (R : Same n u γ dL dR tL tR) (hL : dL.s.2.runs u = some rL) {r : Run I.PK P.b} (l : rL.made ≤ r.made) :
    ∀ h ∈ dL.b.used, ∃ q, update dL.s.2.runs u (some r) h.1.val = some q ∧ h.2.val ≤ q.made := fun h m => by
  obtain ⟨q, hq, k⟩ := R.used h m
  by_cases c : h.1.val = u
  · obtain rfl := Option.some.inj (hL.symm.trans (c ▸ hq))
    exact ⟨r, by rw [c, update_self], k.trans l⟩
  · exact ⟨q, by rw [update_of_ne c, hq], k⟩
/-- A clean look gives the pad that was foreseen. -/
theorem pad_seen {b : Box P U} (wr : CellsKnown b) {x : Label} {op : Seed} {p} (ok : PadOK g b x (cellAt g b.cells (x, op)).1 p)
    (clean : ∀ pad, ⟨x, (cellAt g b.cells (x, op)).1, pad⟩ ∈ b.known → pad = (cellAt g b.cells (x, op)).2) :
    (cellAt g b.cells (x, op)).2 = p := by
  rcases ok with k | ⟨no, rfl⟩
  · exact (clean p k).symm
  · unfold cellAt at no ⊢
    cases e : b.cells (x, op) with
    | none => rfl
    | some v => rw [e] at no; exact (no _ (wr x op v.1 v.2 e)).elim
theorem mem_zip_digest {β : Type} {S : List ℕ} {ops : List Seed} {val : ℕ × Seed → Dig × β} {x} (m : x ∈ S.zip ops) :
    (x.1, (val x).1) ∈ S.zip (((S.zip ops).map val).map (·.1)) := by
  induction S generalizing ops with
  | nil => cases m
  | cons j S ih =>
    cases ops with
    | nil => cases m
    | cons o ops => exact (List.mem_cons.1 m).elim (fun e => e ▸ .head _) fun m => .tail _ (ih m)
/-- A call of signer `u` on the right. -/
theorem signer_step {st} (h : tR.2.slots u = some (.real st)) (s) (m : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) :
    runAt (manyHostL P U W s) γ (many P I (.signer u m)) tR =
      (fixed (fun y => γ (.inr y)) (Many.lateStepWith (signer P) (look tR.2.table) tR.1 m st)).map fun r =>
        (r.1, tR.1, { tR.2 with slots := update tR.2.slots u (some (.real r.2)) }) := by
  rw [runAt_many]
  simp only [manyHostL, Many.simHostL, h, fixed_map, PMF.map_comp]
  rfl
end Nilas.U.Hands
