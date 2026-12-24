import Nunatak.Engine.Proof.Links.Asks
import Nunatak.Engine.Proof.Check.HidesTop
import Nunatak.Engine.Statement.Real
import Common.Tools.Same
/-! # The calls of the dealer's proof

A table that fixes the dealer's proof holds its digests and fixes the coins that a signer computes from them. With the calls
of the digest under the salt replaced by draws, the proof is a draw of six digests, the coins from them, and the levels at the
points that the coins give. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Tools
open Nunatak.Adder (Bit)
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

theorem replay_ask {T : Tab (Call.Reply F M)} {x : Call F M} {v : Call.Reply F M x} :
    replay T (ask' x) = some v ↔ T x = some v := replay_call

/-- A table that fixes the dealer's proof holds the digests of its levels, and fixes the coins from its digests; and each level
is a level of the check. -/
theorem replay_proveFS {T : Tab (Call.Reply F M)} {pr : List ℕ} {u v l₁ l₂ : ℕ → Bit} {st : Stream F} {pv : F.E} {salt : B32}
    {s : Sid} {g0 : B64} {pf : (Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)}
    (h : replay T (proveFS (M := M) pr u v l₁ l₂ st pv salt s g0) = some pf) :
    pf.2.1 0 = g0 ∧ (∀ i : Fin 5, T (.digest salt s (.level i (pf.1 i))) = some (pf.2.1 i.succ)) ∧
      (∀ I : Inputs F M, I.sid = s → replay T (I.dealerCoins pf.2.1) = some (pf.2.2.2, pf.2.2.1)) ∧
      ∀ i, ∃ w pts, pf.1 i = Check.Field.level F pr u v l₁ l₂ w st pv pts i := by
  simp only [proveFS, replay_seq, replay_pure] at h
  obtain ⟨c0, h0, g1, d1, c1, h1, g2, d2, c2, h2, g3, d3, c3, h3, g4, d4, c4, h4, g5, d5, c5, h5, rfl⟩ := h
  refine ⟨rfl, fun i => ?_, fun I e => ?_, fun i => ?_⟩
  · fin_cases i
    exacts [replay_ask.1 d1, replay_ask.1 d2, replay_ask.1 d3, replay_ask.1 d4, replay_ask.1 d5]
  · subst e
    simp only [Inputs.dealerCoins, replay_seq, replay_pure]
    refine ⟨c0, h0, _, ⟨c1, h1, rfl⟩, _, ⟨c2, h2, rfl⟩, _, ⟨c3, h3, rfl⟩, _, ⟨c4, h4, rfl⟩, _, ⟨c5, h5, rfl⟩, ?_⟩
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  · fin_cases i <;> exact ⟨_, _, rfl⟩

theorem noDraw_ask (x : Call F M) : NoDraw (ask' x) := fun _ => trivial
theorem noDraw_proveFS (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st : Stream F) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    NoDraw (proveFS (M := M) pr u v l₁ l₂ st pv salt s g0) := by
  unfold proveFS
  repeat (first | exact trivial | refine noDraw_seq (noDraw_ask _) fun _ => ?_)
theorem noDraw_weightsOf (x : F.E) : NoDraw (weightsOf (M := M) x) := noDraw_seq (noDraw_ask _) fun _ => trivial

/-- The points of the table that the forger may read: all but the digests under a salt outside `K`. -/
def Open (K : List B32) : Call F M → Prop
  | .digest salt _ _ => salt ∈ K
  | _ => True

/-- Six digests drawn one after the other are a draw of six. -/
theorem six_draws {Q α : Type} {R : Q → Type} (f : (Fin 6 → B64) → Prog Q R α) :
    (sample (unif (Fin 6 → B64)) >>= f).Same (sample (unif B64) >>= fun g0 => sample (unif B64) >>= fun g1 =>
      sample (unif B64) >>= fun g2 => sample (unif B64) >>= fun g3 => sample (unif B64) >>= fun g4 =>
      sample (unif B64) >>= fun g5 => f ![g0, g1, g2, g3, g4, g5]) := by
  have step : ∀ (n : ℕ) (f : (Fin (n + 1) → B64) → Prog Q R α), (sample (unif (Fin (n + 1) → B64)) >>= f).Same
      (sample (unif B64) >>= fun g => sample (unif (Fin n → B64)) >>= fun v => f (Matrix.vecCons g v)) := fun n f => by
    refine (Prog.Same.sample_unif_equiv (Fin.consEquiv fun _ => B64) f).symm.trans ?_
    intro σ h s
    refine ext_mean fun φ => ?_
    simp only [mean_lawWith_sample_seq, mean_unif_prod]
    rfl
  refine (step 5 f).trans (.right _ fun g0 => (step 4 _).trans (.right _ fun g1 => (step 3 _).trans (.right _ fun g2 =>
    (step 2 _).trans (.right _ fun g3 => (step 1 _).trans (.right _ fun g4 => (step 0 _).trans (.right _ fun g5 => ?_))))))
  have e : ∀ v : Fin 0 → B64, Matrix.vecCons g5 v = ![g5] := fun v => by rw [Subsingleton.elim v ![]]
  simp only [e]
  exact Prog.Same.sample_const _ _

theorem via_ask_open {K : List B32} {x : Call F M} (h : Open K x) : (ask' x).via (drawOff (ν F M) (Open K)) = ask' x := by
  rw [ask', via_call, drawOff, if_pos h]
theorem via_ask_digest {K : List B32} {salt : B32} (h : salt ∉ K) (s : Sid) (x : DigestIn F) :
    (ask' (.digest salt s x) : Ask F M _).via (drawOff (ν F M) (Open K)) = sample (unif B64) := by
  rw [ask', via_call, drawOff, if_neg (show ¬ Open (M := M) K (.digest salt s x) from h)]; rfl

/-- The dealer's proof after the digest of the dealt halves, with each digest under the salt drawn in place of its call, is a
draw of six digests, the coins from them, and the levels at the points that the coins give. -/
theorem drawn_same {K : List B32} {salt : B32} (hK : salt ∉ K) (I : Inputs F M) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit)
    (st : Stream F) (pv : F.E) (x : DigestIn F) :
    ((ask' (.digest salt I.sid x) >>= fun g0 => proveFS (M := M) pr u v l₁ l₂ st pv salt I.sid g0).via
      (drawOff (ν F M) (Open K))).Same
    (sample (unif (Fin 6 → B64)) >>= fun gs => I.dealerCoins gs >>= fun co =>
      pure (fun k => Check.Field.level F pr u v l₁ l₂ co.1 st pv co.2 k, gs, co.2, co.1)) := by
  refine Prog.Same.trans ?_ (six_draws _).symm
  have hc : ∀ gs cs, (ask' (.coin I.sid gs cs) : Ask F M _).via (drawOff (ν F M) (Open K)) = ask' (.coin I.sid gs cs) :=
    fun gs cs => via_ask_open trivial
  simp only [proveFS, via_bind, via_pure, via_ask_digest hK, hc, Inputs.dealerCoins, bind_assoc, pure_bind]
  intro σ h s
  refine ext_mean fun φ => ?_
  -- Each draw of a digest moves in front of the calls of the coins that come before it.
  have pull : ∀ {β : Type} (x : Ask F M β) (s : σ) (G : β × σ → B64 → ℝ≥0∞),
      mean (lawWith h x s) (fun r => mean (unif B64) fun a => G r a) =
        mean (unif B64) fun a => mean (lawWith h x s) fun r => G r a := fun x s G => mean_comm _ _ _
  simp only [mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, pull]
  iterate 12 refine congrArg _ (funext fun _ => ?_)
  refine congrArg φ (Prod.ext (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))) rfl)
  · funext k
    have lr : ∀ (pts pts' : Fin 5 → F.E) (i : Fin 5) (w : ℕ → F.E), (∀ j : Fin 5, j < i → pts j = pts' j) →
        Check.Field.level F pr u v l₁ l₂ w st pv pts i = Check.Field.level F pr u v l₁ l₂ w st pv pts' i :=
      fun pts pts' i w h => by unfold Check.Field.level; rw [Check.levelReads _ _ _ _ _ _ _ _ _ _ pts pts' i h]
    fin_cases k <;> refine lr _ _ _ _ fun j hj => ?_ <;> fin_cases j <;> first | rfl | (exfalso; revert hj; decide)
  · funext k
    fin_cases k <;> rfl

/-- The calls of the dealer's proof at the digest are under its salt, at its name, and at six points that differ. -/
theorem fresh_proveFS {K : List B32} {salt : B32} (s : Sid) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st : Stream F) (pv : F.E)
    (x : Halves .nonce × Halves .commit) :
    Fresh (Open K) {y | ∀ d, y ≠ .digest salt s d}
      (ask' (.digest salt s (.dealt x)) >>= fun g0 => proveFS (M := M) pr u v l₁ l₂ st pv salt s g0) := by
  by_cases hK : salt ∈ K
  · refine ⟨fun _ g0 => ?_, fun h => absurd hK h⟩
    repeat (first
      | exact trivial
      | refine ⟨fun _ _ => ?_, fun h => absurd trivial h⟩
      | refine ⟨fun _ _ => ?_, fun h => absurd hK h⟩)
  · refine ⟨fun h => absurd h hK, fun _ => ⟨by simp, fun g0 => ?_⟩⟩
    repeat (first
      | exact trivial
      | refine ⟨fun _ _ => ?_, fun h => absurd trivial h⟩
      | refine ⟨fun h => absurd h hK, fun _ => ⟨by simp, fun _ => ?_⟩⟩)
theorem asks_proveFS {P : Call F M → Prop} {salt : B32} {s : Sid} (hd : ∀ d, P (.digest salt s d))
    (hc : ∀ gs cs, P (.coin s gs cs)) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st : Stream F) (pv : F.E) (g0 : B64) :
    Asks P (proveFS (M := M) pr u v l₁ l₂ st pv salt s g0) := by
  repeat (first | exact trivial | refine ⟨hc _ _, fun _ => ?_⟩ | refine ⟨hd _, fun _ => ?_⟩)
end Nunatak.Engine.Links
