import Sylvanite.Proof.Math.Protocol.Bytes.Main
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Proof.Math.Protocol.Client.Popriv1
/-!
Lemmas for POPRIV1 over strings: what a tape yields lies in the support of the suite's samplers and client prover, and
the facts of a seeded Blind run.
-/
open PMF ENNReal
namespace Sylvanite.Seeding
open Suite Bridge Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind
variable {S : Suite} {Z : Seeding S} {α : Type}

theorem eval_lift (H : ∀ q, Z.R q) (c : S.M α) : (Z.lift c).eval H = c.eval (induced H) :=
  eval_subst_of _ _ _ (fun q => eval_of_val (val_base H q)) c

theorem mem_eval_firstSomeN {Q T : Type} {R : Q → Type} {H : ∀ q, R q} {c : T → Comp Q R (Option α)}
    {ts n a} (h : (n, some a) ∈ ((firstSomeN c ts).eval H).support) :
    ∃ t, some a ∈ ((c t).eval H).support := by
  induction ts generalizing n with
  | nil => simp [firstSomeN] at h
  | cons t ts ih =>
    simp only [firstSomeN, eval_bind, mem_support_bind_iff] at h
    obtain ⟨_ | b, hb, h⟩ := h
    · simp only [eval_map, mem_support_map_iff] at h
      obtain ⟨⟨m, _⟩, h, e⟩ := h
      cases e; exact ih h
    · simp at h; exact ⟨t, h.2 ▸ hb⟩

/-- What a tape yields is something that the suite's samplers and client prover can yield. -/
structure Yields (Z : Seeding S) : Prop where
  enc : ∀ h xs t c, Z.enc h xs t = some c → some c ∈ (S.encCoins h xs).support
  cl : ∀ H st K w m r, ((Z.proveCl st K w m r).eval H).support ⊆ ((S.cl.prove st K w m).eval H).support

theorem facts_blindN (hZ : Z.Yields) {H : ∀ q, Z.R q} {ck tag inputs rnd n req st}
    (hb : (n, some (req, st)) ∈ ((Z.blindN ck tag inputs rnd).eval H).support) :
    BlindFacts (induced H) ck tag inputs req st := by
  simp only [blindN, eval_bind, eval_lift, mem_support_bind_iff] at hb
  obtain ⟨ts, -, hb⟩ := hb
  simp only [blindOn, eval_bind, eval_hash, PMF.pure_bind] at hb
  split at hb
  · rename_i h hh
    have hx : (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (inputs i))).eval (induced H)
        = PMF.pure fun i => S.H.toX (induced H (.inl (.h1 ck.kid tag (inputs i)))) :=
      eval_forFin fun i => by simp [PMF.pure_map]
    simp only [eval_bind, hx, PMF.pure_bind] at hb
    split_ifs at hb with h0
    · simp at hb
    rw [eval_liftCl] at hb
    obtain ⟨t, hb⟩ := mem_eval_firstSomeN hb
    simp only [blindAttempt] at hb
    split at hb
    · rename_i c hc
      split at hb
      · simp only [eval_bind, mem_support_bind_iff] at hb
        obtain ⟨_ | π, hπ, hb⟩ := hb
        · simp at hb
        split_ifs at hb with hs
        · simp at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨h, _, _, c, hh, fun i => ⟨rfl, not_exists.1 h0 i⟩, hZ.enc _ _ _ _ hc, rfl, hs,
            hZ.cl _ _ _ _ _ _ hπ, rfl⟩
        · simp at hb
      · simp at hb
    · simp at hb
  · simp at hb

variable {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)
  {Dcl Dpk} {ε : ℝ≥0∞}

theorem Yields.of_faithful (hZ : Z.Faithful Dcl Dpk ε) (hS : Z.Supported)
    (hD : ∀ r, r ∈ Dcl.support) : Z.Yields :=
  ⟨hS.enc, fun H st K w m r x hx => by
    rw [hZ.cl, eval_bind, eval_coin, mem_support_bind_iff]; exact ⟨r, hD r, hx⟩⟩

end Sylvanite.Seeding

theorem Sylvanite.Consts.mem_coinsCl {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : Nizk.ClientCfg P K) (k : Nizk.KeyCfg P) (r) :
    r ∈ (C.coinsCl c k).support :=
  PMF.mem_support_uniformOfFintype (α := Nizk.TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η) r
