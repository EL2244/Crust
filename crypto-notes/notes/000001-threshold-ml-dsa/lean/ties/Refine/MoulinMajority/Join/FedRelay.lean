import Refine.MoulinMajority.Join.FedWire
import Refine.MoulinMajority.Join.SettleEval
import Refine.MoulinMajority.Join.Step
open Common.Hop Moulin.Proof.Box MoulinMajority
/-! # A relay over the game on bytes at fixed tables

A relay with no oracles of its own passes each call on by a program of moves. At fixed tables, a move of the relay over
the game on bytes is a mean over fresh seeds, and each result on given seeds is a run under some chooser. A world that
keeps step with each such run wins no more often than the relay's attacker (play_le). -/
noncomputable section
namespace Refine.Moulin.Fed
open Classical Function Shared.Games Common
open Common (Layer Nothing Game)
open scoped ENNReal

/-! ## The coupling -/
/-- A constant below each value on the support is below the mean. -/
theorem le_tsum_pmf {β : Type} (μ : PMF β) (c : ℝ≥0∞) (F : β → ℝ≥0∞) (h : ∀ r ∈ μ.support, c ≤ F r) : c ≤ ∑' r, μ r * F r := by
  calc c = ∑' r, μ r * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, μ r * F r := ENNReal.tsum_le_tsum fun r => by
      by_cases hr : r ∈ μ.support
      · gcongr; exact h r hr
      · rw [(PMF.apply_eq_zero_iff μ r).2 hr, zero_mul, zero_mul]
/-- Two plays on the same fresh values u: one moves a world by move, the other a state by the distribution D. From related states
after n messages, with at most m more, a bad end of the first is no likelier than the event K of the second. -/
theorem sim {Q W σ U α : Type} {R : Q → Type} (μ : PMF U) (o : Q → Bool) (move : U → (x : Q) → W → R x × W)
    (D : (x : Q) → U → σ → PMF (R x × σ)) (Rel : ℕ → W → σ → Prop) (M : ℕ) (bad : α → W → Prop) (K : α → σ → PMF Bool)
    (hstep : ∀ x u n w t, Rel n w t → (o x = false → n < M) → ∀ r ∈ (D x u t).support,
      (move u x w).1 = r.1 ∧ Rel (if o x then n else n + 1) (move u x w).2 r.2)
    (hwin : ∀ a n w t, Rel n w t → bad a w → K a t true = 1) (p : Prog Q R α) :
    ∀ m n w t, Law.Calls (!o ·) p m → n + m ≤ M → Rel n w t →
      (lawWith (fun x w => μ.map fun u => move u x w) p w).toOuterMeasure {e | bad e.1 e.2} ≤
        ((lawWith (fun x t => μ.bind fun u => D x u t) p t).bind fun r => K r.1 r.2) true := by
  induction p with
  | ret a =>
    intro m n w t _ _ h
    simp only [lawWith, PMF.toOuterMeasure_pure_apply, PMF.pure_bind, Set.mem_setOf_eq]
    split_ifs with hb
    · exact (hwin a n w t h hb).ge
    · exact bot_le
  | draw p f ih =>
    intro m n w t hm hn h
    simp only [lawWith, PMF.bind_bind]
    rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · gcongr; exact ih b m n w t (hm b hb) hn h
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask x f ih =>
    intro m n w t hm hn h
    obtain ⟨h0, hk⟩ := hm
    have h0' : (!o x).toNat ≤ m := h0
    simp only [lawWith, PMF.bind_bind, map_bind_eq]
    rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun u => ?_
    gcongr
    rw [PMF.bind_apply]
    refine le_tsum_pmf _ _ _ fun r hr => ?_
    obtain ⟨he, hr'⟩ := hstep x u n w t h (fun hx => by simp [hx] at h0'; omega) r hr
    show (lawWith _ (f (move u x w).1) (move u x w).2).toOuterMeasure _ ≤ _
    rw [he]
    refine ih r.1 (m - (!o x).toNat) _ _ _ (hk r.1) ?_ hr'
    cases hx : o x <;> simp [hx] at h0' ⊢ <;> omega

/-! ## The relay -/
variable {G : Setup} {Q τ α : Type} {R : Q → Type}
/-- The relay that answers the call x from its state by the program ρ. -/
def plain (ρ : (x : Q) → τ → Prog (ByteMove G) ByteMove.Reply (R x × τ)) (t0 : τ) (α : Type) :
    Layer (Party G → Bytes) R α (Party G → Bytes) (ByteMove.Reply (G := G)) α where
  σ := τ
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first pk := pure (pk, t0)
  host x s := (ρ x s).via fun y => call (Sum.inl y)
  last a _ := pure a
variable (k : Kit G) (ρ : (x : Q) → τ → Prog (ByteMove G) ByteMove.Reply (R x × τ)) (t0 : τ) (last : α → State G → Moulin.Proof.Box.X Bool)
/-- The relay over the game on bytes, as one game, and the same with fresh seeds from a list. -/
def beside : Game (Party G → Bytes) R α := (plain ρ t0 α).comp (onBytes k last)
def besideOn : Game (Party G → Bytes) R α := (plain ρ t0 α).comp (onBytesFed k last)
def tabB (X : Tables) : (z : (beside k ρ t0 last).Z) → (beside k ρ t0 last).V z := pairT (fun e => e.elim) (tab k last X)
def lensB : Lens (beside k ρ t0 last).σ (besideOn k ρ t0 last).σ Sixty' := ((safeLens G).under (above k last).σ).under τ
/-- A move of the game on bytes from a joined state. -/
def actAt (X : Tables) (ch : Pick) (x : ByteMove G) (s : OnState G) (f : Feed) : x.Reply × OnState G × Feed :=
  let g := wireAt k X ch x s.1.1 (s.1.2.2, s.2) f; (g.1, joined g.2.1, g.2.2)
/-- The distribution of a move on the seeds l. -/
def fedMove (X : Tables) (x : Q) (l : List Sixty') (t : τ × OnState G) : PMF (R x × τ × OnState G) :=
  (fixed (ans1 (tabB k ρ t0 last X)) ((besideOn k ρ t0 last).host x ((lensB k ρ t0 last).inj t l))).map
    fun r => (r.1, ((lensB k ρ t0 last).proj r.2).1)

/-- The mean of a move over n uniform seeds is the move of the game. -/
theorem fedMove_mean (X : Tables) (x : Q) (t : τ × OnState G) (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → Sixty')).bind (fun u => fedMove k ρ t0 last X x (List.ofFn u) t) =
      fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).host x t) :=
  (unif_bind_ofFn (T := Sixty') n fun l => fedMove k ρ t0 last X x l t).trans
    (fairGame_mean (fairGame_comp (plain ρ t0 α) (fair_onBytes k last X) _) x t n)
/-- Each result of a move on given seeds is the run of the relay's program under some chooser. -/
theorem fedMove_support (X : Tables) (x : Q) (l : List Sixty') (t : τ) (s : OnState G) :
    ∀ r ∈ (fedMove k ρ t0 last X x l (t, s)).support, ∃ ch : Pick,
      let z := runC ch (actAt k X ch) (ρ x t) s ⟨l, 0⟩; r = (z.1.1, z.1.2, z.2.1) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨ch, e0⟩ := fixed_support _ _ [] 0 y hy
  refine ⟨ch, ?_⟩
  have eC : (besideOn k ρ t0 last).host x ((lensB k ρ t0 last).inj (t, s) l) = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((ρ x t).via fun y => call (Sum.inl y)).serve ((onBytesFed k last).inner Nothing) (s.1, ((s.2.1, l), s.2.2)) := rfl
  erw [eC, runC_map, runC_serve', runC_via'] at e0
  have eR : reRight (V₀ := Nothing) (ptAnsOf (ans1 (tabB k ρ t0 last X))) = topAns k last X := by
    funext y
    rcases y with e | z
    exacts [e.elim, rfl]
  obtain ⟨s1, s2⟩ := runC_sim ch
    (viaAns ch (serveAns ch (ptAnsOf (ans1 (tabB k ρ t0 last X))) ((onBytesFed k last).inner Nothing)) fun y => call (Sum.inl y))
    (actAt k X ch) (fun st fd => ((st.1.1, (st.1.2.1.1, st.1.2.2)), ⟨st.1.2.1.2, fd.i⟩)) (by
      rintro q ⟨b, ⟨⟩⟩ fd
      have e1 := runC_right (V₀ := Nothing) ch (ptAnsOf (ans1 (tabB k ρ t0 last X))) ((onBytesFed k last).host q b) () fd
      rw [eR] at e1
      obtain ⟨v1, v2, v3⟩ := host_wireAt k last X ch q b fd
      refine ⟨(congrArg (fun A => A.1.1) e1).trans v1, ?_⟩
      refine (congrArg (fun A => (((A.1.2.1, (A.1.2.2.1.1, A.1.2.2.2)) : OnState G), (⟨A.1.2.2.1.2, A.2.2.i⟩ : Feed))) e1).trans ?_
      have v4 := congrArg₂ (fun (B : (onBytesFed k last).σ) (F : Feed) =>
        (((B.1, (B.2.1.1, B.2.2)) : OnState G), (⟨B.2.1.2, F.i⟩ : Feed))) v2 v3
      exact v4) (fun _ _ => rfl) (fun _ _ _ => rfl) (ρ x t) ((s.1, ((s.2.1, l), s.2.2)), ()) ⟨[], 0⟩
  subst e0
  exact Prod.ext (congrArg (fun z : R x × τ => z.1) s1)
    (Prod.ext (congrArg (fun z : R x × τ => z.2) s1) (congrArg (fun z : OnState G × Feed => z.1) s2))

/-- The first state of the game on bytes, on the seeds of the parties' ML-KEM keys. -/
def firstOn (seeds : Party G → Dig) : OnState G := let pk (j : Party G) := (k.K.gen (seeds j)).1
  (({ pk := pk }, (), .init), { pk := pk }, seeds, [])
theorem beside_first : (beside k ρ t0 last).first () =
    Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun x => Prog.ret ((fun h => (k.K.gen (x h)).1), t0, firstOn k x) := rfl
/-- The last step reads the oracles of the tables alone. -/
theorem beside_last (X : Tables) (a : α) (t : τ) (s : OnState G) (h : NoDraw (last a s.1.2.2.2)) :
    fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).last a (t, s)) = PMF.pure (Tables.valueOf X.ora (last a s.1.2.2.2)) := by
  have e1 : (beside k ρ t0 last).last a (t, s) = right (V₀ := Nothing) ((((above k last).last a s.1).serve
      (((safe k true).comp (kemGame k)).inner (above k last).V) s.2).bind fun r =>
        right (V₀ := (above k last).V) (((safe k true).comp (kemGame k)).last r.1 r.2)) := rfl
  have e2 : (above k last).last a s.1 = right (V₀ := Nothing) (right (V₀ := Nothing) ((last a s.1.2.2.2).via fun y =>
      (Prog.ask (Sum.inr y) Prog.ret : Prog (SecretCall G ⊕ Ora) (Two SecretCall.Reply Ora.Ans) _))) := rfl
  erw [e1, e2]
  generalize last a s.1.2.2.2 = p at h ⊢
  induction h with
  | ret b => rfl
  | ask q f _ ih => exact ih (X.ora q)

/-- At fixed tables, a world that keeps step with the relay's runs wins no more often than the relay's attacker. -/
theorem play_le {W : Type} (X : Tables) (n₀ M : ℕ) (o : Q → Bool) (move : (Fin n₀ → Sixty') → (x : Q) → W → R x × W)
    (w0 : (Party G → Dig) → W) (bad : α → W → Prop) (Rel : ℕ → W → τ → OnState G → Prop) (hl : ∀ a z, NoDraw (last a z))
    (h0 : ∀ seeds, Rel 0 (w0 seeds) t0 (firstOn k seeds))
    (hstep : ∀ ch x u n w t s, Rel n w t s → (o x = false → n < M) → let y := runC ch (actAt k X ch) (ρ x t) s ⟨List.ofFn u, 0⟩
      (move u x w).1 = y.1.1 ∧ Rel (if o x then n else n + 1) (move u x w).2 y.1.2 y.2.1)
    (hwin : ∀ a n w t s, Rel n w t s → bad a w → Tables.valueOf X.ora (last a s.1.2.2.2) = true)
    (A : (Party G → Bytes) → Prog Q R α) (hM : Sends o A M) :
    ((PMF.uniformOfFintype (Party G → Dig)).bind fun s => lawWith (fun x w => (PMF.uniformOfFintype (Fin n₀ → Sixty')).map
        fun u => move u x w) (A fun j => (k.K.gen (s j)).1) (w0 s)).toOuterMeasure {e | bad e.1 e.2} ≤
      fixed (tabB k ρ t0 last X) ((beside k ρ t0 last).play A) true := by
  have hG : fixed (tabB k ρ t0 last X) ((beside k ρ t0 last).play A) =
      (PMF.uniformOfFintype (Party G → Dig)).bind fun s => (lawWith (fun x (t : τ × OnState G) =>
        (PMF.uniformOfFintype (Fin n₀ → Sixty')).bind fun u => fedMove k ρ t0 last X x (List.ofFn u) t)
          (A fun j => (k.K.gen (s j)).1) (t0, firstOn k s)).bind
        fun r => fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).last r.1 r.2) := by
    show fixed _ (Prog.bind (raise ((beside k ρ t0 last).first ())) fun y =>
      Prog.bind ((A y.1).serve (fun x s => raise ((beside k ρ t0 last).host x s)) y.2) fun r =>
        raise ((beside k ρ t0 last).last r.1 r.2)) = _
    rw [fixed_bind', fixed_raise, beside_first]
    refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun s => ?_))
    refine (PMF.pure_bind _ _).trans ?_
    rw [fixed_bind', fixed_serve]
    simp only [fixed_raise, fedMove_mean]
    rfl
  rw [hG, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  gcongr
  refine sim _ o move (fun x u t => fedMove k ρ t0 last X x (List.ofFn u) t) (fun n w t => Rel n w t.1 t.2) M bad
    (fun a t => fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).last a t)) ?_ ?_ _ M 0 _ _ (hM _) (by omega) (h0 s)
  · rintro x u n w ⟨t, s⟩ h hn r hr
    obtain ⟨ch, rfl⟩ := fedMove_support k ρ t0 last X x _ t s r hr
    exact hstep ch x u n w t s h hn
  · rintro a n w ⟨t, s⟩ h hb
    refine (congrArg (fun q : PMF Bool => q true) (beside_last k ρ t0 last X a t s (hl _ _))).trans ?_
    rw [hwin a n w t s h hb]
    simp
end Refine.Moulin.Fed
