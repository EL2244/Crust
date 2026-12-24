import Graupel.Keygen.Whole.Proof.Plants
import Graupel.Keygen.Whole.Proof.Trials
import Graupel.Keygen.Whole.Witness.RelayRates
import Graupel.Keygen.Whole.Witness.RelayRun
import Graupel.Witness.RunWon
/-! # Key generation: the runs of the coordinator, from fixed answers to chances -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold Planting Early
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_random Shape digestOf)
open _root_.Graupel.Keygen.Whole.Control
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {tests : Tests}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z}

/-! ## From fixed answers to a chance -/
def rated (S : Made → (Party → Draw) → Public → Prop) : ℝ := ((do
  let κ ← Made.law; let f ← indep fun _ : Party => Draw.law
  let P : Public := ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
  pure (S κ f P) : PMF Prop) True).toReal
theorem gives {P : Public} (h : ∀ z, ∀ v ∈ P.planted z, g z = v) : Gives g P := by
  constructor <;> apply h <;> simp [Public.planted, Public.opened, update_of_ne]
theorem sizes_free {κ f ω ω' y} (e : ω 0 = ω' 0) (h : Sizes T N C κ f (withCoins ω y)) : Sizes T N C κ f (withCoins ω' y) := by
  have : (withCoins ω y).table = (withCoins ω' y).table := by unfold Public.table withCoins; dsimp only; rw [e]
  unfold Sizes at h ⊢
  rw [← this]; exact h
theorem core {Q : Made → Prop} (u : Draw → Draw) (coins : Drawn → Fin 4 → Coin) (first : ∀ d, d.coin 0 = coins d 0)
    (p : Drawn → (Party → Draw) → (Party → Party → Point) → (Party × Party → Key) → Code Prop)
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = coins d → Q d.made → Sizes T N C d.made (u ∘ f) P → Gives g P →
      Sure g (p d f x K) id) :
    .ofReal (rated fun κ f P => Q κ ∧ Sizes T N C κ (u ∘ f) P) ≤ mean Drawn.law fun d => mean (indep fun _ => Draw.law) fun f =>
      mean (unif _) fun x => mean (unif _) fun K => mean (lawWith (ro dist) (p d f x K) fun _ => none) fun r => ind r.1 := by
  refine le_trans (le_of_eq ?_) (mean_mono (g := fun d => mean (indep fun _ => Draw.law) fun f => mean Planting.answers fun y =>
    ind (Q d.made ∧ Sizes T N C d.made (u ∘ f) (withCoins d.coin y))) _ fun d hd => mean_mono _ fun f _ =>
      le_mean _ fun x _ => le_mean _ fun K _ => ?_)
  · rw [rated, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
    simp only [Drawn.law, Planting.answers, withCoins, mean_bind', mean_pure', mean_const]
    exact congrArg _ (funext fun _ => mean_comm ..)
  · rw [planted (p d f x K) (coins d) ind]
    refine mean_mono _ fun y _ => le_mean _ fun r m => ind_mono fun c => ?_
    exact sure_random dist _ _ (fun g e => h d hd f x K _ g rfl c.1 (sizes_free (first d) c.2) (gives e)) r m
theorem nu_eq : (under T N C F tests).ν = dist := funext fun z => by cases z <;> rfl
theorem trial_ge {Q : Made → Prop} (coins : Drawn → Fin 4 → Coin) (first : ∀ d, d.coin 0 = coins d 0) (q : Player T N F View) {test}
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = coins d → Q d.made → Sizes T N C d.made f P → Gives g P →
      Sure g (q.serve (Relay.answers T N C F tests d.whole) (false, Early.opening f x K, firstConfig T N C F, [])) fun r => test d.made r.2.2) :
    rate T N C Q ≤ (under T N C F tests).trial N C (ending T N F q) test := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 (le_of_le_of_eq ?_ (Trials.trial_eq _ N C _ test).symm)
  refine (core id coins first (fun d f x K => (fun r : _ × State T N F => test d.made r.2.2) <$> (ending T N F q ()).serve
    (Relay.answers T N C F tests d.whole) (false, Early.opening f x K, firstConfig T N C F, [])) fun d hd f x K P g e a b c =>
      sure_map.2 (sure_serve_bind.2 ((h d hd f x K P g e a b c).mono fun _ v => v))).trans_eq (congrArg _ (funext fun d => ?_))
  rw [nu_eq]
  symm
  iterate 3 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rfl

/-! ## A signature after the run -/
variable (T N) in
def signed (g : (z : Oracle) → z.Ans) (pk : PK) (s : Vec 5 Fq) (msg : Bytes) : Forgery types :=
  let ct := take 48 (g (.H (digestOf g pk msg ++ w1Encode 0)))
  ⟨⟨pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (g (.H ct))) s, fun _ => false⟩⟩
open Graupel.Control in
theorem sure_goal {g : (z : Oracle) → z.Ans} {w : Conf F T N} {s msg} (few : #C < T) (e : w.log.events = (firstConfig T N C F).log.events)
    (o : Graupel.Control.Opens w.log.pub.pk s) (l) : Sure g (Release.goal F T N l (signed T N g w.log.pub.pk s msg) w) id := by
  have h : Shape w.log.pub C 128 (fun _ _ _ => False) w.log := ⟨rfl, by simpa [e, firstConfig] using card_le_univ C,
    fun i => by simp [Log.Corrupt, e, firstConfig], fun _ _ _ ⟨_, _, m⟩ => by simp [e, firstConfig] at m⟩
  have valid : Sure g (verify (fun x => call (Oracle.H x)) w.log.pub.pk msg (signed T N g w.log.pub.pk s msg).sig) id := by
    refine sure_verify _ ((size_scale_challenge _ o.1).trans_lt (by decide))
      (congrArg (fun v => take 48 (g (.H (digestOf g w.log.pub.pk msg ++ w1Encode v)))) (funext fun i => (high_zero ?_).symm))
    simp only [signed]
    rw [app_scale, ← scale_sub]
    exact size_le_iff.1 (size_scale_challenge _ o.2) i
  refine sure_map.2 (sure_map.2 (Sure.mono (P := id) (sure_bind.2 (valid.mono fun _ v => sure_pure.2 ⟨v, by simp [signed, Common.weight]⟩))
    fun _ v => ⟨⟨v, .inl rfl, fun k l => ?_⟩, fun y z k l => ?_⟩))
  · rw [reach_eq h few (fun _ _ _ _ _ => id) l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  rw [line_eq h (fun _ _ _ _ _ => id) l]
  rintro ⟨r, -, enough, -⟩
  refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
  rcases (mem_filter.1 m).2 with ⟨-, run, s, -⟩ | bad
  exacts [(h.started _ _ _ s).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
theorem chance_ge (u : Draw → Draw) (A : Unit → Player T N F (Forgery types))
    (h : ∀ d ∈ Drawn.law.support, ∀ f x K P g, P.coin = d.coin → d.made.bit = 1 → Sizes T N C d.made (u ∘ f) P → Gives g P →
      Sure g ((A ()).serve (Relay.answers T N C F (own T N C) d.whole) (false, Early.opening (u ∘ f) x K, firstConfig T N C F, []))
        fun r => Sure g ((host T N C (fun _ => True) F).last r.1 r.2.2) id) :
    .ofReal (rated fun κ f P => κ.bit = 1 ∧ Sizes T N C κ (u ∘ f) P) ≤ mean Drawn.law fun d => mean (indep fun _ => Draw.law) fun f =>
      mean (unif _) fun x => mean (unif _) fun K => mean (lawWith (ro dist) ((A ()).serve (known N C (host T N C (fun _ => True) F) d.whole)
        (false, Early.opening (u ∘ f) x K, firstConfig T N C F, []) >>= fun r => (host T N C (fun _ => True) F).last r.1 r.2.2) fun _ => none)
          fun r => ind r.1 := by
  refine core u Drawn.coin (fun _ => rfl) _ fun d hd f x K P g e a b c => sure_bind.2 ?_
  rw [show known N C (host T N C (fun _ => True) F) d.whole = Relay.answers T N C F (own T N C) d.whole from
    funext fun x => funext fun ⟨_, _, _, _⟩ => by rcases x with (x | z | ⟨i, r⟩) | σ <;> rfl]
  exact h d hd f x K P g e a b c
end Graupel.Keygen.Whole.Relay
