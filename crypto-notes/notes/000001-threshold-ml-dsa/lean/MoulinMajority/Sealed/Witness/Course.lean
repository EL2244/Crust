import MoulinMajority.Sealed.Witness.Forks
import MoulinMajority.Sealed.Witness.Wide
import MoulinMajority.Sealed.Witness.CorruptStatement
import MoulinMajority.Witness.Packed.WaveGoEnds
import MoulinMajority.Witness.Runs.Shape
/-! # From round 2 to the signature, for any course of the inner steps -/
noncomputable section
namespace MoulinMajority.Sealed.Seen.Wide
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types share holding)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More
open MoulinMajority.Packed.Wit (waveQG)
open Shared.Games Moulin.Proof
variable {G : Setup} {F : Form G Unit} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {n : ℕ} {u : Party G → OutputShares} {p : Party G → ReadyBatch}

theorem onward_ran (fair : Fair F o K st dec key 4 T δ r (n + 1 + 1)) (j₀ : Party G) {κ : PrepResult G}
    (done : ∀ j, Witness.after (whole G key 4) j (L (whole G key 4) T δ r (n + 1 + 1)) = .done κ)
    (hu : ∀ j, u j = update (κ.out j (own' (whole G key 4) T δ j) + Pi.single .pad (padOver j univ (own' (whole G key 4) T δ j).streams .online)) .key
      ((share (st j).1 (whole G key 4) j).getD 0)) {q₀ : Party G → PostCommit G (Option ReadyBatch)}
    (e₀ : ∀ j, q₀ j = batchQ (whole G key 4) key (D (whole G key 4) T δ r (n + 1 + 1)) κ.revealed j)
    (load : LCalm (ora o) (whole G key 4) univ u q₀ 2) (ends : ∀ j, lq (ora o) (whole G key 4) univ u q₀ 2 j = .done (some (p j)))
    {msg l} (hl : ∀ i, holding G Unit F.level ((st i).1.map (·.2.1)) key = holding G Unit F.level l key) (img : ∀ j, (p j).image 0 ≠ none)
    {qW} (eW : qW = waveQG (ora o) p ⟨whole G key 4, []⟩ [0] msg) (hfly : ∀ n ≤ 5, ∀ j, ∃ s k, lqW (ora o) (whole G key 4) univ u qW n j = .send s k)
    (calm : LCalmW (ora o) (whole G key 4) univ u qW 5) {pub c x} (b₁ : Before o K st dec key 4 T δ r 1 pub c x) (shown) :
    let z : Request (types G Unit) := ⟨holding G Unit F.level l key, univ, msg, .attempts [0]⟩
    ∃ cc a w₂ w₆, ran o (onwardAt F dec key 4 (n + 1 + 1) r z shown x) c = (eval (ora o) (finishAt (whole G key 4) key msg shown w₂ w₆), cc) ∧ cc.log.pub = pub ∧
      At cc st [z] (whole G key 4) a ∧ (∀ j, (w₂ j).body = bodyOf (lqW (ora o) (whole G key 4) univ u qW 1 j) (u j)) ∧
      ∀ j, ∃ y, w₆ j = .clear (bodyOf (lqW (ora o) (whole G key 4) univ u qW 5 j) (u j)) y := by
  intro z
  subst eW
  obtain rfl : q₀ = _ := funext e₀
  set t := whole G key 4
  set q₀ := fun j => batchQ t key (D t T δ r (n + 1 + 1)) κ.revealed j
  set qW := waveQG (ora o) p ⟨t, []⟩ [0] msg
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (q₀ := q₀) (κ := fun _ => κ) fair (Nat.succ_ne_zero _) done hu (fun _ => rfl) b₂
  have hq : ∀ j, EveryL (Calm1L t) Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ t (ora o) univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq (ora o) t univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := load.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain ⟨x₄, c₄, e₄, b₄⟩ := (load_round (o := o) (u := u) (n := 0) fair.keyed fair.wire load (by decide) hq
      (spread_of (q := lq (ora o) t univ u q₀ 0) j₀ (fly 0 (by decide)) (hk 0)) b₃).1 fun j => by
    obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
    obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
    have ev := (lateAt_everyQ t (ora o) univ u q₀ hq 0 j).1
    have en : Each Narrow (lq (ora o) t univ u q₀ 0 j) := by
      rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (fair.load j _ _) fun _ => trivial)
    rw [e₀] at ev en
    have := each_served (ora o) (en.2 (lateView t univ u (lq (ora o) t univ u q₀ 0)).broadcast (lateGot t univ u (lq (ora o) t univ u q₀ 0) j))
    rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
    exact ⟨s₁, k₁, e, this.1 _⟩
  obtain ⟨x₅, c₅, a₅, rid, e₅, p₅, -, at₅, s₅⟩ := (load_round (o := o) (u := u) (n := 1) fair.keyed fair.wire load (by decide) hq
    (spread_of (q := lq (ora o) t univ u q₀ 1) j₀ (fly 1 (by decide)) (hk 1)) b₄).2 p ends
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  obtain ⟨w₇, c₇, e₇, b₇⟩ := sign_round (o := o) (q₀ := qW) fair.keyed hl rfl at₆ s₅
    (fun j => ⟨nofun, by decide, by simp, fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact img j⟩) fun j => by
    obtain ⟨s₀, k₀, e⟩ := hfly 0 (by decide) j
    refine ⟨s₀, k₀, e, Eq.trans ?_ e⟩
    obtain ⟨k, e', -⟩ := signing_start t j (p j) [0] msg
    rw [show ((fun _ => none) <$> signing (whole G key 4) j (p j) [0] msg : PostCommit G (Option ReadyBatch)) = _ from e']
    simp only [lqW, lateAtW, qW, waveQG, waveQ, e']; rfl
  have ls (j) : Lists [false, true, true, true, true, false] (qW j) := by
    have := (lists_signing t (mem_univ j) (p j) [0] msg).bind (ks' := []) (f := fun _ => .done (none : Option ReadyBatch)) fun _ => rfl
    obtain ⟨k, e', -⟩ := signing_start t j (p j) [0] msg
    rw [show (signing t j (p j) [0] msg >>= fun _ => .done (none : Option ReadyBatch)) = _ from e'] at this
    simp only [qW, waveQG, waveQ, e']; exact this _
  have kd (n j) := kinds_lqW t (ora o) univ u qW _ (fun j => (waveQ_facts t j (p j) [0] msg _).1) (fun j => (waveQ_facts t j (p j) [0] msg _).2) n j
  have tidy (n) (hn : n ≤ 5) (j s k) (e : lqW (ora o) t univ u qW n j = .send s k) :
      Tidy s ∧ ∀ j' s' k', lqW (ora o) t univ u qW n j' = .send s' k' → s'.lists = s.lists := by
    have (j s k) (e : lqW (ora o) t univ u qW n j = .send s k) : Tidy s ∧ ([false, true, true, true, true, false].drop n).head? = some s.lists := by
      have := lists_lqW (ora o) t univ u ls j n fun m v => hfly m (by omega) j
      rw [e] at this
      obtain ⟨b, ks, e₁, e₂, t, -⟩ := this
      exact ⟨t, by rw [e₁, e₂]; rfl⟩
    exact ⟨(this j s k e).1, fun j' s' k' e' => Option.some.inj ((this j' s' k' e').2.symm.trans (this j s k e).2)⟩
  have round (n) (hn : n < 5) {sp e ks} (hs : (waveKinds t).drop n = (e, sp) :: ks) {pub c w} (b : Wave (F := F) o K st key 4 u qW z n pub c w) :=
    pass_round (o := o) fair.keyed calm hn (tidy n hn.le) (spread_of (q := lqW (ora o) t univ u qW n) j₀ (hfly n hn.le) fun j => hs ▸ kd n j) (hfly (n + 1) hn) b
  obtain ⟨w₈, c₈, e₈, b₈⟩ := round 0 (by decide) rfl b₇
  obtain ⟨w₉, c₉, e₉, b₉⟩ := round 1 (by decide) rfl b₈
  obtain ⟨wa, ca, ea, ba⟩ := round 2 (by decide) rfl b₉
  obtain ⟨wb, cb, eb, bb⟩ := round 3 (by decide) rfl ba
  obtain ⟨wc, cc, ec, pc, ac, vc, atc, sc⟩ := round 4 (by decide) rfl bb
  obtain ⟨-, a₈, v₈, -, s₈⟩ := b₈
  refine ⟨cc, ac, w₈, wc, ?_, pc.trans (p₆.trans p₅), atc, fun j => by rw [(s₈ j).1]; rfl, fun j => ⟨_, (sc j).1⟩⟩
  unfold onwardAt; dsimp only
  rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
  refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o e₆).trans
    ((ran_then o ((ran_then o e₇).trans e₈)).trans ((ran_then o ((ran_then o ((ran_then o ((ran_then o e₉).trans ea)).trans eb)).trans ec)).trans ?_))))
  exact ran_lift o ..
end MoulinMajority.Sealed.Seen.Wide
