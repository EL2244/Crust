import MoulinMajority.Sealed.Keys.Witness.Again
import MoulinMajority.Sealed.Keys.Layer
import MoulinMajority.Sealed.Witness.Signs
/-! # The batch and the online phase of Sealed/Witness on given shares -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf share holding)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

attribute [local irreducible] pickOffset least
theorem Again.signs {key : KeyInfo} {xs w s} {cy : ℕ → Vals} (home : key.committee = 0) (hT0 : key.t = 0) (hp : Path Task.plan fineTable Play.init xs (w, (s, false)))
    (hfit : BatchBase (w, (s, false)) key) (c0 : cy 0 = 0) (sh : ∀ j, s.share (tb key) j = some (curve 1 cy ((trio 1).point j))) {W dec} (hW : Wire.Undoes W dec) :
    ∃ (T : Table (trio 1)) (N : ℕ), ∀ o : Tables (trio 1), ora o = fineTable → (∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) →
      (∀ k u p a b, o (.inr (.streams (o (.inr (.keyed k (.run (o (.inr (.hash (.rid (tb key) u)))) p)))) a b)) = T a b) →
      let F := Keys.formOf W; let st (i : Party (trio 1)) : Store (trio 1) := ([(i, key, curve 1 cy ((trio 1).point i))], 0, 0)
      let z : Request (types (trio 1) Unit) := ⟨holding (trio 1) Unit F.level [key] key, univ, [], .attempts [0]⟩
      ∃ σ c a, ran o (network F dec key 4 N batchReplies z none) ⟨⟨([], ()), []⟩, fun i => (st i, {}), ()⟩ = (some σ, c) ∧ At c st [z] (tb key) a ∧
        ∀ msg, fixed fineTable (KeyOnly.accepts hash 55 (key.pk 0) msg σ) = .pure True := by
  obtain ⟨T, N, κ, x, -, hbe, hN, hx, -, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
  obtain ⟨-, nar⟩ := decodes (trio 1) (trio_ok 1) (by decide)
  have hbl := batch_late_of (batch_nofail' fineTable key xs w s hp hfit T _ N _ hbe)
  choose p hpd using hbl.ends
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  refine ⟨T, n + 1 + 1, fun o' ho hδ hT => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : (x : Point (trio 1)) → x.Ans, o' = fun z => match z with | .inl z => fineTable z | .inr x => g x :=
    ⟨fun x => o' (.inr x), funext fun z => by cases z; exacts [congrFun ho _, rfl]⟩
  set o : Tables (trio 1) := fun z => match z with | .inl z => fineTable z | .inr x => g x
  intro F st z
  let u := keepB T (fun _ => 0) batchReplies univ key 4 w.committed (n + 1 + 1 - 1) (fun _ => κ) s
  let q₀ (j) := batchQ (tb key) key (D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)) κ.revealed j
  have hs (i) : share (st i).1 (whole (trio 1) key 4) i = s.share (tb key) i := by rw [sh]; simp [st, Sessions.share, State.share, Task.parties]
  have fair : Again.Fair F o (fun _ => 0) st dec key 4 T batchReplies (n + 1 + 1) := ⟨fun _ _ => rfl, rfl, hδ, hT, hbe.calm,
    fun k => by unfold batchReplies; split_ifs <;> rfl, hW, fun i => (nar _ _ _ i (tb_ok key home)).1, fun i => (nar _ _ _ i (tb_ok key home)).2,
    fun i => ⟨tb_ok key home, rfl, mem_univ _, by rw [hs, sh]; rfl⟩⟩
  obtain ⟨th, nn, y, c₀, w₁, c₁, e₀, e₁, b₁⟩ := Sealed.Seen.Again.before_one fair ([], ())
  obtain ⟨x₂, c₂, e₂, b₂⟩ := Sealed.Seen.Again.before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := Sealed.Seen.Again.commit_round (u := u) (q₀ := q₀) fair (Nat.succ_ne_zero _) hbe.done (fun j => by
    simp only [u, keepB, entryAt, Nat.add_sub_cancel, own_ge_two (tb key) T _ batchReplies rfl hbe.long j, passed_zero hfit.2.2.2, hs, Pi.zero_apply, add_zero]; rfl)
    (fun _ => rfl) b₂
  have hq : ∀ j, EveryL (Calm1L (tb key)) Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ (tb key) fineTable univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq fineTable (tb key) univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := hbl.calm.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain ⟨x₄, c₄, e₄, b₄⟩ := (load_round (o := o) (u := u) (n := 0) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq fineTable (tb key) univ u q₀ 0) ⟨0, by decide⟩ (fly 0 (by decide)) (hk 0)) b₃).1 fun j => by
    obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
    obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
    have ev := (lateAt_everyQ (tb key) fineTable univ u q₀ hq 0 j).1
    have en : Each Narrow (lq fineTable (tb key) univ u q₀ 0 j) := by
      rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (fair.load j _ _) fun _ => trivial)
    rw [e₀] at ev en
    have := each_served fineTable (en.2 (lateView (tb key) univ u (lq fineTable (tb key) univ u q₀ 0)).broadcast (lateGot (tb key) univ u (lq fineTable (tb key) univ u q₀ 0) j))
    rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
    exact ⟨s₁, k₁, e, this.1 _⟩
  obtain ⟨x₅, c₅, a₅, rid, e₅, p₅, -, at₅, s₅⟩ := (load_round (o := o) (u := u) (n := 1) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq fineTable (tb key) univ u q₀ 1) ⟨0, by decide⟩ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  have fld (j x) (h1 : x ≠ .key) (h2 : x ≠ .pad) : u j x = κ.out j (own' (tb key) T (fun _ => 0) j) x := keepB_field hbe hfit.2.2.2 s j x h1 h2
  obtain ⟨hfly, calm, ⟨d₂, z₂, o₂⟩, d₆, z₆, o₆⟩ := wave_data (key := key) u p (K := fun m => withKey (K m) (cy m)) (fun j x hx => by
      simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (fld j (.cross 0) nofun nofun).trans (hK j _ (.inl rfl))
      · exact (fld j (.nonce 0) nofun nofun).trans (hK j _ (.inr (.inl rfl)))
      · exact (fld j (.noise 0) nofun nofun).trans (hK j _ (.inr (.inr rfl)))
      · simp only [u, keepB, update_self]; rw [sh j]; rfl)
    (fun j => (pool_shown fineTable hfit hbe j (hpd j)).1) (fun i j => pool_d fineTable hfit hbe i j (hpd i) (hpd j))
    (fun d => (gv_at _ _ _ hu0 hn0 c0).trans h0) hj (fun j k => by rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k) c0
  let qW := waveQ₀ fineTable p ⟨tb key, []⟩ [0] []
  obtain ⟨w₇, c₇, e₇, b₇⟩ := sign_round (o := o) (q₀ := qW) fair.keyed (l := [key]) (fun _ => rfl) rfl at₆ s₅
    (fun j => ⟨nofun, by decide, by simp, fun τ hτ => by
      obtain rfl := List.mem_singleton.1 hτ; exact (pool_shown fineTable hfit hbe j (hpd j)).2 0 (by rw [hx]; rfl)⟩) fun j => by
    obtain ⟨s₀, k₀, e⟩ := hfly 0 (by decide) j
    refine ⟨s₀, k₀, e, Eq.trans ?_ e⟩
    obtain ⟨k, e', -⟩ := signing_start (tb key) j (p j) [0] []
    simp only [lqW, lateAtW, waveQ₀, waveQ, e']; rfl
  have ls (j) : Lists [false, true, true, true, true, false] (qW j) := by
    have := (lists_signing (tb key) (mem_univ j) (p j) [0] []).bind (ks' := []) (f := fun _ => .done (none : Option ReadyBatch)) fun _ => rfl
    obtain ⟨k, e', -⟩ := signing_start (tb key) j (p j) [0] []
    rw [show (signing (tb key) j (p j) [0] [] >>= fun _ => .done (none : Option ReadyBatch)) = _ from e'] at this
    simp only [qW, waveQ₀, waveQ, e']; exact this _
  have kd (n j) := kinds_lqW (tb key) fineTable univ u qW _ (fun j => (waveQ_facts (tb key) j (p j) [0] [] _).1) (fun j => (waveQ_facts (tb key) j (p j) [0] [] _).2) n j
  have tidy (n) (hn : n ≤ 5) (j s k) (e : lqW fineTable (tb key) univ u qW n j = .send s k) :
      Tidy s ∧ ∀ j' s' k', lqW fineTable (tb key) univ u qW n j' = .send s' k' → s'.lists = s.lists := by
    have (j s k) (e : lqW fineTable (tb key) univ u qW n j = .send s k) : Tidy s ∧ ([false, true, true, true, true, false].drop n).head? = some s.lists := by
      have := lists_lqW fineTable (tb key) univ u ls j n fun m v => hfly m (by omega) j
      rw [e] at this
      obtain ⟨b, ks, e₁, e₂, t, -⟩ := this
      exact ⟨t, by rw [e₁, e₂]; rfl⟩
    exact ⟨(this j s k e).1, fun j' s' k' e' => Option.some.inj ((this j' s' k' e').2.symm.trans (this j s k e).2)⟩
  have round (n) (hn : n < 5) {sp e ks} (hs : (waveKinds (tb key)).drop n = (e, sp) :: ks) {pub c w} (b : Wave (F := F) o (fun _ => 0) st key 4 u qW z n pub c w) :=
    pass_round (o := o) fair.keyed calm hn (tidy n hn.le) (spread_of (q := lqW fineTable (tb key) univ u qW n) ⟨0, by decide⟩ (hfly n hn.le) fun j => hs ▸ kd n j) (hfly (n + 1) hn) b
  obtain ⟨w₈, c₈, e₈, b₈⟩ := round 0 (by decide) rfl b₇
  obtain ⟨w₉, c₉, e₉, b₉⟩ := round 1 (by decide) rfl b₈
  obtain ⟨wa, ca, ea, ba⟩ := round 2 (by decide) rfl b₉
  obtain ⟨wb, cb, eb, bb⟩ := round 3 (by decide) rfl ba
  obtain ⟨wc, cc, ec, pc, ac, vc, atc, sc⟩ := round 4 (by decide) rfl bb
  obtain ⟨-, a₈, v₈, -, s₈⟩ := b₈
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  have fin : eval fineTable (finish (tb key) key [] w₈ wc) = some σ := by
    have y₂ : (fit (trio 1).point (tb key).parties (tb key).f fun i => (w₈ i).body.toCoordinator) = some d₂ := by
      rw [tb_f, show w₈ = _ from funext fun j => (s₈ j).1]; exact z₂
    have y₆ : (fit (trio 1).point (tb key).parties (tb key).f fun i => (wc i).body.toCoordinator) = some d₆ := by
      rw [tb_f, show wc = _ from funext fun j => (sc j).1]; exact z₆
    unfold finish; dsimp only
    rw [if_pos ⟨fun i => by rw [(sc i).1], by rw [y₂]; rfl, by rw [y₆]; rfl⟩, y₂, y₆]
    simp only [eval_bind, eval_pure, Option.getD_some, o₂, o₆, steer_fine fine_h, Option.map_some]
    exact congrArg (fun v => some (Correct.assemble _ _ _ v)) (zero_add _)
  have all : ran o (network F dec key 4 (n + 1 + 1) batchReplies z none) ⟨⟨([], ()), []⟩, fun i => (st i, {}), ()⟩ = (some σ, cc) := by
    refine (ran_then o e₀).trans ((ran_then o (ran_pure o () c₀)).trans ((ran_then o e₁).trans ?_))
    unfold onward; dsimp only
    rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o e₆).trans
      ((ran_then o ((ran_then o e₇).trans e₈)).trans ((ran_then o ((ran_then o ((ran_then o ((ran_then o e₉).trans ea)).trans eb)).trans ec)).trans ?_))))
    exact (ran_lift o ..).trans (congrArg (·, cc) fin)
  exact ⟨σ, cc, ac, all, atc, fun msg => accepted_fine key hT0 _ msg _ fun _ => rfl⟩
end MoulinMajority.Sealed.Seen
