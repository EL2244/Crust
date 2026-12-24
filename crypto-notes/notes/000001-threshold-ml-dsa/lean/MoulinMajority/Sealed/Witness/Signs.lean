import MoulinMajority.Sealed.Witness.Forks
import MoulinMajority.Witness.Runs.LiarsHost2
/-! # The network signs -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

/-- The shares and pools of the run of Witness/Correct carry an online phase, whose lists of rounds 2 and 6 open to 0. -/
theorem wave_data {key : KeyInfo} (u : Party (trio 1) → OutputShares) (p : Party (trio 1) → ReadyBatch) {K : ℕ → OutputShares}
    (onc : ∀ j, ∀ x ∈ read4, u j x = curve 1 (K · x) ((trio 1).point j)) (hA : ∀ j, (p j).A = 0) (hd : ∀ i j, (p i).maskedKey = (p j).maskedKey)
    (hv : ∀ d, (gvPoints (tb key) d (fun _ => some Live.fineBall) [0] (K 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp)) (hj : ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j)
    (hq : ∀ j k, (u j (.nonce 0) k).2 = 0) (hk : K 0 .key = 0) : let q := lqW fineTable (tb key) univ u (waveQ₀ fineTable p ⟨tb key, []⟩ [0] [])
    (∀ n ≤ 5, ∀ j, ∃ s k, q n j = .send s k) ∧ LCalmW fineTable (tb key) univ u (waveQ₀ fineTable p ⟨tb key, []⟩ [0] []) 5 ∧
    (∃ c, (fit (trio 1).point univ 1 fun j => (bodyOf (q 1 j) (u j)).toCoordinator) = some c ∧ c 0 = 0) ∧
    ∃ c, (fit (trio 1).point univ 1 fun j => (bodyOf (q 5 j) (u j)).toCoordinator) = some c ∧ c 0 = 0 := by
  intro q
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  have three : 1 + 1 ≤ #(univ : Finset (Party (trio 1))) := by rw [Finset.card_fin]; simp [trio]
  have hgo : ∀ j, WaveGo fineTable (fun j => (0, u j)) p ⟨tb key, []⟩ [0] [] j := fun j =>
    wave_fits_fine (tb key) univ u p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; exact three) hA (X := (K · (.nonce 0))) (C := (K · (.noise 0))) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j => hd j j₀)
      (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) (hv _) hj _ (fun _ => rfl) j
  have he : ∀ j, EveryL (Calm1L (tb key)) AnyAsk (waveQ₀ fineTable p ⟨tb key, []⟩ [0] [] j) := fun j => (waveQ_facts (tb key) j (p j) [0] [] _).1
  have hk' : ∀ j, Kinds (waveKinds (tb key)) (waveQ₀ fineTable p ⟨tb key, []⟩ [0] [] j) := fun j => (waveQ_facts (tb key) j (p j) [0] [] _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, q n j = .send f k := fun n hn j =>
    fly_of_nofailW (tb key) fineTable _ _ _ he hk' univ (by show n < 6; omega) j (wave_nofail_of fineTable _ p _ [0] [] hgo n hn j)
  refine ⟨hfly, lcalm_ofW (tb key) fineTable u _ 5 he (fun n hn j _ => hfly n hn.le j)
    fun n _ i _ j _ _ _ _ _ hi hj => align_ofW (tb key) fineTable _ _ _ he hk' _ n i j hi hj, ?_, ?_⟩
  · have z (j) : (bodyOf (q 1 j) (u j)).toCoordinator = 0 := by
      obtain ⟨f, k, e, -, b⟩ := wave_two_step fineTable (tb key) j (p j) [0] [] (muAt fineTable (p j) [])
        (heardAtW fineTable (tb key) univ u (waveQ₀ fineTable p ⟨tb key, []⟩ [0] []) 0 j)
      rw [show q 1 j = _ from (lqW_walk ..).trans e, bodyOf, b, hA, signW_zero (hq j)]
      funext k; simp [cut]
    obtain ⟨c, hc⟩ := fit_zero_some (trio 1).point univ 1
    exact ⟨c, by simp only [z, hc], fit_zero_at _ _ trio_point_inj (fun a _ => trio_point_le a) _ three (fun _ _ => rfl) hc⟩
  · have z (j) : (bodyOf (q 5 j) (u j)).toCoordinator = zPoints (u j) := by
      obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
      obtain ⟨f, k, e, b⟩ := wave_sends_six fineTable (tb key) j (p j) [0] [] (muAt fineTable (p j) [])
        (heardAtW fineTable (tb key) univ u (waveQ₀ fineTable p ⟨tb key, []⟩ [0] []) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
      have tk : takenW fineTable (tb key) (p j) [0] (muAt fineTable (p j) []) c2 c4 = [0] := by
        unfold takenW at ht ⊢
        rw [liveW_fine (tb key) fine_h] at ht ⊢
        by_cases c : (c4 0 (List.idxOf 0 [0])).1 = 1
        · exact List.filter_cons_of_pos (by simpa using c)
        · exact absurd (List.filter_cons_of_neg (by simpa using c)) ht
      rw [show q 5 j = _ from (lqW_walk ..).trans e, bodyOf, b, tk, zPoints]
      refine congrArg ofQ (funext fun k => ?_)
      rw [byTry_one, byTry_one]
      unfold signZ
      rw [chalW_fine (tb key) fine_h]
    have zl (j) (_ : j ∈ univ) : zPoints (u j) = curve 1 (fun m => zPoints (K m)) ((trio 1).point j) := lin_keep lin_zPoints z_reads (onc j)
    obtain ⟨cz, hcz⟩ := fit_of_curve zl
    have nx0 (k) : (K 0 (.nonce 0) k).2 = 0 := by
      have e := fit_unique (x := (trio 1).point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) three (l := fun _ => (0 : Vals))
        (c' := fun m => ofQ fun k => (K m (.nonce 0) k).2) (fit_zero_some _ _ _).choose_spec (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
          have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
          rw [vals_curve_snd] at this ⊢
          exact (hq j k).symm.trans this)) 0 (Nat.zero_le _)
      exact congrArg (fun v => (v k).2) (e.symm.trans (fit_zero_at (trio 1).point univ trio_point_inj (fun a _ => trio_point_le a) 1 three
        (fun _ _ => rfl) (fit_zero_some _ _ _).choose_spec))
    refine ⟨cz, by simp only [z, hcz], ?_⟩
    rw [fit_unique trio_point_inj (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _), z_at _ nx0 hk]

/-- The table of the run, with any answers P at the other points. -/
def anyTable {G : Setup} (g : Oracles) (T : Table G) (P : (x : Point G) → x.Ans) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither x y z i c) => table g T (.inr (.dither x y z i c))
  | .inr x => P x
theorem alike_eq {G : Setup} {g : Oracles} {T : Table G} {o} (h : Alike (table g T) o) : o = anyTable g T fun x => o (.inr x) := by
  funext z
  rcases z with z | x
  · exact h.1 z
  · cases x <;> first | rfl | exact h.2.1 .. | exact h.2.2 ..
attribute [local irreducible] pickOffset least
theorem whole_run : ∃ (F : Form (trio 1) Unit) (dec : _) (T : Table (trio 1)) (key : KeyInfo) (N : ℕ) (z : Request (types (trio 1) Unit)),
    Law.Calls startsBatch F.driver 0 ∧ F.wire.Undoes dec ∧ ∀ P twin, (∀ i ∈ twin, i.val = 0) → let o := anyTable fineTable T P
    ∃ σ cc, (some σ, cc) ∈ (fixed o ((model F).play (trio 1).corrupt fun _ => network F dec key 4 N batchReplies z twin)).support ∧
      Signed F o key z (some σ, cc) ∧ (∃ msg, ∀ level, fixed o ((model F).unapproved level ⟨z.share, msg, σ⟩ cc) = .pure True) ∧ ∀ i ∈ twin, Twinned cc i := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, hp, hfit, no, m, c0, sh⟩ := keyed fineTable fun _ _ _ _ => rfl
  obtain ⟨T, N, κ, x, -, hbe, hN, hx, -, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes (trio 1) (trio_ok 1) (by decide)
  have hbl := batch_late_of (batch_nofail' fineTable key xs w s hp hfit T _ N _ hbe)
  choose p hpd using hbl.ends
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  let F := form l key W
  let u := keepB T (fun _ => 0) batchReplies univ key 4 w.committed (n + 1 + 1 - 1) (fun _ => κ) s
  let q₀ (j) := batchQ (tb key) key (D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)) κ.revealed j
  let z : Request (types (trio 1) Unit) := ⟨holding (trio 1) Unit F.level (pubOf s key).1 key, univ, [], .attempts [0]⟩
  refine ⟨F, dec, T, key, n + 1 + 1, z, Law.calls_map.2 (no ▸ drive_calls startsBatch l), hW, fun P twin ht => ?_⟩
  intro o
  have fair : Fair F o (fun _ => 0) (stores s key) dec key 4 T batchReplies (n + 1 + 1) := ⟨fun _ _ => rfl, rfl,
    fun _ _ _ i _ => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose_spec, fun _ _ _ => rfl, hbe.calm,
    fun k => by unfold batchReplies; split_ifs <;> rfl, hW, fun i => (nar _ _ _ i (tb_ok key home)).1, fun i => (nar _ _ _ i (tb_ok key home)).2,
    fun i => admits home (sh i)⟩
  obtain ⟨th, nn, y, c₀, c₀', w₁, c₁, e₀, e₀', e₁, b₁, tw⟩ := before_one fair (pubOf s key) twin ht
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (q₀ := q₀) fair (Nat.succ_ne_zero _) hbe.done (fun j => by
    simp only [u, keepB, entryAt, Nat.add_sub_cancel, own_ge_two (tb key) T _ batchReplies rfl hbe.long j, passed_zero hfit.2.2.2, share_stores, Pi.zero_apply, add_zero]; rfl)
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
  obtain ⟨w₇, c₇, e₇, b₇⟩ := sign_round (o := o) (q₀ := qW) fair.keyed (l := (pubOf s key).1) (fun i => by
      simp only [stores, pubOf, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl) rfl at₆ s₅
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
  have round (n) (hn : n < 5) {sp e ks} (hs : (waveKinds (tb key)).drop n = (e, sp) :: ks) {pub c w} (b : Wave (F := F) o (fun _ => 0) (stores s key) key 4 u qW z n pub c w) :=
    pass_round (o := o) fair.keyed calm hn (tidy n hn.le) (spread_of (q := lqW fineTable (tb key) univ u qW n) ⟨0, by decide⟩ (hfly n hn.le) fun j => hs ▸ kd n j) (hfly (n + 1) hn) b
  obtain ⟨w₈, c₈, e₈, b₈⟩ := round 0 (by decide) rfl b₇
  obtain ⟨w₉, c₉, e₉, b₉⟩ := round 1 (by decide) rfl b₈
  obtain ⟨wa, ca, ea, ba⟩ := round 2 (by decide) rfl b₉
  obtain ⟨wb, cb, eb, bb⟩ := round 3 (by decide) rfl ba
  obtain ⟨wc, cc, ec, pc, ac, vc, atc, sc⟩ := round 4 (by decide) rfl bb
  obtain ⟨-, a₈, v₈, -, s₈⟩ := b₈
  have pub : cc.log.pub = pubOf s key := pc.trans (p₆.trans p₅)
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
  have rest : ran o (onward F dec key 4 (n + 1 + 1) batchReplies z (th, w₁)) c₁ = (some σ, cc) := by
    unfold onward; dsimp only
    rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o e₆).trans
      ((ran_then o ((ran_then o e₇).trans e₈)).trans ((ran_then o ((ran_then o ((ran_then o ((ran_then o e₉).trans ea)).trans eb)).trans ec)).trans ?_))))
    exact (ran_lift o ..).trans (congrArg (·, cc) fin)
  have all : ran o (network F dec key 4 (n + 1 + 1) batchReplies z twin) ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩ = (some σ, cc) :=
    (ran_then o e₀).trans ((ran_then o e₀').trans ((ran_then o e₁).trans rest))
  have mk : key ∈ (pubOf s key).1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 ⟨0, by decide⟩ (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have hon (h c) : (model F).Honest cc.log h c := ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, v, _⟩ => atc.clean i v⟩
  have some' {P} (a : (model F).Enough cc.log z.share P) : ∃ c, P c := by
    by_contra v
    exact absurd (le_trans a (card_le_card (t := ∅) fun c m => (mem_filter.1 m).2.elim (fun u => (v ⟨c, u⟩).elim) fun u => (u (hon _ c)).elim)) (by show ¬ 3 ≤ 0; decide)
  have stays {strict new} (a : (model F).Agreed cc.log strict z.share new) : False := by
    obtain ⟨aux, a⟩ := a
    obtain ⟨c, i, -, run, _, _, m⟩ : ∃ c, cc.log.Party c fun i => ∃ run, cc.log.Started i run (.reshare z.share new aux) := by
      cases strict
      exacts [let ⟨c, _, u⟩ := a; ⟨c, u⟩, some' a]
    obtain ⟨_, e⟩ := (atc.mute _ _ _ _ _ m).2 _ rfl; cases e
  have prot (strict) : (model F).Protects cc.log strict z.share := by
    refine ⟨.inl ⟨key, pub ▸ mk, by rw [pub], fun k v _ => ?_⟩, fun h v => ?_⟩
    · rw [pub] at v ⊢
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 v
      rw [show y.2.1 = key from of_decide_eq_true (List.mem_filter.1 my).2]
      exact ⟨rfl, Nat.le_add_right ..⟩
    obtain rfl : h = z.share := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays a).elim
    have e : {c ∈ z.share.com.parties | ¬ (model F).Honest cc.log z.share c} = ∅ := filter_eq_empty_iff.2 fun c _ v => v (hon _ c)
    exact ⟨by rw [e]; show 0 < 3; decide, by rw [e]; exact Nat.zero_le _⟩
  have valid (level msg) : fixed o ((model F).valid cc.log level ⟨z.share, msg, σ⟩) = .pure True := by
    have acc : fixed fineTable (KeyOnly.accepts hash 55 (key.pk 0) msg σ) = .pure True := accepted_fine key hT0 _ msg _ fun _ => rfl
    show fixed o ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [fixed_bind, fixed_via _ fineTable o fun _ => rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
  have budget := atc.budget (g := ⟨1, by decide⟩) (mem_univ _) one_ne_zero
  obtain ⟨msg, new⟩ := Infinite.exists_notMem_finset (cc.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none).toFinset
  have fresh {c r} (a : cc.log.Approved c r) : r.msg ≠ msg := fun e => by
    obtain ⟨i, -, run, _, _, m⟩ := a
    exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, congrArg some e⟩))
  refine ⟨σ, cc, all ▸ play_mem o rfl (z := (w, s)) m _, ⟨σ, rfl, budget, pub ▸ mk, by rw [pub], valid 4 _⟩, ⟨msg, fun level => ?_⟩,
    fun i u => (tw i u).later (by have := grows o (onward F dec key 4 (n + 1 + 1) batchReplies z (th, w₁)) c₁; rwa [rest] at this)⟩
  show fixed o ((model F).valid cc.log level ⟨z.share, msg, σ⟩ >>= _) = _
  rw [fixed_bind, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, fun h v u => ?_⟩)
  obtain rfl : h = z.share := by
    clear u
    induction v with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact (stays a).elim
  fin_cases level
  · obtain ⟨r, f, c, -, a⟩ := u; exact fresh a f.2
  · obtain ⟨c, r, f, a⟩ := some' u; exact fresh a f.2
  · obtain ⟨r, f, a⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a f.2
  · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a f.2
  · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a f.2
theorem signs : Signs := by
  obtain ⟨F, dec, T, key, N, z, q, hW, h⟩ := whole_run
  refine ⟨trio 1, F, dec, table fineTable T, key, N, batchReplies, z, trio_ok 1, rfl, q, hW, fun o a => ?_⟩
  obtain ⟨σ, cc, m, u, -⟩ := h (fun x => o (.inr x)) none nofun
  rw [← alike_eq a] at m u
  exact ⟨_, m, u⟩
theorem signs_beside : SignsBesideCopy := by
  obtain ⟨F, dec, T, key, N, z, q, hW, h⟩ := whole_run
  refine ⟨trio 1, F, dec, table fineTable T, key, N, batchReplies, z, ⟨0, by decide⟩, trio_ok 1, rfl, q, hW, fun o a => ?_⟩
  obtain ⟨σ, cc, m, u, -, v⟩ := h (fun x => o (.inr x)) (some ⟨0, by decide⟩) (by rintro _ ⟨⟩; rfl)
  rw [← alike_eq a] at m u
  obtain ⟨y, t, rid, n, e, v⟩ := v _ rfl
  exact ⟨_, m, u, y, t, rid, n, e, fun g => v g.2⟩
theorem full_support {G : Setup} (o : Tables G) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with z | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
theorem wins : Wins := by
  obtain ⟨F, dec, T, key, N, z, q, -, h⟩ := whole_run
  obtain ⟨σ, cc, m, ⟨_, -, b, -⟩, ⟨msg, u⟩, -⟩ := h (fun x => x.law.support_nonempty.some) none nofun
  generalize anyTable fineTable T _ = o at m u
  refine ⟨trio 1, F, fun _ => (fun y => ⟨z.share, msg, y.getD σ⟩) <$> network F dec key 4 N batchReplies z none, trio_ok 1, q, fun level => ?_⟩
  rw [forgery, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Model.play, fixed_bind] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_map, Model.game, fixed_bind, Model.play, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(⟨z.share, msg, σ⟩, cc), (PMF.mem_support_bind_iff ..).2 ⟨x, mx, ?_⟩, ?_⟩, by simp⟩
  · dsimp only at m ⊢
    rw [Threshold.serve_map', fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
  · dsimp only
    rw [fixed_bind, u, PMF.pure_bind]
    exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, b⟩).symm
end MoulinMajority.Sealed.Seen
