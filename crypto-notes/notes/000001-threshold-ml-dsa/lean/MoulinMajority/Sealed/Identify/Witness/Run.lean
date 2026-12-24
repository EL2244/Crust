import MoulinMajority.Sealed.Identify.Witness.RunHub
import MoulinMajority.Sealed.Identify.Witness.RunBatch
import MoulinMajority.Sealed.Identify.Witness.Reads
import MoulinMajority.Sealed.Identify.Witness.Told
import MoulinMajority.Witness.PhaseBesideCoordinator.All
/-! # The coordinator leads a batch and a phase -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More hiding Goes
open MoulinMajority.Witness.Beside hiding first
open MoulinMajority.Linking.Mch hiding At
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

abbrev first : Party (trio 1) := Beside.first
theorem keyed' (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ (key : KeyInfo) (xs l : List (Move (trio 1))) (w : World (trio 1)) (s : State (trio 1)) (c : ℕ → Vals),
    key.committee = 0 ∧ Path Task.plan g Play.init xs (w, (s, false)) ∧ BatchBase (w, (s, false)) key ∧ l.countP startsBatch = 0 ∧
    ((), w, s) ∈ (fixed g ((drive l).serve Sessions.core GameState.init)).support ∧ c 0 = 0 ∧ (first, key) ∈ s.reports ∧
    ∀ j, s.share (tb key) j = some (curve 1 c ((trio 1).point j)) := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, -, c, c0, hc⟩ := key_zero_at g hA
  obtain ⟨xs, w, s, hp, -, hruns, hst, hrep, hfit, hfrom⟩ := key_fits_from he hl
  obtain ⟨-, l, no, -, m⟩ := Sessions.driven_path (trio_ok 1) hp.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, (hruns b mb).1⟩
  refine ⟨key, xs, l, w, s, c, hl.home, hp.1, hfit, no, m, c0, hrep _, fun j => ?_⟩
  obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
  have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
  simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
  rw [hfrom x (List.mem_of_find?_eq_some hx), e, hc]
theorem pool_key (g : Oracles) {key : KeyInfo} {w' : World (trio 1)} {sM : State (trio 1)} (hbase : BatchBase (w', (sM, false)) key) {T δ N κ}
    (hbe : BatchEarly key T δ batchReplies N κ) (j : Party (trio 1)) {p : ReadyBatch} (hp : lq g (tb key) univ (keepB T δ batchReplies univ key 4 w'.committed (N - 1) κ sM)
      (fun j => batchQ (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j) 2 j = .done (some p)) : p.key = key := by
  obtain ⟨A, hone⟩ := load_one planned g key w' sM hbase T δ N κ hbe
  obtain ⟨c, k, -, -, h1, hk⟩ := hone j
  rw [lq_succ_of_fly g _ _ _ _ h1, hk] at hp
  generalize lateGot _ _ _ _ _ = l at hp
  cases hf : fit (trio 1).point (tb key).parties (tb key).f l with
  | none => simp only [fitted, hf, Option.elim] at hp; cases hp
  | some c => rw [fitted_some hf] at hp; cases hp; rfl
/-- A course of the coordinator's code is a course of the game. -/
theorem play_goes {key l W} {o : Tables (trio 1)} {z : GameState (trio 1)} (m : (((), fun k => decide (k = key)), z) ∈ (fixed (ora o) ((watching key l).serve Sessions.core GameState.init)).support)
    (B : Cheaters (⟨watching key l, fun _ _ => 3, W⟩ : Form (trio 1) Unit)) (rd n) {y h s}
    (g : Goes o B (do let a ← askCorrupt {}; pure (a.key, ← lifetime rd (pubOf z.2 key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) {}
      (B.first (pubOf z.2 key, fun _ => none), ⟨⟨pubOf z.2 key, []⟩, fun i => (stores z.2 key i, {}), ()⟩) y h s) :
    (((y.1, y.2.1, y.2.2, h.missed), h.read), s.2) ∈ (fixed o ((model _).play (trio 1).corrupt (B.joined rd n))).support := by
  rw [Model.play, fixed_then]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf z.2 key, fun i => (stores z.2 key i, {}), ()), ?_, ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_then, fixed_via _ (ora o) o fun _ => rfl]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · simp only [show (trio 1).corrupt = ∅ from rfl, notMem_empty, if_false, toList_empty, List.map_nil, Cheaters.joined, Cheaters.opened, Hop.via_map, Common.serve_map]
    erw [serve_around]
    simp only [Functor.map_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, g, rfl⟩

attribute [local irreducible] pickOffset least Goes
theorem passes : Passes := by
  obtain ⟨key, xs, l, w, s, cy, home, hp, hfit, no, m, c0, rep, sh⟩ := keyed' fineTable fun _ _ _ _ => rfl
  obtain ⟨T, N, κ, x, hplain, hbe, hN, hx, -, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes (trio 1) (trio_ok 1) (by decide)
  have hbl := batch_late_of (batch_nofail' fineTable key xs w s hp hfit T _ N _ hbe)
  choose p hpd using hbl.ends
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  let o : Tables (trio 1) := table fineTable T
  let F : Form (trio 1) Unit := ⟨watching key l, fun _ _ => 3, W⟩
  let u := keepB T (fun _ => 0) batchReplies univ key 4 w.committed (n + 1 + 1 - 1) (fun _ => κ) s
  let q₀ (j) := batchQ (tb key) key (D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)) κ.revealed j
  let z : Request (types (trio 1) Unit) := ⟨holding (trio 1) Unit F.level (pubOf s key).1 key, univ, [], .attempts [0]⟩
  have fair : Fair F o (fun _ => 0) (stores s key) dec key 4 T batchReplies (n + 1 + 1) := ⟨fun _ _ => rfl, rfl,
    fun _ _ _ i _ => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose_spec, fun _ _ _ => rfl, hbe.calm,
    fun k => by unfold batchReplies; split_ifs <;> rfl, hW, fun i => (nar _ _ _ i (tb_ok key home)).1, fun i => (nar _ _ _ i (tb_ok key home)).2,
    fun i => admits home (sh i)⟩
  let a : Answer (trio 1) := ⟨fun _ => .nothing, ∅, fun _ => 0, fun _ => (0, 0), key, 4, some ([0], []), true, textSearch, 0⟩
  have long := (Later.stage_length ((member_done (t := tb key) rfl).1 (hbe.done first))).2 rfl
  rw [List.length_map, L_length] at long
  have fl (k) (v : k < n + 1 + 1) (j) : ∃ m k', Witness.after (tb key) j (L (tb key) T (fun _ => 0) batchReplies k) = .send m k' := let ⟨m, k', e, _⟩ := hbe.calm.fly k v j (mem_univ j); ⟨m, k', e⟩
  have J : Judge o key 4 T batchReplies (o (.inr (.bindSeed 0 0 first 0))) := by
    refine ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ _ _ => rfl, ⟨Iio 4, (show #(Iio (4 : Fin 64)) = 4 ∧ ∀ c ∈ Iio (4 : Fin 64), c.val < 4 + 4 by decide),
      by rw [show (Iio (4 : Fin 64)).image (·.val) = range 4 by decide]; rfl⟩, fun i => ?_, fun lg b hb => ?_, fun i hi k hk => ?_⟩
    · obtain ⟨m, k, e⟩ := fl 2 (by omega) i
      obtain ⟨s, a, b⟩ := third_told (t := tb key) rfl i ((V (tb key) T (fun _ => 0) batchReplies 0).broadcast, (V (tb key) T (fun _ => 0) batchReplies 0).broadcast.list)
        ((V (tb key) T (fun _ => 0) batchReplies 1).broadcast, (V (tb key) T (fun _ => 0) batchReplies 1).broadcast.list) []
      cases (sent_after _ _ e).symm.trans a
      simp only [Seen.bodies, nextBody, e, b]; exact hplain.field (t := tb key) i rfl
    · obtain ⟨c, hc, v⟩ := (audit_passes (trio_ok 1) (tb_ok key home) rfl T (fun _ => 0) batchReplies rfl (fl 3 (by omega)) { lg with dither := fun _ => 0 } rfl).2
      refine ⟨c, by rw [funext hb]; exact hc, fun g hg => ?_⟩
      have hr : (V (tb key) T (fun _ => 0) batchReplies 2).broadcast.rows = fun _ _ => false := rfl
      simpa only [hr, Bool.false_eq_true, filter_false, sum_empty] using v g hg
    · obtain ⟨m, k', e⟩ := fl 3 (by omega) i
      have := (after_three univ key 4 le_rfl i _ _ _ e (own' (tb key) T (fun _ => 0) i)).2
      simp only [Seen.bodies, nextBody, e, this, Plan.audit]
      rw [if_pos ⟨hi, hk⟩]; rfl
  obtain ⟨c₀, w₁, c₁, e₀, e₁, b₁, deal⟩ := first_round fair J.bind (pubOf s key)
  obtain ⟨cN, x₃, c₃, b₃, ih⟩ := early_all (a := a) (z := z) (σ := false) (i := first) (u := u) (q₀ := q₀) rfl fair J hbe.done (fun j => by
    simp only [u, keepB, entryAt, Nat.add_sub_cancel, own_ge_two (tb key) T _ batchReplies rfl hbe.long j, passed_zero hfit.2.2.2, share_stores, Pi.zero_apply, add_zero]; rfl)
    (fun _ => rfl) n 1 (by omega) one_ne_zero b₁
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
  obtain ⟨x₅, c₅, a₅, rid, e₅, p₅, qu, at₅, s₅⟩ := (load_round (o := o) (u := u) (n := 1) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq fineTable (tb key) univ u q₀ 1) ⟨0, by decide⟩ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd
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
      Seen.Tidy s ∧ ∀ j' s' k', lqW fineTable (tb key) univ u qW n j' = .send s' k' → s'.lists = s.lists := by
    have (j s k) (e : lqW fineTable (tb key) univ u qW n j = .send s k) : Seen.Tidy s ∧ ([false, true, true, true, true, false].drop n).head? = some s.lists := by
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
  obtain ⟨wc, cc, ec, bc⟩ := round 4 (by decide) rfl bb
  have said {n pub c w} (b : Wave (F := F) o (fun _ => 0) (stores s key) key 4 u qW z n pub c w) : ∃ y : Party (trio 1) → Party (trio 1) → Sessions.Mac,
      ∀ j, w j = .clear (Seen.bodyOf (lqW fineTable (tb key) univ u qW n j) (u j)) (y j) := let ⟨_, _, _, _, v⟩ := b; ⟨_, fun j => (v j).1⟩
  obtain ⟨y₇, v₇⟩ := said b₇; obtain ⟨y₈, v₈⟩ := said b₈; obtain ⟨y₉, v₉⟩ := said b₉; obtain ⟨ya, va⟩ := said ba; obtain ⟨yb, vb⟩ := said bb; obtain ⟨yc, vc⟩ := said bc
  obtain ⟨pc, ac, vv, atc, sc⟩ := bc
  obtain ⟨cd, ed, pd, atd⟩ := refused (o := o) atc (tb key) (0, 0)
  have onc (j) : ∀ x ∈ read4, u j x = curve 1 (fun m => withKey (K m) (cy m) x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (fld j (.cross 0) nofun nofun).trans (hK j _ (.inl rfl))
    · exact (fld j (.nonce 0) nofun nofun).trans (hK j _ (.inr (.inl rfl)))
    · exact (fld j (.noise 0) nofun nofun).trans (hK j _ (.inr (.inr rfl)))
    · simp only [u, keepB, update_self]; rw [sh j]; rfl
  have shown (j) := pool_shown fineTable hfit hbe j (hpd j)
  have hgo (j) : WaveGo fineTable (fun j => (0, u j)) p ⟨tb key, []⟩ [0] [] j :=
    wave_fits_fine (tb key) univ u p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; show _ ≤ #(univ : Finset (Fin 3)); decide) (fun j => (shown j).1) (X := fun m => withKey (K m) (cy m) (.nonce 0)) (C := fun m => withKey (K m) (cy m) (.noise 0))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j => pool_d fineTable hfit hbe j first (hpd j) (hpd first)) (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j))
      ((gv_at _ _ _ hu0 hn0 c0).trans h0) hj _ (fun _ => rfl) j
  obtain ⟨cz, hcz⟩ := fit_of_curve (s := univ) fun j _ => lin_keep lin_zPoints z_reads (onc j)
  let rd : Reader (trio 1) := fun _ _ _ m => some (dec m)
  have su : (first :: seats.tail).toFinset = univ := by decide
  have one : ∃ H, Goes o (Identify.calm F a z) (batch rd (pubOf s key).1 (first :: seats.tail) first key 4 1) {} (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩)
      (none, true) H (true, cc) := by
    let H₀ : Held (trio 1) := { procs := (first :: seats.tail).map (·, 0) }
    obtain ⟨H₁, g₁, q₁⟩ := ends_gather (a := a) (z := z) (h := H₀) (σ := false) rfl rfl (v := { task := some (tb key) }) (.inl nofun) rfl true e₀
    obtain ⟨_, ⟨h₂, x₂, rfl, nt, t₂, r₂⟩, H₂, g₂, q₂⟩ := ih c₀ 
      { log := { rounds := [(fun _ => {}, {})] }, nonces := fun j => (Seen.fresh o (stores s key) (tb key) j).nonce, th := _,
        rid := o (.inr (.hash (.rid (tb key) fun j => (Seen.fresh o (stores s key) (tb key) j).nonce))) } _ H₁ rfl
      ⟨rfl, fun v => absurd v (by omega), fun k v v' => absurd v' (by omega)⟩ e₁ fun _ => deal
    obtain ⟨-, _, _, -, ca₃⟩ := b₃
    obtain ⟨-, _, _, -, ca₄⟩ := b₄
    obtain ⟨_, ⟨p₀, h₃, rfl, hp₀⟩, H₃, g₃, q₃⟩ := load_hub (a := a) (z := z) (H := H₂) (σ := false) (i := first) rfl fair.dith hfit hbe hbl (by omega) t₂ r₂ ca₃ e₄ ca₄ e₅ qu
    obtain rfl : p₀ = p first := by cases hp₀.symm.trans (hpd first); rfl
    obtain ⟨_, rfl, H₄, g₄, q₄⟩ := wave_hub (a := a) (z := z) (H := H₃) (σ := true) (i := first) (h := h₃) (rd := rd) rfl rfl (fun j => (0, u j)) p (fun j => (shown j).1)
      (fun j k => by dsimp only; rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k) hgo hcz (c := fun n => [c₇, c₈, c₉, ca, cb, cc].getD n cc) (w := fun n => [w₇, w₈, w₉, wa, wb, wc].getD n wc)
      (y := fun n => [y₇, y₈, y₉, ya, yb, yc].getD n yc) e₇ (fun n v => by interval_cases n; exacts [v₇, v₈, v₉, va, vb, vc]) fun n v => by
        interval_cases n; exacts [e₈, e₉, ea, eb, ec]
    have word : h₂.log.rounds[3]?.elim 0 (·.2.broadcast.word) = ((D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)).reply 4).word := by
      obtain ⟨y, a, b, -⟩ := nt.2.2 3 (by omega) (by omega)
      have e := replies_get (tb key) (own' (tb key) T fun _ => 0) batchReplies (show 3 < n + 1 + 1 by omega)
      simp only [Option.mem_def.1 a, Option.elim_some, b, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
    refine ⟨H₄, ?_⟩
    unfold batch
    rw [su]
    refine (ask_calm (fun v => by cases v.2.2.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_neg (sorted_empty fun j => by exact ⟨rfl, nofun, nofun⟩)]
    simp only [show (Task.batch univ key 4 : Task (trio 1)).parties = univ from rfl, only_univ]
    refine (Finds.point _ _ _).bind ((Finds.point _ _ _).bind ((Finds.point _ _ _).bind (Goes.bind g₂ ?_)))
    dsimp only
    rw [if_pos (show (Task.batch univ key 4 : Task (trio 1)).slots = 0 from rfl), word]
    refine g₃.bind ?_
    simp only [phases]
    refine (ask_approve (by rw [q₃, q₂, q₁]; nofun) e₆).bind ?_
    rw [show a.request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using (shown first).2 0 (by rw [hx]; rfl))]
    dsimp only
    rw [pool_key fineTable hfit hbe first (hpd first)]
    exact g₄.bind ((ask_calm (fun v => by cases v.1) rfl).bind (.pure _))
  obtain ⟨H₄, g₄⟩ := one
  have two : ∃ y H, Goes o (Identify.calm F a z) (batch rd (pubOf s key).1 (first :: seats.tail) first key 4 0) H₄ (true, cc) (some y, false) H (true, cd) ∧
      y.blamed = [] ∧ y.disputes = [] ∧ y.misfit = none ∧ y.silent ≠ [] := by
    obtain ⟨H₁, g₁, -⟩ := ends_gather (a := a) (z := z) (h := { H₄ with procs := H₄.procs ++ (first :: seats.tail).map (·, 0) }) (σ := true) rfl rfl
      (v := { task := some (tb key) }) (.inl nofun) rfl true ed
    refine ⟨sorted univ univ (fun _ => .nothing) fun _ x => x matches .nonce _, H₁, ?_, by simp [sorted], by simp [sorted], rfl,
      List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), rfl⟩)⟩
    unfold batch
    rw [su]
    refine (ask_calm (fun v => by cases v.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), rfl⟩)))))]
    exact .pure _
  obtain ⟨y, H₅, g₅, f₅⟩ := two
  obtain ⟨P, S, all⟩ : ∃ P S, Goes o (Identify.calm F a z) (do let a ← askCorrupt {}; pure (a.key, ← lifetime rd (pubOf s key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {})) {}
      (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩) (key, P, [(S, y)]) H₅ (true, cd) := by
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y, if y.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (ask_calm (fun v => v.2.1 rfl) rfl).bind (Goes.bind ?_ (.pure _))⟩
    show Goes o _ (lifetime rd _ key 4 (1 + 1) {}) _ _ _ _ _
    rw [lifetime]
    refine (ask_calm (fun v => v.2.1 rfl) rfl).bind ?_
    rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    have l₂ : Goes o (Identify.calm F a z) (lifetime rd (pubOf s key).1 key 4 1 { allowed := seats }) H₄ (true, cc) (Selector.note 0 { allowed := seats } (first :: seats.tail) y,
        [(if y.misfit.isSome then first :: seats.tail else (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, y)]) H₅ (true, cd) := by
      simp only [lifetime]
      refine (ask_calm (fun v => by cases v.1) rfl).bind ?_
      rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
      exact Goes.bind g₅ ((Goes.pure _).bind (.pure _))
    exact Goes.bind g₄ (Goes.bind l₂ (.pure _))
  have pub : cd.log.pub = pubOf s key := pd.trans (pc.trans (p₆.trans p₅))
  have quiet : Law.Calls startsBatch F.driver 0 := Law.calls_map.2 (by
    have := telling_calls (key := key) startsBatch 0 le_rfl l [] false
    rwa [no, Nat.mul_zero, Nat.zero_mul] at this)
  have reads : Reads F rd := reads_of_narrow (trio_ok 1) (by decide) hW (plain_of_small fun ρ => (card_le_univ _).trans_lt (by
    show Fintype.card (Fin 3) < 2 * ((3 - 1) / 2) + 3; decide))
  have told : Reported F := told_sound rfl
  have play := play_goes (o := o) (z := (w, s)) (told_path m ⟨_, rep⟩) (Identify.calm F a z) rd 2 all
  have kept : key ∈ cd.log.pub.1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 first (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    rw [pub]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have last (i) : ∃ p ∈ (cd.state i).2.procs 0, p.t = .batch univ key 4 ∧ ∃ b ∈ p.memory.phases 1, ∃ s ∈ b.log.head?, s.1.echo = ∅ := by
    obtain ⟨_, et, _, _, a₀, b, s₀, k, _, hb, _, _, e, hon⟩ := sc i
    have := kd 5 i
    rw [show lqW fineTable (tb key) univ u qW 5 i = _ from e] at this
    obtain ⟨_, _, _, e', v, -⟩ := this
    cases e'
    exact ⟨ac i, (atd.state i).2.2, et, b, hb, _, hon.2, v⟩
  exact ⟨trio 1, F, rd, a, z, o, trio_ok 1, rfl, rfl, quiet, reads, told, _, play, kept, atd.budget (g := ⟨1, by decide⟩) (mem_univ _) one_ne_zero, ⟨S, y, rfl, f₅⟩, last⟩
end MoulinMajority.Sealed.Identify
