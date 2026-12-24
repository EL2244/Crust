import MoulinMajority.Sealed.Identify.Witness.Run
import MoulinMajority.Sealed.Identify.Witness.EndsHub
import MoulinMajority.Sealed.Identify.Witness.Finish
import MoulinMajority.Sealed.Identify.Proof.EndsOwn
import MoulinMajority.Sealed.Identify.Witness.EndsStatement
import MoulinMajority.Witness.Runs.MoreSigAll
/-! # The coordinator with the log leads a batch and a phase -/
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

theorem owns_ran {G V α} {D : Form G V} {o : Tables G} {t c u} (p : Net D α) : ∀ {z y z'}, ran o p z = (y, z') → Sure.Owns t c u (z, []) → Sure.Owns t c u (z', []) := by
  induction p with
  | ret a => intro z y z' e b; cases e; exact b
  | draw q k ih => exact fun e b => ih _ e b
  | ask x k ih => exact fun {z} _ _ e b => ih _ (z := (Sure.does o x (z, [])).2.1) ((eval_bind ..).symm.trans e) (Sure.owns_steady.1 x (z, []) b)
theorem play_kept {key l W} {o : Tables (trio 1)} {z : GameState (trio 1)} (m : (((), fun k => decide (k = key)), z) ∈ (fixed (ora o) ((watching key l).serve Sessions.core GameState.init)).support)
    (B : Cheaters (⟨watching key l, fun _ _ => 3, W⟩ : Form (trio 1) Unit)) (rd n) {y h s}
    (g : Goes o B (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept rd (pubOf z.2 key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) {}
      (B.first (pubOf z.2 key, fun _ => none), ⟨⟨pubOf z.2 key, []⟩, fun i => (stores z.2 key i, {}), ()⟩) y h s) :
    ((((y.1, y.2.1.1, y.2.1.2, h.missed), y.2.2), h.read), s.2) ∈ (fixed o ((model _).play (trio 1).corrupt (B.kept rd n))).support := by
  have e {G V} {D : Form G V} (B : Cheaters D) {γ : Type} (p : Prog (Threshold.Move (layered D) ⊕ Held G × Seen G V) (Two Threshold.Move.Reply fun _ => Answer G) γ) (σ : B.σ) (c) :
      (p.serve (fun
        | .inl x, s => .ask x fun y => .ret (y, s)
        | .inr x, s => do
          let y ← B.act x s
          x.2.salt.elim (pure y) fun _ => (fun v => ({ y.1 with salt := v }, y.2)) <$> sample (unif Common.Dig)) σ :
          Prog (Threshold.Move (layered D)) Threshold.Move.Reply _).serve (model D).answer c = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (around B) (σ, c) := by
    induction p generalizing σ c with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b σ c)
    | ask x k ih =>
      rcases x with x | x
      · show (model D).answer x c >>= _ = _ <$> ((_ <$> (model D).answer x c) >>= _)
        rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 σ r.2)
      · show Prog.serve _ ((B.act x σ >>= _) >>= _) c = _ <$> ((Prog.serve _ (B.act x σ) c >>= _) >>= _)
        rw [LawfulMonad.bind_assoc, serve_then, LawfulMonad.bind_assoc, _root_.map_bind]
        refine congrArg _ (funext fun y => ?_)
        cases x.2.salt with
        | none => exact ih _ _ _
        | some u => exact congrArg (Prog.draw _) (funext fun v => ih _ _ _)
  rw [Model.play, fixed_then]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf z.2 key, fun i => (stores z.2 key i, {}), ()), ?_, ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_then, fixed_via _ (ora o) o fun _ => rfl]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · simp only [show (trio 1).corrupt = ∅ from rfl, notMem_empty, if_false, toList_empty, List.map_nil, Cheaters.kept, Common.serve_map]
    erw [e]
    simp only [Functor.map_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, g, rfl⟩
attribute [local irreducible] pickOffset least in
theorem formed_fine (t : Task (trio 1)) {p : ReadyBatch} {part : ℕ → Both Fq} {v₂ v₃ v₄ v₅ : Vals} {key} (hT : p.key.t = 0) (img : (p.image 0).getD 0 = 0) (p0 : (part 0).1 = 0)
    (acc : (v₄ 0).1 = 1) (z0 : v₅ = 0) (pk : p.key = key) : let y : Moulin.Proof.Pick := ⟨least t.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    fixed fineTable (formed t p part [0] [] [0, 0, v₂, v₃, v₄, v₅] 0) = .pure (some (0, y, Correct.assemble (key.pk 0) (enc' 14 0) y (Correct.offset y.k), True, True)) := by
  intro y
  subst pk z0
  have nd (x : Ask) : fixed fineTable (Sessions.answered x) = .pure (x.at fineTable) := by
    rw [show Sessions.answered x = x.code by cases x <;> rfl]; exact fixed_eval _ (noDraw_code x)
  have wt : (fun τ : ℕ => ([0].idxOf? τ).map fun n => enc' 14 fun k : Fin (6 * 256) => (([0, 0, v₂, v₃, v₄, 0] : List Vals).getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k) 0 =
      some (enc' 14 0) := congrArg (fun v => some (enc' 14 v)) (funext fun k => by rw [img]; simp)
  have pick (mu W) (e : W 0 = some (enc' 14 0)) : (Ask.offsets t.row 0 mu W).at fineTable 0 = some y := by
    unfold Ask.at Ask.code
    rw [eval_map, eval_each]
    simp only [show (0 : ℕ) < 32 by norm_num, dif_pos, e, Option.elim, steer_fine fine_h, y]
  unfold formed
  rw [Hop.fixed_bind, show fixed fineTable (call (Box.Ora.a p.key.rho)) = .pure 0 from rfl, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind]
  have e := pick ((Ask.spend p.key 0 []).at fineTable) (fun τ : ℕ => ([0].idxOf? τ).map fun n => enc' 14 fun k : Fin (6 * 256) =>
    (([0, 0, v₂, v₃, v₄, 0] : List Vals).getD 1 0 (1536 * n + k)).2 + (p.image τ).getD 0 k) wt
  generalize Ask.at fineTable (.offsets ..) = P at e
  dsimp only at wt ⊢
  rw [e, wt]
  have live : [0].filter (fun τ => decide (P τ ≠ none)) = [0] := List.filter_cons_of_pos (by rw [e]; simp)
  have taken : [0].filter (fun τ => decide ((([0, 0, v₂, v₃, v₄, 0] : List Vals).getD 4 0 ([0].idxOf τ)).1 = 1)) = [0] := List.filter_cons_of_pos (by simpa using acc)
  simp only [live, taken]
  rw [show ((fun k : Fin (5 * 256) => (([0, 0, v₂, v₃, v₄, 0] : List Vals).getD 5 0 (1280 * [0].idxOf 0 + k)).2) + Correct.offset y.k + (part 0).1) = Correct.offset y.k by
    rw [p0]; funext k; simp, Hop.fixed_bind]
  erw [accepted_fine p.key hT t.row [] _ fun _ => rfl]
  rw [PMF.pure_bind]
  simp only [List.mem_singleton]; rfl
attribute [local irreducible] pickOffset least Goes
theorem logs : Logs := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, hp, hfit, -, m, c0, rep, sh, every⟩ := keyed_all fineTable fun _ _ _ _ => rfl
  obtain ⟨T, N, κ, x, hplain, hbe, hN, hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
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
  have hq : ∀ j, EveryL (Calm1L (tb key)) MoulinMajority.Witness.Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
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
  have zl (j) (_ : j ∈ univ) : zPoints (u j) = curve 1 (fun m => zPoints (withKey (K m) (cy m))) ((trio 1).point j) := lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have three : 1 + 1 ≤ #(univ : Finset (Party (trio 1))) := by show _ ≤ #(univ : Finset (Fin 3)); decide
  have z0 : cz 0 = 0 := by
    rw [fit_unique trio_point_inj (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _)]
    refine z_at _ (fun k => ?_) c0
    have e := fit_unique (x := (trio 1).point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) three (l := fun _ => (0 : Vals))
      (c' := fun m => ofQ fun k => (withKey (K m) (cy m) (.nonce 0) k).2) (fit_zero_some _ _ _).choose_spec (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [vals_curve_snd] at this ⊢
        exact ((congrArg (fun v => (v k).2) (fld j (.nonce 0) nofun nofun)).trans (hq0 j k)).symm.trans this)) 0 (Nat.zero_le _)
    exact congrArg (fun v => (v k).2) (e.symm.trans (fit_zero_at (trio 1).point univ trio_point_inj (fun a _ => trio_point_le a) 1 three
      (fun _ _ => rfl) (fit_zero_some _ _ _).choose_spec))
  let rd : Reader (trio 1) := fun _ _ _ m => some (dec m)
  have su : (first :: seats.tail).toFinset = univ := by decide
  have one : ∃ H, ∃ part : ℕ → Both Fq, ∃ v₂ v₃ v₄, part 0 = 0 ∧ (v₄ 0).1 = 1 ∧ Goes o (Identify.calm F a z) (batchKept rd (pubOf s key).1 (first :: seats.tail) first key 4 1) {}
      (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩)
      ((none, true), [.load (tb key) (fun _ => 0) key (some (p first)), .phase (tb key) (fun _ => 0) (p first) part [0] [] [0, 0, v₂, v₃, v₄, cz 0]]) H (true, cc) := by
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
    obtain ⟨v₂, v₃, v₄, acc, H₄, g₄, q₄⟩ := kept_hub (a := a) (z := z) (H := H₃) (σ := true) (i := first) (h := h₃) (rd := rd) rfl rfl (fun j => (0, u j)) p (fun j => (shown j).1)
      (fun j k => by dsimp only; rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k) hgo hcz (c := fun n => [c₇, c₈, c₉, ca, cb, cc].getD n cc) (w := fun n => [w₇, w₈, w₉, wa, wb, wc].getD n wc)
      (y := fun n => [y₇, y₈, y₉, ya, yb, yc].getD n yc) e₇ (fun n v => by interval_cases n; exacts [v₇, v₈, v₉, va, vb, vc]) fun n v => by
        interval_cases n; exacts [e₈, e₉, ea, eb, ec]
    have word : h₂.log.rounds[3]?.elim 0 (·.2.broadcast.word) = ((D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)).reply 4).word := by
      obtain ⟨y, a, b, -⟩ := nt.2.2 3 (by omega) (by omega)
      have e := replies_get (tb key) (own' (tb key) T fun _ => 0) batchReplies (show 3 < n + 1 + 1 by omega)
      simp only [Option.mem_def.1 a, Option.elim_some, b, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
    refine ⟨H₄, publicNonce (tb key) h₂.log κ.revealed, v₂, v₃, v₄, ?_, acc, ?_⟩
    · obtain ⟨y, a, -, b⟩ := nt.2.2 2 (by omega) (by omega)
      have rs (k) : h₂.log.roundingSum (tb key) k = 0 := sum_eq_zero fun i _ => by rw [Option.mem_def.1 a, Option.elim_some, b, J.zero]; rfl
      simp only [publicNonce, rs, hx, Option.getD_some, rounded_zero _ hx0, show (tb key).slots = 0 from rfl, if_true, add_zero]
      refine Prod.ext ?_ ?_ <;> funext k <;> simp [both, modq]
    unfold batchKept
    rw [su]
    refine (ask_calm (fun v => by cases v.2.2.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_neg (sorted_empty fun j => by exact ⟨rfl, nofun, nofun⟩)]
    simp only [show (Task.batch univ key 4 : Task (trio 1)).parties = univ from rfl, only_univ]
    refine (Finds.point _ _ _).bind ((Finds.point _ _ _).bind ((Finds.point _ _ _).bind (Goes.bind g₂ ?_)))
    dsimp only
    rw [if_pos (show (Task.batch univ key 4 : Task (trio 1)).slots = 0 from rfl), word]
    refine g₃.bind (Goes.bind (a := ((none, true), [.phase (tb key) (fun _ => 0) (p first) (publicNonce (tb key) h₂.log κ.revealed) [0] [] [0, 0, v₂, v₃, v₄, cz 0]])) ?_ (.pure _))
    simp only [phasesKept]
    refine (ask_approve (by rw [q₃, q₂, q₁]; nofun) e₆).bind ?_
    rw [show a.request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using (shown first).2 0 (by rw [hx]; rfl))]
    dsimp only
    rw [pool_key fineTable hfit hbe first (hpd first)]
    exact g₄.bind ((ask_calm (fun v => by cases v.1) rfl).bind ((Goes.pure _).bind (.pure _)))
  obtain ⟨H₄, part, v₂, v₃, v₄, p0, acc, g₄⟩ := one
  have two : ∃ y H, Goes o (Identify.calm F a z) (batchKept rd (pubOf s key).1 (first :: seats.tail) first key 4 0) H₄ (true, cc) ((some y, false), []) H (true, cd) := by
    obtain ⟨H₁, g₁, -⟩ := ends_gather (a := a) (z := z) (h := { H₄ with procs := H₄.procs ++ (first :: seats.tail).map (·, 0) }) (σ := true) rfl rfl
      (v := { task := some (tb key) }) (.inl nofun) rfl true ed
    refine ⟨sorted univ univ (fun _ => .nothing) fun _ x => x matches .nonce _, H₁, ?_⟩
    unfold batchKept
    rw [su]
    refine (ask_calm (fun v => by cases v.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), rfl⟩)))))]
    exact .pure _
  obtain ⟨y, H₅, g₅⟩ := two
  let E : List (Outcome (trio 1)) := [.load (tb key) (fun _ => 0) key (some (p first)), .phase (tb key) (fun _ => 0) (p first) part [0] [] [0, 0, v₂, v₃, v₄, cz 0]]
  obtain ⟨P, S, all⟩ : ∃ P S, Goes o (Identify.calm F a z) (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept rd (pubOf s key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {})) {}
      (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩) (key, (P, [(S, y)]), E) H₅ (true, cd) := by
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y, if y.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (ask_calm (fun v => v.2.1 rfl) rfl).bind (Goes.bind ?_ (.pure _))⟩
    show Goes o _ (lifetimeKept rd _ key 4 (1 + 1) {}) _ _ _ _ _
    rw [lifetimeKept]
    refine (ask_calm (fun v => v.2.1 rfl) rfl).bind ?_
    rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    have l₂ : Goes o (Identify.calm F a z) (lifetimeKept rd (pubOf s key).1 key 4 1 { allowed := seats }) H₄ (true, cc) ((Selector.note 0 { allowed := seats } (first :: seats.tail) y,
        [(if y.misfit.isSome then first :: seats.tail else (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, y)]), []) H₅ (true, cd) := by
      simp only [lifetimeKept]
      refine (ask_calm (fun v => by cases v.1) rfl).bind ?_
      rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
      exact Goes.bind g₅ ((Goes.pure _).bind (.pure _))
    exact Goes.bind g₄ (Goes.bind l₂ (.pure _))
  have pub : cd.log.pub = pubOf s key := pd.trans (pc.trans (p₆.trans p₅))
  have reads : Reads F rd := reads_of_narrow (trio_ok 1) (by decide) hW (plain_of_small fun ρ => (card_le_univ _).trans_lt (by
    show Fintype.card (Fin 3) < 2 * ((3 - 1) / 2) + 3; decide))
  have told : Reported F := told_sound rfl
  have play := play_kept (o := o) (z := (w, s)) (told_path m ⟨_, rep⟩) (Identify.calm F a z) rd 2 all
  have kept : key ∈ cd.log.pub.1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 first (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    rw [pub]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have pk := pool_key fineTable hfit hbe first (hpd first)
  have img : ((p first).image 0).getD 0 = 0 := by
    have word : ((D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)).reply 4).word = 0 := by
      have e := replies_get (tb key) (own' (tb key) T fun _ => 0) batchReplies (show 3 < n + 1 + 1 by omega)
      simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
    rw [pool_image fineTable hfit hbe first (hpd first)]
    funext k
    simp only [word, hx, Option.map_some, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq, fineTable]
  refine ⟨trio 1, F, rd, a, z, o, trio_ok 1, rfl, rfl, reads, told, _, play, tb key, fun _ => 0, p first, part, [], _, 0,
    ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩, Correct.assemble (key.pk 0) (enc' 14 0)
      ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ (Correct.offset (least (tb key).row 0 (enc' 14 0) 0)), by rw [pk], rfl, pk ▸ kept,
    formed_fine (tb key) (pk ▸ hT0) img (by rw [p0]; rfl) acc z0 pk, ?_⟩
  have own : Sure.Owns (D := F) (tb key) (fun _ => 0) u (cd, []) := owns_ran _ ed (owns_ran _ ec (owns_ran _ eb (owns_ran _ ea (owns_ran _ e₉ (owns_ran _ e₈ (owns_ran _ e₇
    fun j _ => let ⟨_, b, _, h₀, _, ow, _⟩ := (s₅ j).2; ⟨_, (at₆.state j).2.2, b, h₀, ow⟩))))))
  have nonce : (both fun k => (Identify.whole (fun i => (cd.state i).2) (tb key) (fun _ => 0) (.nonce 0) k).2) + part 0 = 0 := by
    have uq (j k) : (u j (.nonce 0) k).2 = 0 := by rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k
    have z (k) : (Identify.whole (fun i => (cd.state i).2) (tb key) (fun _ => 0) (.nonce 0) k).2 = 0 := by
      rw [own.whole]
      simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, smul_eq_mul, Prod.snd_mul, uq, mul_zero, sum_const_zero]
    rw [p0, add_zero]; exact Prod.ext (funext fun _ => z _) (funext fun _ => z _)
  dsimp only
  rw [nonce, pk]
  refine ⟨0, ?_, ?_, short_fine key hT0 _⟩
  · simp only [fun i => (atd.state i).1]
    exact (through_zero home hT0 c0 (fun j => hfit.2.2.1 j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)) every).1
  · rw [show modq (0 : Pair).1 = 0 from funext fun _ => Int.cast_zero, Chain.scale_right]; simp [Correct.assemble]
end MoulinMajority.Sealed.Identify
