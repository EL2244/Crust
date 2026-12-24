import MoulinMajority.Sealed.Identify.Witness.FinishStatement
import MoulinMajority.Sealed.Identify.Witness.FinishFrame
import MoulinMajority.Sealed.Identify.Witness.Run
import MoulinMajority.Sealed.Witness.Signs
import MoulinMajority.Proof.Correct.Phase
/-! # The network names a finished phase -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More hiding Goes
open MoulinMajority.Linking.Mch hiding At
open MoulinMajority.Correct (picksAt fails fails_eq assemble Accepted offset)
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

section
variable {G : Setup} {V' : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Common.Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ N n d : ℕ} {T : Table G} {r : ℕ → Broadcast G} {c c' : Config (layered F)} {pub : (types G V').Pub} {x x' : Common.Dig × (Party G → Word G)}
theorem ends_pos {A last y} (o : Tables G) (m : (y, c) ∈ (fixed o ((model F).play G.corrupt A)).support)
    (h : fixed (ora o) (last y c.log (fun i => (c.state i).1.1) fun i => (c.state i).2) = .pure true) : 0 < ends F A last := by
  rw [ends, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩, by simp⟩
  dsimp only
  rw [fixed_map, fixed_via _ (ora o) o fun _ => rfl, h, PMF.pure_map]
  exact (PMF.mem_support_pure_iff ..).2 (by simp)
theorem fails_true {v : Correct.Phase G} {held good} {g : Oracles} {z : GameState G} {p wt} {ok : Prop} (hp : picksAt g v v.τ = some p)
    (hw : v.digits (g (.a v.key.rho)) v.τ = some wt) (tk : v.τ ∈ v.taken (picksAt g v)) {a y} (H : held z (g (.a v.key.rho)) (picksAt g v) a y)
    (acc : fixed g (KeyOnly.accepts hash 55 (v.key.pk (g (.a v.key.rho))) v.msg (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p))) = .pure ok)
    (bad : ¬ good z (g (.a v.key.rho)) a y p (assemble (v.key.pk (g (.a v.key.rho))) wt p (v.z (picksAt g v) p)) ok) : fixed g (fails v held good z) = .pure true := by
  rw [fails_eq, hp, hw]
  dsimp only
  rw [Up.fixed_bind, acc, PMF.pure_bind, Up.fixed_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨tk, a, y, H, bad⟩)
theorem first_same (h : Fair F o K st dec key n₀ T r N) {th u y w} (e : ran o (greet F (whole G key n₀)) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = ((th, u, y), c))
    (e' : ran o (toAll F 0 fun _ => .first u fun _ => y) c = (w, c')) : Same c' [{}] := fun j b mb => by
  obtain ⟨c₀, e₀, -, at', -⟩ := greet_ran (D := F) (o := o) (pub := pub) h.admits
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj (e₀.symm.trans e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj e₁).2
  obtain ⟨k, ek⟩ := Witness.after_one (whole G key n₀) T none' r j rfl
  obtain ⟨_, _, eb⟩ := eval_begin (D := F) (o := o) rfl (h.admits j) h.streams rfl ek
  have := at'.stepped (o := o) (fun _ => .first (fun i => (Seen.fresh o st (whole G key n₀) i).nonce) fun _ => o (.inr (.hash (.part 0 0 none)))) j
  rw [e', (take_first (by rfl) (by rfl)).trans eb] at this
  obtain ⟨⟨⟩, -⟩ | ⟨_, _, v, v'⟩ := this
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj v)
  cases v'.symm.trans mb
  rfl
/-- All machines stand on one list of common parts, whose words are 0. -/
def Level (c : Config (layered F)) : Prop := ∃ l, Same c l ∧ ∀ y ∈ l, y.word = 0
theorem Level.next {P P' : Party G → Sessions.Memory G → Prop} {a a' rid rid' d' sp y} (h : Level c) (b : Round (st := st) c (whole G key n₀) a rid x.1 d P)
    (e : ran o (relay F dec (whole G key n₀) sp y x) c = (x', c')) (b' : Round (st := st) c' (whole G key n₀) a' rid' x'.1 d' P') (hP : ∀ j m, P j m → Poised m)
    (hy : y.word = 0) : Level c' ∧ ∀ j, ((a j).memory.phases 0).isSome → (a' j).memory.batch = (a j).memory.batch := by
  obtain ⟨l, s, w⟩ := h
  obtain ⟨y', e', s', k⟩ := relay_same b.at' (fun j => ⟨(b.stand j).1.live, hP _ _ (b.stand j).2⟩) e b'.at' (fun j => (b'.stand j).1.live) s
  exact ⟨⟨_, s', List.forall_mem_cons.2 ⟨e'.trans hy, w⟩⟩, k⟩
theorem early_poised (j m) (h : Early G key n₀ T r n j m) : Poised m :=
  let ⟨a, s, k, e, _, ht, _, _, _, _, hon⟩ := h; ⟨a, by rw [e], .inl ⟨by rw [e], ⟨_, _, _, ht⟩, s, k, hon⟩⟩
theorem late_poised {u q₀} (j m) (h : Seen.Late o key n₀ u q₀ n j m) : Poised m := let ⟨a₀, a, s, k, hb, hp, _, _, _, _, _, hon⟩ := h; ⟨a₀, hb, .inr ⟨a, s, k, hp, hon⟩⟩
theorem level_steps (h : Fair F o K st dec key n₀ T r N) (hr : ∀ n, (r n).word = 0) : ∀ (k n : ℕ) {c : Config (layered F)} {x}, n ≠ 0 → n + k < N →
    Before o K st dec key n₀ T r n pub c x → Level c → ∃ x' c', ran o (relays F dec (whole G key n₀) r k n x) c = (x', c') ∧
      Before o K st dec key n₀ T r (n + k) pub c' x' ∧ Level c'
  | 0, _, c, x, _, _, b, l => ⟨x, c, rfl, b, l⟩
  | k + 1, n, _, _, h0, hn, b, l => by
    obtain ⟨x', c', e, b'⟩ := before_step h h0 (by omega) b
    obtain ⟨x'', c'', e', b'', l''⟩ := level_steps h hr k (n + 1) (Nat.succ_ne_zero _) (by omega) b'
      (let ⟨_, _, _, u, _⟩ := b; let ⟨_, _, _, u', _⟩ := b'; (l.next u e u' early_poised (hr n)).1)
    exact ⟨x'', c'', (ran_then o e).trans e', by rwa [Nat.add_right_comm] at b'', l''⟩
theorem lastAt_body (q y) : (lastAt (G := G) q y).2 = Seen.bodyOf q y := by cases q <;> rfl
end

theorem keyed_all (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ (key : KeyInfo) (xs l : List (Move (trio 1))) (w : World (trio 1)) (s : State (trio 1)) (c : ℕ → Vals),
    key.committee = 0 ∧ key.t = 0 ∧ Path Task.plan g Play.init xs (w, (s, false)) ∧ BatchBase (w, (s, false)) key ∧ l.countP startsBatch = 0 ∧
    ((), w, s) ∈ (fixed g ((drive l).serve Sessions.core GameState.init)).support ∧ c 0 = 0 ∧ (first, key) ∈ s.reports ∧
    (∀ j, s.share (tb key) j = some (curve 1 c ((trio 1).point j))) ∧ ∀ x ∈ s.stored, x.2.2 = curve 1 c ((trio 1).point x.1) := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT0, c, c0, hc⟩ := key_zero_at g hA
  obtain ⟨xs, w, s, hp, -, hruns, hst, hrep, hfit, hfrom⟩ := key_fits_from he hl
  obtain ⟨-, l, no, -, m⟩ := Sessions.driven_path (trio_ok 1) hp.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, (hruns b mb).1⟩
  refine ⟨key, xs, l, w, s, c, hl.home, hT0, hp.1, hfit, no, m, c0, hrep _, fun j => ?_, fun x mx => by rw [hfrom x mx, hc]⟩
  obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
  have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
  simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
  rw [hfrom x (List.mem_of_find?_eq_some hx), e, hc]
theorem reply_word {G : Setup} {d : Transcript G} (h : ∀ y ∈ d.past, y.word = 0) (n) : (d.reply n).word = 0 := by
  rw [Transcript.reply, List.getD_eq_getElem?_getD]
  rcases e : d.past.reverse[n - 1]? with _ | y
  exacts [rfl, h y (List.mem_reverse.1 (List.mem_of_getElem? e))]
theorem play_net {key l W α} {o : Tables (trio 1)} {z : GameState (trio 1)}
    (m : (((), fun k => decide (k = key)), z) ∈ (fixed (ora o) ((watching key l).serve Sessions.core GameState.init)).support)
    (p : Net (⟨watching key l, fun _ _ => 3, W⟩ : Form (trio 1) Unit) α) : ran o p ⟨⟨pubOf z.2 key, []⟩, fun i => (stores z.2 key i, {}), ()⟩ ∈
      (fixed o ((model _).play (trio 1).corrupt fun _ => p)).support := by
  rw [Model.play, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf z.2 key, fun i => (stores z.2 key i, {}), ()), ?_, by
    rw [show (trio 1).corrupt = ∅ from rfl, toList_empty]; exact Seen.eval_mem o _⟩
  show _ ∈ (fixed o (_ >>= _)).support
  rw [fixed_bind, fixed_via _ (ora o) o fun _ => rfl]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, m, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem gram_nought (r : Row) : keyAndGram r 0 = 0 ∧ Proof.Passes r 0 := by
  have p (n : ℕ) (j : Fin n) : Common.part (0 : Vec n ℤ) j = 0 := rfl
  have g : Proof.gram r 0 = 0 := by funext k; simp [Proof.gram, Proof.paired, p, Shared.Gauss.times]
  exact ⟨by funext i; simp [keyAndGram, cut, g, flat, nth], by simp [Proof.Passes, gram', g, sides]⟩
theorem through_zero {s : State (trio 1)} {key : KeyInfo} {c : ℕ → Vals} (home : key.committee = 0) (T0 : key.t = 0) (c0 : c 0 = 0)
    (st : ∀ j, ∃ v, (j, key, v) ∈ s.stored) (all : ∀ x ∈ s.stored, x.2.2 = curve 1 c ((trio 1).point x.1)) :
    Through (fun i => (stores s key i).1) 0 key 0 ∧ ∀ k, Through (fun i => (stores s key i).1) 0 key k → (modq k.1 : Vec 5 Fq) = 0 := by
  have f1 : (trio 1).f key.committee = 1 := by rw [home]; rfl
  refine ⟨⟨by simp [InRange, Common.size], (gram_nought _).2, by rw [T0]; funext i; simp [Common.image, Chain.app_zero, modq], c, c0.trans (gram_nought _).1.symm,
    fun j _ => ?_⟩, fun k ⟨_, _, _, c', e, h⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := st j
    obtain rfl : v = curve 1 c ((trio 1).point j) := all _ hv
    rw [f1]
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, if_pos rfl⟩
  have : c' 0 = c 0 := curve_unique (x := (trio 1).point) (s := univ) trio_point_inj (fun a _ => trio_point_le a) (f := 1) (by decide) (fun j _ => by
    obtain ⟨y, my, ey⟩ := List.mem_map.1 (h j (mem_sdiff.2 ⟨by rw [home, trio_on_zero]; exact mem_univ _, notMem_empty _⟩))
    split_ifs at ey with u
    · subst ey; rw [f1] at my; exact all _ (List.mem_filter.1 my).1
    · exact (u (congrArg (·.1) ey)).elim) 0 (Nat.zero_le _)
  funext i
  have v := congrArg (fun z : Vals => (z i).2) (e.symm.trans (this.trans c0))
  have := i.2
  simpa [keyAndGram, cut, flat, nth, modq, show i.val < 1280 by omega, show i.val < 2816 by omega] using v
/-- What the run gives for the named phase v at the end c. -/
structure Reached (F : Form (trio 1) Unit) (shift : Vals) (n : Party (trio 1) → ℕ × ℕ) (v : Correct.Phase (trio 1)) (c : Config (layered F)) (u : Party (trio 1) → OutputShares)
    (cz : ℕ → Vals) : Prop where
  (done : Finished { v with cz := cz } c.log.pub.1 (fun i => (c.state i).2) n 0 u) (budget : Budget c.log) (last : v.cz = fun m => cz m + shift) (zero : cz 0 = 0)
  (at0 : v.τ = 0) (pub : v.pub = 0) (nonce : v.y u = 0) (vec : v.key.t = 0) (digits : v.digits 0 0 = some (enc' 14 0))
  (pick : picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩) (taken : v.taken (picksAt fineTable v) = [0])
  key : Through (fun i => (c.state i).1.1) 0 v.key 0 ∧ ∀ k, Through (fun i => (c.state i).1.1) 0 v.key k → (modq k.1 : Vec 5 Fq) = 0
attribute [local irreducible] pickOffset least
theorem names : ∃ (F : Form (trio 1) Unit) (dec : _) (T : Table (trio 1)) (key : KeyInfo) (N : ℕ) (z : Request (types (trio 1) Unit)) (d : _) (told : _),
    Law.Calls startsBatch F.driver 0 ∧ Reported F ∧ ∀ shift, ∃ x c u cz, (x, c) ∈ (fixed (table fineTable T) ((model F).play (trio 1).corrupt fun _ =>
      naming F dec key 4 N batchReplies z d told shift)).support ∧ Reached F shift x.1 x.2 c u cz := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, hp, hfit, no, m, c0, rep, sh, all⟩ := keyed_all fineTable fun _ _ _ _ => rfl
  obtain ⟨T, N, κ, x, -, hbe, hN, hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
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
  have plain (k) : (batchReplies k).word = 0 := by unfold batchReplies; split_ifs <;> rfl
  obtain ⟨th, nn, y, c₀, c₀', w₁, c₁, e₀, e₀', e₁, b₁, -⟩ := before_one fair (pubOf s key) none nofun
  obtain rfl : c₀ = c₀' := congrArg Prod.snd e₀'
  obtain ⟨x₂, c₂, e₂, b₂, l₂⟩ := level_steps fair plain n 1 one_ne_zero (by omega) b₁ ⟨_, first_same fair e₀ e₁, by simp⟩
  rw [Nat.add_comm 1 n] at b₂
  have hu (j) : u j = update (κ.out j (own' (tb key) T none' j) + Pi.single .pad (padOver j univ (own' (tb key) T none' j).streams .online)) .key
      ((share (stores s key j).1 (tb key) j).getD 0) := by
    simp only [u, keepB, entryAt, Nat.add_sub_cancel, own_ge_two (tb key) T _ batchReplies rfl hbe.long j, passed_zero hfit.2.2.2, share_stores, Pi.zero_apply, add_zero]; rfl
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (q₀ := q₀) fair (Nat.succ_ne_zero _) hbe.done hu (fun _ => rfl) b₂
  have passed := commit_passed (u := u) (q₀ := q₀) fair (Nat.succ_ne_zero _) hbe.done hu (fun _ => rfl) b₂ e₃ first
  have l₃ : Level c₃ := let ⟨_, _, _, v, _⟩ := b₂; let ⟨_, _, _, v', _⟩ := b₃; (l₂.next v e₃ v' early_poised (plain _)).1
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
  obtain ⟨x₅, c₅, a₅, rid, e₅, p₅, -, r₅⟩ := (load_round (o := o) (u := u) (n := 1) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq fineTable (tb key) univ u q₀ 1) ⟨0, by decide⟩ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd
  obtain ⟨-, a₃, _, r₃, -⟩ := b₃
  obtain ⟨-, a₄, _, r₄, -⟩ := b₄
  obtain ⟨l₄, k₄⟩ := l₃.next r₃ e₄ r₄ late_poised rfl
  obtain ⟨⟨past, same, words⟩, k₅⟩ := l₄.next r₄ e₅ r₅ late_poised rfl
  have kept : (a₅ first).memory.batch = (a₃ first).memory.batch := (k₅ _ (let ⟨_, _, _, _, _, e, _⟩ := (r₄.stand first).2; by rw [e]; rfl)).trans
    (k₄ _ (let ⟨_, _, _, _, _, e, _⟩ := (r₃.stand first).2; by rw [e]; rfl))
  obtain ⟨at₅, s₅⟩ := r₅
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  have same₆ : Same c₆ past := fun j b mb => by cases (at₆.state j).2.2.symm.trans mb; exact same j _ (at₅.state j).2.2
  have fld (j x) (h1 : x ≠ .key) (h2 : x ≠ .pad) : u j x = κ.out j (own' (tb key) T (fun _ => 0) j) x := keepB_field hbe hfit.2.2.2 s j x h1 h2
  have onc (j) : ∀ x ∈ read4, u j x = curve 1 (fun m => withKey (K m) (cy m) x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (fld j (.cross 0) nofun nofun).trans (hK j _ (.inl rfl))
    · exact (fld j (.nonce 0) nofun nofun).trans (hK j _ (.inr (.inl rfl)))
    · exact (fld j (.noise 0) nofun nofun).trans (hK j _ (.inr (.inr rfl)))
    · simp only [u, keepB, update_self]; rw [sh j]; rfl
  have shown (j) := pool_shown fineTable hfit hbe j (hpd j)
  have uq (j k) : (u j (.nonce 0) k).2 = 0 := by rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k
  obtain ⟨hfly, calm, ⟨d₂, z₂, o₂⟩, d₆, z₆, o₆⟩ := wave_data (key := key) u p (K := fun m => withKey (K m) (cy m)) onc (fun j => (shown j).1)
    (fun i j => pool_d fineTable hfit hbe i j (hpd i) (hpd j)) (fun d => (gv_at _ _ _ hu0 hn0 c0).trans h0) hj uq c0
  let qW := waveQ₀ fineTable p ⟨tb key, []⟩ [0] []
  obtain ⟨w₇, c₇, e₇, b₇⟩ := sign_round (o := o) (q₀ := qW) fair.keyed (l := (pubOf s key).1) (fun i => by
      simp only [stores, pubOf, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl) rfl at₆ s₅
    (fun j => ⟨nofun, by decide, by simp, fun τ hτ => by
      obtain rfl := List.mem_singleton.1 hτ; exact (shown j).2 0 (by rw [hx]; rfl)⟩) fun j => by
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
  have trail := pass_trail bb ec bc (pass_trail ba eb bb (pass_trail b₉ ea ba (pass_trail b₈ e₉ b₉ (pass_trail b₇ e₈ b₈
    (sign_trail rfl at₆ s₅ same₆ e₇ b₇)))))
  let q := lqW fineTable (tb key) univ u qW
  have said {n pub c w} (b : Wave (F := F) o (fun _ => 0) (stores s key) key 4 u qW z n pub c w) (j) : (w j).body = Seen.bodyOf (q n j) (u j) := by
    obtain ⟨_, _, _, _, v⟩ := b; rw [(v j).1]; rfl
  obtain ⟨-, d2, -, d4, -, -, -, -, e4, et⟩ : WaveGo fineTable (fun j => (0, u j)) p ⟨tb key, []⟩ [0] [] first :=
    wave_fits_fine (tb key) univ u p (fun j => muAt fineTable (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a)
      (by rw [tb_f]; show _ ≤ #(univ : Finset (Fin 3)); decide) (fun j => (shown j).1) (X := fun m => withKey (K m) (cy m) (.nonce 0)) (C := fun m => withKey (K m) (cy m) (.noise 0))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j => pool_d fineTable hfit hbe j first (hpd j) (hpd first)) (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j))
      ((gv_at _ _ _ hu0 hn0 c0).trans h0) hj _ (fun _ => rfl) first
  have acc : (d4 0 0).1 = 1 := by
    unfold takenW at et
    rw [liveW_fine (tb key) fine_h] at et
    by_contra v
    exact et (List.filter_cons_of_neg (by simpa using v))
  have y₂ : (fit (trio 1).point (tb key).parties (tb key).f fun i => (w₈ i).body.toCoordinator) = some d₂ := by rw [tb_f]; simp only [said b₈]; exact z₂
  have y₆ : (fit (trio 1).point (tb key).parties (tb key).f fun i => (wc i).body.toCoordinator) = some d₆ := by rw [tb_f]; simp only [said bc]; exact z₆
  have y₅ : (fit (trio 1).point (tb key).parties (tb key).f fun i => (wb i).body.entry i) = some d4 := by
    refine Eq.trans (congrArg _ (funext fun i => ?_)) e4
    rw [said bb]
    exact ((congrFun (view_eq (u := u) (tb key) rfl (q 4) (spread_of (sp := false) first (hfly 4 (by decide)) (kd 4)) first).2 i).trans (if_pos ⟨mem_univ _, nofun⟩)).symm
  obtain ⟨pc, ac, vc, atc, sc⟩ := id bc
  have pub : cc.log.pub = pubOf s key := pc.trans (p₆.trans p₅)
  let d : Transcript (trio 1) := ⟨tb key, { request := ([0], []) } :: past⟩
  refine ⟨F, dec, T, key, n + 1 + 1, z, d, κ.revealed, Law.calls_map.2 (by
    have := telling_calls (key := key) startsBatch 0 le_rfl l [] false
    rwa [no, Nat.mul_zero, Nat.zero_mul] at this), told_sound rfl, fun shift => ?_⟩
  let v : Correct.Phase (trio 1) := ⟨0, key, d, 0, κ.revealed, fun i => (w₈ i).body.toCoordinator, fun i => (wb i).body.entry i, fun i => (wc i).body.toCoordinator,
    d₂, d4, fun m => d₆ m + shift, 0⟩
  have run : ran o (naming F dec key 4 (n + 1 + 1) batchReplies z d κ.revealed shift) ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩ = ((fun _ => (0, 0), v), cc) := by
    unfold naming; dsimp only
    rw [ran_then o e₀]; dsimp only
    rw [ran_then o e₁, Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o e₆).trans
      ((ran_then o ((ran_then o e₇).trans e₈)).trans ((ran_then o ((ran_then o ((ran_then o e₉).trans ea)).trans eb)).trans ((ran_then o ec).trans ?_)))))
    rw [ran_pure]
    erw [y₂, y₅, y₆]; rfl
  have img : v.image 0 0 = 0 := funext fun k => by
    have word : (v.d.reply 4).word = 0 := reply_word (d := d) (fun y m => (List.mem_cons.1 m).elim (fun e => by rw [e]) (words y)) 4
    simp only [Correct.Phase.image, word, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (d₂ 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, o₂]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [picksAt, Ask.ans]
    rw [if_pos (by omega), show fineTable (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]
  have held (j) : ∃ v, (j, key, v) ∈ s.stored := hfit.2.2.1 j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  have mem := play_net (o := o) (z := (w, s)) (told_path m ⟨_, rep⟩) (naming F dec key 4 (n + 1 + 1) batchReplies z d κ.revealed shift)
  refine ⟨(fun _ => (0, 0), v), cc, u, d₆, (congrArg (· ∈ _) run).mp mem, ⟨⟨univ, (4 : ℕ), rfl⟩, ?_, ⟨first, mem_sdiff.2 ⟨mem_univ _, notMem_empty _⟩, ?_⟩, ?_,
      ⟨o (.inr (.hash (.opening x₅.1 [0] []))), fun j _ => ?_⟩, y₂, y₅, y₆⟩,
    atc.budget (g := ⟨1, by decide⟩) (mem_univ _) one_ne_zero, rfl, o₆, rfl, rfl, ?_, hT0, dig, pk, ?_, ?_⟩
  · obtain ⟨_, hv⟩ := held first
    rw [pub]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  · obtain ⟨b, mb, e⟩ := passed _ (r₃.at'.state first).2.2
    exact ⟨ac first, (atc.state first).2.2, b, (trail first _ (atc.state first).2.2).2.1.trans (kept.trans mb), κ, by rw [(sc first).2.1]; exact e, rfl⟩
  · exact img.trans ((congrArg (· + 0) (Chain.app_zero _)).trans (add_zero _)).symm
  · obtain ⟨-, -, lv, -, a₀, b, s₆, k₆, -, hb, -, ow, e₆, hon⟩ := sc j
    obtain ⟨t₁, -, t₃⟩ := trail j _ (atc.state j).2.2
    obtain ⟨t₄, t₅, t₆⟩ := t₃ b hb
    refine ⟨ac j, (atc.state j).2.2, lv, t₁, b, hb, ow, by rw [hon.1]; rfl, t₄, t₅, _, _, _, _, _, _,
      (congrArg _ (List.cons_head?_tail hon.2).symm).trans (by rw [t₆]; rfl), ?_, ?_, ?_⟩
    · exact congrArg (·.toCoordinator) ((lastAt_body ..).trans (said b₈ j).symm)
    · exact congrArg (·.entry j) ((lastAt_body ..).trans (said bb j).symm)
    · show _ = (wc j).body.toCoordinator
      rw [said bc, show q 5 j = _ from e₆, ow]; rfl
  · have z (k) : (secretOf univ 1 u (.nonce 0) k).2 = 0 := by
      simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, smul_eq_mul, Prod.snd_mul, uq, mul_zero, sum_const_zero]
    show (both fun k => (secretOf univ (tb key).f u (.nonce 0) k).2) + 0 = 0
    rw [tb_f, add_zero]; exact Prod.ext (funext fun _ => z _) (funext fun _ => z _)
  · have l : v.attempts.filter (picksAt fineTable v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    show v.taken _ = _
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using acc)
  · simp only [fun i => (atc.state i).1]; exact through_zero home hT0 c0 held all
theorem Reached.response {F shift n v c u cz} (h : Reached F shift n v c u cz) (p : Pick) (k : Fin (5 * 256)) :
    v.z (picksAt fineTable v) p k = (shift k).2 + offset p.k k := by
  simp [Correct.Phase.z, h.taken, h.at0, h.last, h.zero, h.pub]
theorem short_fine (key : KeyInfo) (hT : key.t = 0) (r : Row) : let p : Pick := ⟨least r 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    Correct.Short 0 0 0 p (assemble (key.pk 0) (enc' 14 0) p (offset p.k)) := by
  intro p
  have acc := accepted_fine key hT r [] (offset p.k) fun _ => rfl
  rw [Accepted, Correct.accepts_eq] at acc
  have acc := congrArg PMF.support acc
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff, eq_iff_iff, iff_true] at acc
  refine ⟨acc.1.1, ?_, acc.2⟩
  · have : Correct.gap 0 0 p.c (0 : Both Fq).2 = 0 := by
      have m {n} : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
      have l : Correct.low 0 = 0 := funext fun _ => by simp [Correct.low_form, modpm]
      simp only [Correct.gap, Common.image, Prod.fst_zero, Prod.snd_zero, m, Chain.app_zero, add_zero, l, Chain.scale_right, sub_zero]
    rw [this]; simp [Common.size, centred]
theorem finishes : Finishes := by
  obtain ⟨F, dec, T, key, N, z, d, told, quiet, rep, h⟩ := names
  obtain ⟨⟨n, v⟩, c, u, cz, m, h⟩ := h 0
  refine ⟨trio 1, F, dec, key, N, batchReplies, z, d, told, trio_ok 1, rfl, quiet, rep, ends_pos _ m ?_⟩
  have e : v.z (picksAt fineTable v) ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ = offset (least v.d.task.row 0 (enc' 14 0) 0) :=
    funext fun k => (h.response _ k).trans (zero_add _)
  refine fails_true (g := fineTable) (h.at0 ▸ h.pick) (h.at0 ▸ h.digits) (by rw [h.taken, h.at0]; simp) (a := Sessions.freshRun first (.keygen 0)) (y := u)
    ⟨?_, h.budget⟩ (accepted_fine _ h.vec _ _ _ fun k => congrFun e k) (not_not.2 ⟨trivial, 0, h.key.1, ?_, ?_⟩)
  · have := h.done
    rwa [show cz = v.cz from funext fun m => by rw [h.last]; exact (add_zero _).symm] at this
  · show v.z _ _ = _
    rw [e, h.nonce, show modq (0 : Pair).1 = 0 from funext fun _ => Int.cast_zero, Chain.scale_right]; simp
  · rw [e, h.nonce]; exact short_fine _ h.vec _
theorem needsFit : NeedsFit := by
  obtain ⟨F, dec, T, key, N, z, d, told, quiet, rep, h⟩ := names
  obtain ⟨⟨n, v⟩, c, u, cz, m, h⟩ := h 1
  refine ⟨trio 1, F, dec, key, N, batchReplies, z, d, told, 1, trio_ok 1, rfl, quiet, rep, ends_pos _ m ?_⟩
  refine fails_true (g := fineTable) (h.at0 ▸ h.pick) (h.at0 ▸ h.digits) (by rw [h.taken, h.at0]; simp) (a := Sessions.freshRun first (.keygen 0)) (y := u)
    ⟨⟨cz, h.done⟩, h.budget⟩ (Correct.accepts_eq ..) fun ⟨k, t, e, _⟩ => ?_
  have := congrFun e ⟨0, by decide⟩
  rw [h.nonce, h.key.2 k t, Chain.scale_right] at this
  simp [assemble, h.response] at this
end MoulinMajority.Sealed.Identify
