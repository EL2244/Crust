import MoulinMajority.Sealed.Adaptive.Witness.Batch
/-! # The turns of the network on the static types -/
noncomputable section
namespace MoulinMajority.Sealed.Seen.Any
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types share holding pairOf)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Witness.Keyed
open MoulinMajority.Packed.Wit (waveQG)
open Shared.Games Moulin.Proof
variable {G : Setup} {F : Form G Unit} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {v : ℕ → Vals} {T : Table G} {r : ℕ → Broadcast G} {N n d : ℕ} {κ : PrepResult G} {p : Party G → ReadyBatch} {cw cz : ℕ → Vals} {P : Pick}
  {l : List KeyInfo} {c : Config (layered F)} {pub : (types G Unit).Pub} {x : Dig × (Party G → Word G)}

/-- Under each run key of the pair keys K the table has the streams T. -/
def Streams (o : Tables G) (K : Party G × Party G → Dig) (T : Table G) : Prop :=
  ∀ rid a b, o (.inr (.streams (o (.inr (.keyed (K (pairOf a b)) (.run rid (pairOf a b))))) a b)) = T a b
/-- The premises on the tables, the code and the course of the batch. -/
structure Fits (F : Form G Unit) (o : Tables G) (K) (st : Party G → Store G) (dec) (key : KeyInfo) (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (keyed : Keyed K st) (honest : G.corrupt = ∅) (dith : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (streams : Streams o K T)
  (calm : Calm (whole G key 4) T none' r N) (bare : ∀ n, (r n).request.1 = []) (wire : F.wire.Undoes dec)
  (engine : ∀ i, Each Narrow ((whole G key 4).plan.engine (whole G key 4) i)) (load : ∀ i word told, Each Narrow (openMaskedKey (whole G key 4) i key word told))
  (admits : ∀ i, Admits i (st i).1 (whole G key 4))
attribute [local irreducible] Plan.party Task.plan in
theorem eval_first {t : Task G} {i} (hK : Keyed K st) (hp : t.parties = univ) (adm : Admits i (st i).1 t) (hT : Streams o K T) {s k K₀}
    (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : let u i := (fresh o st t i).nonce; let h : Dig := o (.inr (.hash (.part 0 0 none)))
    let rid : Dig := o (.inr (.hash (.rid t u))); let th : Dig := o (.inr (.hash (.view rid {} fun _ => h)))
    ∃ x x', eval (wants o i (st i)) ((fresh o st t i).begin i F (st i).1 u fun _ => h) = some (.deal (s.body (dealt t T i s k).own) x x',
      { fresh o st t i with rid := rid, first := th, th := th, memory := { batch := some (dealt t T i s k) } }) := by
  intro u h rid th
  obtain ⟨e₁, e₂⟩ := eval_start (needsAt o i (st i) rid th th) adm (T := T) (fun j => by
    have e : Hop.eval (α := Dig) (wants o i (st i)) (want (.runKey j rid)) = o (.inr (.keyed (K (pairOf i j)) (.run rid (pairOf i j)))) := by rw [← hK]; rfl
    constructor <;> rw [needsAt, needs, eval_bind, e]
    exacts [hT rid i j, swap i j ▸ hT rid j i]) e e'
  have r₁ : o (.inr (.hash (.rid (fresh o st t i).t (only (fresh o st t i).t.parties u)))) = rid := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  have r₂ : o (.inr (.hash (.view rid {} (only (fresh o st t i).t.parties fun _ => h)))) = th := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  unfold Proc.begin
  rw [eval_bind, if_neg fun v => v.elim (· rfl) (· rfl)]
  simp only [eval_bind, ev_hash, wants_hash, eval_pure]
  rw [r₁, r₂, eval_inner]
  generalize hz : Hop.eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  have hz' : eval (needsAt o i (st i) rid th th) (Sessions.begin t i (st i).1 {}) = z := hz
  rw [hz'] at e₁ e₂
  rw [e₁, e₂]
  exact ⟨_, _, rfl⟩
attribute [local irreducible] Plan.engine in
theorem Fits.before (h : Fits F o K st dec key T r N) (h0 : n ≠ 0) (hn : n + 1 < N) (b : Before o K st dec key 4 T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key 4) false (r n) x) c = (x', c') ∧ Before o K st dec key 4 T r (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => h.calm.fly (n + 1) hn j (mem_univ _)
  choose a' hi ht tl len ow _ z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have body (j) : bodies G key 4 T r (n + 1) j = (s j).body (own' (whole G key 4) T none' j) := by simp only [bodies, nextBody, e]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodies G key 4 T r (n + 1) i)) (y' := fun th' => tagsAt o K th' (echoes G key 4 T r (n + 1)) (bodies G key 4 T r (n + 1)))
    (m := fun th' i => { batch := some { a' i th' with wait := some (k i), log := (s i, (s i).body (a' i th').own) :: (a' i th').log } })
    (fun th' i => ((z i th').1 _ _ (e i)).trans (by
      rw [sent h.keyed false (hi i th') (E := echoes G key 4 T r (n + 1)) (b := bodies G key 4 T r (n + 1)) (by simp only [echoes, echoOf, e]) (by rw [body, ow])]))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by have := narrow_after (T := T) (r := r) h.engine (n := n + 1) (by omega) i; rw [e] at this; rw [body]; exact this.1 _⟩)
  refine ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, _, s j, k j, (st' j).2.1, hi j th', ht j th', tl j th', len j th', ?_, e j, rfl, rfl⟩⟩, car' fun _ => rfl⟩
  rw [ownAt, if_neg (by omega)]; exact ow j th'
theorem Fits.commit {u q₀} (h : Fits F o K st dec key T r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G}
    (done : ∀ j, Witness.after (whole G key 4) j (L (whole G key 4) T none' r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key 4) T none' j) + Pi.single .pad (padOver j univ (own' (whole G key 4) T none' j).streams .online)) .key
      ((share (st j).1 (whole G key 4) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key 4) key (D (whole G key 4) T none' r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key 4 T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key 4) false (r n) x) c = (x', c') ∧ After o K st dec key 4 u q₀ 0 (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key 4) key (D (whole G key 4) T none' r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key 4) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (whole G key 4) T none' r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodyOf (lq (ora o) (whole G key 4) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => echoOf (lq (ora o) (whole G key 4) univ u q₀ 0 j)) fun j => bodyOf (lq (ora o) (whole G key 4) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => echoOf (lq (ora o) (whole G key 4) univ u q₀ 0 j)) (b := fun j => bodyOf (lq (ora o) (whole G key 4) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, echoOf]) (by simp only [e₀, bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, bodyOf]; exact this.1 _⟩)
  exact ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; refine ⟨_, _, s j, k j, rfl, put_at .., ?_⟩; exact ⟨by simp [ph j th'], rfl, rfl, ht j th', e₀ j, rfl, rfl⟩⟩⟩, car' fun _ => rfl⟩
variable (F o K st dec key v T r N κ p cw cz P l) in
/-- The tables, the stores and the course of the inner steps fit each other. -/
structure Scene : Prop where
  fair : Fits F o K st dec key T r N
  plays : Plays key v T r N κ p cw cz P
  table : ora o = g₁
  shares : ∀ j, share (st j).1 (whole G key 4) j = some (curve (whole G key 4).f v (G.point j))
  keys : ∀ i, (st i).1.map (·.2.1) = l
variable (F l key) in
def request : Request (types G Unit) := ⟨holding G Unit F.level l key, univ, msg₁, .attempts [0]⟩
variable (key p) in
abbrev phase : Party G → PostCommit G (Option ReadyBatch) := waveQG g₁ p ⟨whole G key 4, []⟩ [0] msg₁
theorem start_ran {t} (adm : ∀ i, Admits i (st i).1 t) : ∃ c', ran o (each G.n fun i => tell F i 0 (.inr (.start 0 t (0, 0)))) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ =
    (fun i => .nonce (fresh o st t i).nonce, c') ∧ At c' st [] t (fresh o st t) := by
  let c : Config (layered F) := ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩
  have s (i) : stepAt o c i (.inr (.start 0 t (0, 0))) = ((.nonce (fresh o st t i).nonce, none), { procs := update (fun _ => none) 0 (some (fresh o st t i)) }) := by
    simp only [stepAt, Desk.step, c, adm i, and_self, if_true, eval_map, ev_nonce]; rfl
  obtain ⟨c', r, p, ev, st', -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.start 0 t (0, 0))) id c nofun nofun
  simp only [id, s] at r ev st'
  have mem {z} (m : z ∈ c'.log.events) : ∃ j, z = .step j 0 (.inr (.start 0 t (0, 0))) (.nonce (fresh o st t j).nonce, none) [] := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.elim (fun ⟨j, e⟩ => ⟨j, e.symm⟩) nofun
  have ag (j rid) : ages c'.log j rid = [] := by rw [ages_round c.log c'.log 0 _ _ ev]; rfl
  exact ⟨c', r, fun i m => (mem m).elim nofun, fun i => by rw [st']; exact ⟨rfl, rfl, by simp⟩,
    fun _ _ _ _ ⟨_, _, m⟩ => (mem m).elim nofun, fun _ _ _ _ _ _ _ _ m => (mem m).elim nofun, fun j _ rid => by simp [ag],
    fun _ _ _ _ _ m => (mem m).elim fun _ e => by cases e; exact ⟨rfl, nofun⟩⟩
theorem first_ran (h : Fits F o K st dec key T r N) (at' : At c st [] (whole G key 4) (fresh o st (whole G key 4))) :
    let u i := (fresh o st (whole G key 4) i).nonce; let y : Dig := o (.inr (.hash (.part 0 0 none))); let rid : Dig := o (.inr (.hash (.rid (whole G key 4) u)))
    ∃ w c', ran o (toAll F 0 fun _ => .first u fun _ => y) c = (w, c') ∧
      Before o K st dec key 4 T r 1 c'.log.pub c' (o (.inr (.hash (.view rid {} fun _ => y))), w) ∧
      ∀ j, ∃ a ∈ (c'.state j).2.procs 0, a.rid = rid ∧ ¬ ((a.memory.phases 0).isSome ∨ commits a.memory) := by
  intro nn y rid
  choose k ek using fun j => Witness.after_one (whole G key 4) T none' r j rfl
  choose u v eb using fun j => eval_first (F := F) (o := o) h.keyed rfl (h.admits j) h.streams rfl (ek j)
  obtain ⟨c', e', -, at''⟩ := at'.toAll o (fun _ => .first _ _) _ _ (fun i => (take_first (by rfl) (by rfl)).trans (eb i)) fun i => ⟨rfl, one_ne_zero⟩
  refine ⟨_, c', e', ⟨rfl, _, _, ⟨at'', fun j => ⟨⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, _, _, k j, rfl, rfl, rfl, rfl, rfl, rfl, ek j, rfl, rfl⟩⟩,
    fun j => (if_pos rfl).mpr ⟨⟨u j, v j, ?_⟩, if_neg (by simp only [echoes, echoOf, ek]; exact notMem_empty _)⟩⟩, fun j => ⟨_, (at''.state j).2.2, rfl, by simp [commits, dealt]⟩⟩
  simp only [bodies, nextBody, ek]; rfl
variable (S : Scene F o K st dec key v T r N κ p cw cz P l)
include S
theorem Scene.commit (e : N = n + 1) (b : Before o K st dec key 4 T r n pub c x) : ∃ x' c', ran o (relay F dec (whole G key 4) false (r n) x) c = (x', c') ∧
    After o K st dec key 4 (points key v T κ) (loading key T r N κ) 0 N pub c' x' := by
  subst e
  exact S.fair.commit (κ := fun _ => κ) (by have := S.plays.long; omega) S.plays.done (fun j => by rw [S.shares]; rfl) (fun _ => rfl) b
theorem Scene.load (j₀ : Party G) {m} (hm : m < 2) (b : After o K st dec key 4 (points key v T κ) (loading key T r N κ) m d pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key 4) (m = 0) {} x) c = (x', c') ∧
      (m = 0 → After o K st dec key 4 (points key v T κ) (loading key T r N κ) 1 (d + 1) pub c' x') ∧
      (m = 1 → ∃ a rid, Round (st := st) c' (whole G key 4) a rid x'.1 (d + 1) (Ready key 4 (points key v T κ) p)) := by
  have load := S.plays.load; have ends := S.plays.ends
  rw [← S.table] at load ends
  set t := whole G key 4
  set u := points key v T κ
  set q₀ := loading key T r N κ
  have hq : ∀ j, EveryL (Calm1L t) Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ t (ora o) univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq (ora o) t univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := load.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · obtain ⟨x', c', e, b'⟩ := (load_round (o := o) (u := u) (n := 0) S.fair.keyed S.fair.wire load (by decide) hq
        (spread_of (q := lq (ora o) t univ u q₀ 0) j₀ (fly 0 (by decide)) (hk 0)) b).1 fun j => by
      obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
      obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
      have ev := (lateAt_everyQ t (ora o) univ u q₀ hq 0 j).1
      have en : Each Narrow (lq (ora o) t univ u q₀ 0 j) := by
        rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (S.fair.load j _ _) fun _ => trivial)
      rw [e₀] at ev en
      have := each_served (ora o) (en.2 (lateView t univ u (lq (ora o) t univ u q₀ 0)).broadcast (lateGot t univ u (lq (ora o) t univ u q₀ 0) j))
      rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
      exact ⟨s₁, k₁, e, this.1 _⟩
    exact ⟨x', c', e, fun _ => b', nofun⟩
  · obtain ⟨x', c', a, rid, e, -, -, b'⟩ := (load_round (o := o) (u := u) (n := 1) S.fair.keyed S.fair.wire load (by decide) hq
      (spread_of (q := lq (ora o) t univ u q₀ 1) j₀ (fly 1 (by decide)) (hk 1)) b).2 p ends
    exact ⟨x', c', e, nofun, fun _ => ⟨a, rid, b'⟩⟩
theorem Scene.fly : ∀ n ≤ 5, ∀ j, ∃ s k, lqW (ora o) (whole G key 4) univ (points key v T κ) (phase key p) n j = .send s k := by
  rw [S.table]; exact S.plays.fly
theorem Scene.sign {a rid th} (at' : At c st [request F key l] (whole G key 4) a) (sa : ∀ j, Stand (whole G key 4) rid th d (a j) ∧ Ready key 4 (points key v T κ) p j (a j).memory) :
    ∃ w c', ran o (toAll F 0 fun _ => .sign 0 (request F key l)) c = (w, c') ∧ Wave o K st key 4 (points key v T κ) (phase key p) (request F key l) 0 c.log.pub c' w :=
  sign_round (o := o) (q₀ := phase key p) S.fair.keyed S.keys rfl at' sa
    (fun j => ⟨nofun, by decide, by simp, fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact S.plays.image j⟩) fun j => by
    obtain ⟨s₀, k₀, e⟩ := S.fly 0 (by decide) j
    refine ⟨s₀, k₀, e, Eq.trans ?_ e⟩
    obtain ⟨k, e', -⟩ := signing_start (whole G key 4) j (p j) [0] msg₁
    rw [show ((fun _ => none) <$> signing (whole G key 4) j (p j) [0] msg₁ : PostCommit G (Option ReadyBatch)) = _ from e', S.table]
    simp only [lqW, lateAtW, waveQG, waveQ, e']; rfl
theorem Scene.wave (j₀ : Party G) (hn : n < 5) {z w} (b : Wave o K st key 4 (points key v T κ) (phase key p) z n pub c w) :
    ∃ w' c', ran o (pass F (whole G key 4) (n = 1) w) c = (w', c') ∧ Wave o K st key 4 (points key v T κ) (phase key p) z (n + 1) pub c' w' := by
  have hfly := S.fly; have calm := S.plays.wave
  rw [show LCalmW g₁ = LCalmW (ora o) by rw [S.table]] at calm
  set t := whole G key 4
  set u := points key v T κ
  set qW := phase key p
  have ls (j) : Lists [false, true, true, true, true, false] (qW j) := by
    have := (lists_signing t (mem_univ j) (p j) [0] msg₁).bind (ks' := []) (f := fun _ => .done (none : Option ReadyBatch)) fun _ => rfl
    obtain ⟨k, e', -⟩ := signing_start t j (p j) [0] msg₁
    rw [show (signing t j (p j) [0] msg₁ >>= fun _ => .done (none : Option ReadyBatch)) = _ from e'] at this
    simp only [qW, t, waveQG, waveQ] at e' ⊢; rw [e']; exact this _
  have kd (n j) := kinds_lqW t (ora o) univ u qW _ (fun j => (waveQ_facts t j (p j) [0] msg₁ _).1) (fun j => (waveQ_facts t j (p j) [0] msg₁ _).2) n j
  have tidy (j s k) (e : lqW (ora o) t univ u qW n j = .send s k) :
      Tidy s ∧ ∀ j' s' k', lqW (ora o) t univ u qW n j' = .send s' k' → s'.lists = s.lists := by
    have (j s k) (e : lqW (ora o) t univ u qW n j = .send s k) : Tidy s ∧ ([false, true, true, true, true, false].drop n).head? = some s.lists := by
      have := lists_lqW (ora o) t univ u ls j n fun m v => hfly m (by omega) j
      rw [e] at this
      obtain ⟨b, ks, e₁, e₂, t, -⟩ := this
      exact ⟨t, by rw [e₁, e₂]; rfl⟩
    exact ⟨(this j s k e).1, fun j' s' k' e' => Option.some.inj ((this j' s' k' e').2.symm.trans (this j s k e).2)⟩
  obtain ⟨e, ks, hs⟩ : ∃ e ks, (waveKinds t).drop n = (e, decide (n = 1)) :: ks := by interval_cases n <;> exact ⟨_, _, rfl⟩
  exact pass_round (o := o) S.fair.keyed calm hn tidy (spread_of (q := lqW (ora o) t univ u qW n) j₀ (hfly n hn.le) fun j => hs ▸ kd n j) (hfly (n + 1) hn) b
end MoulinMajority.Sealed.Seen.Any
