import MoulinMajority.Sealed.Witness.Batch
import MoulinMajority.Sealed.Witness.Decodes
import MoulinMajority.Witness.Runs.WaveHalf
import MoulinMajority.Witness.Runs.WaveSign
/-! # The commit point, the load and the online phase under the network -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinMajority.Witness (servedW servedLog L V D own' nextBody Calm lq lqW LCalm LCalmW lateSpread lateView lateGot batchQ EveryL Served AnyAsk Kinds Calm1L)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' β : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ : ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n d : ℕ} {c : Config (layered F)} {pub : (types G V').Pub}
  {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)} {x : Dig × (Party G → Word G)}

/-- What all rounds after the commit point share: the reply of the game's course is the one that the network forms. -/
theorem view_eq (t : Task G) (hs : t.slots = 0) (q : Party G → PostCommit G (Option ReadyBatch)) {sp} (e : sp = decide (lateSpread univ q)) (j) :
    (lateView t univ u q).broadcast = common t sp (fun j => bodyOf (q j) (u j)) {} ∧
      lateGot t univ u q j = if sp then handedTo t sp (fun j => bodyOf (q j) (u j)) j false else (common t sp (fun j => bodyOf (q j) (u j)) {}).list := by
  subst e
  have e : lateView t univ u q = Witness.honest t (decide (lateSpread univ q)) (fun j => bodyOf (q j) (u j)) {} :=
    congrArg (Witness.honest t _ · {}) (funext fun j => by cases q j <;> rfl)
  have : (lateView t univ u q).broadcast = common t (decide (lateSpread univ q)) (fun j => bodyOf (q j) (u j)) {} := by
    simp only [e, Witness.honest, formReply, if_pos hs]; rfl
  refine ⟨this, ?_⟩
  rw [lateGot, this, e]; simp only [decide_eq_true_eq]; rfl
variable (o key n₀ u q₀) in
def Late (n : ℕ) (j : Party G) (m : Memory G) : Prop := ∃ a₀ a s k, m.batch = some a₀ ∧ m.phases 0 = some a ∧ m.phases 1 = none ∧ a.party = j ∧ a.own = u j ∧
  a.transcript.task = whole G key n₀ ∧ lq (ora o) (whole G key n₀) univ u q₀ n j = .send s k ∧ On a s k
variable (o K st dec key n₀ u q₀) in
def After (n d : ℕ) (pub : (types G V').Pub) (c : Config (layered F)) (x : Dig × (Party G → Word G)) : Prop := let q := lq (ora o) (whole G key n₀) univ u q₀ n
  c.log.pub = pub ∧ ∃ a rid, Round (st := st) c (whole G key n₀) a rid x.1 d (Late o key n₀ u q₀ n) ∧
    Carried o K dec x.1 d x.2 (fun j => bodyOf (q j) (u j)) (tagsAt o K x.1 (fun j => echoOf (q j)) fun j => bodyOf (q j) (u j))
theorem put_at (z) (f : ℕ → Option (Phase G)) (k y) : (Memory.mk z (update f k (some y))).phases k = some y := update_self ..
theorem commit_round (h : Fair F o K st dec key n₀ T r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G}
    (done : ∀ j, Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key n₀ T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ After o K st dec key n₀ u q₀ 0 (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (whole G key n₀) T none' r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) (b := fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, echoOf]) (by simp only [e₀, bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, bodyOf]; exact this.1 _⟩)
  exact ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; refine ⟨_, _, s j, k j, rfl, put_at .., ?_⟩; exact ⟨by simp [ph j th'], rfl, rfl, ht j th', e₀ j, rfl, rfl⟩⟩⟩, car' fun _ => rfl⟩
variable (key n₀ u) in
def Ready (p : Party G → ReadyBatch) (j : Party G) (m : Memory G) : Prop := ∃ a₀ a, m.batch = some a₀ ∧ m.phases 0 = some a ∧ m.phases 1 = none ∧ a.own = u j ∧
  a.transcript.task = whole G key n₀ ∧ a.result = some (some (p j))
theorem load_round (hK : Keyed K st) (hW : F.wire.Undoes dec) (calm : LCalm (ora o) (whole G key n₀) univ u q₀ N) (hn : n < N)
    (hq : ∀ j, EveryL (Calm1L (whole G key n₀)) Served (q₀ j)) {sp} (hsp : sp = decide (lateSpread univ (lq (ora o) (whole G key n₀) univ u q₀ n)))
    (b : After o K st dec key n₀ u q₀ n d pub c x) : let q := lq (ora o) (whole G key n₀) univ u q₀ (n + 1)
    ((∀ j, ∃ s k, q j = .send s k ∧ Narrow (s.body (u j))) → ∃ x' c', ran o (relay F dec (whole G key n₀) sp {} x) c = (x', c') ∧
      After o K st dec key n₀ u q₀ (n + 1) (d + 1) pub c' x') ∧
    ∀ p : Party G → ReadyBatch, (∀ j, q j = .done (some (p j))) → ∃ x' c' a rid, ran o (relay F dec (whole G key n₀) sp {} x) c = (x', c') ∧ c'.log.pub = pub ∧ (∀ j, x'.2 j = .nothing) ∧
      Round (st := st) c' (whole G key n₀) a rid x'.1 (d + 1) (Ready key n₀ u p) := by
  intro q
  obtain ⟨pb, a, rid, ⟨at', sa⟩, car⟩ := b
  choose a₀ y s k hb hp h1 hi ow ht e hon using fun j => (sa j).2
  have wt (j) : (a j).waits = true := by simp [Proc.waits, hp, (hon j).1]
  let b₀ (j) := bodyOf (lq (ora o) (whole G key n₀) univ u q₀ n j) (u j)
  have body (j) : b₀ j = (s j).body (u j) := by simp only [b₀, e, bodyOf]
  have spr (i) : (s i).spread = sp := by
    obtain ⟨_, _, e', -, v⟩ := calm.fly n hn i (mem_univ _)
    cases (e i).symm.trans e'; rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact v
  have step (th' i) := late_step (V := V') (o := o) (level := F.level) (sh := (st i).1) (c := eval (wants o i (st i)) ((a i).coins i (0 : Dig))) (rid := rid)
    (th := x.1) (th' := th') (r := common (whole G key n₀) sp b₀ {}) (handed := handedTo (whole G key n₀) sp b₀ i)
    (x := lateGot (whole G key n₀) univ u (lq (ora o) (whole G key n₀) univ u q₀ n) i) (E := fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ n j)) (b := b₀)
    hK (hb i) (hp i) (hi i) (hon i) rfl (by rw [spr]; exact (view_eq _ rfl _ hsp i).2) (by rw [body, ow])
    (by rw [body]; exact (calm.entry n hn i (mem_univ _) _ _ (e i) i (mem_univ _)).symm) fun j m => ⟨by
      simp only [e, echoOf]; exact calm.echo n hn i (mem_univ _) j (mem_univ _) _ _ _ _ (e i) (e j) ▸ m, by
      rw [body]; exact (calm.entry n hn j (mem_univ _) _ _ (e j) i (mem_univ _)).symm⟩
  have nx (i) : (servedW (ora o) (k i (common (whole G key n₀) sp b₀ {}) (lateGot (whole G key n₀) univ u (lq (ora o) (whole G key n₀) univ u q₀ n) i))).2 = q i := by
    have ev := (Witness.lateAt_everyQ (whole G key n₀) (ora o) univ u q₀ hq n i).1
    rw [e] at ev
    rw [← served_same _ (ev.2 _ _), ← (view_eq _ rfl _ hsp i).1]; exact (Witness.lq_succ_of_fly _ _ _ _ _ (e i)).symm
  simp only [nx] at step
  refine ⟨fun h => ?_, fun p h => ?_⟩
  · choose s' k' e' nar using h
    obtain ⟨th', w', c', b', r', p', at'', st', car', -⟩ := relay_ran (rid := rid) hK rfl rfl hW at' (fun j => ⟨(sa j).1, wt j⟩) car sp (r := {}) rfl
      (z := fun i => .sent (bodyOf (q i) (u i))) (y' := fun th' => tagsAt o K th' (fun j => echoOf (q j)) fun j => bodyOf (q j) (u j))
      (m := fun _ i => { (a i).memory with phases := update (a i).memory.phases 0 (some ⟨(y i).party, ⟨(y i).transcript.task, common (whole G key n₀) sp b₀ {} ::
        (y i).transcript.past⟩, (y i).own, (s' i, (s' i).body (y i).own) :: (y i).log, some (k' i), (y i).result⟩) })
      (fun th' i => by
        have := step th' i
        rwa [e', sent (i := i) hK true (by exact hi i) (E := fun j => echoOf (q j)) (b := fun j => bodyOf (q j) (u j)) (by simp only [e', echoOf])
          (by simp only [e', bodyOf, ow])] at this)
      (fun _ i => by simp [hb]) (.inl fun i => ⟨rfl, by simp only [e', bodyOf]; exact nar i⟩)
    exact ⟨_, c', r', p'.trans pb, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
      rw [(st' j).2.1]; refine ⟨_, _, s' j, k' j, hb j, put_at .., ?_⟩; exact ⟨by simp [h1], hi j, ow j, ht j, e' j, rfl, rfl⟩⟩⟩, car' fun _ => rfl⟩
  · obtain ⟨th', w', c', b', r', p', at'', st', -, qu⟩ := relay_ran (rid := rid) hK rfl rfl hW at' (fun j => ⟨(sa j).1, wt j⟩) car sp (r := {}) rfl
      (z := fun _ => .quiet) (y' := fun _ _ => 0) (b' := b₀)
      (m := fun _ i => { (a i).memory with phases := update (a i).memory.phases 0 (some ⟨(y i).party, ⟨(y i).transcript.task, common (whole G key n₀) sp b₀ {} ::
        (y i).transcript.past⟩, (y i).own, (y i).log, none, some (some (p i))⟩) }) (fun th' i => (step th' i).trans (by rw [h]; rfl))
      (fun _ i => by simp [hb]) (.inr fun i => ⟨rfl, fun _ => by simp [ready]⟩)
    exact ⟨_, c', b', rid, r', p'.trans pb, fun j => qu j rfl, at'', fun j => ⟨(st' j).1, by
      rw [(st' j).2.1]; refine ⟨_, _, hb j, put_at .., ?_⟩; exact ⟨by simp [h1], ow j, ht j, rfl⟩⟩⟩

/-! ## Approvals and the online phase -/
theorem At.approve {t a} (h : At c st [] t a) (z : Request (types G V')) :
    ∃ w c', ran o (each G.n fun i => tell F i 1 (.inl (.sign z))) c = (w, c') ∧ c'.log.pub = c.log.pub ∧ At c' st [z] t a := by
  obtain ⟨c', e, p, ev, st', -⟩ := ran_tells o id injective_id 1 (fun _ => .inl (.sign z)) id c h.clean fun j _ => h.quiet rfl j 1
  have s (i) : stepAt o c i (.inl (.sign z)) = ((.nothing, none), { (c.state i).2 with armed := z :: (c.state i).2.armed }) := rfl
  simp only [id, s, id_map] at e ev st'
  have mem {y} (m : y ∈ c'.log.events) : (∃ j, y = .step j 1 (.inl (.sign z)) (.nothing, none) []) ∨ y ∈ c.log.events := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.imp_left fun ⟨j, u⟩ => ⟨j, u.symm⟩
  refine ⟨_, c', e, p, fun i m => (mem m).elim nofun (h.clean i), fun i => by rw [st']; exact ⟨(h.state i).1, by rw [(h.state i).2.1], (h.state i).2.2⟩, nofun,
    fun _ _ _ _ _ _ _ _ m => (mem m).elim nofun (h.marks _ _ _ _ _ _ _ _), fun j hj rid => ?_,
    fun _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, fun _ u => ⟨z, by cases u; rfl⟩⟩) (h.mute _ _ _ _ _)⟩
  rw [ages_round c.log c'.log 1 _ _ ev]; exact h.line j hj rid
variable (o K st key n₀ u q₀) in
def Wave (z : Request (types G V')) (n : ℕ) (pub : (types G V').Pub) (c : Config (layered F)) (w : Party G → Word G) : Prop :=
  let q := lqW (ora o) (whole G key n₀) univ u q₀ n
  c.log.pub = pub ∧ ∃ a v, At c st [z] (whole G key n₀) a ∧ ∀ j, w j = .clear (bodyOf (q j) (u j)) (tagsAt o K v (fun j => echoOf (q j)) (fun j => bodyOf (q j) (u j)) j) ∧
    (a j).t = whole G key n₀ ∧ (a j).live = true ∧ ((a j).phase 0).2 = v ∧ ∃ a₀ y s k, (a j).memory.batch = some a₀ ∧ (a j).memory.phases 1 = some y ∧ y.party = j ∧
      y.own = u j ∧ q j = .send s k ∧ On y s k
theorem depth_pos {a : Proc G} {y} (h : a.memory.batch = some y) : a.depth ≠ 0 := by simp [Proc.depth, h]
theorem take_sign {g} {a : Proc G} {i l ar k z} (h : a.live = true) (h' : ready a.memory = true ∧ z ∈ ar) :
    eval g (a.take i F l ar (.sign k z)) = eval g (a.sign i F l k z) := by
  unfold Proc.take; rw [if_neg (by simp [h])]; exact congrArg _ (if_pos h')
theorem take_online {g} {a : Proc G} {i l ar k y z} (h : a.live = true) : eval g (a.take i F l ar (.online k y z)) = eval g (a.online i F l k y z) := by
  unfold Proc.take; rw [if_neg (by simp [h])]
theorem sign_round (hK : Keyed K st) {a rid th p ts msg l} (hl : ∀ i, (st i).1.map (·.2.1) = l) {z : Request (types G V')}
    (hz : z = ⟨holding G V' F.level l key, univ, msg, .attempts ts⟩) (at' : At c st [z] (whole G key n₀) a)
    (sa : ∀ j, Stand (whole G key n₀) rid th d (a j) ∧ Ready key n₀ u p j (a j).memory)
    (hts : ∀ j, ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, (p j).image τ ≠ none)
    (hq : ∀ j, ∃ s k, lqW (ora o) (whole G key n₀) univ u q₀ 0 j = .send s k ∧
      (servedW (ora o) ((fun _ => none) <$> signing (whole G key n₀) j (p j) ts msg : PostCommit G (Option ReadyBatch))).2 = .send s k) :
    ∃ w c', ran o (toAll F 0 fun _ => .sign 0 z) c = (w, c') ∧ Wave o K st key n₀ u q₀ z 0 c.log.pub c' w := by
  choose s k e e' using hq
  choose a₀ y hb hp h1 ow ht res using fun j => (sa j).2
  choose m ev mb y' my yi yo yon using fun i => eval_sign (D := F) (E := fun j => echoOf (lqW (ora o) (whole G key n₀) univ u q₀ 0 j))
    (b := fun j => bodyOf (lqW (ora o) (whole G key n₀) univ u q₀ 0 j) (u j)) hK (hb i) (hp i) (h1 i) (ht i) (res i) (hts i) (e' i)
    (by simp only [e, echoOf]) (by simp only [e, bodyOf, ow])
  simp only [hl, ← hz] at ev
  obtain ⟨c', r', p', at''⟩ := at'.toAll o (fun _ => .sign 0 z) _ _ (fun i => (take_sign (sa i).1.live ⟨by simp [ready, hp, res], .head _⟩).trans (ev i)) fun i => ⟨(sa i).1.task, depth_pos (mb i)⟩
  exact ⟨_, c', r', p', _, o (.inr (.hash (.opening th ts msg))), at'', fun j => ⟨by dsimp only; rw [(sa j).1.th], (sa j).1.task, (sa j).1.live, by simp only [update_self]; rw [(sa j).1.th],
    _, _, s j, k j, mb j, my j, yi j, (yo j).trans (ow j), e j, yon j⟩⟩
/-- A step of an online phase sums nothing, and lists an entry or has none. -/
def Tidy (m : Outgoing G OutputShares) : Prop := ∀ x, (m.body x).sum = 0 ∧ (m.spread = false → m.lists = false → (m.body x).entry = 0)
theorem pass_round (hK : Keyed K st) (calm : LCalmW (ora o) (whole G key n₀) univ u q₀ N) (hn : n < N) {z w}
    (tidy : ∀ j s k, lqW (ora o) (whole G key n₀) univ u q₀ n j = .send s k → Tidy s ∧ ∀ j' s' k', lqW (ora o) (whole G key n₀) univ u q₀ n j' = .send s' k' → s'.lists = s.lists)
    {sp} (hsp : sp = decide (lateSpread univ (lqW (ora o) (whole G key n₀) univ u q₀ n))) (fly : ∀ j, ∃ s k, lqW (ora o) (whole G key n₀) univ u q₀ (n + 1) j = .send s k)
    (b : Wave o K st key n₀ u q₀ z n pub c w) : ∃ w' c', ran o (pass F (whole G key n₀) sp w) c = (w', c') ∧ Wave o K st key n₀ u q₀ z (n + 1) pub c' w' := by
  obtain ⟨pb, a, v, at', sa⟩ := b
  choose hw ht lv hv a₀ y s k hb hp hi ow e hon using sa
  choose s' k' e' using fly
  let b₀ (j) := bodyOf (lqW (ora o) (whole G key n₀) univ u q₀ n j) (u j)
  have body (j) : b₀ j = (s j).body (u j) := by simp only [b₀, e, bodyOf]
  have spr (i) : (s i).spread = sp := by
    obtain ⟨_, _, e', -, v⟩ := calm.fly n hn i (mem_univ _)
    cases (e i).symm.trans e'; rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact v
  let X (j i : Party G) : Vals := if sp then codeword (whole G key n₀).f (b₀ i).toCoordinator (G.point j) else (b₀ i).entry i
  have sum0 : ∑ j ∈ (whole G key n₀).dealers.toFinset, (b₀ j).sum = 0 := sum_eq_zero fun j _ => by rw [body]; exact ((tidy j _ _ (e j)).1 _).1
  have fm (i) : (formed (s i) (X i)).1 = common (whole G key n₀) sp b₀ {} ∧ lateGot (whole G key n₀) univ u (lqW (ora o) (whole G key n₀) univ u q₀ n) i =
      if (s i).spread then (formed (s i) (X i)).2 false else (formed (s i) (X i)).1.list := by
    rw [(view_eq _ rfl _ hsp i).2]
    have : (formed (s i) (X i)).1 = common (whole G key n₀) sp b₀ {} := by
      unfold formed common; rw [sum0, spr]
      cases sp
      · cases hl : (s i).lists
        · refine congrArg (fun l => ({ list := l } : Broadcast G)) (funext fun j => ?_)
          rw [if_pos ⟨mem_univ _, nofun⟩, body, ((tidy j _ _ (e j)).1 _).2 (spr j) (((tidy i _ _ (e i)).2 _ _ _ (e j)).trans hl)]
        · exact congrArg (fun l => ({ list := l } : Broadcast G)) (funext fun j => (if_pos ⟨mem_univ _, nofun⟩).symm)
      · exact congrArg (fun l => ({ list := l } : Broadcast G)) (funext fun j => (if_neg fun v => v.2 rfl).symm)
    refine ⟨this, ?_⟩
    rw [this, spr]; unfold formed; rw [spr]
    cases sp <;> rfl
  have nx (i) : (servedW (ora o) (k i (formed (s i) (X i)).1 (lateGot (whole G key n₀) univ u (lqW (ora o) (whole G key n₀) univ u q₀ n) i))).2 = .send (s' i) (k' i) := by
    rw [(fm i).1, ← (view_eq _ rfl _ hsp i).1, ← e']
    have := e i
    simp only [lqW] at this ⊢; simp only [Witness.lateAtW, this]; rfl
  choose m ev mb y' my yi yo yon using fun i => eval_online (D := F) (a := a i) (x := X i) (E := fun j => echoOf (lqW (ora o) (whole G key n₀) univ u q₀ n j)) (b := b₀)
    (E' := fun j => echoOf (lqW (ora o) (whole G key n₀) univ u q₀ (n + 1) j)) (b' := fun j => bodyOf (lqW (ora o) (whole G key n₀) univ u q₀ (n + 1) j) (u j))
    hK (by rw [ht]; rfl) (hb i) (hp i) (hi i) (hon i) (by rw [body, ow]) (fm i).2
    (by rw [body]; exact (calm.entry n hn i (mem_univ _) _ _ (e i) i (mem_univ _)).symm) (fun j m => ⟨by
      simp only [e, echoOf]; exact calm.echo n hn i (mem_univ _) j (mem_univ _) _ _ _ _ (e i) (e j) ▸ m, by
      rw [body]; exact (calm.entry n hn j (mem_univ _) _ _ (e j) i (mem_univ _)).symm⟩) (nx i) (by simp only [e', echoOf]) (by simp only [e', bodyOf, ow])
  obtain ⟨c', r', p', at''⟩ := at'.toAll o (fun i => .online 0 (X i) fun j => tagsAt o K ((a i).phase 0).2 (fun j => echoOf (lqW (ora o) (whole G key n₀) univ u q₀ n j)) b₀ j i) _ _
    (fun i => (take_online (lv i)).trans (ev i)) fun i => ⟨ht i, depth_pos (mb i)⟩
  refine ⟨_, c', Eq.trans ?_ r', p'.trans pb, _, o (.inr (.hash (.next v (common (whole G key n₀) sp b₀ {})))), at'', fun j => ⟨by dsimp only; rw [hv, (fm j).1], ht j, lv j,
    by simp only [update_self]; rw [hv, (fm j).1], _, _, s' j, k' j, mb j, my j, yi j, (yo j).trans (ow j), e' j, yon j⟩⟩
  simp only [pass, hw, hv, Word.body, Word.tags]; rfl
end MoulinMajority.Sealed.Seen
