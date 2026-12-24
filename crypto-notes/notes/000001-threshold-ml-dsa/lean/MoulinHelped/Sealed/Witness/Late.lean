import MoulinHelped.Sealed.Witness.Batch
import MoulinHelped.Sealed.Witness.Decodes
import MoulinHelped.Witness.Runs.Load3
/-! # The commit point, the load and the deposit under the network -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinHelped.Witness (servedW servedLog L V D own' nextBody Calm lq LCalm lateSpread lateView lateGot batchQ EveryL Served Kinds Calm1L)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' β : Type} {F : Form G V'} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {n₀ : ℕ × Finset ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n d : ℕ} {c : Config (layered F)} {pub : (types G V').Pub}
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
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key n₀) T none' j)) .key
      (cut (2944, 1280) ((share (st j).1 (whole G key n₀) j).getD 0))) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key n₀ T r n pub c x) :
    ∃ x' c', ran o (relay F dec (whole G key n₀) false (r n) x) c = (x', c') ∧ After o K st dec key n₀ u q₀ 0 (n + 1) pub c' x' := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key n₀) key (D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (whole G key n₀) T none' r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c', b', r', p', at'', st', car'⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed rfl (ht i th') (w := u i)
      (E := fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) (b := fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, echoOf]) (by simp only [e₀, bodyOf])))
    (fun _ _ => rfl) (fun i => by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, bodyOf]; exact this.1 _) (.inl ⟨fun _ => rfl, rfl⟩)
  exact ⟨_, c', r', p'.trans p, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
    rw [(st' j).2.1]; refine ⟨_, _, s j, k j, rfl, put_at .., ?_⟩; exact ⟨by simp [ph j th'], rfl, rfl, ht j th', e₀ j, rfl, rfl⟩⟩⟩, car'⟩
variable (key n₀ u) in
def termOf (p : ReadyBatch) (δ : Party G → Vals) (j : Party G) : Vals := depositShare (whole G key n₀) j p (update (u j) .pad (δ j))
variable (key n₀ u) in
def Ready (p : ReadyBatch) (δ : Party G → Vals) (j : Party G) (m : Memory G) : Prop := ∃ a₀ a, m.batch = some a₀ ∧ m.phases 0 = some a ∧ m.phases 1 = none ∧
  a.own = update (u j) .part (termOf key n₀ u p δ j) ∧
  a.transcript.task = whole G key n₀ ∧ a.result = some (some p)
theorem load_round (hK : Keyed K st) (hW : F.wire.Undoes dec) (calm : LCalm (ora o) (whole G key n₀) univ u q₀ N) (hn : n < N)
    (hq : ∀ j, EveryL (Calm1L (whole G key n₀)) Served (q₀ j)) {sp} (hsp : sp = decide (lateSpread univ (lq (ora o) (whole G key n₀) univ u q₀ n)))
    (b : After o K st dec key n₀ u q₀ n d pub c x) : let q := lq (ora o) (whole G key n₀) univ u q₀ (n + 1)
    ((∀ j, ∃ s k, q j = .send s k ∧ Narrow (s.body (u j))) → ∃ x' c', ran o (relay F dec (whole G key n₀) sp {} x) c = (x', c') ∧
      After o K st dec key n₀ u q₀ (n + 1) (d + 1) pub c' x') ∧
    ∀ p : ReadyBatch, (∀ j, q j = .done (some p)) → (∀ δ j, Narrow ({ sum := termOf key n₀ u p δ j } : Message G)) → Narrow ({} : Message G) →
      ∃ x' c' a rid δ, ∑ i, δ i = 0 ∧ ran o (relay F dec (whole G key n₀) sp {} x) c = (x', c') ∧ c'.log.pub = pub ∧
      Round (st := st) c' (whole G key n₀) a rid x'.1 (d + 1) (Ready key n₀ u p δ) ∧
      Carried o K dec x'.1 (d + 1) x'.2 (fun i => if i ∈ (whole G key n₀).signers then {} else { sum := termOf key n₀ u p δ i }) 0 := by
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
  refine ⟨fun h => ?_, fun p h nar nar' => ?_⟩
  · choose s' k' e' nar using h
    obtain ⟨th', w', c', b', r', p', at'', st', car'⟩ := relay_ran (rid := rid) hK rfl rfl hW at' (fun j => ⟨(sa j).1, wt j⟩) car sp (r := {}) rfl
      (z := fun i => .sent (bodyOf (q i) (u i))) (y' := fun th' => tagsAt o K th' (fun j => echoOf (q j)) fun j => bodyOf (q j) (u j))
      (m := fun _ i => { (a i).memory with phases := update (a i).memory.phases 0 (some ⟨(y i).party, ⟨(y i).transcript.task, common (whole G key n₀) sp b₀ {} ::
        (y i).transcript.past⟩, (y i).own, (s' i, (s' i).body (y i).own) :: (y i).log, some (k' i), (y i).result⟩) })
      (fun th' i => by
        have := step th' i
        rwa [e', sent (i := i) hK true (by exact hi i) (E := fun j => echoOf (q j)) (b := fun j => bodyOf (q j) (u j)) (by simp only [e', echoOf])
          (by simp only [e', bodyOf, ow])] at this)
      (fun _ i => by simp [hb]) (fun i => by simp only [e', bodyOf]; exact nar i) (.inl ⟨fun _ => rfl, rfl⟩)
    exact ⟨_, c', r', p'.trans pb, b', rid, ⟨at'', fun j => ⟨(st' j).1, by
      rw [(st' j).2.1]; refine ⟨_, _, s' j, k' j, hb j, put_at .., ?_⟩; exact ⟨by simp [h1], hi j, ow j, ht j, e' j, rfl, rfl⟩⟩⟩, car'⟩
  · let z (i : Party G) : Phase G := ⟨(y i).party, ⟨(y i).transcript.task, common (whole G key n₀) sp b₀ {} :: (y i).transcript.past⟩, (y i).own, (y i).log, none, some (some p)⟩
    let δ := padAt o K (o (.inr (.hash (.deposit rid p.maskedKey)))) univ
    let m (i : Party G) : Memory G := { (a i).memory with phases := update (a i).memory.phases 0 (some (z i)) }
    have pl (i) : pool (m i) = some (z i, p) := by simp [pool, m, z]
    obtain ⟨th', w', c', b', r', p', at'', st', car'⟩ := relay_ran (rid := rid) hK rfl rfl hW at' (fun j => ⟨(sa j).1, wt j⟩) car sp (r := {}) rfl
      (z := fun _ => .quiet) (y' := 0) (b' := fun i => if i ∈ (whole G key n₀).signers then {} else { sum := termOf key n₀ u p δ i })
      (m := fun _ i => m i) (m' := fun _ i => deposited (δ i) i (m i)) (fun th' i => (step th' i).trans (by rw [h]; rfl))
      (fun _ i => by simp [m, hb]) (fun i => by split_ifs; exacts [nar', nar δ i])
      (.inr ⟨rfl, δ, fun i => ⟨rfl, fun _ => ⟨rfl, _, pl i, rfl, by simp only [z, termOf, ht, ow]⟩⟩⟩)
    refine ⟨_, c', b', rid, δ, pads_cancel .., r', p'.trans pb, ⟨at'', fun j => ⟨(st' j).1, ?_⟩⟩, car'⟩
    rw [(st' j).2.1, deposited, pl, Option.elim_some]
    refine ⟨_, _, hb j, put_at .., ?_⟩
    exact ⟨by simp [m, h1], by simp only [z, termOf, ht, ow], ht j, rfl⟩

/-! ## Approvals -/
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
    fun _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, fun _ u => ⟨z, by cases u; rfl⟩⟩) (h.mute _ _ _ _ _), fun i => by rw [st']; exact h.spare i⟩
  rw [ages_round c.log c'.log 1 _ _ ev]; exact h.line j hj rid
theorem depth_pos {a : Proc G} {y} (h : a.memory.batch = some y) : a.depth ≠ 0 := by simp [Proc.depth, h]
end MoulinHelped.Sealed.Seen
