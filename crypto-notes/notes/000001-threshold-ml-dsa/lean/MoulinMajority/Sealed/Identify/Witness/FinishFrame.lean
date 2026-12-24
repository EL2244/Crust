import MoulinMajority.Sealed.Witness.Late
/-! # What the rounds of the network keep of transcripts and logs -/
noncomputable section
namespace MoulinMajority.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinMajority.Witness (lqW lq L own' batchQ)
open Shared.Games Moulin.Proof
variable {G : Setup} {V β : Type} {D : Form G V} {o : Tables G} {st : Party G → Store G} {c c' : Config (layered D)} {ar : List (Request (types G V))}
  {t : Task G} {a : Party G → Proc G}

/-- The common parts of the present run of a batch. -/
def cur (m : Memory G) : List (Broadcast G) := match m.phases 0, m.batch with
  | some a, _ => a.transcript.past | none, some a => a.transcript.past | none, none => []
section
variable {O Q : Type} {R : Q → Type} (n : (x : Need G) → x.Ans) (t : Task G) (late : Bool)
theorem send_keeps (a : Run G O O Q R β) (p) : (eval n (send t late a p)).2.transcript = a.transcript ∧
    ∀ b, (eval n (send t late a p)).1.1 = .sent b → ∃ z, (eval n (send t late a p)).2.log = z :: a.log := by
  cases p with
  | send s k => rw [eval_send]; exact ⟨rfl, fun _ _ => ⟨_, rfl⟩⟩
  | _ => exact ⟨rfl, nofun⟩
theorem hear_some {a : Run G O O Q R β} {s k} (h : On a s k) (r hd tags) :
    ∃ y, eval n (hear t late a r hd tags) = some y ∧ ∀ z, y = .inl z → ∀ b, z ≠ .sent b := by
  unfold hear; rw [h.1, h.2]; dsimp only
  rw [eval_bind, eval_pure]
  refine ⟨_, rfl, fun z e b => ?_⟩
  split_ifs at e <;> first | (cases e; nofun) | (generalize Finset.min (α := Party G) _ = v at e; cases v <;> cases e; nofun)
end
theorem proceed_eq (n : (x : Need G) → x.Ans) (a : Phase G) (p) : ∃ q, eval n (proceed t a p) = eval n (send t true a q) := ⟨_, by rw [proceed, eval_bind]⟩
/-- The batch or its load waits for a reply. -/
def Poised (m : Memory G) : Prop := ∃ a₀, m.batch = some a₀ ∧ ((m.phases 0 = none ∧ (∃ S key, ∃ K : ℕ, a₀.transcript.task = .batch S key K) ∧ ∃ s k, On a₀ s k) ∨
  ∃ y s k, m.phases 0 = some y ∧ On y s k)
theorem step_cur (n : (x : Need G) → x.Ans) {level i l c} {m : Memory G} {r h tags} (hm : Poised m) (hr : r.request.1 = []) :
    let y := eval n (Sessions.step (V := V) level i l c m 0 (.inr (.reply r h tags)))
    (∃ b, y.1.1 = .sent b) ∨ ready y.2 → cur y.2 = r :: cur m := by
  intro y
  obtain ⟨a₀, hb, ⟨hp, ⟨S, key, K, ht⟩, s, k, hon⟩ | ⟨x, s, k, hp, hon⟩⟩ := hm
  · obtain ⟨z, e, nz⟩ := hear_some n a₀.transcript.task false hon r h tags
    have : y = eval n (Sessions.replyBefore i l c m a₀ r h tags) := by simp only [y, Sessions.step, hb, hp, hr, ne_eq, not_true, if_false, if_true]
    rw [this, Sessions.replyBefore, eval_bind, e]
    have cm : cur m = a₀.transcript.past := by simp only [cur, hp, hb]
    rcases z with z | p
    · rintro (⟨b, v⟩ | v)
      · exact (nz _ rfl b v).elim
      · simp [ready, hp, eval_pure] at v
    · intro _
      cases p with
      | done κ =>
        obtain ⟨_, ⟨_, past⟩, _, _, _, _⟩ := a₀
        obtain rfl := ht
        simp only [Sessions.commit, Transcript.after_plain (d := ⟨.batch S key (K : ℕ), r :: past⟩) rfl, eval_bind, eval_pure, cur, update_self]
        obtain ⟨q, e⟩ := proceed_eq (t := .batch S key (K : ℕ)) n _ _
        rw [e, (send_keeps ..).1, ← cur, cm]
      | _ => simp only [eval_map, cur, hp, (send_keeps ..).1, hb]
  · obtain ⟨z, e, -⟩ := hear_some n a₀.transcript.task true hon r h tags
    have : y = eval n (Sessions.replyAfter a₀.transcript.task m 0 x r h tags) := by simp only [y, Sessions.step, hb, hp, hr, ne_eq, not_true, if_false]
    rw [this, Sessions.replyAfter, eval_bind, e]
    intro _
    simp only [eval_bind, eval_pure, cur, update_self, hp]
    rcases z with z | p
    · rfl
    · obtain ⟨q, e⟩ := proceed_eq (t := a₀.transcript.task) n _ p
      rw [Sum.elim_inr, e, (send_keeps ..).1]
theorem step_batch (n : (x : Need G) → x.Ans) {level i l c} {m : Memory G} {r h tags x} (hp : m.phases 0 = some x) :
    (eval n (Sessions.step (V := V) level i l c m 0 (.inr (.reply r h tags)))).2.batch = m.batch := by
  rcases hb : m.batch with _ | a₀
  · simp only [Sessions.step, hb, Sessions.idle, eval_pure]
  simp only [Sessions.step, hb, hp]
  split_ifs
  · exact hb
  rw [Sessions.replyAfter, eval_bind]
  cases eval n (hear _ _ _ _ _ _)
  · exact hb
  · simp only [eval_bind, eval_pure, hb]
theorem reply_mem (g : (x : Want G) → x.Ans) (a : Proc G) (i l r h tags sum list) : ∃ w b, eval g (a.reply i D l r h tags sum list) = some (w, b) ∧
    (b.live → r.request.1 = [] ∧ ∃ n c, let y := eval n (Sessions.step (V := V) D.level i l c a.memory 0 (.inr (.reply r h tags)))
      b.memory = y.2 ∧ ((∃ x, y.1.1 = .sent x) ∨ ready y.2)) := by
  have dead (a : Proc G) (w) {P : Proc G → Prop} : ∃ w' b, eval g (a.drop w) = some (w', b) ∧ (b.live → P b) := ⟨_, _, rfl, nofun⟩
  have rest (v : Bool) : ∃ w b, eval g (if ¬ v ∨ r.request.1 ≠ [] then a.drop .nothing else do
      let th ← want (.hash (.view a.th r (only (taggers a.t a.depth) list)))
      let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r h tags))
      let a := { a with th := th, past := r :: a.past, memory := y.2 }
      match y.1.1 with
      | .sent b => do
        let last := i ∉ a.t.signers ∧ commits a.memory
        let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
        pure (some (.sealed z, { a with live := ¬ last }))
      | .complaint j => a.drop (.complaint j)
      | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) = some (w, b) ∧
      (b.live → r.request.1 = [] ∧ ∃ n c, let y := eval n (Sessions.step (V := V) D.level i l c a.memory 0 (.inr (.reply r h tags)))
        b.memory = y.2 ∧ ((∃ x, y.1.1 = .sent x) ∨ ready y.2)) := by
    split_ifs with u
    · exact dead ..
    have hr : r.request.1 = [] := by_contra fun e => u (.inr e)
    rw [eval_bind, eval_bind, eval_bind, Proc.inner, eval_via]
    generalize hy : eval _ (Sessions.step _ _ _ _ _ _ _) = y
    dsimp only
    split
    · rename_i e
      exact ⟨_, _, by rw [eval_bind, eval_bind, eval_pure], fun _ => ⟨hr, _, _, by rw [hy]; exact ⟨rfl, .inl ⟨_, e⟩⟩⟩⟩
    · exact dead ..
    · split_ifs with v
      · exact ⟨_, _, rfl, fun _ => ⟨hr, _, _, by rw [hy]; exact ⟨rfl, .inr v⟩⟩⟩
      · exact dead ..
  unfold Proc.reply
  rw [eval_bind]
  split_ifs
  · exact dead ..
  · rw [eval_bind]; exact rest _
  · rw [eval_bind]; exact rest _
theorem At.stepped (h : At c st ar t a) (x : Party G → Input G V) (j) : let y := ran o (Sealed.toAll D 0 x) c
    (eval (wants o j (st j)) ((a j).take j D (st j).1 ar (x j)) = none ∧ y.1 j = .nothing) ∨
    ∃ b n, eval (wants o j (st j)) ((a j).take j D (st j).1 ar (x j)) = some (y.1 j, b) ∧ (y.2.state j).2.procs 0 = some { b with age := n } := by
  obtain ⟨c', r, -, -, st', -⟩ := ran_tells o id injective_id 0 (fun i => .inr (.give 0 (x i))) id c h.clean nofun
  simp only [id, id_map] at r st'
  intro y
  have e : y = _ := r
  rw [e]; dsimp only
  rw [st']
  simp only [stepAt, Desk.step, (h.state j).1, (h.state j).2.1, (h.state j).2.2, eval_bind]
  rcases eval (wants o j (st j)) ((a j).take j D (st j).1 ar (x j)) with _ | ⟨w, b⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨b, _, rfl, by simp only [eval_pure, update_self]; rfl⟩
/-- Process 0 of each machine stands on the common parts l. -/
def Same (c : Config (layered D)) (l : List (Broadcast G)) : Prop := ∀ j, ∀ a ∈ (c.state j).2.procs 0, cur a.memory = l
theorem replies_same {r : Broadcast G} {hd tg sm : Party G → _} {ls l} {a' : Party G → Proc G} (h : At c st ar t a) (hp : ∀ j, (a j).live = true ∧ Poised (a j).memory)
    (e : (ran o (toAll D 0 fun i => .reply r (hd i) (tg i) (sm i) ls) c).2 = c') (h' : At c' st ar t a') (lv : ∀ j, (a' j).live = true) (s : Same c l) (j) :
    cur (a' j).memory = r :: l ∧ (((a j).memory.phases 0).isSome → (a' j).memory.batch = (a j).memory.batch) := by
  have wt : (a j).waits = true := by
    obtain ⟨a₀, hb, ⟨hp, -, s, k, hon⟩ | ⟨y, s, k, hp, hon⟩⟩ := (hp j).2 <;> simp [Proc.waits, hb, hp, hon.1]
  obtain ⟨w, b₁, e₁, u⟩ := reply_mem (D := D) (wants o j (st j)) (a j) j (st j).1 r (hd j) (tg j) (sm j) ls
  have tk : eval (wants o j (st j)) ((a j).take j D (st j).1 ar (.reply r (hd j) (tg j) (sm j) ls)) = some (w, b₁) := by
    unfold Proc.take; rw [if_neg (by simp [(hp j).1])]; dsimp only; rw [if_pos wt]; exact e₁
  obtain ⟨v, -⟩ | ⟨b', n, v, v'⟩ := h.stepped (o := o) (fun i => .reply r (hd i) (tg i) (sm i) ls) j
  · cases tk.symm.trans v
  cases tk.symm.trans v
  rw [e] at v'
  have lv' := lv j
  rw [← Option.some.inj (v'.symm.trans (h'.state j).2.2)] at lv' ⊢
  obtain ⟨hr, n, cc, em, ok⟩ := u lv'
  dsimp only
  rw [em, step_cur n (hp j).2 hr ok, s j _ (h.state j).2.2]
  exact ⟨rfl, fun v => let ⟨_, e⟩ := Option.isSome_iff_exists.1 v; step_batch n e⟩
theorem relay_same {dec sp r x x' l} {a' : Party G → Proc G} (h : At c st ar t a) (hp : ∀ j, (a j).live = true ∧ Poised (a j).memory)
    (e : ran o (relay D dec t sp r x) c = (x', c')) (h' : At c' st ar t a') (lv : ∀ j, (a' j).live = true) (s : Same c l) :
    ∃ r', r'.word = r.word ∧ Same c' (r' :: l) ∧ ∀ j, ((a j).memory.phases 0).isSome → (a' j).memory.batch = (a j).memory.batch := by
  have op (i) : ran o (opened D dec x.1 x.2 i) c = ((ran o (opened D dec x.1 x.2 i) c).1, c) := by
    unfold opened; split <;> rfl
  have pts (f : Party G → Hashed G) : ran o (each G.n fun i => point D (.hash (f i))) c = (fun i => o (.inr (.hash (f i))), c) := ran_each o fun i => ran_point ..
  unfold relay at e
  rw [ran_then o (ran_each o op)] at e
  dsimp only at e
  rw [ran_then o (pts _), ran_then o (ran_point ..), ran_bind] at e
  have := replies_same (c' := c') h hp (congrArg Prod.snd e) h' lv s
  exact ⟨common t sp _ r, rfl, fun j b mb => by cases (h'.state j).2.2.symm.trans mb; exact (this j).1, fun j => (this j).2⟩

/-! ## Online phases -/
theorem sign_mem (g : (x : Want G) → x.Ans) {a b : Proc G} {i l w a₀ x pool S key K ts msg sh S'} (hb : a.memory.batch = some a₀) (hp : a.memory.phases 0 = some x)
    (ht : x.transcript.task = .batch S key K) (hr : x.result = some (some pool))
    (e : eval g (a.sign i D l 0 ⟨sh, S', msg, .attempts ts⟩) = some (w, b)) : (b.phase 0).1 = g (.hash (.opening a.th ts msg)) ∧
    b.memory.batch = a.memory.batch ∧ ∀ y ∈ b.memory.phases 1,
      y.transcript = ⟨x.transcript.task, { request := (ts, msg) } :: x.transcript.past⟩ ∧ y.log.tail = [] := by
  unfold Proc.sign at e
  simp only [eval_bind, ev_hash, eval_pure, Proc.inner, eval_via, Sessions.step, hb, hp, Option.elim_some, Sessions.sign, ht, hr] at e
  generalize (fun z => eval g (needs i a.rid _ _ z)) = n at e
  split_ifs at e with u v
  · cases e
    obtain ⟨q, eq⟩ := proceed_eq (t := a₀.transcript.task) n ⟨i, ⟨.batch S key K, { request := (ts, msg) } :: x.transcript.past⟩, x.own, [], none, none⟩
      ((fun _ => none) <$> signing (.batch S key K) i pool ts msg)
    simp only [eval_bind, eval_pure, eq, update_self] at v ⊢
    refine ⟨trivial, hb.symm, ?_⟩
    rintro _ ⟨⟩
    refine ⟨by rw [(send_keeps ..).1, ht], ?_⟩
    cases q <;> first | rfl | (rw [eval_send]; rfl)
  · simp [Sessions.idle, eval_pure] at *
theorem online_mem (g : (x : Want G) → x.Ans) {a b : Proc G} {i l m τ a₀ y s k x tags} (hb : a.memory.batch = some a₀) (hp : a.memory.phases 1 = some y)
    (h : On y s k) (e : eval g (a.online i D l 0 x tags) = some (.clear m τ, b)) : (b.phase 0).1 = (a.phase 0).1 ∧ b.memory.batch = a.memory.batch ∧
    ∃ r, ∀ y' ∈ b.memory.phases 1, y'.transcript = ⟨y.transcript.task, r :: y.transcript.past⟩ ∧ y'.log.tail = y.log := by
  have hr : (formed s (only a.t.signers x)).1.request.1 = [] := by unfold formed; split_ifs <;> rfl
  unfold Proc.online at e
  simp only [zero_add, hp, h.1, h.2, eval_bind, ev_hash, eval_pure, Proc.inner, eval_via, Sessions.step, hb, hr, ne_eq, not_true, if_false, Sessions.replyAfter] at e
  generalize (fun z => eval g (needs i a.rid _ _ z)) = n at e
  obtain ⟨z, ez, nz⟩ := hear_some n a₀.transcript.task true h (formed s (only a.t.signers x)).1 (formed s (only a.t.signers x)).2 tags
  simp only [ez, eval_bind, eval_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e, rfl⟩ := e
  refine ⟨by simp, hb.symm, (formed s (only a.t.signers x)).1, ?_⟩
  simp only [update_self]
  rintro _ ⟨⟩
  rcases z with z | p
  · cases z <;> first | exact (nz _ rfl _ rfl).elim | cases e
  · obtain ⟨q, eq⟩ := proceed_eq (t := a₀.transcript.task) n _ p
    rw [Sum.elim_inr, eq] at e ⊢
    refine ⟨(send_keeps ..).1, ?_⟩
    cases q <;> first | (rw [eval_send]; rfl) | cases e
/-- Process 0 holds the batch B. Its phase 0 starts at the hash v, has taken n replies after the common parts l, and has sent the messages lg before its last. -/
def Trail (c : Config (layered D)) (t : Task G) (v : Dig) (B : Party G → Option (Batch G)) (l : List (Broadcast G)) (n : ℕ)
    (lg : Party G → List (Outgoing G OutputShares × Message G)) : Prop := ∀ j, ∀ a ∈ (c.state j).2.procs 0, (a.phase 0).1 = v ∧
  a.memory.batch = B j ∧ ∀ y ∈ a.memory.phases 1, y.transcript.task = t ∧ y.transcript.past.drop n = l ∧ y.log.tail = lg j
variable {K : Party G × Party G → Dig} {key : KeyInfo} {n₀ n d : ℕ} {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)}
  {z : Request (types G V)} {pub : (types G V).Pub} {w w' : Party G → Word G}
theorem sign_trail {rid th p ts msg sh l} (hz : z = ⟨sh, univ, msg, .attempts ts⟩) (h : At c st [z] (whole G key n₀) a)
    (sa : ∀ j, Stand (whole G key n₀) rid th d (a j) ∧ Ready key n₀ u p j (a j).memory) (s : Same c l)
    (e : ran o (toAll D 0 fun _ => .sign 0 z) c = (w', c')) (b : Wave o K st key n₀ u q₀ z 0 pub c' w') :
    Trail c' (whole G key n₀) (o (.inr (.hash (.opening th ts msg)))) (fun j => (a j).memory.batch) ({ request := (ts, msg) } :: l) 0 fun _ => [] := fun j x mx => by
  obtain ⟨-, _, _, -, b⟩ := b
  obtain ⟨a₀, y, hb, hp, -, -, ht, res⟩ := (sa j).2
  have := h.stepped (o := o) (fun _ => .sign 0 z) j
  rw [e] at this
  obtain ⟨-, v⟩ | ⟨b', _, v, v'⟩ := this
  · cases v.symm.trans (b j).1
  cases v'.symm.trans mx
  rw [take_sign (sa j).1.live ⟨by simp [ready, hp, res], .head _⟩, hz] at v
  obtain ⟨e₁, e₂, e₃⟩ := sign_mem _ hb hp ht res v
  have := s j _ (h.state j).2.2
  simp only [cur, hp] at this
  exact ⟨by rw [e₁, (sa j).1.th]; rfl, e₂, fun y m => by rw [(e₃ y m).1, this]; exact ⟨ht, rfl, (e₃ y m).2⟩⟩
/-- The step that party j sends at q, with its message. -/
def lastAt (q : PostCommit G (Option ReadyBatch)) (x : OutputShares) : Outgoing G OutputShares × Message G := match q with
  | .send s _ => (s, s.body x) | _ => ({}, {})
theorem pass_trail {sp v B l lg} (b : Wave o K st key n₀ u q₀ z n pub c w) (e : ran o (pass D (whole G key n₀) sp w) c = (w', c'))
    (b' : Wave o K st key n₀ u q₀ z (n + 1) pub c' w') (s : Trail c (whole G key n₀) v B l n lg) :
    Trail c' (whole G key n₀) v B l (n + 1) fun j => lastAt (lqW (ora o) (whole G key n₀) univ u q₀ n j) (u j) :: lg j := fun j x mx => by
  obtain ⟨-, a, _, h, b⟩ := b
  obtain ⟨-, _, _, -, b'⟩ := b'
  obtain ⟨-, -, lv, -, a₀, y, s₀, k, hb, hp, -, ow, eq, hon⟩ := b j
  obtain ⟨s₁, s₂, s₃⟩ := s j _ (h.state j).2.2
  have := h.stepped (o := o) (fun j => .online 0 (fun i => if sp then codeword (whole G key n₀).f (w i).body.toCoordinator (G.point j) else (w i).body.entry i)
    fun i => (w i).tags j) j
  rw [show ran o (toAll D 0 _) c = _ from e] at this
  obtain ⟨-, v⟩ | ⟨b₁, _, v, v'⟩ := this
  · cases v.symm.trans (b' j).1
  cases v'.symm.trans mx
  rw [take_online lv, show (w', c').1 j = _ from (b' j).1] at v
  obtain ⟨e₁, e₂, r, e₃⟩ := online_mem _ hb hp hon v
  refine ⟨e₁.trans s₁, e₂.trans s₂, fun y' m => ?_⟩
  obtain ⟨t₁, t₂, t₃⟩ := s₃ y hp
  dsimp only
  rw [(e₃ y' m).1, (e₃ y' m).2, eq, ← t₃, lastAt, ← ow]
  exact ⟨t₁, t₂, (List.cons_head?_tail hon.2).symm⟩
/-- At the commit point each process keeps a batch whose steps end on its replies. -/
theorem commit_passed {dec T r x x'} (h : Fair D o K st dec key n₀ T r (n + 1)) (h0 : n ≠ 0) {κ : Party G → PrepResult G}
    (done : ∀ j, Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r (n + 1)) = .done (κ j))
    (hu : ∀ j, u j = update ((κ j).out j (own' (whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (Witness.D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j)
    (b : Before o K st dec key n₀ T r n pub c x) (e' : ran o (relay D dec (whole G key n₀) false (r n) x) c = (x', c')) (j) :
    ∀ a ∈ (c'.state j).2.procs 0, ∃ b ∈ a.memory.batch, ((whole G key n₀).plan.party (whole G key n₀) j).after b.transcript.gots = .done (κ j) := by
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (whole G key n₀) key (Witness.D (whole G key n₀) T none' r (n + 1)) (κ j).revealed j
  have e₀ (j) : lq (ora o) (whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := D) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (Witness.D (whole G key n₀) T none' r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, Witness.D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c', b', r', -, at'', st', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => echoOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j)) (b := fun j => bodyOf (lq (ora o) (whole G key n₀) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, echoOf]) (by simp only [e₀, bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, bodyOf]; exact this.1 _⟩)
  cases r'.symm.trans e'
  intro y my
  cases (at''.state j).2.2.symm.trans my
  refine ⟨a' j th', by rw [(st' j).2.1]; rfl, Eq.trans ?_ (done j)⟩
  have l₁ := (List.length_reverse ..).trans (len j th'); have l₂ := Witness.L_length (whole G key n₀) T none' r (n + 1); have := tl j th'
  rw [Transcript.gots, Witness.after]
  generalize (a' j th').transcript.past.reverse = l at l₁ this ⊢
  generalize L (whole G key n₀) T none' r (n + 1) = l' at l₂ this ⊢
  rcases l with _ | ⟨_, l⟩; · cases l₁
  rcases l' with _ | ⟨_, l'⟩; · cases l₂
  obtain rfl : l = l' := this
  rfl
end MoulinMajority.Sealed.Seen
