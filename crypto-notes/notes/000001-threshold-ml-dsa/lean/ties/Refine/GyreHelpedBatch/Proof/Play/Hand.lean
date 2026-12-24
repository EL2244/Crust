import Refine.GyreHelpedBatch.Proof.Play.HandParts
import Refine.GyreHelpedBatch.Proof.Play.BatchBase
/-! # The step for a hand-off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {ω : Table c.p lock} {T : Tab c} {k : Book c} {s : Rec c} {x : Code c} {n : ℕ} {e : Entry c} {o : KeyOut c.p lock slots}
attribute [local irreducible] Proc.signAt Helper.node helperKey
theorem hand_node {outs} (r : Reach ω s) (hm : s.batches[n]? = some (procOf O key e (o.rho, o.t))) (h : Live O key ω e (procOf O key e (o.rho, o.t)))
    (p : (procOf O key e (o.rho, o.t)).signAt GyreHelped.expand ω (procOf O key e (o.rho, o.t)).view = .pass outs) :
    e.y.node (base O key ω n e) (e.part key (GyreHelped.expand o.rho)) = .pass outs :=
  (eq_of_heq (node_base r hm h (pk := (o.rho, o.t)) ⟨rfl, rfl, rfl, rfl⟩)).symm.trans p

/-- The crate's call gives the specification's reply and a sender. -/
theorem hand_call [Wide] (O' : Oracles) {m} (b : Bytes) (hb : GyreHelped.Small b) (hs : e.y.stage = .passed) {outs}
    (hm : HEq (Proc.signAt GyreHelped.expand ω m m.view) (Plan.pass outs : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)))
    (hn : e.y.node (base O key ω n e) (e.part key (GyreHelped.expand o.rho)) = .pass outs) {y} (hy : x.procs n = some y)
    (ok' : NodeOk O key ω n e m o y) : ∃ z, IsSender z ((senderOf key e o outs).handOff O' b).2 ∧ ∀ s' h,
      @act c key (calls O') ω s' h (.handOff n b) x = ok (some ((senderOf key e o outs).handOff O' b).1,
        { x with procs := update x.procs n (some { y with sender := some z }) }) := by
  obtain ⟨z, e1, hz⟩ := sends_ok O' ok' hs hm hn
  obtain ⟨v, e2, rfl, sm⟩ := slice?_small hb
  obtain ⟨⟨r, z'⟩, e3, h1, h2⟩ := WP.spec_imp_exists (((@sends _ (calls O').toExt O' _ _ (plays_ext O') ok'.pub).2.2 z _ hz).2 v sm)
  refine ⟨z', h2, fun s' h => ?_⟩
  have : sent (bytes ·.val) r = ((senderOf key e o outs).handOff O' (bytes v.val)).1 := by
    revert h1
    rcases r with r | r <;> rcases ((senderOf key e o outs).handOff O' (bytes v.val)).1 with u | u <;> intro h1
    · exact h1.elim
    · exact congrArg Except.ok h1
    · exact congrArg Except.error h1
    · exact h1.elim
  simp only [act, hy, e1, e2, need, bind_tc_ok, e3]
  rw [← this]; rfl

/-- The book's test of a request is the sender's. -/
theorem hand_test {outs} {q : GyreHelped.Request} :
    (∀ g ∈ q.groups, ∃ R, (senderOf key e o outs).groups[g.val]? = some (R, false)) ↔ ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent := by
  refine forall₂_congr fun g _ => ?_
  simp only [senderOf, List.getElem?_ofFn]
  constructor
  · rintro ⟨R, h⟩
    split at h
    · rename_i lt; exact ⟨lt, by simpa using congrArg Prod.snd (Option.some.inj h)⟩
    · cases h
  · exact fun ⟨h1, h2⟩ => ⟨_, by rw [dif_pos h1, decide_eq_false h2]⟩

/-- A new sender for entry `n`, with more groups spent. -/
theorem Procs.hand (h : Procs O key ω k s x) (r : Reach ω s) {s' : Rec c} (ex : Extends s s') (he : k.procs n = some e) (G : List ℕ)
    (b : s'.batches = s.batches) (sp : s'.spent = s.spent ++ G.map (n, ·))
    (sd : ∀ a rid V, (a, Said.echo rid V) ∈ s'.said ↔ (a, Said.echo rid V) ∈ s.said) {k' : Book c} {x' : Code c}
    (k1 : k'.procs = update k.procs n (some { e with spent := e.spent ++ G })) (k2 : k'.echoes = k.echoes)
    (cx : ∀ n', n' ≠ n → x'.procs n' = x.procs n')
    (cn : ∀ m o, s.batches[n]? = some m → helperKey GyreHelped.expand slots ω s e.j e.r = some o → ∀ y ∈ x'.procs n,
      NodeOk O key ω n { e with spent := e.spent ++ G } m o y) : Procs O key ω k' s' x' := by
  refine ⟨fun n' e' h' => ?_, fun n' h' => ?_, fun a rid V => by rw [sd, k2]; exact h.echoes a rid V⟩
  · rw [k1] at h'
    by_cases c : n' = n
    · subst c
      rw [update_self] at h'
      obtain rfl := Option.some.inj h'
      obtain ⟨m, o, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.ok n' e he
      refine ⟨m, o, b ▸ h1, helperKey_stable _ _ _ ex (fun y hy => (r.core.key y hy).counted) h2, h3, h4,
        fun st => let l := h5 st; ⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7, l.8, l.9⟩,
        ⟨h6.1, fun a b => ex.said.subset (h6.2 a b)⟩, fun g => ?_, cn m o h1 h2⟩
      rw [sp, List.mem_append, List.mem_append, h7]; simp
    · rw [update_of_ne c] at h'
      exact (h.ok n' e' h').frame r ex (by rw [b]) (fun g => by rw [sp]; simp [c, Ne.symm c]) (cx n' c)
  · rw [k1] at h'
    have c : n' ≠ n := fun c => by rw [c, update_self] at h'; cases h'
    rw [update_of_ne c] at h'
    rw [cx n' c]; exact h.none n' h'

/-- What an entry that has passed gives. -/
theorem ProcOk.passed (h : ProcOk O key ω s x n e) (hs : e.y.stage = .passed) : ∃ o, ∃ outs : Fin e.t → Circuit.Out c.k Fq,
    s.batches[n]? = some (procOf O key e (o.rho, o.t)) ∧ helperKey GyreHelped.expand slots ω s e.j e.r = some o ∧
    Live O key ω e (procOf O key e (o.rho, o.t)) ∧
    (procOf O key e (o.rho, o.t)).signAt GyreHelped.expand ω (procOf O key e (o.rho, o.t)).view = .pass outs ∧
    (∀ g, g ∈ e.spent ↔ (n, g) ∈ s.spent) ∧ ∀ y ∈ x.procs n, NodeOk O key ω n e (procOf O key e (o.rho, o.t)) o y := by
  obtain ⟨m, o, h1, h2, h3, -, h5, h6, h7, h8⟩ := h
  have lv := h5 (.inr hs)
  have pass {α : Type} {K : Plan c.k Fq α} (h : K.Passed) : ∃ a, K = .pass a := by
    cases K <;> first | exact ⟨_, rfl⟩ | exact h.elim
  obtain ⟨outs, p⟩ := pass (h6.1 hs)
  obtain rfl := lv.eq h3
  exact ⟨o, outs, h1, h2, lv, p, h7, h8⟩

/-- A refusal of the sender changes nothing but the making of the sender. -/
theorem hand_refused [Wide] {g a} {b : Bytes} (good : Good O key ω T k s x) (he : k.procs n = some e) (hb : GyreHelped.Small b) (hs : e.y.stage = .passed)
    (no : ∀ o outs, (senderOf key e o outs).handOff O b = (.error a, senderOf key e o outs)) :
    Follows' O key ω T x g (.handOff n b) (.error a) .plain k s := by
  refine .inr ⟨nofun, O, has_pure, ?_⟩
  cases hy : x.procs n with
  | none => exact ⟨none, x, by simp only [act, hy], nofun, good⟩
  | some y =>
    obtain ⟨o, outs, h1, h2, lv, p, -, h8⟩ := (good.procs.ok n e he).passed hs
    have nk := h8 y hy
    obtain ⟨z, hz, e1⟩ := hand_call O (m := procOf O key e (o.rho, o.t)) b hb hs (heq_of_eq p) (hand_node good.reach h1 lv p) hy nk
    rw [no] at hz e1
    refine ⟨_, _, e1 _ _, fun u hu => (Option.some.inj hu).symm, good.reach, ?_, good.labels,
      good.signers.frame good.reach (Extends.refl _) List.prefix_rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl⟩
    refine good.procs.hand good.reach (Extends.refl _) he [] rfl (by simp) (fun _ _ _ => Iff.rfl) ?_ rfl
      (fun n' c => update_of_ne c _ _) fun m' o' e2 e3 y' hy' => ?_
    · rw [List.append_nil]; exact (update_eq_self_iff.2 he.symm).symm
    · obtain rfl := Option.some.inj (h1.symm.trans e2)
      obtain rfl := Option.some.inj (h2.symm.trans e3)
      obtain rfl := Option.some.inj ((update_self n _ x.procs).symm.trans hy')
      rw [List.append_nil]
      exact ⟨nk.pub, nk.sk, nk.geo, nk.inv, nofun, fun z' hz' => Option.some.inj hz' ▸ ⟨hs, outs, heq_of_eq p, hz⟩⟩

/-- What the model's move gives on a request that the book lets pass. -/
theorem hand_move {g pk outs named out s'} {rq : Engine.Request c.p} (h1 : s.batches[n]? = some (procOf O key e pk))
    (h2 : helperKey GyreHelped.expand slots ω s e.j e.r = some o)
    (p : (procOf O key e pk).signAt GyreHelped.expand ω (procOf O key e pk).view = .pass outs) (I : List (Fin e.t)) (hI : rq.groups = I.map (·.val))
    (ok' : rq.Rules ∧ e.j ∈ rq.senders ∧ ∀ g ∈ rq.groups, (n, g) ∉ s.spent)
    (u : Under T (answerAt g ω (.handoff n rq named) s) (out, s')) (lab : Label c.p)
    (hl : lab = ⟨e.rid, rq, I.map fun i => pubOf (outs i)⟩) :
    s' = { s with spent := s.spent ++ rq.groups.map (n, ·), said := (e.j, .label lab) :: s.said } ∧
    List.Forall₂ (fun (i : Fin e.t) msg => ∃ rs : Fin c.N → Share c.N, msg = Deal.handoffSent rq.signers
      ((outs i).xi, (outs i).x, Layer.packE (outs i).e, Layer.packMask (fun a => ((outs i).m a).value), fun a => if a ∈ rq.signers then
        Layer.dot lock (fun b => slots.elt (o.levels rq.level a b)) (lock.pack (Layer.packE (outs i).e, (outs i).xi, (outs i).x)) else 0) rs ∧
      ∀ j ∈ rq.signers, if j ∈ c.Cs then rs j = named i j else T (.stream lab i e.j j) = some (rs j)) I out := by
  subst hl
  have h2' : helperKey GyreHelped.expand slots ω s e.j (procOf O key e pk).run = some o := h2
  have f1 : (procOf O key e pk).party = .inl e.j := rfl
  have f2 : (procOf O key e pk).nonces = some e.ns := rfl
  simp only [answerAt, answer, answerWith, h1, f1, f2, p, h2'] at u
  rw [if_pos ⟨ok'.1, ok'.2.1, fun g hg => ⟨by rw [hI] at hg; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg; exact i.2, ok'.2.2 g hg⟩⟩] at u
  have el : (rq.groups.map fun g => ((if h : g < (procOf O key e pk).task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD
      fun _ => (true, 0)) = I.map fun i => pubOf (outs i) := by
    rw [hI, List.map_map]
    exact List.map_congr_left fun i _ => by rw [Function.comp, dif_pos (show i.val < (procOf O key e pk).task.val from i.2)]; rfl
  rw [el] at u
  obtain ⟨msgs, u1, u2⟩ := under_bind.1 u
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (under_pure.1 u2)
  refine ⟨rfl, ?_⟩
  have := under_mapM u1
  rw [hI, List.forall₂_map_left_iff] at this
  refine this.imp fun i msg h => ?_
  obtain ⟨rs, v1, v2⟩ := under_bind.1 h
  rw [dif_pos (show i.val < (procOf O key e pk).task.val from i.2)] at v2
  refine ⟨rs, (under_pure.1 v2).symm, fun j hj => ?_⟩
  have := under_each v1 j
  rw [if_pos hj] at this
  split_ifs at this ⊢
  · exact (under_pure.1 this).symm
  · obtain ⟨v, e1, rfl⟩ := under_ask.1 this
    exact e1

/-- The sender's step on a request that passes its tests. -/
theorem handOff_ok (O' : Oracles) {outs} {b q} (hq : readRequest b = some q) (R : q.Rules (c.setting e.r 0)) (me : e.j ∈ q.A (c.setting e.r 0))
    (fr : ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent) (I : List (Fin e.t)) (hI : q.groups = I.map fun i => (i.val : Fq))
    (vI : ∀ i ∈ I, ((i.val : Fq)).val = i.val) :
    let sp := senderOf key e o outs
    let l := O'.digest (label "label") [ofFn (dig e.r), e.y.rid, q.bytes, I.flatMap fun i => (readyOf (outs i)).shown]
    sp.handOff O' b = (.ok (wire (I.flatMap fun i => sp.sent O' q l i.val (readyOf (outs i))) ++
        (q.S (c.setting e.r 0)).flatMap fun j => GyreHelped.mac O' (ofFn (key e.r (.inl e.j) (.inr j))) e.j j l),
      senderOf key { e with spent := e.spent ++ q.groups.map (·.val) } o outs) := by
  intro sp l
  have nm : (q.groups.filterMap fun n => sp.groups[n.val]?.map fun g => (n, g.1)) = I.map fun i => ((i.val : Fq), readyOf (outs i)) := by
    rw [hI, List.filterMap_map, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    simp only [Function.comp, vI i hi, sp, senderOf, List.getElem?_ofFn, dif_pos i.2, Option.map_some]
    rfl
  unfold Sender.handOff
  rw [if_neg (fun h => h rfl), hq]
  dsimp only
  rw [if_pos ⟨R, me, hand_test.2 fr⟩, nm]
  erw [List.flatMap_map, List.flatMap_map]
  refine Prod.ext rfl ?_
  show Sender.mk _ _ _ _ = Sender.mk _ _ _ _
  congr 1
  refine List.ext_getElem (by simp [sp, senderOf]) fun i _ _ => ?_
  simp [sp, senderOf]

/-- The crate's values under the call's oracles are the model's messages. -/
theorem hand_values {q : GyreHelped.Request} {z : Spoken c} {l : ℕ} {outs : Fin e.t → Circuit.Out c.k Fq} {out : List (Share c.N)}
    {S : List (Fin c.N)} (hS : S = q.S (c.setting e.r 0)) (R : q.Rules (c.setting e.r 0)) (I : List (Fin e.t)) (hI : q.groups = I.map fun i => (i.val : Fq)) (vI : ∀ i ∈ I, ((i.val : Fq)).val = i.val)
    (msgs : List.Forall₂ (fun (i : Fin e.t) msg => ∃ rs : Fin c.N → Share c.N, msg = Deal.handoffSent (requestOf e.r q).signers
      ((outs i).xi, (outs i).x, Layer.packE (outs i).e, Layer.packMask (fun a => ((outs i).m a).value),
        fun a => if a ∈ (requestOf e.r q).signers then Layer.dot lock (fun b => slots.elt (o.levels (requestOf e.r q).level a b))
          (lock.pack (Layer.packE (outs i).e, (outs i).xi, (outs i).x)) else 0) rs ∧
      ∀ j ∈ (requestOf e.r q).signers, if j ∈ c.Cs then rs j = Share.of S
        (GyreHelped.masks O (ofFn (key e.r (.inl e.j) (.inr j))) e.j j (dig l) (i.val : Fq)) else T (.stream z.2 i e.j j) = some (rs j)) I out) :
    (I.flatMap fun i => (senderOf key e o outs).sent (masked O T l z S (q.groups.flatMap fun g =>
      (S.filter (· ∉ c.Cs)).map fun j : Fin c.N => (ofFn (key e.r (.inl e.j) (.inr j)), g, e.j, j))) q (dig l) i.val
      (readyOf (outs i))) = out.flatMap (Share.flat S) := by
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by rw [List.length_map, List.length_map, msgs.length_eq]) fun a a1 a2 => ?_)
  rw [List.length_map] at a1 a2
  obtain ⟨rs, em, hr⟩ := (List.forall₂_iff_get.1 msgs).2 a a1 a2
  have hi : I[a] ∈ I := List.getElem_mem _
  rw [List.getElem_map, List.getElem_map, show out[a] = _ from em]
  subst hS
  refine (sent_flat _ (senderOf key e o outs) (q := q) R _ _ _ _ rs (flat_tags _ fun j hj => ?_) fun j hj i lt => ?_).symm
  · rw [if_pos (mem_signers.2 hj), requestOf_level R]; rfl
  · have := hr j (mem_signers.2 hj)
    have f := R.facts
    split_ifs at this with hc
    · rw [this]
      erw [Share.flat_of f.2.2.2.2.1]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, f.2.2.1]; exact lt), List.getElem_map, List.getElem_range]
      refine (congrFun (masked_miss O fun y hy ⟨_, e⟩ => ?_) i).symm
      obtain ⟨g', -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hy
      exact (by simpa using (List.mem_filter.1 hj').2 : j' ∉ c.Cs) ((show j' = j from e) ▸ hc)
    · have g1 : (I[a].val : Fq) ∈ q.groups := by rw [hI]; exact List.mem_map_of_mem hi
      have g2 : j ∈ (q.S (c.setting e.r 0)).filter fun j : Fin c.N => decide (j ∉ c.Cs) := List.mem_filter.2 ⟨hj, by simpa using hc⟩
      refine Eq.trans ?_ (congrFun (masked_hit O (j := j) (a := e.j) (List.mem_flatMap.2 ⟨_, g1, List.mem_map_of_mem g2⟩)) i).symm
      unfold streamAt
      rw [vI _ hi, show T (.stream z.2 I[a].val e.j j) = _ from this]; rfl

set_option maxHeartbeats 800000 in
theorem step_handOff [Wide] (n : ℕ) (b : Bytes) : Step O key (.handOff n b) := by
  intro ω T k s x g v h k' s' good did
  have skip {a} (d : Did g ω T (pure (a, Hint.skip, k)) s (v, h, k') s') : Follows' O key ω T x g (.handOff n b) v h k' s' := by
    obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨-, rfl, rfl⟩ : a = v ∧ Hint.skip = h ∧ k = k' := by simpa using e1
    exact .inl ⟨rfl, good⟩
  change Did g ω T (toParty k (k.procs n) (GyreHelped.Small b) fun e => handOff O key n e k b) s (v, h, k') s' at did
  unfold toParty at did
  cases he : k.procs n with
  | none => rw [he] at did; exact skip did
  | some e =>
  rw [he] at did
  dsimp only at did
  split_ifs at did with hb
  swap
  · exact skip did
  by_cases hs : e.y.stage = .passed
  swap
  · have : handOff O key n e k b = pure (.error .Step, .plain, k) := by
      unfold handOff; revert hs; cases e.y.stage <;> intro hs <;> first | exact absurd rfl hs | rfl
    rw [this] at did
    obtain ⟨e1, rfl⟩ := did_pure.1 did
    obtain ⟨rfl, rfl, rfl⟩ : Except.error Abort.Step = v ∧ Hint.plain = h ∧ k = k' := by simpa using e1
    refine .inr ⟨nofun, O, has_pure, ?_⟩
    cases hy : x.procs n with
    | none => exact ⟨none, x, by simp only [act, hy], nofun, good⟩
    | some y =>
      obtain ⟨m, o, -, -, -, -, -, -, -, h8⟩ := good.procs.ok n e he
      have ok' := h8 y hy
      have no : y.sender = none := Option.eq_none_iff_forall_not_mem.2 fun z hz => hs (ok'.sender z hz).1
      letI := calls O
      have st : y.helper.step ≠ .Passed := fun t => hs (ok'.inv.ends.1.1 t)
      obtain ⟨back, e2⟩ : ∃ back, y.helper.program_mut (@program (calls O)) = ok (none, back) := by
        unfold engine.Helper.program_mut
        rw [step_passed, bind_tc_ok, if_neg (by simp [st])]
        exact ⟨_, rfl⟩
      have e3 : @Node.sends (calls O) y = ok none := by
        unfold Node.sends; rw [no]; dsimp only; rw [e2, bind_tc_ok]; rfl
      exact ⟨some (.error .Step), x, by simp only [act, hy, e3, bind_tc_ok], fun u hu => by cases hu; rfl, good⟩
  obtain ⟨o, outs, h1, h2, lv, p, sp, h8⟩ := (good.procs.ok n e he).passed hs
  obtain ⟨o₀, bl, same⟩ := blank_pass lv ⟨rfl, rfl, rfl, rfl⟩ (heq_of_eq p)
  have refuse {a} (d : Did g ω T (pure (Except.error a, Hint.plain, k)) s (v, h, k') s')
      (no : ∀ o outs, (senderOf key e o outs).handOff O b = (.error a, senderOf key e o outs)) :
      Follows' O key ω T x g (.handOff n b) v h k' s' := by
    obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨rfl, rfl, rfl⟩ : Except.error a = v ∧ Hint.plain = h ∧ k = k' := by simpa using e1
    exact hand_refused good he hb hs no
  unfold handOff at did
  rw [hs, bl] at did
  cases hq : readRequest b with
  | none =>
    rw [hq] at did
    exact refuse did fun o outs => by unfold Sender.handOff; rw [if_neg (fun h => h rfl), hq]
  | some q =>
  rw [hq] at did
  dsimp only at did
  by_cases t1 : q.Rules (c.setting e.r 0) ∧ e.j ∈ q.A (c.setting e.r 0) ∧ ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent
  swap
  · rw [if_pos t1] at did
    exact refuse did fun o outs => by
      unfold Sender.handOff; rw [if_neg (fun h => h rfl), hq]
      exact if_neg fun ⟨a, b, d⟩ => t1 ⟨a, b, hand_test.1 d⟩
  rw [if_neg (not_not.2 t1)] at did
  by_cases t2 : GyreHelped.Small k.labels
  swap
  · rw [if_pos t2] at did; exact skip did
  rw [if_neg (not_not.2 t2)] at did
  obtain ⟨R, me, fr⟩ := t1
  obtain ⟨I, hI, vI⟩ := groups_fin fun g hg => (fr g hg).1
  have gI : (requestOf e.r q).groups = I.map (·.val) := by
    show q.groups.map _ = _
    rw [hI, List.map_map]; exact List.map_congr_left vI
  have eo : (q.groups.filterMap fun g => if h : g.val < e.t.val then some (o₀ ⟨_, h⟩) else none) = I.map o₀ := by
    rw [hI, List.filterMap_map, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    have := vI i hi
    rw [Function.comp, dif_pos (by rw [this]; exact i.2)]
    exact congrArg (some ∘ o₀) (Fin.ext this)
  have e1 : ((I.map o₀).flatMap fun z => (readyOf z).shown) = I.flatMap fun i => (readyOf (outs i)).shown := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun i _ => by simp only [Ready.shown, readyOf, (same i).1, (same i).2]
  have e2 : (I.map o₀).map (pubOf (p := c.p)) = I.map fun i => pubOf (outs i) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => by funext l; simp only [Function.comp, pubOf, (same i).1, (same i).2]
  rw [eo, e1, e2] at did
  generalize hx : (([ofFn (dig e.r), e.y.rid, q.bytes, I.flatMap fun i => (readyOf (outs i)).shown],
    ⟨e.rid, requestOf e.r q, I.map fun i => pubOf (outs i)⟩) : Spoken c) = z at did
  generalize hL : (if z ∈ k.labels then k.labels else k.labels ++ [z]) = L at did
  obtain ⟨out, s₁, d1, d2⟩ := did_bind.1 did
  obtain ⟨e3, rfl⟩ := did_pure.1 d2
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj e3 |>.imp_right Prod.mk.inj
  obtain ⟨rc, ex⟩ := d1.reach good.reach
  have z2 : z.2 = ⟨e.rid, requestOf e.r q, I.map fun i => pubOf (outs i)⟩ := by rw [← hx]
  obtain ⟨es, msgs⟩ := hand_move h1 h2 p I gI ⟨requestOf_rules R, mem_senders.2 me, fun g hg hn => by
    obtain ⟨y, hy, rfl⟩ := mem_groups.1 hg; exact (fr y hy).2 ((sp _).2 hn)⟩ (did_move.1 d1) z.2 z2
  have pre : k.labels <+: L := by rw [← hL]; split_ifs; exacts [List.prefix_rfl, List.prefix_append _ _]
  have cached (i) (hi : i ∈ I) (j) (hj : j ∈ (requestOf e.r q).signers) (hc : j ∉ c.Cs) : (T (.stream z.2 i.val e.j j)).isSome := by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨rs, -, hr⟩ := (List.forall₂_iff_get.1 msgs).2 a ha (msgs.length_eq ▸ ha)
    have := hr j hj
    rw [if_neg hc] at this
    exact Option.isSome_iff_exists.2 ⟨_, this⟩
  have formed : Formed z := by
    have len : q.groups.length = (I.map outs).length := by rw [hI]; simp
    obtain ⟨s1, s2⟩ := shown_lanes (I.map outs) len
    refine ⟨q, e.y.rid, fun p => lanesOf' (I.map outs)[p], (Hand.readRequest_some hq).1, ?_, ?_, ?_, ?_⟩ <;> rw [← hx]
    · exact R
    · rw [s1, List.flatMap_map]; rfl
    · rfl
    · rw [← s2, List.map_map]; rfl
  have labels : Labels T { k with
      procs := update k.procs n (some { e with spent := e.spent ++ q.groups.map (·.val) }), labels := L,
      spoken := (e.j, z) :: k.spoken } s₁ := by
    have zL : z ∈ L := by rw [← hL]; split_ifs with m; exacts [m, by simp]
    refine ⟨?_, fun y hy => ?_, fun a y hy => ?_, fun a lab hl => ?_⟩
    · have := good.labels.nodup
      unfold GyreHelped.Small at t2
      show L.Nodup ∧ L.length ≤ _
      rw [← hL]; split_ifs with m
      · exact this
      · exact ⟨List.nodup_append.2 ⟨this.1, List.nodup_singleton _, fun a ha b hb e => m (by rw [← List.mem_singleton.1 hb, ← e]; exact ha)⟩,
          by simp; omega⟩
    · change y ∈ L at hy
      rw [← hL] at hy; split_ifs at hy
      · exact good.labels.formed y hy
      · exact (List.mem_append.1 hy).elim (good.labels.formed y) fun hy => List.mem_singleton.1 hy ▸ formed
    · rw [es]
      rcases List.mem_cons.1 hy with e4 | hy
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
        refine ⟨zL, List.mem_cons_self, fun g hg j hj hc => ?_⟩
        rw [z2] at hg hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (gI ▸ hg)
        exact cached i hi j hj hc
      · obtain ⟨a1, a2, a3⟩ := good.labels.spoken a y hy
        exact ⟨pre.subset a1, List.mem_cons_of_mem _ a2, a3⟩
    · rw [es] at hl
      rcases List.mem_cons.1 hl with e4 | hl
      · rw [Said.label.inj (Prod.mk.inj e4).2, z2]
        exact fun e => R.1 (by rw [hI, List.map_eq_nil_iff.1 e]; rfl)
      · exact good.labels.said a lab hl
  have fin {x' : Code c} (c1 : x'.signers = x.signers) (c2 : ∀ n', n' ≠ n → x'.procs n' = x.procs n')
      (c3 : ∀ y ∈ x'.procs n, NodeOk O key ω n { e with spent := e.spent ++ q.groups.map (·.val) } (procOf O key e (o.rho, o.t)) o y) :
      Good O key ω T { k with
        procs := update k.procs n (some { e with spent := e.spent ++ q.groups.map (·.val) }), labels := L,
        spoken := (e.j, z) :: k.spoken } s₁ x' := by
    refine ⟨rc, good.procs.hand good.reach ex he _ (by rw [es]) (by rw [es]; rfl) (fun a rid V => by rw [es]; simp) rfl rfl c2
      fun m' o' e2 e3 => ?_, labels, good.signers.frame good.reach ex pre rfl rfl (by rw [es]) (by rw [es]; exact ⟨rfl, rfl, rfl⟩) c1⟩
    obtain rfl := Option.some.inj (h1.symm.trans e2)
    obtain rfl := Option.some.inj (h2.symm.trans e3)
    exact c3
  obtain ⟨O', hO⟩ : ∃ O', masked O T (L.idxOf z) z (q.S (c.setting e.r 0)) (q.groups.flatMap fun g => ((q.S (c.setting e.r 0)).filter
    fun j : Fin c.N => decide (j ∉ c.Cs)).map fun j : Fin c.N => (ofFn (key e.r (.inl e.j) (.inr j)), g, e.j, j)) = O' := ⟨_, rfl⟩
  refine .inr ⟨nofun, O', hO ▸ has_masks O key fun y hy => ?_, ?_⟩
  · obtain ⟨g', hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (hI ▸ hg)
    obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
    have := cached i hi j (mem_signers.2 j1) (by simpa using j2)
    rwa [← vI i hi] at this
  cases hy : x.procs n with
  | none => exact ⟨none, x, by simp only [act, hy], nofun, fin rfl (fun _ _ => rfl) (by rw [hy]; nofun)⟩
  | some y =>
    have nk := h8 y hy
    obtain ⟨u, hu, e4⟩ := hand_call O' (m := procOf O key e (o.rho, o.t)) b hb hs (heq_of_eq p) (hand_node good.reach h1 lv p) hy nk
    have lab : O'.digest (label "label") [ofFn (dig e.r), e.y.rid, q.bytes, I.flatMap fun i => (readyOf (outs i)).shown] = dig (L.idxOf z) := by
      rw [← hO]
      exact (masked_digest O _ _).trans (if_pos (by rw [← hx]))
    have hk := handOff_ok (key := key) (o := o) (outs := outs) O' hq R me fr I hI vI
    rw [lab] at hk
    rw [hk] at hu
    refine ⟨_, _, e4 _ _, fun w hw => ?_, fin rfl (fun n' c => update_of_ne c _ _) fun y' hy' => ?_⟩
    · have v1 := hand_values (key := key) (o := o) rfl R I hI vI msgs
      rw [hO] at v1
      have v2 (j : Fin c.N) (kk) : GyreHelped.mac O' kk e.j j (dig (L.idxOf z)) = GyreHelped.mac O kk e.j j (dig (L.idxOf z)) :=
        hO ▸ masked_mac O ..
      refine (Option.some.inj hw).symm.trans ((congrArg Prod.fst hk).trans ?_)
      exact congrArg Except.ok (congrArg₂ (· ++ ·) (congrArg wire v1) (List.flatMap_congr fun j _ => v2 j _))
    · obtain rfl := Option.some.inj ((update_self n _ x.procs).symm.trans hy')
      exact ⟨nk.pub, nk.sk, nk.geo, nk.inv, nofun, fun z' hz' => Option.some.inj hz' ▸ ⟨hs, outs, heq_of_eq p, hu⟩⟩
end Refine.GyreHelpedBatch.Play
