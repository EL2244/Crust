import Refine.MoulinHelpedSealed.Keys.Inner.Greet
open Common MoulinMajority MoulinHelped
/-! # The start of a sealed key generation -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y : Bytes} {H : Here G}

/-- The state in which the first message has left, with the task c₀ in place of the one that new makes. -/
theorem new_sealed (hw : System.Platform.numBits = 64) (L : Laid G) {c : committee.Committee} (hc : CommitteeIs (G := G) c ρ y) {ch g m} {c₀ : committee.Task}
    (ht : H.l.task = .keygen ρ) (hp : TaskIs c₀ H.l.task H.l.parts) (h0 : H.l.n = 0 ∧ H.l.attempts = 0 ∧ H.l.start = 0 ∧ H.past = [])
    (hch : ChannelIs .live false 0 ch H) (hm : MessageIs X .live H H.l.last m) (hz : H.Sized X)
    (hg : GreetingIs g kem H ∧ ∀ j, H.keys j = []) (hs : H.spread = false ∧ H.lists = false ∧ H.l.fast = false) :
    keygen.KeyGen.new (X := X.ext) c ch g m ⦃ r => bytes r.2.val = H.messageAt X H.l.last ∧
      EarlyAt X .live kem C ρ y { r.1 with task := c₀ } H (fun _ _ => afterFirst H.l.task H.l.party) ∧ Waiting' X .live r.1 H ⦄ := by
  have fl := first_flies .live hch.group.sound h0.1 h0.2.1
  unfold keygen.KeyGen.new
  simp only [committee_clone, form_eq, bind_tc_ok, Moulin.secret_new, keygen.secret, deal_none]
  refine spec_bind (hch.send_spec fl.1 (fun _ => hz) hm) ?_
  rintro ⟨v, _⟩ ⟨q, rfl⟩
  refine spec_bind (keygen_spec X hw L hc) fun tk htk => spec_bind (extra_spec hc.2.2.2.1) fun a ha =>
    spec_bind (sizes_spec (G := G) (ρ := ρ)) fun sz hz => spec_bind (Key.pair_at ha).1 fun x1 w1 => spec_bind (Key.pair_at ha).2 fun x2 w2 =>
    spec_bind (sizes_spec (G := G) (ρ := ρ)) fun s1 h1 => spec_bind (Key.pair_at h1.kept).1 fun i hi => ?_
  have hi : i.val = 10147 := hi
  step as ⟨i1, e1⟩
  refine spec_bind (sizes_spec (G := G) (ρ := ρ)) fun s2 h2 => spec_bind (Key.pair_at h2.kept).2 fun j hj => ?_
  have hj : j.val = 1301 := hj
  step as ⟨j1, e2⟩
  refine spec_bind (engine_new _ (P := H.l.task.plan) (ht ▸ ⟨hz.signs, hz.masks, ?_, hz.first, hz.products⟩)) fun en hen =>
    spec_bind program_default fun pr hpr => spec_bind (Pₘ := fun _ => True) (by simp [key.Opened.Insts.CoreDefaultDefault.default,
      core.default.DefaultArray.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun op _ => (spec_ok _).2 ⟨q, ⟨⟨nofun, L, ht, h0.2.1, h0.2.2.1,
        hp, hc, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, fun n => absurd h0.1 n, fun _ n => absurd h0.1 n, by rw [h0.2.2.2, h0.1]; rfl,
        fun n => absurd h0.1 n, hs.2.2⟩, by rw [h0.1]; exact hch.fields .., .greet h0.1 hen hpr fun _ => hg, hs.1⟩,
      ⟨hm, fun e => by rw [e] at fl; cases fl.2⟩, fl.1, fun _ => back_of_quiet X hs.2.1, h0.2.2.1⟩
  show [i1.val, j1.val] = [13171, 2741]
  rw [show i1.val = 13171 by omega, show j1.val = 2741 by omega]
theorem bare_of {ch : channel.Channel} {e k} (h : ChannelIs .live e k ch H) : ChannelIs .live e k (bareCh ch) H :=
  ⟨h.group, h.member, h.me, h.session, h.view, h.round, h.small, h.keys, h.own, h.runs, h.erased, rfl⟩
/-- Before the first reply the hash is not read. -/
theorem first_viewed {s : keygen.KeyGen} {c' : committee.Task} (n0 : H.l.n = 0) (h : EarlyAt X .live kem C ρ y { s with task := unflag c' } H fun _ _ => afterFirst H.l.task H.l.party) :
    EarlyAt X .live kem C ρ y (viewed { s with task := c' } s.ch.view) (rehash H (bytes s.ch.view.val)) fun _ _ => afterFirst H.l.task H.l.party := by
  have st : Undealt s.engine H.l.task.plan ∧ s.program.tested.val = [] ∧ GreetingIs s.greeting kem H ∧ ∀ j, H.keys j = [] := by
    have := h.stage
    generalize (fun _ _ => afterFirst H.l.task H.l.party : EarlyRest G) = k at this
    cases this with
    | greet _ a b d => exact ⟨a, b, d rfl⟩
    | «show» _ _ _ _ _ _ P => have := P.counts; omega
    | _ => omega
  exact ⟨⟨h.runs, h.laid, h.task, h.attempts, h.start, h.taskIs, h.committee, h.extra, h.weights, h.idle, fun n => absurd n0 n, fun _ n => absurd n0 n, h.past,
    fun n => absurd n0 n, h.long⟩, Shut.ChannelIs.rehash (bare_of h.ch) rfl,
    .greet n0 st.1 st.2.1 fun _ => ⟨⟨st.2.2.1.seed, st.2.2.1.sent, st.2.2.1.secrets, st.2.2.1.sized⟩, st.2.2.2⟩, h.spread⟩
/-- The start of a sealed key generation. -/
theorem start_claim (L : Laid G) (hK : Sized X.K) (hw : System.Platform.numBits = 64) : letI := X.ext
    ∀ (c : committee.Committee) ρ y (kem : Array U8 64#usize) (tk c' : committee.Task) (draw : Slice U8) nonce secret,
    CommitteeIs (G := G) c ρ y → let t : MoulinHelped.Task G := .keygen ρ; let parts := taskParts X y [] [] t ++ [text "sealed"]
    committee.Task.keygen c = .ok tk → c' = { tk with parts := c'.parts, sealed := true } → owned c'.parts.val = parts →
    bytes draw.val = nonce ++ secret → nonce.length = 64 → secret.length = 64 →
    ((∀ j ∈ G.members ρ, keyIn y j ≠ ownKey X kem) → pairs.Greeting.sealed c' c c false kem (alloc.vec.Vec.new U8) draw ⦃ r => r = .Err .Task ⦄) ∧
    ∀ j ∈ G.members ρ, keyIn y j = ownKey X kem → let H := greeting X j t parts nonce secret (keyIn y) fun _ => []
      pairs.Greeting.sealed c' c c false kem (alloc.vec.Vec.new U8) draw ⦃ r => if ∀ i ∈ greeted t j, X.K.key (keyIn y i) then
        ∃ ch g m, r = .Ok (ch, g, m) ∧ keygen.KeyGen.new c ch g m ⦃ z =>
          bytes z.2.val = nonce ++ (greeted t j).flatMap (fun i => (H.sent i).1) ∧
          InnerAt X (_root_.Rust.fixed 64 kem.val) ρ y ⟨{ z.1 with task := c' }, none⟩ H (.early fun _ _ => afterFirst t j) ⦄
      else r = .Err .Task ⦄ := by
  intro c ρ y kem tk c' draw nonce secret hc t parts ek ec ep hd ln _
  have htk : TaskIs tk t (taskParts X y [] [] t) := by have := keygen_spec X hw L hc; rwa [ek, spec_ok] at this
  have hp : TaskIs (unflag c') t parts := by
    rw [ec]
    refine ⟨htk.group, htk.attempts, htk.extra, htk.audits, htk.params, htk.row, ep, by simp [parts, t, taskParts], fun p m => ?_, rfl⟩
    rcases List.mem_append.1 m with m | m
    · exact htk.short p m
    · rw [List.mem_singleton.1 m]; decide
  have hg : GroupIs c'.group t := hp.group
  refine ⟨greeting_none X L hK hg (registered_make hc) false kem _ draw, fun j hj hk => ?_⟩
  intro H
  refine spec_mono (greeting_sealed X L hK hg (registered_make hc) false kem _ draw rfl (parts := parts) (keys := fun _ => []) (task_write (c := unflag c') hp) hd ln hj hk
    (.inl ⟨rfl, fun _ => rfl⟩)) fun r q => ?_
  dsimp only at q
  split_ifs at q ⊢
  swap; · exact q
  obtain ⟨ch, g, m, rfl, q1, q2, q3⟩ := q
  obtain ⟨C, K⟩ := checks (G := G) X .live
  have mj : j ∈ t.partyList := by have : j ∈ partyList t := q1.member; simpa [partyList, t, Task.receiverList, Task.receivers] using this
  have fs : H.l.fields = [.nonces, .ciphertexts t.partyList t.partyList] := rfl
  have sz : H.Sized X := by
    intro f hf _ _
    rw [fs] at hf
    rcases List.mem_pair.1 hf with rfl | rfl
    · show nonce.length = _
      simp [ln, routeOf, shapeSize, entryShape]
    · show (List.flatMap _ _).length = _ * 1568
      rw [List.length_flatMap]
      exact (congrArg List.sum (List.map_congr_left (g := fun _ => 1568) q2.sized)).trans (by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]; exact congrArg (· * 1568) (if_pos rfl).symm)
  refine ⟨ch, g, m, rfl, spec_mono (new_sealed (C := C) (H := H) hw L hc rfl hp ⟨rfl, rfl, rfl, rfl⟩ q1 q3 sz ⟨q2, fun _ => rfl⟩ ⟨rfl, rfl, rfl⟩)
    fun ⟨s, v⟩ ⟨u1, u2, u3⟩ => ⟨u1.trans ?_, rfl, ⟨u3.waits, u3.flies, u3.back, u3.start⟩, bare_of u2.ch, C, s.ch.view, K, first_viewed rfl u2⟩⟩
  have m0 : j ∈ (MoulinHelped.Field.nonces : MoulinHelped.Field G).senders t := by simpa [MoulinHelped.Field.senders, t, Task.receiverList, Task.receivers] using mj
  unfold Here.messageAt
  rw [fs, List.filter_cons_of_pos (by exact decide_eq_true m0), List.filter_cons_of_pos (by exact decide_eq_true mj)]
  simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, Here.tagsAt, List.append_nil]
  rfl
end Refine.Helped.ShutKey
