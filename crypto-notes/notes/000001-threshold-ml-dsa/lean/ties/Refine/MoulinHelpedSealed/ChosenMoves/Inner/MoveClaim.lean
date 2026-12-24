import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveRound
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The start of a sealed resharing, and the claim -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.ShutKey (host keyAfter greeting)
variable {G : Setup} {X : Tables} {p : Fixed G} {H : Here G}

theorem new_task [moulin_majority.Ext] (t t' on c z) : Reshare.new t on c z = (fun u => ({ u.1 with task := t }, u.2)) <$> Reshare.new t' on c z := by
  obtain ⟨ch, g, m⟩ := z
  unfold Reshare.new
  simp only [Std.uncurry_apply_pair]
  repeat' first | exact Shut.ends rfl | refine Shut.both_pair rfl fun _ _ => ?_ | refine Shut.both rfl fun _ => ?_
/-- The first message holds the nonce and the ciphertexts. -/
theorem first_message (ht : H.l.task = p.t) (so : Sound H.l.task) (hj : H.l.party ∈ partyList H.l.task) (h0 : H.l.n = 0) (hz : H.l.attempts = 0) :
    H.messageAt X {} = H.l.nonce ++ (greeted H.l.task H.l.party).flatMap fun i => (H.sent i).1 := by
  have ap {j} (a : j ∈ H.l.task.parties) : j ∉ H.l.task.receivers := fun b => disjoint_left.1 (disjoint_old_new so.task) a b
  have m0 : H.l.party ∈ (MoulinHelped.Field.nonces : MoulinHelped.Field G).senders H.l.task := hj
  unfold Here.messageAt
  rw [fields_eq ht hz, h0, List.cons_append, List.cons_append, List.getD_cons_zero, List.filter_cons_of_pos (by exact decide_eq_true m0)]
  by_cases o : H.l.party ∈ H.l.task.parties
  · have g : greeted H.l.task H.l.party = H.l.task.receiverList.erase H.l.party := by
      rw [List.erase_of_not_mem fun a => ap o (mem_news.1 a)]; rw [ht] at o ⊢; exact if_pos o
    rw [List.filter_cons_of_pos (by exact decide_eq_true (mem_olds.2 o)), List.filter_cons_of_neg (by exact fun a => ap o (mem_news.1 (of_decide_eq_true a))), g]
    simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, Here.tagsAt, List.append_nil]
    rfl
  · have g : greeted H.l.task H.l.party = (partyList H.l.task).erase H.l.party := by rw [ht] at o ⊢; exact if_neg o
    rw [List.filter_cons_of_neg (by exact fun a => o (mem_olds.1 (of_decide_eq_true a))),
      List.filter_cons_of_pos (by exact decide_eq_true (mem_news.2 ((mem_partiesOf.1 hj).resolve_left o))), g]
    simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, Here.tagsAt, List.append_nil]
    rfl
/-- The first message leaves, in the state H with the parts of the sealed task c'. -/
theorem new_shut {tk c' : committee.Task} {on : committee.Shared} {c : committee.Committee} {ch g m q} {j nonce secret key keys} {parts : List Bytes}
    (eH : H = greeting X j p.t parts nonce secret key keys) (ln : nonce.length = 64) (ht : TaskIs tk p.t q) (hg : c'.group = tk.group) (sl : c'.sealed = true)
    (hp : owned c'.parts.val = parts ∧ parts.length ≤ 9) (hc : CommitteeIs (G := G) c p.ρ p.new ∧ Moulin.PublicKeyIs on.key p.key.rho (X.ora (.a p.key.rho)) p.key.t)
    (r1 : ChannelIs .live false 0 ch H) (r2 : GreetingIs g p.kem H) (r3 : MessageIs X .live H {} m)
    (hk : ∀ i ∈ partyList p.t, i ≠ j → i ∉ greeted p.t j → (keys i).length = 64) (ho : j ∈ p.t.receivers → keys j = []) :
    Reshare.new (X := X.ext) c' on c (ch, g, m) ⦃ u => bytes u.2.val = nonce ++ (greeted p.t j).flatMap (fun i => (H.sent i).1) ∧
      ∀ held, (j ∈ p.t.parties → HoldsBoth held (5912, 2608) p.share) → InnerAt X p { u.1 with held := held } H (.early (afterGreet p.t j) false) ⦄ := by
  subst eH
  have so := ht.group.sound
  obtain ⟨⟨s, v⟩, e, a1, a2, a4⟩ := spec_imp_exists (new_spec' (X := X) (role := .live) (p := p) (task := tk) (on := on) (c := c) (ch := ch) (g := g) (m := m)
    (H := reparts (greeting X j p.t parts nonce secret key keys) q)
    ⟨rfl, channel_parts r1 q, ht, ⟨rfl, rfl⟩, hc, .inl rfl, fun _ a ha na u => hk a ha na (u.resolve_left (not_not.2 rfl)), fun _ => ho, rfl⟩ rfl
    (fun _ => first_sized' (p := p) rfl so rfl rfl ln r2.sized) (message_parts r3 q))
  rw [@new_task X.ext c' tk, e, Shut.map_ok, spec_ok]
  refine ⟨a1.trans (first_message (p := p) rfl so r1.member rfl rfl), fun held hh => ⟨sl, s.task, q, _, .inl rfl, ?_, fun _ => ⟨?_, hp⟩, fun u => absurd rfl u⟩⟩
  · have w := a4 held
    have c0 := w.base.ch
    exact .greet ⟨w.base.congr ⟨c0.group, c0.member, c0.me, c0.session, c0.view, c0.round, c0.small, c0.keys, c0.own, c0.runs, c0.erased, rfl⟩ rfl rfl rfl,
      w.flies, w.waits, w.back, w.spread⟩ rfl (a2 ▸ ⟨r2.seed, r2.sent, r2.secrets, r2.sized⟩) hh
  · have k := (@new_task X.ext tk tk on c (ch, g, m)).symm.trans e
    rw [e, Shut.map_ok] at k
    exact hg.trans (congrArg (·.1.task.group) (Result.ok_injective k))
theorem moving : Moving := fun G X hG hK hw => by
  refine ⟨?_, fun _ _ _ _ => shown, fun _ _ _ _ tail h => listed h tail, fun _ _ _ _ inc seed h ht => round_shut hG h ht inc seed,
    fun _ _ _ _ h n => forget_shut h n,
    fun _ _ _ y inc h ht => by cases y <;> exact confirm_shut h ht inc⟩
  intro on c S key ρ old new view kem tk c' draw nonce secret hs hc hρ t parts pk seed ht ec ep hd ln _ opens
  have so := ht.group.sound
  have eg : c'.group = tk.group := by rw [ec]
  have hg : GroupIs c'.group t := eg ▸ ht.group
  have rg : Registered on.committee c t pk := registered_reshare so hs.2.1 hc
  have few : (parts ++ [text "sealed"]).length ≤ 9 := by simp [parts, t, taskParts]
  have wr : committee.Task.write c' ⦃ r => bytes r.val = encode (parts ++ [text "sealed"]) ⦄ := by
    have sh : ∀ z ∈ parts ++ [text "sealed"], z.length ≤ 512 := fun z m => by
      rcases List.mem_append.1 m with m | m
      exacts [ht.short z m, by rw [List.mem_singleton.1 m]; decide]
    have := room_le sh
    unfold committee.Task.write
    refine spec_bind (encode_owned_spec _ (by rw [deref_val, ep]; have := usize_big; omega)) fun s hs => ?_
    simp only [secret_deref, bind_tc_ok, to_vec_eq, spec_ok, vec_mk_val, deref_val]
    rw [hs, deref_val, ep]
  have home {i} (hi : i ∈ S) : G.committee i = key.committee := (mem_filter.1 (so.task.1 hi)).2
  refine ⟨fun joins held => ShutKey.greeting_none X hG hK hg rg joins kem held draw, fun j hj hk => ?_, fun own j x held hx hj hk eh => ?_⟩
  · have no : j ∉ t.parties := fun a => disjoint_left.1 (disjoint_old_new so.task) a hj
    refine spec_mono (ShutKey.greeting_sealed X hG hK hg rg true kem _ draw rfl wr (keys := fun _ => []) hd ln hj hk (.inl ⟨rfl, fun _ => rfl⟩)) fun r q => ?_
    dsimp only at q
    split_ifs at q ⊢
    swap; · exact q
    obtain ⟨ch, g, m, rfl, r1, r2, r3⟩ := q
    exact ⟨_, rfl, r1.me_eq (by simp), spec_mono (new_shut (p := ⟨S, key, ρ, new, seed, 0⟩) rfl ln ht eg (by rw [ec]) ⟨ep, few⟩ ⟨hc, hs.2.2⟩ r1 r2 r3
      (fun a ha na u => absurd (not_greeted so rfl ha na u).2.2 no) fun _ => rfl) fun u ⟨a, b⟩ => ⟨a, b u.1.held fun v => absurd v no⟩⟩
  · have kx {i} (hi : i ∈ S) : (if G.committee i = ρ then [] else x.keys (G.point i)) = x.keys (G.point i) := if_neg (by rw [home hi]; exact hρ)
    have hks := placed_spec X hG hx hg rfl
    rw [eh, spec_ok] at hks
    refine spec_mono (ShutKey.greeting_sealed X hG hK hg rg false kem held draw rfl wr (keys := fun i => if G.committee i = ρ then [] else x.keys (G.point i)) hd ln hj hk
      (.inr ⟨hks _ (fun _ a => kx a) (fun a ha => if_pos (by simpa [t, Task.receivers, Setup.members] using ha)) j,
        fun e => by have := hx.sized (G.point j); rw [(kx hj).symm.trans e] at this; cases this⟩)) fun r q => ?_
    dsimp only at q
    split_ifs at q ⊢
    swap; · exact q
    obtain ⟨ch, g, m, rfl, r1, r2, r3⟩ := q
    exact ⟨_, rfl, r1.me_eq (by simp), spec_mono (new_shut (p := ⟨S, key, ρ, new, seed, x.share⟩) rfl ln ht eg (by rw [ec]) ⟨ep, few⟩ ⟨hc, hs.2.2⟩ r1 r2 r3
      (fun a ha na u => (congrArg List.length (kx (not_greeted so rfl ha na u).2.1)).trans (hx.sized _))
      fun u => absurd u (disjoint_left.1 (disjoint_old_new so.task) hj)) fun u ⟨a, b⟩ => ⟨a, b (own.mod_p, own.mod_q) fun _ => ⟨hx.modP, hx.modQ⟩⟩⟩
end Refine.Helped.ShutMove
