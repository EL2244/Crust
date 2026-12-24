import MoulinHelped.Live.Hints.GamePlan
import MoulinHelped.Live.Proof.Completes.Top
/-! # The network goes on after a batch that ends by chance -/
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live.Hints
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Tool Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}
  {t : Task G} {i : Party G} {key : KeyInfo} {u : ℕ → Vals} {msg : Bytes}

theorem note_empty {L} {p : Selector G} (h : Fresh L p) (ρ S) : p.note ρ S {} = { p with failed := true } := by
  obtain ⟨a, b, c, d, e, f, i, j, k⟩ := p
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp [Selector.note]
section
variable (early : EarlyRule) (door : LoadDoor) (load : LoadAlike) (sign : SignAlike) (hD : AllAt D msg) (hG : G.Ok)
  (hρ : Fitting (G := G) Task.plan)
include early door load sign hD hG hρ in
theorem batch_most {S : List (Party G)} {K : Size} (ht : t = .batch S.toFinset key K) (h0 : t.slots = 0) (clean : Disjoint t.parties G.corrupt)
    (fit : Fits t z) (hz : MoulinHelped.Reached g z) (hi : i ∈ t.parties) {n : ℕ} (ph : s₀.phase = .early i) (st : s₀.t = t) (vs : s₀.views = none)
    (fu : s₀.fuel = n + 1) (sg : s₀.signed = false) (room : z.2.1.attemptsSpent + 32 ≤ G.maxAttempts) (calm : m.missed ⊆ G.corrupt) :
    GivesF g D (forgetCommands (Recording.batch S i key K (n + 1))) m z s₀ fun y m' z' s' => Astray g key u z' ∨
      (y = ((some {}, false), []) ∧ Over s₀ (some {}, false) s' ∨ (∃ b, y.1 = (none, b) ∧ Over s₀ (none, b) s') ∧
        ∃ w, y.2 = [w] ∧ Fine key msg w ∧ Span z.1.runs.length z'.1.runs.length w.batch.transcript.sid) ∧
        m'.missed ⊆ G.corrupt ∧ z.1.runs.length ≤ z'.1.runs.length ∧ z'.1.runs.length ≤ z.1.runs.length + #t.parties ∧ cnt 1 z'.1 ≤ cnt 1 z.1 + 1 ∧
        z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + 32 := by
  have ok := fit.1
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have ha : t.afterCommit = t := Task.after_plain h0
  have ik : i ∈ t.holders := by rw [← Task.after_old, ha]; exact hi
  have nb : ¬ isKeygen s₀.t := by rw [st, ht]; nofun
  have stay {β : Type} {p : Coordinator G β} {m z s} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : Astray g key u z) : GivesF g D p m z s fun a m' z' s' => Astray g key u z' ∨ Q a m' z' s' :=
    (GivesF.of (Gives.steady (astray_steady hG hρ) h fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  refine GivesF.bind (((early G g D t key i m z s₀ hG hρ ⟨ok, hb.new⟩ ik hz ph st vs).and (early_opened hG hρ key i)).both reached_steady hz
    fun y m₁ z₁ s₁ h₁ ⟨h, c₀, op, ec⟩ => ?_)
  have calm₁ := op.2.2.2.2.2 fit calm
  rcases y with y | ⟨κ, h', c⟩
  · obtain ⟨rfl, T, l, rfl⟩ := h hb calm₁
    exact GivesF.pure (.inr ⟨.inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [FaithfulState.batchOver, sg], fun _ e => (Option.some.inj e).symm⟩, calm₁, op.2.1, op.1,
      (op.2.2.1 1).trans (by split_ifs <;> omega), by rw [op.2.2.2.1]; omega⟩)
  obtain rfl : c₀ = c := (ec _ _ _ rfl).symm
  rename' c₀ => c
  obtain ⟨tied, done, f⟩ := h
  have lk := f.like
  obtain ⟨o, d, hd, dr, ho, ld, en⟩ := door G g t i h' c κ m₁ z₁ s₀ s₁ hG hρ ⟨ok, hb.new⟩ ik h₁ st tied done f _ key K u ht
    fun j hj => absurd (mem_inter.1 hj).2 (disjoint_left.1 clean (mem_inter.1 hj).1)
  have span {hi'} (e : z₁.1.runs.length = hi') (l told) : Span z.1.runs.length (some hi') (BatchRecord.transcript ⟨t, h', l, told⟩).sid := by
    obtain ⟨y, l', e'⟩ := List.exists_cons_of_ne_nil tied.some
    have nn := tied.nonces y (by simp [e'])
    obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
    refine ⟨(t, fun j => if j ∈ t.parties ∪ t.receivers then some (y.2.broadcast.nonces j) else none, y.2.broadcast.sid), by simp [BatchRecord.transcript, Transcript.sid, e'],
      ⟨j₀, c j₀, by simp [nn, hj₀, (mem_sdiff.1 hj₀).1]⟩, fun j n hn => ?_⟩
    simp only [nn] at hn
    split_ifs at hn with h1 h2 <;> cases hn
    obtain ⟨-, a, ha, -⟩ := tied.runs j h2
    exact ⟨op.2.2.2.2.1 j h2, fun h hh => by cases hh; exact e ▸ (List.getElem?_eq_some_iff.1 ha).1⟩
  dsimp only
  rw [drop_bind]
  rw [ha] at dr
  simp only [ha] at ho ld en hd ⊢
  have pk := pass_kept (opens := false) hG hρ hb h0 h₁ tied done (last_clean f tied.some)
  generalize h'.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) = word at dr ld en ⊢
  have re : Reacts g D t o i false s₀ (some <$> openMaskedKey t i key word κ.revealed) (fun j => some <$> openMaskedKey t j key word κ.revealed) h'.last s₁ :=
    fun said w s' ns hs => by
      obtain ⟨rfl, rfl⟩ := says_pass f tied.some ph st done ns hs
      refine ⟨_, ?_, rfl, rfl⟩
      exact ⟨⟨lk.key, lk.plan, lk.picked, lk.left, lk.fuel, lk.signed, lk.t, lk.pool, fun n => (if_neg (lk.t ▸ n)).trans (lk.share n)⟩,
        fun _ => congrArg (PartySteps.run g) ld, fun j hj => ⟨congrArg Prod.fst (en j hj), congrArg (PartySteps.run g) (congrArg Prod.snd (en j hj)),
          fun e => absurd e nb⟩⟩
  have A := late_ruleF (s₀ := s₀) (wv := false) some _ (Subset.refl _) true (fun _ => rfl) (fun _ => ⟨st ▸ ha, fun b _ e j hj => ⟨b, e j hj⟩⟩) _ dr (fun _ => .move _)
    (fun j => clear_reply hG hρ (last_clean f tied.some j)) re (fun e => nomatch e) (load G g t i o key _ κ.revealed hG ok hb.new ho)
    (.inr (loading_flies ..)) (fun _ e => nomatch e) hd
  have B := Soft.lateD (g := g) (D := D) (t := t) true i t.parties (openMaskedKey t i key word κ.revealed) h'.last _ true c none
    (fun j => .reply hG hρ (c j) h'.last.broadcast (h'.last.priv j)) m₁ z₁ s₁
  rw [← late_eq_lateD] at A B
  have E : Gives (strict G g) (coordAfterCommit t i t.parties (openMaskedKey t i key word κ.revealed) h'.last (fun j => move (.reply (c j) h'.last.broadcast (h'.last.priv j))) true false c none)
      m₁ z₁ fun _ _ z' => MoulinHelped.Reached g z' ∧ ∃ a ∈ z'.1.runs, a.transcript.task = t ∧ a.result = some κ := by
    unfold openMaskedKey
    rw [spread_bind, late_fly]
    refine Gives.bind (pk.mono fun y m' z' h => Gives.steady (I := fun z' => MoulinHelped.Reached g z' ∧ ∃ a ∈ z'.1.runs, a.transcript.task = t ∧ a.result = some κ)
      (fun x z ⟨hz, a, ha, h1, h2⟩ r hr => ⟨reached_steady x z hz r hr, ?_⟩) h fun _ _ _ => id)
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    obtain ⟨b, h3, -, h4, -, -, -, -, h5, -⟩ := (grows_step hG hρ (glob hG hρ hz).sane hr).runs c a hc
    exact ⟨b, List.mem_of_getElem? h3, h4.trans h1, (h5 (by rw [h2]; rfl)).trans h2⟩
  have all := ((A.and B).and (GivesF.of (late_sure _ (sure_load hi key word κ.revealed)))).and (GivesF.of E)
  rw [← drop_late t i t.parties _ _ (some .reply) _ _ _ _ _ _ fun j => drop_reply' _ _ _] at all
  have dep := load_deposit (g := g) (D := D) (t := t) (S := t.parties) (cmd := some .reply) (new := true) (opens := false) (c := c) (due := none) (m := m₁) (z := z₁)
    (x := fun j => Recording.move (.reply (c j) h'.last.broadcast (h'.last.priv j))) nb (st ▸ ha) (openMaskedKey t i key word κ.revealed)
    (fun j => drop_reply' (c j) _ _ ▸ .move _) ((followL_pass f tied.some ph st nb done ld (loading_flies ..)).loads (by rw [f.same, ph]; nofun))
    (.inr (loading_flies ..))
  refine GivesF.bind (GivesF.mono ((GivesF.of_map all).and dep) fun y m₂ z₂ s₂ ⟨⟨⟨⟨h₂, sf⟩, su⟩, hz₂, kp⟩, dp⟩ => ?_)
  rcases h₂ with bad | ⟨e, -⟩ | h₂
  · exact stay (.inl bad)
  · cases e
  rcases y with y | ⟨b, c', seen⟩
  · exact h₂.elim
  obtain ⟨p, rfl, pk, pi⟩ := su _ _ rfl
  by_cases void : ∀ τ < 32, κ.revealed τ = none
  · obtain ⟨a, h1, h2, h3⟩ := kp
    exact stay (.inr ⟨hz₂, a, h1, by rw [h2, ht], h2 ▸ h0, h2 ▸ clean, κ, h3, void⟩)
  obtain ⟨-, -, lead, q, u', ri, rfl, rfl, fin, d', hd', rest⟩ := h₂
  have l := ri.like
  have nu : ¬ isKeygen u'.t := l.t ▸ nb
  have dp : u'.deposit = _ := (loaded_deposit u').symm.trans (dp _ _ _ rfl).2
  rw [show u'.placed false i = _ from loaded_done nu (ri.lead nb)]
  have op₂ := op.soft sf
  have some' : ∃ τ, τ < 32 ∧ κ.revealed τ ≠ none := by simpa using void
  refine GivesF.mono (wave_rule (s₀ := s₀) (key := key) (u := u) (o := fun j => PostCommit.points o d' j (.done (some p))) sign hD hG ok hb.new
    (ho.part fun j _ x hx => Function.update_of_ne hx ..) (Subset.refl _) clean (by rw [ht]; rfl) (hd'.trans hd) ⟨l.key, l.plan, l.picked, l.left, l.share nb,
    (congrArg _ (l.t.trans st)).trans ha, nu, l.fuel.trans fu, rfl, l.signed.trans sg,
    fun j hj => absurd (mem_inter.1 hj).2 (disjoint_left.1 clean (mem_inter.1 hj).1)⟩
    (by simp only [BatchRecord.hub, ha, dp]) (some'.imp fun τ h => ⟨h.1, mt (pi τ).1 h.2⟩) (fun j hj => ?_) (op₂.2.2.2.1 ▸ room) (sf.1 ▸ calm₁))
    fun y m₃ z₃ s₃ h₃ => h₃.imp .inl fun ⟨ov, ⟨seen', e, sums⟩, c₃, sm, me⟩ => ?_
  · obtain ⟨⟨x, hc, a, ha, h1, h2, h3, h4⟩, -⟩ := rest j hj
    rw [fin j (mem_sdiff.1 hj).1] at h3 h4
    exact ⟨hc, a, ha, h1, h2, h3, h4.2⟩
  have len : z₃.1.runs.length = z₂.1.runs.length := by simpa using congrArg List.length sm
  have cn : cnt 1 z₃.1 = cnt 1 z₂.1 := Same.cnt (z := (z₂.1, z₃.2)) ⟨sm, rfl⟩ 1
  refine ⟨.inr ⟨ov, _, e, ⟨rfl, pk, h0, clean.mono_left fun j hj => Task.holders_subset _ ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))),
    fun e => ⟨clean, sums e⟩, Nat.find some', List.mem_filter.2 ⟨List.mem_range.2 (Nat.find_spec some').1, by simpa using mt (pi _).1 (Nat.find_spec some').2⟩,
    (Nat.find_spec some').2, fun τ' h => by_contra fun n => Nat.find_min some' h ⟨h.trans (Nat.find_spec some').1, n⟩⟩,
    span (sf.2.len.symm.trans len.symm) _ _⟩, c₃, len ▸ op₂.2.1, len ▸ op₂.1, cn ▸ (op₂.2.2.1 1).trans (by split_ifs <;> omega),
    op₂.2.2.2.1 ▸ me⟩

include early door load sign hD hG hρ in
theorem life_most {runs N L} (room : Room G key.committee runs N) (choice : Choice G key.committee L) (ne : (G.members key.committee).Nonempty) (n : ℕ) : ∀ {p : Selector G} {m z s} (b : ℕ), b + n = N →
    MoulinHelped.Reached g z → Held g key u z → Fresh L p → p.Inv key.committee G.corrupt → s.phase = .pick → s.key = key → s.plan = p → s.left = n + 1 → m.missed ⊆ G.corrupt →
    z.1.runs.length ≤ (runs + b) * #(G.members key.committee) → cnt 1 z.1 ≤ b → z.2.1.attemptsSpent ≤ 32 * b →
    GivesF g D (forgetCommands (firstBatches key D.size n p)) m z s fun y _ z' _ => Astray g key u z' ∨
      n ≤ #(y.2.map (·.batch.transcript.sid)).toFinset + y.1.2.countP (fun x => decide ¬ x.2.Nonempty) ∧ ∀ w ∈ y.2, Fine key msg w ∧ Span z.1.runs.length none w.batch.transcript.sid := by
  have hk := size_ok D
  obtain ⟨three, le, -⟩ := (hG.2 key.committee).2.2.resolve_left ne.ne_empty
  obtain ⟨i, W, eW⟩ : ∃ i W, ((G.members key.committee \ L).sort (· ≤ ·)).take (G.minBatch key.committee) = i :: W :=
    List.exists_cons_of_ne_nil (by
      have := le_card_sdiff L (G.members key.committee); have := choice.few
      have : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right ..
      rw [← List.length_pos_iff, List.length_take, length_sort]; omega)
  induction n with
  | zero => intros; exact GivesF.pure (.inr ⟨Nat.zero_le _, nofun⟩)
  | succ n ih =>
    intro p m z s b hb hz held fr hp ph sk sp sl calm c₁ c₂ c₃
    rw [firstBatches, drop_bind, drop_hearS]
    refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
    have e := fr.pick choice.few D.search
    rw [eW] at e
    set p₁ : Selector G := { p with matched := D.search.pairs ∅ [], allowed := (G.members key.committee \ L).sort (· ≤ ·) }
    have wd : p₁.widen key.committee (i :: W) = (i :: W, 0, 0) := if_pos (choice.plain.imp_right fun h => by simp only [p₁, length_sort]; omega)
    simp only [Says, FaithfulState.step, ph, sk, sp, e, wd] at hw
    obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
    simp only [Driver.act, e, wd, drop_bind]
    have e2 : (p.pick key.committee D.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p D.search hp
    rw [e] at inv
    have pk := picked _ e2
    obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch (i :: W).toFinset key ⟨if p₁.failed then 4 else D.size, 0, 0, chosenSigners key.committee (i :: W) ∅⟩ := ⟨_, rfl⟩
    have fits := Packed.Bound.chosen_fits hG (ρ := key.committee) ∅ pk.1 (fun j hj => (pk.2.1 j hj).1) (by
      rw [← List.toFinset_card_of_nodup pk.1]; exact (le_max_left _ _).trans (pick_size hp e2))
    have ok : t.Ok := ht ▸ ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨pick_size hp e2, fits.1, fits.2⟩, by
      dsimp only; split_ifs
      exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    have sub : t.parties ⊆ G.members key.committee := by have := ok.1; rwa [show t.committee = key.committee by rw [ht]; rfl] at this
    have card := card_le_card sub
    have mul : (runs + b) * #(G.members key.committee) + #(G.members key.committee) = (runs + (b + 1)) * #(G.members key.committee) := by ring
    have top : (runs + (b + 1)) * #(G.members key.committee) ≤ G.maxRuns := (Nat.mul_le_mul_right _ (by omega)).trans room.runCap
    refine GivesF.bind ((batch_most (s₀ := s₁) (u := u) early door load sign hD hG hρ ht (by rw [ht]; rfl)
      (disjoint_left.2 fun j hj => choice.honestFirst j (by rw [eW]; rw [ht] at hj; exact List.mem_toFinset.1 hj))
      ⟨ok, by omega, by rw [ht]; exact c₂.trans_lt (show b < G.maxBatches by have := room.batchCap; omega), fun j hj => ?_⟩ hz (by rw [ht]; simp [Task.parties])
      (by rw [e₁]) (by rw [e₁, ht]) (by rw [e₁]) (by rw [e₁]; simp [sl]) (by rw [e₁]) (by have := room.attemptCap; omega) calm).both
      (I := fun z => MoulinHelped.Reached g z ∧ Held g key u z) (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩
      fun ⟨⟨y, b'⟩, ws⟩ m₂ z₂ s₂ h₂ h => ?_)
    · have := held.1 j (sdiff_subset_sdiff sub (Subset.refl _) hj)
      rw [ht] at hj ⊢
      simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map, List.find?_isSome]
      exact ⟨_, this, by simp⟩
    rcases h with off | ⟨⟨eb, o1, o2, o3, -, o5, -⟩ | ⟨⟨b'', eb, o1, o2, o3, -, o5, -⟩, w₁, ew, fine, sp₁⟩, calm₂, l₁, l₂, l₃, l₄⟩
    · exact (GivesF.of (Gives.steady (astray_steady hG hρ) off fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
    · cases eb
      subst e₁
      have nt := note_empty (L := L) (p := p₁) ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩ key.committee (i :: W)
      refine GivesF.bind (GivesF.mono (ih (b + 1) (by omega) h₂.1 h₂.2 ?_ ?_ o1 o2 o5 (o3.trans (by simp [sl])) calm₂ (by omega) (by omega) (by omega))
        fun r m₃ z₃ s₃ h₃ => GivesF.pure (h₃.imp_right fun ⟨h₃, h₄⟩ => ⟨?_, fun w hw => ?_⟩))
      · show Fresh L (p₁.note key.committee (i :: W) {})
        rw [nt]; exact ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩
      · show (p₁.note key.committee (i :: W) {}).Inv _ _
        rw [nt]; exact inv.failed true
      · have ne : ¬ ({} : Finding G).Nonempty := by simp [Finding.Nonempty]
        simp only [Option.map_some, Option.toList_some, List.singleton_append, List.nil_append, List.countP_cons, ne, not_false_eq_true, decide_true, if_true]
        convert (Nat.succ_le_succ h₃).trans_eq (Nat.add_assoc _ _ 1)
      · obtain ⟨I, e1, h5, h6⟩ := (h₄ w hw).2
        exact ⟨(h₄ w hw).1, I, e1, h5, fun j k h => ⟨l₁.trans (h6 j k h).1, nofun⟩⟩
    cases eb
    cases ew
    subst e₁
    refine GivesF.bind (GivesF.mono (ih (b + 1) (by omega) h₂.1 h₂.2 ?_ ?_ o1 o2 o5 (o3.trans (by simp [sl])) calm₂ (by omega) (by omega) (by omega))
      fun r m₃ z₃ s₃ h₃ => GivesF.pure (h₃.imp_right fun ⟨h₃, h₄⟩ => ⟨?_, fun w hw => ?_⟩))
    · cases b' <;> exact ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩
    · cases b'; exacts [inv, inv.failed false]
    · simp only [List.singleton_append, List.map_cons, List.toFinset_cons, Option.map_none, Option.toList_none, List.nil_append]
      rw [card_insert_of_notMem]
      · convert (Nat.succ_le_succ h₃).trans_eq (Nat.add_right_comm _ _ 1)
      intro hm
      obtain ⟨w, hw, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
      obtain ⟨I, e1, -, h5⟩ := (h₄ w hw).2
      obtain ⟨I', e2, ⟨j, k, h6⟩, h7⟩ := sp₁
      cases e1.symm.trans (e.trans e2)
      exact absurd ((h7 j k h6).2 _ rfl) (not_lt.2 (h5 j k h6).1)
    · rcases List.mem_cons.1 hw with rfl | hw
      · obtain ⟨I, e1, h5, h6⟩ := sp₁
        exact ⟨fine, I, e1, h5, fun j k h => ⟨(h6 j k h).1, nofun⟩⟩
      · obtain ⟨I, e1, h5, h6⟩ := (h₄ w hw).2
        exact ⟨(h₄ w hw).1, I, e1, h5, fun j k h => ⟨l₁.trans (h6 j k h).1, nofun⟩⟩
end
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ in
theorem network_most {msg} (hD : AllAt D msg) {n} (room : Room G D.committee D.runs n) (choice : Choice G D.committee D.late) {r}
    (hr : r ∈ (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false)).support) (kept : r.2.2.2 = false)
    (home : r.1.1.1.committee = D.committee) : Done D.committee msg (n - empties r.1) r.1 ∨ Void (r.2.1, r.2.2.1) := by
  obtain ⟨y, hy, e1, e2, e3⟩ := all_support hr
  unfold Done empties
  rw [e1, e2, e3]
  rw [e1] at home
  rw [e3] at kept
  rw [besideT_drop, lawWith_map, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [drop_bind, drop_hearS] at hy
  change y ∈ (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _).support at hy
  rw [Prog.serve, lawWith_bind] at hy
  obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have start : MoulinHelped.Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map] at hx
  obtain ⟨⟨s, z⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have first : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s ∧ (G.members D.committee).Nonempty ∧
      Grew (D.runs * #(G.members D.committee)) (.empty, GameState.init.2, false) z := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs
    · cases (PMF.mem_support_pure_iff ..).1 hs; exact .inr (.inl (Nat.succ_ne_self _))
    · have hi := (mem_sort _).1 (List.mem_of_mem_head? e)
      exact (keyed_rule earlyRule keyDoor keyAlike hG hρ hi _ start _ hs).imp_right (Or.imp_right fun h => ⟨h, ⟨i, hi⟩, keyed_counts hG hρ i _ _ hs⟩)
  have sound {Q} (h : GivesF g D (forgetCommands (firstBatches s.key D.size n { queue := D.late.sort (· ≤ ·) }) >>= fun l => pure (s.key, l)) {} z
      { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 } Q) : Q y.1.1.1 y.1.1.2 y.2 y.1.2 := by
    refine WpF.sound (fun _ _ => rfl) (fun x s hs => if_neg fun e => hs ?_) h nofun y (by rw [drop_bind] at hy; exact hy)
    rcases e' : s.phase <;> simp [e'] at e ⊢
  have key : y.1.1.1.1 = s.key := sound (Q := fun a _ _ _ => a.1 = s.key) (GivesF.bind (anyF fun _ _ _ _ => GivesF.pure rfl))
  dsimp only at kept home ⊢
  rcases first with lost | ne | ⟨⟨hk, u, held, sh⟩, ne, c₁, c₂, c₃⟩
  · rw [lost_law _ lost y hy] at kept; cases kept
  · exact absurd (key ▸ home) ne
  rw [← hk] at room choice ne c₁
  obtain ⟨⟨hz', held'⟩, h⟩ := sound (Q := fun a m' z' _ => (MoulinHelped.Reached g z' ∧ Held g s.key u z') ∧ (Astray g s.key u z' ∨
      n ≤ #(a.2.2.map (·.batch.transcript.sid)).toFinset + a.2.1.2.countP (fun x => decide ¬ x.2.Nonempty) ∧ ∀ w ∈ a.2.2, Fine s.key msg w ∧ Span z.1.runs.length none w.batch.transcript.sid))
    (GivesF.bind ((life_most (p := { queue := D.late.sort (· ≤ ·) }) (s := { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }) earlyRule loadDoor loadAlike signAlike hD hG hρ
      room choice ne n 0 (Nat.zero_add _) hz held ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ rfl rfl rfl rfl (empty_subset _)
      (by simpa [World.empty] using c₁) c₂ c₃.le).both (I := fun z => MoulinHelped.Reached g z ∧ Held g s.key u z)
      (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩ fun _ _ _ _ h h' => GivesF.pure ⟨h, h'⟩))
  rcases h with ((e | ⟨i, hi, x, hx, e⟩) | v) | h
  · rw [kept] at e; cases e
  · exact absurd ((glob hG hρ hz').single i _ _ _ hx (held'.1 i hi)) e
  · exact .inr v.2
  · exact .inl ⟨home, Nat.sub_le_iff_le_add.2 h.1, fun w hw => key ▸ (h.2 w hw).1⟩
end MoulinHelped.Live.Hints
