import MoulinMajority.Live.PackedSign.Proof.Void
import MoulinMajority.Live.PackedSign.Proof.Counts
/-! # Each packed batch that does not end by chance has its session, but for void batches -/
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}
  {t : Task G} {i : Party G} {key : KeyInfo} {u : ℕ → Vals} {msg : Bytes}

theorem mark1_imp {P Q : Prop} (h : P → Q) : mark1 P ≤ mark1 Q := by
  by_cases p : P
  exacts [(mark1_le _).trans (mark1_pos (h p)).ge, (mark1_neg p).trans_le zero_le]
theorem val_split {α β : Type} {B : MoulinMajority.Cheaters G} {p : Coordinator G α} {f : α → Coordinator G β} {b : B.σ} {F : (β × CoordRuns G) × B.σ → St (later G g) → ℝ≥0∞}
    {I : ((β × CoordRuns G) × B.σ) × St (later G g) → Prop} {V : α → Prop} {a c : ℝ≥0∞} (F1 : ∀ y t, F y t ≤ 1)
    (hI : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (Find.runsBeside B (p >>= f) m b) z).support, I r)
    (hV : Hop.val (step Task.plan (strict G g)) (fun y _ => mark1 (V y.1.1)) (Find.runsBeside B p m b) z ≤ a)
    (h : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (Find.runsBeside B p m b) z).support, ¬ V r.1.1.1 →
      ∀ r' ∈ (lawWith (step Task.plan (strict G g)) (Find.runsBeside B (f r.1.1.1) r.1.1.2 r.1.2) r.2).support, I r' → F r'.1 r'.2 ≤ c) :
    Hop.val (step Task.plan (strict G g)) F (Find.runsBeside B (p >>= f) m b) z ≤ a + c := by
  refine le_trans (b := Hop.val (step Task.plan (strict G g)) (fun y t => if I (y, t) then F y t else 0) _ z) (avg_le_avg fun r hr => (if_pos (hI r hr)).ge) ?_
  refine (Hints.beside_bind ..).trans_le (le_trans (avg_le_avg fun r hr => ?_) (le_trans (le_of_eq ((Tool.Hyb.avg_add _ _ fun _ => c).trans
    (congrArg _ (Tool.Hyb.avg_const _ _)))) (add_le_add hV le_rfl)))
  dsimp only
  by_cases v : V r.1.1.1
  · rw [mark1_pos v]
    exact le_add_right (Tool.Hyb.val_le_one _ _ (fun _ _ => by split_ifs; exacts [F1 _ _, zero_le]) _ _)
  refine le_add_left (avg_le_of _ _ _ fun r' hr' => ?_)
  dsimp only
  split_ifs with e
  exacts [h r hr v r' hr' e, zero_le]
theorem first_facts (h : Packs G key.committee) (K : ℕ) : (Packed.first key K : Task G).slots ≠ 0 ∧ Disjoint (Packed.first key K : Task G).rounders G.corrupt := by
  obtain ⟨⟨three, many⟩, hon⟩ := h
  have most : 2 ≤ (#(G.members key.committee) + 1 - 2 * G.f key.committee) / 2 := by omega
  simp only [Packed.first, Selector.widen, length_sort, if_neg (show ¬ (G.f key.committee < 3 ∨ (#(G.members key.committee) + 1 - 2 * G.f key.committee) / 2 < 2) by omega)]
  refine ⟨(two_pos.trans_le (Packed.Bound.per_per most).1).ne', disjoint_left.2 fun j hj => hon j ?_⟩
  simp only [Task.rounders, Task.parties, List.mem_toFinset] at hj
  rw [(List.toFinset_sort (· ≤ ·) ((sort_nodup _ _).sublist (List.take_sublist _ _))).2 ((pairwise_sort _ _).sublist (List.take_sublist _ _)), List.take_take] at hj
  exact List.take_subset_take_left _ (min_le_left _ _) hj
variable (g key u msg t z s₀) in
def After (y : (Option (Finding G) × Bool) × List (SessionRecord G)) (m' : CoordRuns G) (z' : St (later G g)) (s' : FaithfulState G) : Prop := Bad g key u z' ∨
  (y = ((some {}, false), []) ∧ Live.Over s₀ (some {}, false) s' ∨ (∃ b, y.1 = (none, b) ∧ Live.Over s₀ (none, b) s') ∧
    ∃ w, y.2 = [w] ∧ Fine key msg w ∧ Span z.1.runs.length z'.1.runs.length w.batch.transcript.sid) ∧
    m'.missed ⊆ G.corrupt ∧ z.1.runs.length ≤ z'.1.runs.length ∧ z'.1.runs.length ≤ z.1.runs.length + #t.parties ∧ cnt 1 z'.1 ≤ cnt 1 z.1 + 1 ∧
    z'.2.1.attemptsSpent ≤ z.2.1.attemptsSpent + 32
variable (hD : AllAt D msg) (hG : G.Ok)
include hD hG
theorem batch_split {S : List (Party G)} {K : Size} (ht : t = .batch S.toFinset key K) (fst : ∃ K, t = Packed.first key K) (h0 : t.slots ≠ 0) (clean : Disjoint t.rounders G.corrupt)
    (fit : Fits t z) (hz : MoulinMajority.Reached g z) (hi : i ∈ t.signers) {n : ℕ} (ph : s₀.phase = .early i) (st : s₀.t = t) (vs : s₀.views = none)
    (fu : s₀.fuel = n + 1) (sg : s₀.signed = false) (sh : ∀ j ∈ t.parties ∩ G.corrupt, s₀.share j = curve t.f u (G.point j))
    (room : z.2.1.attemptsSpent + 32 ≤ G.maxAttempts) (calm : m.missed ⊆ G.corrupt) :
    ∃ tail, forgetCommands (Recording.batch S i key K (n + 1)) = coordBeforeCommit t key (t.plan.party t i) {} {} 0 >>= tail ∧
      GivesF g D (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z s₀ fun y m₁ z₁ s₁ => s₁.phase ≠ .first ∧ ((¬ ∃ q ∈ y.getRight?, ∀ τ < 32, q.1.revealed τ = none) →
        GivesF g D (tail y) m₁ z₁ s₁ (After g z s₀ t key u msg)) := by
  have hρ := planned G hG
  have ok := fit.1
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have okA := ok.after hG
  have hS : t.afterCommit.parties ⊆ t.parties := by rw [Task.after_old]; exact Task.keepers_subset _
  have nb : ¬ isKeygen s₀.t := by rw [st, ht]; nofun
  have stay {β : Type} {p : Coordinator G β} {m z s} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : Bad g key u z) :
      GivesF g D p m z s fun a m' z' s' => Bad g key u z' ∨ Q a m' z' s' :=
    (GivesF.of (Gives.steady (bad_steady key u) h fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  refine ⟨_, rfl, ((earlyRule G g D t key i m z s₀ hG hρ ⟨ok, hb.new⟩ hi hz ph st vs).and (early_opened hG hρ key i)).both reached_steady hz
    fun y m₁ z₁ s₁ h₁ ⟨h, c₀, op, ec⟩ => ?_⟩
  have calm₁ := op.2.2.2.2.2 fit calm
  rcases y with y | ⟨κ, h', c⟩
  · obtain ⟨rfl, T, l, rfl⟩ := h hb calm₁
    exact ⟨nofun, fun _ => GivesF.pure (.inr ⟨.inl ⟨rfl, rfl, rfl, rfl, rfl, by simp [FaithfulState.batchOver, sg], fun _ e => (Option.some.inj e).symm⟩, calm₁, op.2.1, op.1,
      (op.2.2.1 1).trans (by split_ifs <;> omega), by rw [op.2.2.2.1]; omega⟩)⟩
  obtain rfl : c₀ = c := (ec _ _ _ rfl).symm
  rename' c₀ => c
  obtain ⟨tied, done, f⟩ := h
  refine ⟨by rw [f.same]; dsimp only; rw [ph]; nofun, fun void => ?_⟩
  have lk := f.like
  obtain ⟨o, d, hd, dr, ho, ld, en⟩ := loadDoor G g t i h' c κ m₁ z₁ s₀ s₁ hG hρ ⟨ok, hb.new⟩ hi h₁ st tied done f _ key K u ht
    fun j hj => (congrFun (lk.share nb) j).trans (sh j hj)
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
  generalize h'.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) = word at dr ld en ⊢
  have re : Reacts g D t.afterCommit o i false s₀ (some <$> openMaskedKey t.afterCommit i key word κ.revealed)
      (fun j => some <$> openMaskedKey t.afterCommit j key word κ.revealed) h'.last s₁ := fun said w s' ns hs => by
    obtain ⟨rfl, rfl⟩ := says_pass f tied.some ph st done ns hs
    refine ⟨_, ?_, rfl, rfl⟩
    exact ⟨⟨lk.key, lk.plan, lk.picked, lk.left, lk.fuel, lk.signed, lk.t, lk.pool, fun n => (if_neg (lk.t ▸ n)).trans (lk.share n)⟩,
      fun _ => congrArg (PartySteps.run g) ld, fun j hj => ⟨congrArg Prod.fst (en j hj), congrArg (PartySteps.run g) (congrArg Prod.snd (en j hj)),
        fun e => absurd e nb⟩⟩
  have A := late_ruleF (s₀ := s₀) (wv := false) some _ hS true (fun _ => rfl) _ dr (fun _ => .move _)
    (fun j => clear_reply hG hρ (last_clean f tied.some j)) re (fun e => nomatch e) (loadAlike G g t.afterCommit i o key _ κ.revealed hG okA ho)
    (.inr (loading_flies ..)) (fun _ e => nomatch e)
  have B := Soft.lateD (g := g) (D := D) (t := t.afterCommit) true i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) h'.last _ true c none
    (fun j => .reply hG hρ (c j) h'.last.broadcast (h'.last.priv j)) m₁ z₁ s₁
  rw [← late_eq_lateD] at A B
  have all := (A.and B).and (GivesF.of (late_sure _ (sure_load (Task.after_old t ▸ hi) key word κ.revealed)))
  rw [← drop_late t.afterCommit i t.parties _ _ (some .reply) _ _ _ _ _ _ fun j => drop_reply' _ _ _] at all
  refine GivesF.bind (GivesF.mono (GivesF.of_map all) fun y m₂ z₂ s₂ ⟨⟨h₂, sf⟩, su⟩ => ?_)
  rcases h₂ with bad | ⟨e, -⟩ | h₂
  · exact stay bad
  · cases e
  rcases y with y | ⟨b, c', seen⟩
  · exact h₂.elim
  obtain ⟨p, rfl, pk, pi⟩ := su _ _ rfl
  obtain ⟨-, -, lead, q, u', ri, rfl, rfl, fin, d', hd', rest⟩ := h₂
  have l := ri.like
  have nu : ¬ isKeygen u'.t := l.t ▸ nb
  rw [show u'.placed false i = _ from loaded_done nu (ri.lead nb)]
  have op₂ := op.soft sf
  have some' : ∃ τ, τ < 32 ∧ κ.revealed τ ≠ none := by simpa using void
  refine GivesF.mono (wave_rule (s₀ := s₀) (key := key) (u := u) signAlike hD hG okA ho hS (hd'.trans hd) ⟨l.key, l.plan, l.picked, l.left, l.share nb,
    congrArg _ (l.t.trans st), nu, l.fuel.trans fu, rfl, l.signed.trans sg, fun j hj => (ri.seats j hj).1⟩
    (some'.imp fun τ h => ⟨h.1, mt (pi τ).1 h.2⟩) (fun j hj => ?_) (op₂.2.2.2.1 ▸ room) (sf.1 ▸ calm₁))
    fun y m₃ z₃ s₃ h₃ => h₃.imp_right fun ⟨ov, ⟨seen', e⟩, c₃, sm, me⟩ => ?_
  · obtain ⟨⟨x, hc, a, ha, h1, h2, h3, h4⟩, -⟩ := rest j hj
    rw [fin j (mem_sdiff.1 hj).1] at h4
    exact ⟨hc, a, ha, h1, h2, h3, h4.2⟩
  have len : z₃.1.runs.length = z₂.1.runs.length := by simpa using congrArg List.length sm
  have cn : cnt 1 z₃.1 = cnt 1 z₂.1 := Same.cnt (z := (z₂.1, z₃.2)) ⟨sm, rfl⟩ 1
  refine ⟨.inr ⟨ov, _, e, ⟨rfl, pk, h0, fst, clean,
    Nat.find some', List.mem_filter.2 ⟨List.mem_range.2 (Nat.find_spec some').1, by simpa using mt (pi _).1 (Nat.find_spec some').2⟩,
    (Nat.find_spec some').2, fun τ' h => by_contra fun n => Nat.find_min some' h ⟨h.trans (Nat.find_spec some').1, n⟩⟩,
    span (sf.2.len.symm.trans len.symm) _ _⟩, c₃, len ▸ op₂.2.1, len ▸ op₂.1, cn ▸ (op₂.2.2.1 1).trans (by split_ifs <;> omega),
    op₂.2.2.2.1 ▸ me⟩
omit hD hG in
def Whole (key : KeyInfo) (msg : Bytes) (lo n : ℕ) (y : (Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G)) : Prop :=
  n ≤ #(y.2.map (·.batch.transcript.sid)).toFinset + y.1.2.countP (fun x => decide ¬ x.2.Nonempty) ∧ ∀ w ∈ y.2, Fine key msg w ∧ Span lo none w.batch.transcript.sid
theorem life_odds (N' : ℕ) {runs N} (room : Room G key.committee runs N) (packs : Packs G key.committee) (n : ℕ) : ∀ {p : Selector G} {m z} {s : FaithfulState G} (b : ℕ), b + n = N →
    MoulinMajority.Reached g z → Held g key u z → Fresh ∅ p → p.Inv key.committee G.corrupt → s.phase = .pick → s.key = key → s.plan = p → s.left = n + 1 →
    (∀ j ∈ G.members key.committee ∩ G.corrupt, s.share j = curve (G.f key.committee) u (G.point j)) → m.missed ⊆ G.corrupt →
    z.1.runs.length ≤ (runs + b) * #(G.members key.committee) → cnt 1 z.1 ≤ b → z.2.1.attemptsSpent ≤ 32 * b → Find.MineOk m z.1 →
    Hop.val (step Task.plan (strict G g)) (fun y t => mark1 (¬ Bad g key u t ∧ ¬ Whole key msg z.1.runs.length n y.1.1))
      (Find.runsBeside (faithful D N') (forgetCommands (firstBatches key D.size n p)) m s) z ≤ n * tiny := by
  have hρ := planned G hG
  have hk := size_ok D
  have ne : (G.members key.committee).Nonempty := card_pos.1 (by have := packs.room.2; omega)
  obtain ⟨three, le, -⟩ := (hG.2 key.committee).2.2.resolve_left ne.ne_empty
  obtain ⟨i, W, eW⟩ : ∃ i W, ((G.members key.committee).sort (· ≤ ·)).take (G.threshold key.committee) = i :: W :=
    List.exists_cons_of_ne_nil (by rw [← List.length_pos_iff, List.length_take, length_sort]; omega)
  induction n with
  | zero =>
    intro p m z s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ((Hints.beside_pure _ _ _ _ _).trans (mark1_neg fun h => h.2 ⟨Nat.zero_le _, nofun⟩)).trans_le zero_le
  | succ n ih =>
    intro p m z s b hb hz held fr hp ph sk sp sl sh calm c₁ c₂ c₃ mine
    rw [firstBatches, drop_bind, drop_hearS]
    refine (Hints.beside_bind ..).trans_le <| avg_le_of _ _ _ fun ⟨⟨⟨a, m₁⟩, s₁⟩, z₁⟩ hr => ?_
    obtain ⟨w, hw, ea, em, ez⟩ := Hints.sound_beside N' (GivesF.hear (Q := fun a m' z' s' => ∃ w, Says g D s {} w s' ∧ a = D.act w s'.T s.key s.pool ∧ m' = m ∧ z' = z)
      fun w _ h => ⟨w, h, rfl, rfl, rfl⟩) (by rw [ph]; nofun) _ hr
    dsimp only at hw ea em ez
    subst ea em ez
    have e := fr.pick (ρ := key.committee) (by simpa using le) D.search
    rw [sdiff_empty, eW] at e
    have e2 : (p.pick key.committee D.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p D.search hp
    have pk := picked _ e2
    obtain ⟨K, hK⟩ : ∃ K, K = if p.failed then 4 else D.size := ⟨_, rfl⟩
    have ok : (Task.batch (i :: W).toFinset key ((K : ℕ) : Size)).Ok := ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, pick_size hp e2, by
      rw [hK]; split_ifs
      exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    obtain ⟨okw, keep, -⟩ := MoulinMajority.Packed.Bound.widen_task e2 ok
    rw [e] at inv
    set p₁ : Selector G := { p with matched := D.search.pairs ∅ [], allowed := (G.members key.committee).sort (· ≤ ·) }
    simp only [Says, FaithfulState.step, ph, sk, sp, e] at hw okw keep
    obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
    simp only [Driver.act, e, drop_bind]
    have ef : Packed.first key K = (.batch (p₁.widen key.committee (i :: W)).1.toFinset key ⟨K, (p₁.widen key.committee (i :: W)).2.1, (p₁.widen key.committee (i :: W)).2.2⟩ : Task G) := by
      rw [Packed.first, eW]; rfl
    rw [show (if p₁.failed then 4 else D.size) = K from hK.symm] at e₁ ⊢
    generalize p₁.widen key.committee (i :: W) = sw at okw keep e₁ ef ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep e₁ ef ⊢
    have card : #S.toFinset ≤ #(G.members key.committee) := card_le_card okw.1
    have mul : (runs + b) * #(G.members key.committee) + #(G.members key.committee) = (runs + (b + 1)) * #(G.members key.committee) := by ring
    have top : (runs + (b + 1)) * #(G.members key.committee) ≤ G.maxRuns := (Nat.mul_le_mul_right _ (by omega)).trans room.runCap
    have hi : i ∈ (Task.batch S.toFinset key ⟨K, k', w'⟩ : Task G).signers := by rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    obtain ⟨h0, clean⟩ := first_facts packs K
    rw [ef] at h0 clean
    have p₁' : s₁.phase = .early i := by rw [e₁]
    obtain ⟨tail, split, path⟩ := batch_split (s₀ := s₁) (u := u) (m := m₁) (n := n) hD hG rfl ⟨K, ef.symm⟩ h0 clean
      ⟨okw, by show _ + #S.toFinset ≤ _; omega, c₂.trans_lt (show b < G.maxBatches by have := room.batchCap; omega), fun j hj => by
        have := held.1 j (sdiff_subset_sdiff okw.1 (Subset.refl _) hj)
        simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map, List.find?_isSome]
        exact ⟨_, this, by simp⟩⟩ hz hi p₁' (by rw [e₁]) (by rw [e₁]) (by rw [e₁]; simp [sl]) (by rw [e₁])
      (fun j hj => by rw [e₁]; exact sh j (inter_subset_inter okw.1 (Subset.refl _) hj)) (by have := room.attemptCap; omega) calm
    have kept := Hints.sound_beside (D := D) (s := s₁) N' (GivesF.of ((Real.gives_of_map (f := Prod.fst) (drop_batch _ _ _ _ _ ▸
      Find.keepsMine_batch hG hρ S i key ⟨K, k', w'⟩ (n + 1) m₁ z₁ (glob hG hρ hz).sane mine)).both (I := fun z => MoulinMajority.Reached g z ∧ Held g key u z)
      (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩ fun _ _ _ h h' => And.intro h h')) (by rw [p₁']; nofun)
    refine (Hints.beside_bind ..).trans_le ?_
    rw [split] at kept ⊢
    refine (val_split (V := fun y => ∃ q ∈ y.getRight?, ∀ τ < 32, q.1.revealed τ = none) (c := n * tiny) (fun _ _ => Tool.Hyb.val_le_one _ _ (fun _ _ => mark1_le _) _ _) kept
      (early_void (D := D) N' hz mine ⟨hG, okw, h0⟩ hi p₁' (by rw [e₁]) (by rw [e₁])) fun r hr void ⟨⟨⟨⟨⟨y, b'⟩, ws⟩, m₂⟩, s₂⟩, z₂⟩ hr₂ ⟨h₂, mine₂⟩ => ?_).trans_eq (by push_cast; ring)
    obtain ⟨nf, go⟩ := Hints.sound_beside N' path (by rw [p₁']; nofun) r hr
    have h := Hints.sound_beside N' (go void) nf _ hr₂
    dsimp only at h h₂ mine₂ ⊢
    refine (Hints.beside_bind ..).trans_le ?_
    rcases h with bad | ⟨⟨eb, o1, o2, o3, o4, o5, -⟩ | ⟨⟨b'', eb, o1, o2, o3, o4, o5, -⟩, w₁, ew, fine, sp₁⟩, calm₂, l₁, l₂, l₃, l₄⟩
    · refine (avg_le_of _ _ 0 fun r hr => ((Hints.beside_pure ..).trans (mark1_neg fun h => h.1 ?_)).le).trans zero_le
      exact (bad_steady key u).free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
        rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) _) r hr) bad
    · cases eb
      subst e₁
      have nt := Hints.note_empty (L := ∅) (p := p₁) ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩ key.committee (i :: W)
      refine le_trans (avg_le_avg fun r _ => (Hints.beside_pure ..).trans_le (mark1_imp fun h => ⟨h.1, fun ⟨h₃, h₄⟩ => h.2 ⟨?_, fun w hw => ?_⟩⟩))
        (ih (b + 1) (by omega) h₂.1 h₂.2 ?_ ?_ o1 o2 o5 (o3.trans (by simp [sl])) (o4 ▸ sh) calm₂ (by change _ ≤ _ + #S.toFinset at l₂; omega) (by omega) (by omega) mine₂)
      · have ne : ¬ ({} : Finding G).Nonempty := by simp [Finding.Nonempty]
        simp only [Option.map_some, Option.toList_some, List.singleton_append, List.nil_append, List.countP_cons, ne, not_false_eq_true, decide_true, if_true]
        convert (Nat.succ_le_succ h₃).trans_eq (Nat.add_assoc _ _ 1)
      · obtain ⟨I, e1, h5, h6⟩ := (h₄ w hw).2
        exact ⟨(h₄ w hw).1, I, e1, h5, fun j k h => ⟨l₁.trans (h6 j k h).1, nofun⟩⟩
      · show Fresh ∅ (p₁.note key.committee (i :: W) {})
        rw [nt]; exact ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩
      · show (p₁.note key.committee (i :: W) {}).Inv _ _
        rw [nt]; exact inv.failed true
    cases eb
    cases ew
    subst e₁
    refine le_trans (avg_le_avg fun r _ => (Hints.beside_pure ..).trans_le (mark1_imp fun h => ⟨h.1, fun ⟨h₃, h₄⟩ => h.2 ⟨?_, fun w hw => ?_⟩⟩))
      (ih (b + 1) (by omega) h₂.1 h₂.2 ?_ ?_ o1 o2 o5 (o3.trans (by simp [sl])) (o4 ▸ sh) calm₂ (by change _ ≤ _ + #S.toFinset at l₂; omega) (by omega) (by omega) mine₂)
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
    · cases b' <;> exact ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩
    · cases b'; exacts [inv, inv.failed false]
end MoulinMajority.Live.PackedSign
