import MoulinMajority.Live.Packed.Statement
import MoulinMajority.Live.Proof.Reach
/-! # Each path that is not lost and has no chance end gives a ready batch -/
noncomputable section
namespace MoulinMajority.Live.Packed
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s s₀ : FaithfulState G}
  {t : Task G} {i : Party G} {key : KeyInfo} {u : ℕ → Vals}
variable (hD : ∀ p, D.request p = none) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)

include hD hG hρ in
theorem batch_ready {S : List (Party G)} {K : Size} (ht : t = .batch S.toFinset key K) (fit : Fits t z) (hz : MoulinMajority.Reached g z)
    (hi : i ∈ t.signers) (ph : s₀.phase = .early i) (st : s₀.t = t) (vs : s₀.views = none)
    (sh : ∀ j ∈ t.parties ∩ G.corrupt, s₀.share j = curve t.f u (G.point j)) (c₀ : cnt 1 z.1 = 0) (calm : m.missed ⊆ G.corrupt) :
    GivesF g D (forgetCommands (Recording.batch S i key K 1)) m z s₀ fun y _ z' _ => Bad g key u z' ∨ (∃ f ∈ y.1.1, ¬ f.Nonempty) ∨
      Ready t key (z'.1, z'.2.1) := by
  have ok := fit.1
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have okA := ok.after hG
  have hS : t.afterCommit.parties ⊆ t.parties := by rw [Task.after_old]; exact Task.keepers_subset _
  have nb : ¬ isKeygen s₀.t := by rw [st, ht]; nofun
  have stay {β : Type} {p : Coordinator G β} {m z s} {Q : β → CoordRuns G → St (later G g) → FaithfulState G → Prop} (h : Bad g key u z) :
      GivesF g D p m z s fun a m' z' s' => Bad g key u z' ∨ Q a m' z' s' :=
    (GivesF.of (Gives.steady (bad_steady key u) h fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  refine GivesF.bind (((earlyRule G g D t key i m z s₀ hG hρ ⟨ok, hb.new⟩ hi hz ph st vs).and (early_opened hG hρ key i)).both reached_steady hz
    fun y m₁ z₁ s₁ h₁ ⟨h, c₀, op, ec⟩ => ?_)
  have calm₁ := op.2.2.2.2.2 fit calm
  rcases y with y | ⟨κ, h', c⟩
  · obtain ⟨rfl, -⟩ := h hb calm₁
    exact GivesF.pure (.inr (.inl ⟨_, rfl, by simp [Finding.Nonempty]⟩))
  obtain ⟨tied, done, f⟩ := h
  have lk := f.like
  obtain ⟨o, d, hd, dr, ho, ld, en⟩ := loadDoor G g t i h' c κ m₁ z₁ s₀ s₁ hG hρ ⟨ok, hb.new⟩ hi h₁ st tied done f _ key K u ht
    fun j hj => (congrFun (lk.share nb) j).trans (sh j hj)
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
  obtain ⟨p, rfl, pk, -⟩ := su _ _ rfl
  obtain ⟨-, -, lead, q, u', ri, rfl, rfl, fin, d', hd', rest⟩ := h₂
  have done : Ready t key (z₂.1, z₂.2.1) := by
    refine ⟨(sf.2.cnt 1).trans_le ((op.2.2.1 1).trans (by split_ifs <;> omega)), fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨-, a, ha, e1, e2, -⟩ := tied.runs j hj
      have : (j, t) ∈ z₂.1.runs.map mark := sf.2.1 ▸ List.mem_map.2 ⟨a, List.mem_of_getElem? ha, Prod.ext e1 (congrArg Transcript.task e2)⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 this
      exact ⟨b, hb, congrArg Prod.fst e, congrArg Prod.snd e⟩
    · rw [← Task.after_old] at hj
      obtain ⟨⟨x, hc, a, ha, h1, h2, h3, h4⟩, -⟩ := rest j hj
      rw [fin j (mem_sdiff.1 hj).1] at h4
      exact ⟨a, List.mem_of_getElem? ha, h1, h2 ▸ hd'.trans hd, p, h4.2, pk⟩
  dsimp only
  rw [Recording.sessions, drop_bind, drop_hearS]
  refine GivesF.bind (GivesF.hear fun w s₃ _ => ?_)
  have e : (D.act w s₃.T (u'.placed false i).key (u'.placed false i).pool).request = none := by
    simp only [Driver.act]; cases (u'.placed false i).pool <;> simp [hD]
  simp only [e, Option.filter]
  exact GivesF.pure (.inr (.inr done))

include hD hG hρ in
theorem life_ready {runs} (room : Room G key.committee runs 1) (ne : (G.members key.committee).Nonempty) (hz : MoulinMajority.Reached g z) (held : Held g key u z)
    (ph : s.phase = .pick) (sk : s.key = key) (sp : s.plan = {}) (sh : ∀ j ∈ G.members key.committee ∩ G.corrupt, s.share j = curve (G.f key.committee) u (G.point j))
    (calm : m.missed ⊆ G.corrupt) (c₁ : z.1.runs.length ≤ runs * #(G.members key.committee)) (c₂ : cnt 1 z.1 = 0) :
    GivesF g D (forgetCommands (firstBatches key D.size 1 {})) m z s fun y _ z' _ => Bad g key u z' ∨ (∃ x ∈ y.1.2, ¬ x.2.Nonempty) ∨
      Ready (first key D.size) key (z'.1, z'.2.1) := by
  have hk := size_ok D
  obtain ⟨three, le, -⟩ := (hG.2 key.committee).2.2.resolve_left ne.ne_empty
  obtain ⟨i, W, eW⟩ : ∃ i W, ((G.members key.committee).sort (· ≤ ·)).take (G.threshold key.committee) = i :: W :=
    List.exists_cons_of_ne_nil (by rw [← List.length_pos_iff, List.length_take, length_sort]; omega)
  have hp : ({} : Selector G).Inv key.committee G.corrupt := ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩
  rw [firstBatches, drop_bind, drop_hearS]
  refine GivesF.bind (GivesF.hear fun w s₁ hw => ?_)
  have e := Fresh.pick (L := ∅) (p := {}) ⟨rfl, by simp, rfl, rfl, rfl, rfl⟩ (ρ := key.committee) (by simpa using le) D.search
  rw [sdiff_empty, eW] at e
  have e2 : (({} : Selector G).pick key.committee D.search).2 = some (i :: W) := congrArg Prod.snd e
  have pk := (pickInv G key.committee G.corrupt {} D.search hp).2.1 _ e2
  have ok : (Task.batch (i :: W).toFinset key ((D.size : ℕ) : Size)).Ok :=
    ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, pick_size hp e2, hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨okw, keep, -⟩ := MoulinMajority.Packed.Bound.widen_task e2 ok
  simp only [Says, FaithfulState.step, ph, sk, sp, e] at hw okw keep
  obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
  simp only [Driver.act, e, drop_bind]
  have ef : first key D.size = let y := ({ matched := D.search.pairs ∅ [], allowed := (G.members key.committee).sort (· ≤ ·) } : Selector G).widen key.committee (i :: W)
      (.batch y.1.toFinset key ⟨D.size, y.2.1, y.2.2⟩ : Task G) := by rw [first, eW]; rfl
  rw [ef]
  generalize ({ matched := D.search.pairs ∅ [], allowed := (G.members key.committee).sort (· ≤ ·) } : Selector G).widen key.committee (i :: W) = sw at okw keep e₁ ⊢
  rcases sw with ⟨S, k', w'⟩
  dsimp only at okw keep e₁ ⊢
  have card : #S.toFinset ≤ #(G.members key.committee) := card_le_card okw.1
  have top := room.runCap
  refine GivesF.bind ((batch_ready (s₀ := s₁) (u := u) hD hG hρ rfl ⟨okw, by show _ + #S.toFinset ≤ _; rw [Nat.add_mul] at top; omega,
    c₂.trans_lt room.batchCap, fun j hj => ?_⟩ hz (by rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self) (by rw [e₁]) (by rw [e₁]; rfl) (by rw [e₁])
    (fun j hj => by rw [e₁]; exact sh j (inter_subset_inter okw.1 (Subset.refl _) hj)) c₂ calm).mono fun ⟨⟨y, b'⟩, ws⟩ m₂ z₂ s₂ h => ?_)
  · have := held.1 j (sdiff_subset_sdiff okw.1 (Subset.refl _) hj)
    have hj' := (mem_sdiff.1 hj).1
    simp only [State.share, if_pos hj', Option.isSome_map, List.find?_isSome]
    exact ⟨_, this, by simp⟩
  refine GivesF.bind (GivesF.pure (GivesF.pure (h.imp_right (Or.imp_left fun ⟨f, hf, nf⟩ => ?_))))
  cases hf
  exact ⟨_, List.mem_cons_self, nf⟩

include hD hG hρ in
theorem network_ready (hl : D.late = ∅) (room : Room G D.committee D.runs 1) {r}
    (hr : r ∈ (lawWith (step Task.plan (strict G g)) (network D 1 ()) (.empty, GameState.init.2, false)).support) (kept : r.2.2.2 = false)
    (home : r.1.1.1.committee = D.committee) : Ready (first r.1.1.1 D.size) r.1.1.1 (r.2.1, r.2.2.1) ∨
      (∃ x ∈ r.1.1.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports := by
  obtain ⟨y, hy, e1, -, e3⟩ := all_support hr
  rw [e1, e3]
  rw [e1] at home
  rw [e3] at kept
  rw [besideT_drop, lawWith_map, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [drop_bind, drop_hearS] at hy
  change y ∈ (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _).support at hy
  rw [Prog.serve, lawWith_bind] at hy
  obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have start : MoulinMajority.Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map, hl, sort_empty] at hx
  obtain ⟨⟨s, z⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have one : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s ∧ (G.members D.committee).Nonempty ∧
      Grew (D.runs * #(G.members D.committee)) (.empty, GameState.init.2, false) z := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs
    · cases (PMF.mem_support_pure_iff ..).1 hs; exact .inr (.inl (Nat.succ_ne_self _))
    · have hi := (mem_sort _).1 (List.mem_of_mem_head? e)
      exact (keyed_rule earlyRule keyDoor keyAlike hG hρ hi _ start _ hs).imp_right (Or.imp_right fun h => ⟨h, ⟨i, hi⟩, keyed_counts hG hρ i _ _ hs⟩)
  have sound {Q} (h : GivesF g D (forgetCommands (firstBatches s.key D.size 1 {}) >>= fun l => pure (s.key, l)) {} z
      { s with phase := .pick, plan := {}, left := 2 } Q) : Q y.1.1.1 y.1.1.2 y.2 y.1.2 := by
    refine WpF.sound (fun _ _ => rfl) (fun x s hs => if_neg fun e => hs ?_) h nofun y (by rw [drop_bind] at hy; simp only [startFrom, sort_empty] at hy; exact hy)
    rcases e' : s.phase <;> simp [e'] at e ⊢
  have key : y.1.1.1.1 = s.key := sound (Q := fun a _ _ _ => a.1 = s.key) (GivesF.bind (anyF fun _ _ _ _ => GivesF.pure rfl))
  dsimp only at kept home ⊢
  rcases one with lost | ne | ⟨⟨hk, u, held, sh⟩, ne, c₁, c₂, -⟩
  · rw [lost_law _ lost y hy] at kept; cases kept
  · exact absurd (key ▸ home) ne
  rw [← hk] at room ne c₁
  obtain ⟨⟨hz', held'⟩, h⟩ := sound (Q := fun a m' z' _ => (MoulinMajority.Reached g z' ∧ Held g s.key u z') ∧
      (Bad g s.key u z' ∨ (∃ x ∈ a.2.1.2, ¬ x.2.Nonempty) ∨ Ready (first s.key D.size) s.key (z'.1, z'.2.1)))
    (GivesF.bind ((life_ready (s := { s with phase := .pick, plan := {}, left := 2 }) hD hG hρ room ne hz held rfl rfl rfl sh (empty_subset _)
      (by simpa [World.empty] using c₁) (Nat.le_zero.1 c₂)).both (I := fun z => MoulinMajority.Reached g z ∧ Held g s.key u z)
      (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩ fun _ _ _ _ h h' => GivesF.pure ⟨h, h'⟩))
  rcases h with (e | ⟨i, hi, x, hx, e⟩) | h | h
  · rw [kept] at e; cases e
  · exact absurd ((glob hG hρ hz').single i _ _ _ hx (held'.1 i hi)) e
  · exact .inr ⟨h, key ▸ held'.2⟩
  · exact .inl (key ▸ h)
end MoulinMajority.Live.Packed
