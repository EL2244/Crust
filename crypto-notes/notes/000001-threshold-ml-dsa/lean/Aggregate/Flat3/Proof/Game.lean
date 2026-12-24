import Aggregate.Flat3.Proof.Play
import Aggregate.Flat3.Statement.Game
open Aggregate.Iop.Compile

/-! # The rules of the game at category 3, and accepted runs -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at cut_whole NoSend)

variable [F : Frame]
theorem level_spec {n i : ℕ} {t : Compile.Tree} (h : level n t = some i) : i < n ∧ F.tree i = t :=
  ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩
theorem level_tree {n j : ℕ} (hn : n ≤ 241) (hj : j < n) : level n (F.tree j) = some j := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1
    (show (level n (F.tree j)).isSome from List.find?_isSome.2 ⟨j, List.mem_range.2 hj, by simp⟩)
  obtain ⟨h1, h2⟩ := level_spec hi
  rw [hi, F.apart (by omega) (by omega) h2]

/-- What the game asks of a system. -/
structure Reader.Ok (c : Reader) (ε : ℚ) (R n : ℕ) : Prop where
  same : ∀ m, (c.plan m).trees = (c.plan (cut [])).trees ∧ (c.plan m).depth = (c.plan (cut [])).depth ∧
    (c.plan m).round = (c.plan (cut [])).round
  trees : c.first ≤ (c.plan (cut [])).trees ∧ (c.plan (cut [])).trees ≤ 241
  first : c.first ≤ 2 ∧ ∀ i < (c.plan (cut [])).trees, (c.plan (cut [])).round i = 0 ↔ i < c.first
  each : ∀ i < (c.plan (cut [])).trees, (c.plan (cut [])).depth i ≤ 32 ∧ (c.plan (cut [])).round i < rounds c.steps ∧
    ∀ j < (c.plan (cut [])).trees, (c.plan (cut [])).round i = (c.plan (cut [])).round j → i = j ∨ i < c.first
  count : rounds c.steps ≤ R ∧ R ≤ 2 ^ 16
  places : ((List.range (c.plan (cut [])).trees).map fun i => 2 ^ ((c.plan (cut [])).depth i + 1) - 1).sum ≤ n
  fit : AllFit 8192 208 c.steps
  follows : ∀ l m, FollowsQ (c.check l m) c.steps
  keeps : ∀ l m, (c.plan m).Keeps (c.check l m) 0 c.first 0
  sound : ∀ l m ws (f : Compile.Tree → Index → Words Nw), (∀ j < c.first, ∀ x, ws j x = F.row j (f (F.tree j) (leaf x)).1) →
    (∀ a ∈ c.near m (tabOf (f 1)), ¬ c.wit l m (f 0) a) →
    Doomed (ENNReal.ofReal ε) (fun _ => True) ((c.check l m).tree ws)

variable {c : Reader} {ε : ℚ} {Rn n' : ℕ}
theorem timed_of (hc : c.Ok ε Rn n') (m) : ∀ {q : Iop F.Row Unit} {r k o : ℕ}, (c.plan m).Keeps q r k o → (c.reading ε).Timed q r
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun x => timed_of hc m (h x)
  | .commit i _ _, r, _, _, ⟨_, h1, h2, h⟩ => by
    obtain ⟨s1, -, s3⟩ := hc.same m
    rw [s1] at h1; rw [s3] at h2
    refine ⟨⟨.ofNat _ r, ?_, Nat.mod_eq_of_lt ?_⟩, fun x => timed_of hc m (h x)⟩
    · show (level _ (F.tree i)).map _ = _
      rw [level_tree hc.trees.2 h1, Option.map_some, h2]
    · have := (hc.each i h1).2.1; have := hc.count; omega
  | .chal _ _ _, _, _, _, h => fun x => timed_of hc m (h x)
  | .read _ _ _ _, _, _, _, h => fun x => timed_of hc m (h.2.2.2.2 x)

theorem commits_spec (hc : c.Ok ε Rn n') {t n} (h : (c.reading ε).commits t = some n) :
    ∃ i < (c.plan (cut [])).trees, F.tree i = t ∧ n.val = (c.plan (cut [])).round i := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := level_spec hi
  have := (hc.each i h1).2.1
  have := hc.count
  exact ⟨i, h1, h2, Nat.mod_eq_of_lt (by omega)⟩

theorem card_words (n : ℕ) : (Fintype.card (Fin n → Word) : ℚ) = 2 ^ (64 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]; push_cast; rfl

theorem places_le (nl : ℕ) (d : ℕ → ℕ) (P : Set Pos)
    (h : ∀ p ∈ P, ∃ i < nl, p.tree = F.tree i ∧ p.height.val ≤ d i ∧ p.index.val < 2 ^ (d i - p.height.val)) (hn : nl ≤ 241) :
    P.encard ≤ (((List.range nl).map fun i => 2 ^ (d i + 1) - 1).sum : ℕ) := by
  let f (p : Pos) : Pos := { p with tree := (level nl p.tree).elim 0 treeOf }
  have e : ∀ p : Pos, ∀ i < nl, p.tree = F.tree i → (f p).tree = treeOf i := fun p i hi hp => by
    simp only [f, hp, level_tree hn hi, Option.elim_some]
  rw [← Set.InjOn.encard_image (f := f) fun p hp q hq hpq => ?_]
  · refine encard_places nl d _ ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi, h1, h2⟩ := h p hp
    exact ⟨i, hi, e p i hi h1, h2⟩
  · obtain ⟨i, hi, h1, -⟩ := h p hp
    obtain ⟨j, hj, h2, -⟩ := h q hq
    obtain rfl := treeOf_inj (by omega) (by omega) ((e p i hi h1).symm.trans ((congrArg Pos.tree hpq).trans (e q j hj h2)))
    obtain ⟨_, _, _⟩ := p
    obtain ⟨_, _, _⟩ := q
    obtain ⟨-, rfl, rfl⟩ := Pos.mk.inj hpq
    exact congrArg (Pos.mk · _ _) (h1.trans h2.symm)

theorem game_some {R : Cls → Option Reader} {b} (h : R b = some c) : (game ε R).V b = { (c.reading ε).V (cut []) with
    finds l m := ∃ a ∈ c.near m.msg (tabOf (m.words 1)), c.wit l m.msg (m.words 0) a
    wit _ _ _ := True
    witnessed _ _ _ := ⟨none, trivial⟩ } := by
  simp only [game, h, Option.elim_some]

theorem rules {R : Cls → Option Reader} (hε : 0 ≤ ε) (hR : ∀ b, ∀ c ∈ R b, c.Ok ε Rn n') :
    Rules (game ε R) (numsOf ε Rn n') := by
  have one := fun (c : Reader) (hc : c.Ok ε Rn n') => have g := fun l m => good_of (hc.follows l m) hc.fit
    walk_rb_of (c.reading ε) (cut []) c.first
      (fun l m => ∃ a ∈ c.near m.msg (tabOf (m.words 1)), c.wit l m.msg (m.words 0) a) (fun _ _ _ => True)
      (fun _ _ _ => ⟨none, trivial⟩)
      (fun j hj => by
        show (level _ (F.tree j)).map _ = _
        rw [level_tree hc.trees.2 (hj.trans_le hc.trees.1), Option.map_some,
          (hc.first.2 j (hj.trans_le hc.trees.1)).2 hj]; rfl)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hε)
      (fun l m => ⟨(g l m).1, by
        show (readQ _ _ _ _).iop.Ordered _
        rw [(g l m).2.2]; exact ordered_of (hc.keeps l m), by
        show (c.reading ε).Timed (readQ _ _ _ _).iop 0
        rw [(g l m).2.2]; exact timed_of hc m (hc.keeps l m)⟩)
      fun l m ws hws hf => by
        show DoomedBy _ (List.replicate _ _) ((readQ _ _ _ _).iop.tree ws)
        rw [(g l m.msg).2.2]
        exact (Each.doomedBy_bridge _ _ _ ε _ []).1 (hc.sound l m.msg ws m.words hws fun a ha hw => hf ⟨a, ha, hw⟩)
          (rounds_tree ws (hc.follows l m.msg))
  have none' : ∀ b, R b = none → ∃ V, (game ε R).V b = idle V := fun b h => ⟨_, by simp only [game, h, Option.elim_none]; rfl⟩
  refine ⟨fun x => le_of_eq ((chance_pick _ (Fin.castLE_injective _) x).trans (by rw [card_words]; rfl)),
    fun x => le_of_eq ((chance_pick _ (Fin.castLE_injective _) x).trans (by rw [card_words]; rfl)),
    fun y => chance_pick (Fin.natAdd 8) (Fin.natAdd_injective 208 8) y,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ <;> rcases hk : R b with _ | c
  all_goals first
    | (have hc : Reader.Ok _ ε Rn n' := hR b _ hk; rw [game_some hk])
    | (have hk' : R b = none := hk; obtain ⟨V, e⟩ := none' b hk'; rw [e])
  · exact ⟨fun _ => trivial, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ h => h⟩
  · exact (one c hc).1
  · exact fun _ _ _ _ h => h.elim
  · exact (one c hc).2
  · intro i; simp [idle]
  · intro n
    by_cases h : ∃ i < (c.plan (cut [])).trees, c.first ≤ i ∧ n.val = (c.plan (cut [])).round i
    · obtain ⟨i, hi, h1, h2⟩ := h
      refine le_trans (Set.encard_le_one_iff.2 fun t t' ht ht' => ?_) one_le_two
      obtain ⟨j, hj, rfl, e⟩ := commits_spec hc ht
      obtain ⟨k, hk, rfl, e'⟩ := commits_spec hc ht'
      rw [← ((hc.each i hi).2.2 j hj (h2.symm.trans e)).resolve_right (by omega),
        ← ((hc.each i hi).2.2 k hk (h2.symm.trans e')).resolve_right (by omega)]
    · refine (Set.encard_le_encard (t := {F.tree 0, F.tree 1}) fun t ht => ?_).trans
        ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl))
      obtain ⟨j, hj, rfl, e⟩ := commits_spec hc ht
      have : j < c.first := not_le.1 fun h' => h ⟨j, hj, h', e⟩
      have := hc.first.1
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals simp
  · exact fun i hi => absurd hi (Nat.not_lt_zero _)
  · intro i hi
    have hi' : i < (List.replicate (rounds c.steps) ε).length := hi
    have e : ((c.reading ε).V (cut [])).line i = ε := (List.getD_eq_getElem _ _ hi').trans (List.getElem_replicate _)
    exact ⟨hε.trans e.ge, e.le⟩
  · exact Nat.zero_le _
  · exact List.length_replicate.trans_le hc.count.1
  · simp [idle, Verifier.Placed]
  · refine (places_le (c.plan (cut [])).trees (c.plan (cut [])).depth _ (fun p hp => ?_) hc.trees.2).trans (Nat.cast_le.2 hc.places)
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨i, hi, ht, -⟩ := commits_spec hc hn
    have hd : (((c.reading ε).V (cut [])).depth p.tree).val ≤ (c.plan (cut [])).depth i := by
      show ((level _ p.tree).elim 0 fun i => Fin.ofNat 256 ((c.plan (cut [])).depth i)).val ≤ _
      rw [← ht, level_tree hc.trees.2 hi]
      exact Nat.mod_le _ _
    have h2' : p.height.val ≤ (((c.reading ε).V (cut [])).depth p.tree).val := h2
    exact ⟨i, hi, ht.symm, h2'.trans hd, lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hd _))⟩

variable {D : Log}
/-- A run that the listing accepts from its first message on, with each opened tree planted, is accepted in the game. -/
theorem accepted {R : Cls → Option Reader} {b : Cls} (hb : R b = some c) (hc : c.Ok ε Rn n') {l : Words Nw} {u : Val}
    (hu : D (.keys l) = some u) {w : List Word} (hw : w.length ≤ Nw) {v : Val} {T : Tx} {y : Str}
    (hkd : ∀ j : Fin 8, (cut w).at (c.kd (cut w) + j) = cv u j)
    (h0 : (hist D T.link)[0]? = some (cut w, y))
    (ho : Ok D T.link (wsOf T) (placesOf T) (readQ 8192 208 (c.check l (cut w)) c.steps) ⟨b, none, v, w⟩)
    (hg : Grows D ⟨b, none, v, w⟩ T.link (rounds c.steps))
    (hn : ∀ tree, (∀ i < (c.plan (cut w)).trees, tree ≠ F.tree i) → Bare T tree)
    (ht : ∀ i < (c.plan (cut w)).trees, Bare T (F.tree i) ∨ ∃ rt,
      Planted D T (F.tree i) ((c.plan (cut w)).depth i) ((c.plan (cut w)).width i) rt ∧
      (i < c.first → ∀ j, rt j = (cut w).at ((if F.tree i = 1 then w.length - F.hw else c.other (cut w)) + j)) ∧
      (c.first ≤ i → (c.plan (cut w)).round i < (hist D T.link).length →
        ∃ a ∈ (hist D T.link)[(c.plan (cut w)).round i]?, ∀ j : Fin F.hw, a.1.at j = rt j)) :
    ∃ ch : Chain Srt, ch.cls = b ∧ ch.start = .first b (cut w) ∧
      (game ε R).Accepted D ⟨ch, cut T.link.msg, l, T.rows, T.nodes⟩ := by
  obtain ⟨s1, s2, s3⟩ := hc.same (cut w)
  rw [s1] at hn ht
  rw [s2, s3] at ht
  set p := c.plan (cut []) with hp
  obtain ⟨ch, hch⟩ : ∃ ch, T.link.past = some ch := by
    cases e : T.link.past with
    | none => rw [hist, e] at h0; cases h0
    | some ch => exact ⟨ch, rfl⟩
  have hh : hist D T.link = told D ch := by rw [hist, hch]; rfl
  obtain ⟨i1, i2, i3⟩ := hg.2.1 (fun _ e => by cases e) ch hch
  obtain rfl : ch.cls = b := i2.trans hg.1
  have hlen : (told D ch).length = rounds c.steps := by rw [← hh, hg.2.2]; exact Nat.zero_add _
  obtain ⟨new, n1, -, a1, a2⟩ := ho
  obtain rfl : told D ch = new := hh ▸ n1
  rw [hh] at h0 ht
  have c400 := hc.count
  have hl16 : (told D ch).length ≤ 2 ^ 16 := by rw [hlen]; omega
  have m0 : ch.start.msg = cut w := by
    obtain ⟨y', e⟩ := told_head (D := D) ch
    exact congrArg Prod.fst (Option.some.inj (e.symm.trans h0))
  have st : ∀ ch : Chain Srt, ch.start = .first ch.cls ch.start.msg := fun ch => by
    induction ch with
    | first => rfl
    | next ch _ _ _ ih => exact ih
  refine ⟨ch, rfl, m0 ▸ st ch, ?_⟩
  have hV := game_some (ε := ε) hb
  obtain ⟨l1, l2⟩ := linked_of (game ε R) rfl ch i1 hl16
  have hcell := fun r a => cell_of (game ε R) rfl ch r a i1 hl16
  have hroot : ∀ tree, ¬ Bare T tree → ∃ j < p.trees, tree = F.tree j ∧ ∃ rt,
      Planted D T (F.tree j) (p.depth j) ((c.plan (cut w)).width j) rt ∧
      ∀ (hh : Fin 256) (i : Index) (d : Dig), Placed T.nodes (F.tree j) (p.depth j) rt hh.val i d →
        ∃ c', ((⟨ch, cut T.link.msg, l, T.rows, T.nodes⟩ : Run Srt).Hashes c' ∨ c' ∈ ch.cells) ∧
          (game ε R).field c' (.pos ⟨F.tree j, hh, i⟩) = some (.inl d) := fun tree nb => by
    obtain ⟨j, hj, rfl⟩ : ∃ j < p.trees, tree = F.tree j := by
      by_contra h
      exact nb (hn tree fun j hj e => h ⟨j, hj, e⟩)
    obtain ⟨rt, b1, b2, b3⟩ := (ht j hj).resolve_left nb
    obtain ⟨c1, c2, c3⟩ := hc.each j hj
    refine ⟨j, hj, rfl, rt, b1, ?_⟩
    rintro hh i d (⟨e1, rfl, rfl⟩ | ⟨q, a, b, e1, e2, e3, e4, rfl⟩)
    · obtain ⟨a, f1, f2⟩ : ∃ a ∈ (told D ch)[p.round j]?, ∀ k : Fin F.hw, a.1.at ((if j < c.first then
          if F.tree j = 1 then a.1.1.length - F.hw else c.other a.1 else 0) + k) = d k := by
        by_cases hj' : j < c.first
        · refine ⟨_, (hc.first.2 j hj).2 hj' ▸ h0, fun k => ?_⟩
          rw [if_pos hj', cut_whole hw, b2 hj']
        · simp only [if_neg hj', Nat.zero_add]
          exact b3 (not_lt.1 hj') (hlen ▸ c2)
      obtain ⟨k, f3⟩ := hcell _ a f1
      refine ⟨_, .inr f3, ?_⟩
      have hlv := level_tree hc.trees.2 hj
      rw [Game.field, if_pos]
      · refine congrArg (fun z => some (Sum.inl z)) (funext fun k => ?_)
        rw [hV, ← f2 k]
        show a.1.at ((if _ then _ else _) + _) = _
        congr 2
        refine if_congr ⟨fun e => ?_, fun e => by rw [(hc.first.2 j hj).2 e]; rfl⟩ rfl rfl
        have := congrArg Fin.val e
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (show p.round j < 2 ^ 16 from c2.trans_le (by omega))] at this
        exact (hc.first.2 j hj).1 this
      · rw [hV]
        refine ⟨?_, Fin.ext ?_, rfl⟩
        · show (level p.trees _).map _ = _
          rw [hlv]; rfl
        · show hh.val = ((level p.trees _).elim 0 _ : Fin 256).val
          rw [hlv, e1]
          exact (Nat.mod_eq_of_lt (by omega)).symm
    · exact ⟨.node q a b, .inl e1, by rw [Game.field, if_pos ⟨e2, e3, e4⟩]⟩
  refine ⟨⟨l1, ?_, ?_⟩, _, i3, ?_⟩
  · show ch.num.val + 1 = _
    rw [l2, hlen, hV]; exact List.length_replicate.symm
  · rintro (⟨tree, i, row⟩ | ⟨q, a, b⟩ | l' | _) hx
    · obtain ⟨j, hj, rfl, rt, b1, b2⟩ := hroot tree fun hb => by cases (hb.1 i).symm.trans hx
      obtain ⟨c1, v, c2, c3⟩ := b1.1 i row hx
      obtain ⟨c', c4, c5⟩ := b2 0 i _ c3
      refine ⟨?_, v, c', c2, c4, c5⟩
      show row.1.length = ((game ε R).V ch.cls).rowLen _ _
      rw [hV, c1, m0]
      show _ = (level p.trees _).elim 0 _
      rw [level_tree hc.trees.2 hj]; rfl
    · obtain ⟨j, hj, e, rt, b1, b2⟩ := hroot q.tree fun hb => by cases (hb.2 q rfl).symm.trans hx
      obtain ⟨c1, v, c2, c3⟩ := b1.2 q a b e hx
      obtain ⟨c', c4, c5⟩ := b2 q.height q.index _ c3
      exact ⟨c1, v, c', c2, c4, by rw [← e] at c5; exact c5⟩
    · obtain rfl : l' = l := hx
      obtain ⟨k, f3⟩ := hcell 0 _ h0
      refine ⟨trivial, u, _, hu, .inr f3, ?_⟩
      rw [Cell.label, Game.field, if_pos (by rfl), hV]
      exact congrArg (fun z => some (Sum.inr z)) (funext hkd)
    · exact hx.elim
  · show ((game ε R).V ch.cls).checks l (_ ++ [(ch.msg, _)]) (cut T.link.msg) T.rows
    rw [past_told (game ε R) rfl ch _ i1 i3, hV]
    obtain ⟨y', e⟩ := told_head (D := D) ch
    refine ⟨(ch.start.msg, y'), by rw [Option.mem_def, List.head?_eq_getElem?, e], ?_⟩
    rw [m0]
    exact ⟨a1, a2⟩

end Aggregate.Flat3
