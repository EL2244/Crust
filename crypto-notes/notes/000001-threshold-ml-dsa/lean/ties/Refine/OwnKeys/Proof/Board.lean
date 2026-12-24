import Refine.OwnKeys.Proof.BoardParts
import Refine.OwnKeysHash.Proof.Separates
/-! # The calls of the board -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)
open Refine.Mldsa (par used read)
open Refine.OwnKeysHash (ascii strings stream Input)
variable (F : Funs) {N : ℕ}

theorem Before.trans {a b c} (h : Before a b) (g : Before b c) : Before a c := by
  unfold Before at *; rw [UScalar.eq_equiv] at *; omega
theorem Before.total {a b : board.Place} (h : ¬ Before a b) (g : ¬ Before b a) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold Before at *; rw [UScalar.eq_equiv] at *
  dsimp only at h g
  congr 1 <;> exact UScalar.eq_of_val_eq (by omega)
theorem earliest : Earliest F := fun p salt => by
  refine ⟨fun j hj => .inl ⟨by simp [blank, hj], by simp [blank, hj], by simp⟩, fun L s x b s' h ⟨t, e⟩ j hj => ?_,
    fun L L' s s' same one h h' j hj => ?_, fun _ => rfl⟩
  · cases b with
    | false =>
      obtain rfl : s' = s := e
      have no (y) (hy : s'.2[j]? = some y) (c : x.party = j) (v : Counts F p salt x) : ¬ Before x.place y := fun g =>
        Bool.false_ne_true (t.2 ⟨v, y, c ▸ hy, g⟩)
      rcases h j hj with ⟨a, b, c⟩ | ⟨y, a, b, c, d⟩
      · refine .inl ⟨a, b, fun z ⟨m, q⟩ => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        exacts [no _ b q.1 q.2.1 q.2.2, c z ⟨m, q⟩]
      · refine .inr ⟨y, ⟨List.mem_cons_of_mem _ a.1, a.2⟩, b, c, fun z ⟨m, q⟩ => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        exacts [no _ c q.1 q.2.1, d z ⟨m, q⟩]
    | true =>
      obtain ⟨v, y, hy, g⟩ := t.1 rfl
      obtain rfl : s' = _ := e
      by_cases c : x.party = j
      · subst c
        have irr : ¬ Before x.place x.place := by unfold Before; omega
        have set {α : Type} {l : List α} {u w} (q : l[x.party]? = some u) : (l.set x.party w)[x.party]? = some w :=
          List.getElem?_set_self (List.getElem?_eq_some_iff.1 q).1
        rcases h _ hj with ⟨a, b, c⟩ | ⟨z, a, b, c, d⟩ <;> obtain rfl := Option.some.inj (hy.symm.trans ‹_›)
        · refine .inr ⟨x, ⟨by simp, rfl, v, g⟩, set a, set b, fun w ⟨m, q⟩ => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          exacts [irr, (c w ⟨m, q⟩).elim]
        · refine .inr ⟨x, ⟨by simp, rfl, v, g.trans a.2.2.2⟩, set b, set c, fun w ⟨m, q⟩ => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          exacts [irr, fun u => d w ⟨m, q⟩ (u.trans g)]
      · simp only [if_true, List.getElem?_set_ne c]
        rcases h j hj with ⟨a, b, d⟩ | ⟨y, a, b, d, e⟩
        · refine .inl ⟨a, b, fun z ⟨m, q⟩ => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          exacts [c q.1, d z ⟨m, q⟩]
        · refine .inr ⟨y, ⟨List.mem_cons_of_mem _ a.1, a.2⟩, b, d, fun z ⟨m, q⟩ => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          exacts [(c q.1).elim, e z ⟨m, q⟩]
  · rcases h j hj with ⟨a, -, c⟩ | ⟨x, a, b, -, d⟩ <;> rcases h' j hj with ⟨a', -, c'⟩ | ⟨y, a', b', -, d'⟩
    · rw [a, a']
    · exact (c y ⟨(same y).2 a'.1, a'.2⟩).elim
    · exact (c' x ⟨(same x).1 a.1, a.2⟩).elim
    · rw [b, b', one x a.1 y ((same y).2 a'.1) (Before.total (d' x ⟨(same x).1 a.1, a.2⟩) (d y ⟨(same y).2 a'.1, a'.2⟩))]

theorem salts : Salts F := fun D seed h short => by
  unfold board.Digests.close
  refine WP.spec_bind (Pₘ := fun x : Bool × Option Word => x.1 = D.plan.seeded ∧ x.2.map (bytes ·.val) = saltOf D.plan (bytes seed.val)) ?_ ?_
  · by_cases sd : D.plan.seeded
    swap
    · rw [if_neg sd, saltOf, if_pos sd]
      exact (WP.spec_ok _).2 ⟨by simpa using sd, rfl⟩
    rw [if_pos sd, saltOf, if_neg (not_not.2 sd)]
    have z : (∃ x ∈ bytes seed.val, x ≠ 0) ↔ ¬ ∀ y ∈ seed.val, y.val = 0 :=
      ⟨fun ⟨_, m, ne⟩ q => let ⟨y, hy, e⟩ := List.mem_map.1 m; ne (e ▸ Fin.ext (q y hy)),
        fun n => by_contra fun c => n fun y hy => by_contra fun ne => c ⟨byte y, List.mem_map_of_mem hy, fun e => ne (congrArg Fin.val e)⟩⟩
    dsimp only
    by_cases long : seed.len ≥ 24#usize
    · rw [if_pos long, bind_assoc]
      step with erased_spec as ⟨b, hb⟩
      by_cases c : b
      · rw [if_pos c, bind_tc_ok, if_neg fun q => z.1 q.2 (hb.1 c)]
        exact (WP.spec_ok _).2 ⟨sd.symm, rfl⟩
      · rw [if_neg c, bind_assoc, if_pos ⟨by rw [bytes_length]; scalar_tac, z.2 (mt hb.2 c)⟩]
        refine WP.spec_bind (salt_spec _ seed short) fun a ha => ?_
        rw [bind_tc_ok, ← ha]
        exact (WP.spec_ok _).2 ⟨sd.symm, rfl⟩
    · rw [if_neg long, bind_tc_ok, if_neg fun q => by have := q.1; rw [bytes_length] at this; scalar_tac]
      exact (WP.spec_ok _).2 ⟨sd.symm, rfl⟩
  rintro ⟨b, salt⟩ ⟨rfl, e⟩
  step with nothing_spec as ⟨v, hv⟩
  step with unseen_spec as ⟨w, hw⟩
  exact ⟨⟨h.1, by simp [hw], by cases salt; exacts [hv, hv.counted]⟩, e, Prod.ext hv hw⟩
theorem named : Named := by
  refine ⟨fun set c source keys set' c' source' keys' h h' e => ?_, fun e e' seed seed' h h' q => ?_, fun f g x => ?_⟩
  · have short (set c) {source} {keys : List Bytes} (h : ∀ x ∈ source :: keys, x.length < 2 ^ 61) :
      ∀ x ∈ members set c source keys, x.length < 2 ^ 61 := by simpa [members] using h
    have := OwnKeysHash.flat_inj (short set c h) (short set' c' h') (congrArg Prod.snd e)
    simp only [members, List.cons.injEq, OwnKeysHash.u64_iff] at this
    obtain ⟨a, b, d, g, u, e⟩ := this
    refine ⟨?_, by cases c; cases c'; simp_all, e⟩
    cases set <;> cases set' <;> first | rfl | exact absurd a (by decide +kernel)
  · have := OwnKeysHash.flat_inj (by simpa [OwnKeysHash.epoch_length] using h) (by simpa [OwnKeysHash.epoch_length] using h') (congrArg Prod.snd q)
    simp only [List.cons.injEq, and_true] at this
    exact ⟨OwnKeysHash.epochs this.1, this.2⟩
  · have : ∀ v ∈ ["committee", "salt"], ∀ u ∈ OwnKeysHash.uses, ascii ("own-key-timelock/" ++ v) ≠ ascii ("own-key-timelock/" ++ u) := by
      decide +kernel
    exact ⟨fun e => absurd (congrArg Prod.fst e) (show ascii _ ≠ ascii _ by decide +kernel),
      fun e => this _ (by simp) _ (OwnKeysHash.label_mem x) (congrArg Prod.fst e),
      fun e => this _ (by simp) _ (OwnKeysHash.label_mem x) (congrArg Prod.fst e)⟩

variable {F}
theorem Counted.set {p salt l} (h : Counted F p salt l) {j} {v : alloc.vec.Vec U8} {sig} (g : Valid F p j salt (bytes v.val) sig) :
    Counted F p salt (l.set j v) := ⟨by simpa using h.1, fun i hi => by
  have hi : i < l.length := by simpa using hi
  by_cases c : j = i
  · subst c
    rw [getElem!_pos _ j (by simpa), List.getElem_set_self]; exact .inr ⟨_, g⟩
  · rw [getElem!_pos _ i (by simpa), List.getElem_set_ne c, ← getElem!_pos l i hi]; exact h.2 i hi⟩
theorem owned_set (l : Batches) (j) (v : alloc.vec.Vec U8) : owned (l.set j v) = (owned l).set j (bytes v.val) := List.map_set
variable (F) [X : Ext]

omit F X in
theorem cases_if {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (hx : c → WP.spec x P) (hy : ¬ c → WP.spec y P) :
    WP.spec (if c then x else y) P := by
  split
  exacts [hx ‹_›, hy ‹_›]
omit F X in
theorem fits_spec (source : Slice U8) : board.names_a_seed_or_none source ⦃ b => (b ↔ source.val = [] ∨ source.val.length = 48) ⦄ := by
  unfold board.names_a_seed_or_none
  step as ⟨b, hb⟩
  have hb : b ↔ source.val = [] := by rw [hb, ← List.length_eq_zero_iff]
  split
  · exact (WP.spec_ok _).2 (iff_of_true rfl (.inl (hb.1 ‹_›)))
  · exact (WP.spec_ok _).2 (by rw [decide_eq_true_eq, or_iff_right (mt hb.2 ‹_›)]; constructor <;> intro <;> scalar_tac)
theorem opens : Opens F := fun h chain number rule set keys views c source short => by
  have big := usize_big
  unfold board.Digests.new
  dsimp only
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by scalar_tac
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by scalar_tac
  have sh : (1#usize <<< 16#i32 : Result Usize) ⦃ m => m.val = 2 ^ 16 ⦄ := by
    step as ⟨m, hm⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    · rw [hm]; exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *])
  step with sh as ⟨m, m16⟩
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by have := q.2.2.1.2.2.1; scalar_tac
  have few : views.val.length ≤ 2 ^ 16 := by scalar_tac
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by have := q.2.2.2.1; scalar_tac
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by have := q.2.2.2.2.1; scalar_tac
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => by have := q.2.2.2.2.2.1; scalar_tac
  step as ⟨b0, h0⟩
  have fold {α : Type} (b c : Prop) [Decidable b] [Decidable c] (x y : α) : (if b then x else if c then y else x) = if ¬ b ∧ c then y else x := by
    by_cases b <;> by_cases c <;> simp [*]
  have h0 : ¬ b0 ↔ source.val ≠ [] := by rw [h0, ne_eq, ← List.length_eq_zero_iff]
  rw [fold]
  refine cases_if (fun _ => ?_) fun _ => ?_
  · exact (WP.spec_ok _).2 fun ⟨_, q⟩ => q.2.2.2.2.2.2 (h0.1 ‹_ ∧ _›.1) ‹_ ∧ _›.2
  have apart : source.val ≠ [] → c.digests ≠ c.salt := fun q e => ‹¬ (_ ∧ _)› ⟨h0.2 q, e⟩
  step with fits_spec as ⟨b1, h1⟩
  refine cases_if (fun _ => ?_) fun _ => ?_
  swap
  · exact (WP.spec_ok _).2 fun q => ‹¬ _› (h1.2 q.1)
  have fits := h1.1 ‹_›
  have hs : Short source := by rcases fits with e | e <;> simp [Short, e]
  step with committee_spec set c source hs keys short as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨z, hz, lz⟩
  step with batch_any h _ 0#usize views none z.deref few as ⟨o, ho⟩
  split_ifs at ho with q <;> subst ho
  swap
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (WP.spec_ok _).2 fun ⟨_, g⟩ => q ⟨g.2.2.1.1, g.2.2.1.2.1, by simp [size] at lz ⊢; scalar_tac⟩
  simp only [branch_some, bind_tc_ok]
  have ne := List.length_pos_iff.2 q.1
  step as ⟨u, hu⟩
  split
  · exact (WP.spec_ok _).2 fun ⟨_, g⟩ => by have := g.2.2.1.2.2.2 u (hu ▸ List.getElem_mem _); scalar_tac
  have pos : ∀ x ∈ views.val, 0 < x.val := fun x m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    rcases Nat.eq_zero_or_pos i with rfl | c
    · scalar_tac
    · have := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 q.2.1) 0 i (by simpa [nats]) (by simpa [nats]) c
      simp only [nats, List.getElem_map] at this
      omega
  step as ⟨b, hb⟩
  step with nothing_spec as ⟨d, hd⟩
  step with alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU8) keys (fun x _ => vec_clone x) as ⟨ks, ek⟩
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU64 views (fun x _ => rfl) as ⟨vs, ev⟩
  step with unseen_spec as ⟨w, hw⟩
  have ek : ks.val = keys.val := by rw [ek]; rfl
  have ev : vs.val = views.val := by rw [ev]; rfl
  have sd : decide (¬ b) = true ↔ bytes source.val ≠ [] := by
    rw [decide_eq_true_eq, hb, ne_eq, ← List.length_eq_zero_iff, bytes_length]
  exact ⟨⟨⟨⟨by scalar_tac, by scalar_tac, by simp [ek]⟩, ⟨_, sd, ek ▸ ha⟩, ev ▸ ⟨q.1, q.2.1, few, pos⟩, ⟨by scalar_tac, by scalar_tac, by scalar_tac,
    fun g => apart fun e => sd.1 g (congrArg bytes e)⟩, hd.counted⟩, by simp [hw]⟩, ek, ev, ⟨sd, ek ▸ ha⟩, Prod.ext hd hw, fits⟩

theorem counts_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (hj : j.val < p.epoch.n.val) (salt) {y u} {b : Bool} (hb : b ↔ Before y u)
    (items sig : Slice U8) : (if b then board.Plan.signed p j salt items sig else ok false) ⦃ b =>
      (b ↔ Valid F p j.val salt (bytes items.val) (bytes sig.val) ∧ Before y u) ⦄ := by
  split
  · exact WP.spec_mono (signed_spec h s j hj salt items sig) fun r hr => by rw [hr, and_iff_left (hb.1 ‹_›)]
  · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun q => ‹¬ _› (hb.2 q.2))
theorem takes : Takes F := fun h j y items sig => by
  refine ⟨fun D s => ?_, fun K s => ?_⟩
  · unfold board.Digests.take
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, iff_of_false (by simp) fun q => by have := q.1.1; scalar_tac, rfl⟩
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, iff_of_false (by simp) fun q => by have : _ < y.height.val := q.1.2.2.1; scalar_tac, rfl⟩
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, iff_of_false (by simp) fun q => by have : y.height.val ≤ _ := q.1.2.2.2; scalar_tac, rfl⟩
    have hj : j.val < D.plan.epoch.n.val := by scalar_tac
    have l1 := s.1.digests.1
    have l2 := s.2
    step as ⟨u, hu⟩
    step with before_spec as ⟨a, ha⟩
    refine WP.spec_bind (counts_spec F h s.1 j hj none ha items sig) fun b hb => ?_
    have t : b ↔ Counts F D.plan none ⟨j.val, y, bytes items.val, bytes sig.val⟩ ∧ ∃ z ∈ D.seen.val[j.val]?, Before y z := by
      rw [hb, Counts, List.getElem?_eq_getElem (by omega), ← hu]
      simp only [hj, true_and, Option.isSome_none, Bool.false_eq_true, if_false, Option.mem_def, Option.some.injEq, exists_eq_left']
      exact and_congr_left' (and_iff_left ⟨by scalar_tac, by scalar_tac⟩).symm
    split
    swap
    · exact (WP.spec_ok _).2 ⟨s, rfl, iff_of_false (by simp) (mt t.2 ‹_›), rfl⟩
    step as ⟨v, hv⟩
    step as ⟨_, f, _, hf⟩
    step as ⟨_, g, _, hg⟩
    subst hf hg
    exact ⟨⟨⟨s.1.parties, s.1.named, s.1.plan, s.1.cutoffs, by
      rw [alloc.vec.Vec.set_val_eq]; exact s.1.digests.set (hv ▸ (hb.1 ‹_›).1)⟩, by simpa using l2⟩, iff_of_true rfl (t.1 ‹_›),
      by simp [digestStage, owned_set, hv]⟩
  · obtain ⟨p, _ | salt, ks, seen⟩ := K <;> unfold board.Keys.take
    · dsimp only
      split_ifs <;> first | exact (WP.spec_ok _).2 ⟨s, rfl, rfl, rfl, rfl⟩ | simp_all
    dsimp only
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, rfl, iff_of_false (by simp) fun q => by have := q.1.1; scalar_tac, rfl⟩
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, rfl, iff_of_false (by simp) fun q => by have : _ < y.height.val := q.1.2.2.1; scalar_tac, rfl⟩
    split
    · exact (WP.spec_ok _).2 ⟨s, rfl, rfl, iff_of_false (by simp) fun q => by have : y.height.val ≤ _ := q.1.2.2.2; scalar_tac, rfl⟩
    have hj : j.val < p.epoch.n.val := by scalar_tac
    have l1 : ks.val.length = p.epoch.n.val := s.2.2.1
    have l2 : seen.val.length = p.epoch.n.val := s.2.1
    simp only [core.option.Option.is_some, Option.isSome_some, if_true, bind_assoc]
    step as ⟨u, hu⟩
    step with before_spec as ⟨a, ha⟩
    refine WP.spec_bind (counts_spec F h s.1 j hj (some salt) ha items sig) fun b hb => ?_
    have t : b ↔ Counts F p (some salt) ⟨j.val, y, bytes items.val, bytes sig.val⟩ ∧ ∃ z ∈ seen.val[j.val]?, Before y z := by
      rw [hb, Counts, List.getElem?_eq_getElem (by omega), ← hu]
      simp only [hj, true_and, Option.isSome_some, if_true, Option.mem_def, Option.some.injEq, exists_eq_left']
      exact and_congr_left' (and_iff_left ⟨by scalar_tac, by scalar_tac⟩).symm
    split
    swap
    · exact (WP.spec_ok _).2 ⟨s, rfl, rfl, iff_of_false (by simp) (mt t.2 ‹_›), rfl⟩
    step as ⟨v, hv⟩
    step as ⟨_, f, _, hf⟩
    step as ⟨_, g, _, hg⟩
    subst hf hg
    exact ⟨⟨s.1, by simpa using l2, by simpa using Counted.set s.2.2 (hv ▸ (hb.1 ‹_›).1)⟩, iff_of_true rfl (t.1 ‹_›),
      by simp [keyStage, owned_set, hv]⟩

omit X in
theorem first_digests (E : Earliest F) (p d salt L s) : First F { p with digests := d } salt L s ↔ First F p salt L s := by
  unfold First; rw [(E p salt).2.2.2 d]

theorem runD_first (h : F.Are X) (T : Takes F) (E : Earliest F) (D) (s : Begun F D) (b : digestStage D = blank D.plan.epoch.n.val) (l : List Call) :
    ∃ D', runD D l = ok D' ∧ Begun F D' ∧ D'.plan = { D.plan with digests := D'.plan.digests } ∧ First F D'.plan none (l.map post) (digestStage D') := by
  induction l with
  | nil => exact ⟨D, rfl, s, rfl, b ▸ (E D.plan none).1⟩
  | cons c l ih =>
    obtain ⟨D', e, s', p, f⟩ := ih
    obtain ⟨⟨x, D''⟩, e2, s2, p2, t⟩ := WP.spec_imp_exists ((T h c.1 c.2.1 c.2.2.1 c.2.2.2).1 D' s')
    refine ⟨D'', by simp only [runD, e, e2, bind_tc_ok], s2, by rw [p2, p], ?_⟩
    have := (E D'.plan none).2.1 _ _ _ _ _ f t
    rw [p2, first_digests F E]; exact this
theorem runK_first (h : F.Are X) (T : Takes F) (E : Earliest F) (K) (s : Keyed F K) (b : keyStage K = blank K.plan.epoch.n.val) (y) (ey : K.salt = some y)
    (l : List Call) : ∃ K', runK K l = ok K' ∧ Keyed F K' ∧ K'.plan = K.plan ∧ K'.salt = K.salt ∧ First F K'.plan K'.salt (l.map post) (keyStage K') := by
  induction l with
  | nil => exact ⟨K, rfl, s, rfl, rfl, b ▸ (E K.plan _).1⟩
  | cons c l ih =>
    obtain ⟨K', e, s', p, q, f⟩ := ih
    obtain ⟨⟨x, K''⟩, e2, s2, p2, q2, t⟩ := WP.spec_imp_exists ((T h c.1 c.2.1 c.2.2.1 c.2.2.2).2 K' s')
    refine ⟨K'', by simp only [runK, e, e2, bind_tc_ok], s2, p2.trans p, q2.trans q, ?_⟩
    have ey' : K'.salt = some y := q.trans ey
    rw [ey'] at t f
    have := (E K'.plan (some y)).2.1 _ _ _ _ _ f t
    rw [p2, q2, ey']; exact this

theorem along : Along F := fun h l => ⟨fun D s b => runD_first F h (takes F) (earliest F) D s b l,
  fun K y s b e => runK_first F h (takes F) (earliest F) K s b y e l⟩

theorem message_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (salt) (v : alloc.vec.Vec U8) {items} (e : bytes v.val = items)
    (l : items.length = p.views.val.length * size salt) : table.Epoch.batch p.epoch j p.views.deref salt v.deref
    ⦃ o => ∃ m, o = some m ∧ Holds F p j.val salt items ⟨v, m⟩ ⦄ := by
  refine WP.spec_mono (batch_any h p.epoch j p.views.deref salt v.deref (by simpa using s.plan.2.2.1)) fun o ho => ?_
  simp only [deref_val] at ho
  rw [ho, if_pos ⟨s.plan.1, s.plan.2.1, by rw [← l, ← e, bytes_length]⟩]
  exact ⟨_, rfl, e, l, by rw [e]⟩
omit F X in
theorem erased_word (root : Word) : board.erased root.to_slice ⦃ b => (b ↔ root = (0 : Word)) ⦄ :=
  WP.spec_mono (erased_spec _) fun b hb => hb.trans ⟨fun q => Word.ext fun i hi => by
    rw [show (0 : Word) = Word.zero from rfl, Word.zero_get hi, getElem!_pos _ i (by rw [Word.length]; exact hi)]
    exact BitVec.eq_of_toNat_eq (q _ (by rw [to_slice_val]; exact List.getElem_mem _)), fun q y m => by
    rw [q, to_slice_val, show (0 : Word).val = List.replicate 32 0#u8 from rfl] at m
    rw [List.eq_of_mem_replicate m]; rfl⟩
theorem gives_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (hj : j.val < p.epoch.n.val) (root) : board.Plan.gives_digests p j root
    ⦃ c => (c ↔ bytes p.digests.val[j.val]!.val = digestsOf F p j.val root) ⦄ := by
  have l1 : p.digests.val.length = p.epoch.n.val := s.digests.1
  unfold board.Plan.gives_digests
  step with digests_spec h s j root as ⟨v, hv⟩
  step as ⟨d', hd'⟩
  step as ⟨c, hc⟩
  step with clear_vec (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) v
  rw [hc, decide_eq_true_eq, deref_val, deref_val, getElem!_pos _ _ (by omega), ← hd', ← hv, bytes_inj, eq_comm]
theorem offers : Offers F := fun h => by
  refine ⟨fun D j root s => ?_, fun K j root s => ?_⟩
  · unfold board.Digests.batch
    split
    · exact (WP.spec_ok _).2 (by rw [if_neg fun q => by have := q.1; scalar_tac])
    simp only [lift, bind_tc_ok]
    step with erased_word as ⟨b, z⟩
    split
    · exact (WP.spec_ok _).2 (by rw [if_neg fun q => q.2 (z.1 ‹_›)])
    step with digests_spec h s.1 j root as ⟨v, hv⟩
    step
    refine WP.spec_bind (message_spec F h s.1 j none v hv (flat_length ..)) ?_
    rintro _ ⟨m, rfl, hm⟩
    simp only [branch_some, bind_tc_ok]
    exact (WP.spec_ok _).2 (by rw [if_pos ⟨by scalar_tac, mt z.2 ‹_›⟩]; exact ⟨_, rfl, hm⟩)
  · obtain ⟨p, salt, ks, seen⟩ := K
    unfold board.Keys.batch
    dsimp only
    split
    · exact (WP.spec_ok _).2 (by cases salt; exacts [rfl, by dsimp only; rw [if_pos (.inl (by scalar_tac))]])
    have hj : j.val < p.epoch.n.val := by scalar_tac
    have l1 : p.digests.val.length = p.epoch.n.val := s.1.digests.1
    step as ⟨d, hd⟩
    have ed : p.digests.val[j.val]! = d := by rw [getElem!_pos _ _ (by omega), hd]
    step as ⟨b, hb⟩
    have z : b ↔ d.val = [] := by rw [hb]; simp
    split
    · exact (WP.spec_ok _).2 (by cases salt; exacts [rfl, by dsimp only; rw [if_pos (.inr (ed ▸ z.1 ‹_›))]])
    have due : ¬ (p.epoch.n.val ≤ j.val ∨ p.digests.val[j.val]!.val = []) := not_or.2 ⟨by omega, ed ▸ mt z.2 ‹_›⟩
    cases salt
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (WP.spec_ok _).2 rfl
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg due]
    step with gives_spec F h s.1 j hj root as ⟨c, y⟩
    split
    · step with keys_spec h s.1 j _ root as ⟨w, hw⟩
      refine WP.spec_bind (message_spec F h s.1 j (some _) w hw (flat_length ..)) ?_
      rintro _ ⟨m, rfl, hm⟩
      exact (WP.spec_ok _).2 (by rw [if_pos (y.1 ‹_›)]; exact ⟨_, rfl, hm⟩)
    · exact (WP.spec_ok _).2 (by rw [if_neg (mt y.2 ‹_›)])
omit F X in
theorem root_spec (lasting fresh out : Word) (key : Slice U8) (hk : Short key) : board.put_root lasting key fresh out
    ⦃ r => bytes r.val = read (stream "root" [bytes lasting.val, bytes key.val, bytes fresh.val]) 0 32 ⦄ := by
  unfold board.put_root
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind (OwnKeysHash.start "root" _ (by decide) (by simp)) fun x hx => ?_
  refine WP.spec_bind (OwnKeysHash.feedA x _ hx (by decide)) fun x1 h1 => WP.spec_bind (OwnKeysHash.feed x1 _ h1 hk) fun x2 h2 => ?_
  exact WP.spec_bind (OwnKeysHash.feedA x2 _ h2 (by decide)) fun x3 h3 => OwnKeysHash.out32 x3 h3
omit F X in
theorem hedge_spec (sender : Slice U8) (lasting : Word) (fresh out : Long) (hn : Short sender) : board.put_hedge sender lasting fresh out
    ⦃ r => bytes r.val = read (stream "hedge" [bytes sender.val, bytes lasting.val, bytes fresh.val]) 0 64 ⦄ := by
  unfold board.put_hedge
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind (OwnKeysHash.start "hedge" _ (by decide) (by simp)) fun x hx => ?_
  refine WP.spec_bind (OwnKeysHash.feed x _ hx hn) fun x1 h1 => WP.spec_bind (OwnKeysHash.feedA x1 _ h1 (by decide)) fun x2 h2 => ?_
  exact WP.spec_bind (OwnKeysHash.feedA x2 _ h2 (by decide)) fun x3 h3 => OwnKeysHash.out64 x3 h3
omit F X in
theorem cleared {n : Usize} (a : Array U8 n) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ y => ∀ x ∈ y.val, x.val = 0 ⦄ := by
  have each (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m ∧
      ∀ x ∈ m.val, x.val = 0 := by
    induction l with
    | nil => exact ⟨_, rfl, by simp⟩
    | cons x l ih =>
      obtain ⟨m, hm, z⟩ := ih
      exact ⟨⟨0#u8 :: m.val, by simp [m.property]⟩, by
        rw [zeroize.each, hm, show (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok 0#u8 from rfl, bind_tc_ok,
          bind_tc_ok], List.forall_mem_cons.2 ⟨rfl, z⟩⟩
  obtain ⟨m, hm, z⟩ := each a.val
  rw [Array.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]
  exact (WP.spec_ok _).2 (by simpa using z)
omit F X in
theorem both_spec {x : Result Bool} {a : Bool} {A B : Prop} (ha : a ↔ A) (hx : x ⦃ b => (b ↔ B) ⦄) :
    (if a then ok false else do let b ← x; ok (decide (¬ b))) ⦃ c => (c ↔ ¬ (A ∨ B)) ⦄ := by
  split
  · exact (WP.spec_ok _).2 (iff_of_false (by simp) (not_not.2 (.inl (ha.1 ‹_›))))
  · exact WP.spec_bind hx fun b hb => (WP.spec_ok _).2 (by rw [decide_eq_true_eq, hb, not_or, and_iff_right (mt ha.2 ‹_›)])
omit F X in
theorem mixes_spec : Mixes := by
  refine ⟨fun lasting fresh out key hk => ?_, fun sender lasting fresh out hn => ?_,
    fun u f g hf hg e => OwnKeysHash.flat_inj hf hg (congrArg Prod.snd e), fun f g x => ?_⟩
  · unfold board.hashed_root
    simp only [lift, bind_tc_ok]
    step with erased_word as ⟨a, ha⟩
    refine WP.spec_bind (both_spec ha (erased_word fresh)) fun c hc => ?_
    cases c
    · rw [if_neg (by simp), bind_tc_ok]
      exact WP.spec_bind (cleared fresh) fun y hy => (WP.spec_ok _).2 ⟨hy, (if_pos (not_not.1 (mt hc.2 (by simp)))).mpr ⟨rfl, rfl⟩⟩
    · rw [if_pos rfl]
      exact WP.spec_bind (root_spec lasting fresh out key hk) fun r hr => WP.spec_bind (cleared fresh) fun y hy =>
        (WP.spec_ok _).2 ⟨hy, (if_neg (hc.1 rfl)).mpr ⟨rfl, hr⟩⟩
  · have zeros : ∀ x ∈ (Array.repeat 64#usize 0#u8).val, x.val = 0 := fun x m => by
      rw [List.eq_of_mem_replicate (show x ∈ List.replicate 64 0#u8 from m)]; rfl
    unfold board.hedged
    simp only [lift, bind_tc_ok]
    step with erased_word as ⟨a, ha⟩
    refine WP.spec_bind (both_spec ha (erased_spec fresh.to_slice)) fun c hc => ?_
    rw [to_slice_val] at hc
    cases c
    · rw [if_neg (by simp), bind_tc_ok]
      exact WP.spec_bind (cleared fresh) fun y hy => (WP.spec_ok _).2 ⟨hy, (if_pos (not_not.1 (mt hc.2 (by simp)))).mpr ⟨rfl, zeros⟩⟩
    · rw [if_pos rfl]
      exact WP.spec_bind (hedge_spec sender lasting fresh out hn) fun r hr => WP.spec_bind (cleared fresh) fun y hy =>
        (WP.spec_ok _).2 ⟨hy, (if_neg (hc.1 rfl)).mpr ⟨rfl, hr⟩⟩
  · have : ∀ v ∈ ["root", "hedge"], ∀ u ∈ "committee" :: "salt" :: OwnKeysHash.uses,
        ascii ("own-key-timelock/" ++ v) ≠ ascii ("own-key-timelock/" ++ u) := by decide +kernel
    exact ⟨fun e => absurd (congrArg Prod.fst e) (show ascii _ ≠ ascii _ by decide +kernel), fun u m =>
      ⟨fun e => this u m _ (by simp) (congrArg Prod.fst e), fun e => this u m _ (by simp) (congrArg Prod.fst e),
        fun e => this u m _ (by simp [OwnKeysHash.label_mem x]) (congrArg Prod.fst e)⟩⟩
end Refine.OwnKeys.Board
