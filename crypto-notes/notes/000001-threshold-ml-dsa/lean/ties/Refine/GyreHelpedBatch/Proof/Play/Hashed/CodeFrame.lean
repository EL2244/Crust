import Refine.GyreHelpedBatch.Proof.Play.Hashed.Numbers
/-! # Frames for the invariant -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s' : Rec c} {T T' : Tab c} {C C' : Cells c} {x x' : Code c}
  {t t' : Trace c} {τ : Bool} {α : Type}

/-- The book grows, and the numbers of listed nonces stay. -/
structure Stable (k k' : Notes c) : Prop where
  strange : k.strange <+: k'.strange
  helper : ∀ (τ : TaskName) a b, b ∈ k.strange → ofFn τ ++ b ∈ k.strange → k'.helperNo τ a b = k.helperNo τ a b
  signer : ∀ r i b, b ∈ k.strange → k'.signerNo r i b = k.signerNo r i b
  lists : k.labels <+: k'.labels ∧ k.spoken ⊆ k'.spoken ∧ k.taken <+: k'.taken ∧ k.made <+: k'.made ∧ k.given <+: k'.given
  seen : k.seen ⊆ k'.seen
theorem Stable.refl (k : Notes c) : Stable k k :=
  ⟨List.prefix_rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ⟨List.prefix_rfl, fun _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩, fun _ h => h⟩
theorem Stable.trans {k'' : Notes c} (h : Stable k k') (h' : Stable k' k'') : Stable k k'' :=
  ⟨h.strange.trans h'.strange, fun τ a b m m' => (h'.helper τ a b (h.strange.subset m) (h.strange.subset m')).trans (h.helper τ a b m m'),
    fun r i b m => (h'.signer r i b (h.strange.subset m)).trans (h.signer r i b m), ⟨h.lists.1.trans h'.lists.1, fun _ m => h'.lists.2.1 (h.lists.2.1 m),
    h.lists.2.2.1.trans h'.lists.2.2.1, h.lists.2.2.2.1.trans h'.lists.2.2.2.1, h.lists.2.2.2.2.trans h'.lists.2.2.2.2⟩,
    fun _ m => h'.seen (h.seen m)⟩
theorem Notes.other_mono (e : k.strange <+: k'.strange) {b} (m : b ∈ k.strange) : k'.other b = k.other b := by
  obtain ⟨l, e⟩ := e
  rw [Notes.other, Notes.other, ← e, List.idxOf_append_of_mem m]
/-- No nonce is made, and entries keep their helper and task. -/
theorem Stable.of (e1 : k.strange <+: k'.strange) (e2 : k'.made = k.made) (e3 : k'.given = k.given)
    (e4 : ∀ n, (k'.procs n).map (fun e => (e.j, e.given)) = (k.procs n).map fun e => (e.j, e.given))
    (e5 : k.labels <+: k'.labels) (e6 : k.spoken ⊆ k'.spoken) (e7 : k.taken <+: k'.taken) (e8 : k.seen ⊆ k'.seen) :
    Stable k k' := by
  refine ⟨e1, fun τ a b _ m => ?_, fun r i b m => ?_, ⟨e5, e6, e7, e2 ▸ List.prefix_rfl, e3 ▸ List.prefix_rfl⟩, e8⟩
  · rw [Notes.helperNo, Notes.helperNo, Notes.other_mono e1 m, e2]
    congr 4
    funext x
    congr 2
    have := e4 x.2
    apply propext
    rcases h : k.procs x.2 with _ | e <;> rcases h' : k'.procs x.2 with _ | e' <;> rw [h, h'] at this <;> simp at this ⊢
    rw [this.1, this.2]
  · rw [Notes.signerNo, Notes.signerNo, Notes.other_mono e1 m, e3]
theorem RidIs.mono {ρ rid} (h : RidIs D k ρ rid) (st : Stable k k') : RidIs D k' ρ rid := by
  obtain ⟨τ, b, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨τ, b, h1, h2, fun _ m => st.strange.subset (h3 m), fun a => (h4 a).trans (st.helper τ a _ (h3 ?_) (h3 ?_)).symm, h5,
    List.map_subset _ st.seen h6⟩
  · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨a, rfl⟩)
/-- One batch of the model has one name in bytes. -/
theorem RidIs.unique {ρ rid rid'} {B} (m : Mirror D ω k t B) (h : RidIs D k ρ rid) (h' : RidIs D k ρ rid') : rid = rid' :=
  rid_one m.numbered h h'
theorem Notes.request_mono (st : Stable k k') {r} {q : GyreHelped.Request} (R : q.Rules (c.setting r 0)) (fit : q.Fits) (h : q.nonces ⊆ k.strange) :
    k'.request r q = k.request r q := by
  unfold Notes.request
  dsimp only
  congr 1; funext i
  by_cases m : i ∈ q.S (c.setting r 0)
  · refine (if_pos m).trans (Eq.trans ?_ (if_pos m).symm)
    have lt : (q.S (c.setting r 0)).idxOf i < q.nonces.length := by
      have := List.idxOf_lt_length_iff.2 m
      have e : (q.S (c.setting r 0)).length = q.signers.length := by simpa using congrArg List.length R.facts.1
      rw [fit.2.2.2.2.1]; exact e ▸ this
    rw [List.getD_eq_getElem _ _ lt]; exact st.signer _ _ _ (h (List.getElem_mem _))
  · exact (if_neg m).trans (if_neg m).symm
theorem Formed.mono {y S} (h : Formed D k y S) (st : Stable k k') : Formed D k' y S := by
  obtain ⟨q, rid, lane, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨q, rid, lane, h1, h2, h3, h4, h5.mono st, fun _ m => st.strange.subset (h6 m), h7.trans (Notes.request_mono st h2 h1 h6).symm, h8⟩
theorem Formed.unique {y S S'} (h : Formed D k y S) (h' : Formed D k' y S') : S = S' := by
  obtain ⟨q, _, _, h1, -, h3, rfl, -⟩ := h
  obtain ⟨q', _, _, h1', -, h3', rfl, -⟩ := h'
  rw [h3] at h3'
  have e := (List.cons.inj (List.cons.inj (List.cons.inj h3').2).2).1
  rw [(Request.bytes_inj (a := []) (b := []) h1 h1' (by rw [List.append_nil, List.append_nil]; exact e)).1]
theorem Formed.signers {y S} (h : Formed D k y S) : S.toFinset = y.2.req.signers ∧ S.Nodup ∧ S.length = c.T ∧ y.2.req.Rules := by
  obtain ⟨q, _, _, -, h2, -, rfl, -, -, h7, -⟩ := h
  obtain ⟨-, -, f3, -, f5, -⟩ := h2.facts
  rw [h7]; exact ⟨rfl, f5, f3, requestOf_rules h2⟩
theorem Full.mono {y} (h : Full k y) (st : Stable k k') : Full k' y := by
  exact ⟨st.lists.1.subset h.1, fun a ha hc => st.lists.2.1 (h.2 a ha hc)⟩
theorem NameOf.mono {a n S} (h : NameOf D k a n S) (st : Stable k k') : NameOf D k' a n S :=
  let ⟨y, h1, h2, h3⟩ := h; ⟨y, h1.mono st, h2.mono st, h3⟩
/-- One attempt has one name and one order of signers. -/
theorem NameOf.unique {a n n' S S'} (l : Labels D k s T t) (h : NameOf D k a n S) (h' : NameOf D k a n' S') : n = n' ∧ S = S' := by
  obtain ⟨y, h1, h2, h3, rfl, -⟩ := h
  obtain ⟨y', h1', h2', h3', rfl, -⟩ := h'
  obtain ⟨b, hb, hc⟩ := take_honest h2.signers.2.2.2
  obtain rfl := l.once b y y' (h1.2 b hb hc) (h1'.2 b (h3'.symm ▸ h3 ▸ hb) hc) (h3.trans h3'.symm)
  exact ⟨rfl, h2.unique h2'⟩
theorem Notes.attempt_mono (st : Stable k k') {i r n a} (h : k.attempt i r n = some a) : k'.attempt i r n = some a := by
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact Option.bind_eq_some_iff.2 ⟨y, find_prefix st.lists.2.2.1 h1, h2⟩
theorem HeldOk.frame {i r h a d} (H : HeldOk D k s i r h a d) (st : Stable k k') (tk : s.takes <+: s'.takes)
    (e : s'.msg1 a i = s.msg1 a i ∧ s'.e2 a i = s.e2 a i ∧ s'.v3 a i = s.v3 a i) : HeldOk D k' s' i r h a d := by
  obtain ⟨nm, h1, h2⟩ := H.took
  obtain ⟨y, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨⟨Notes.attempt_mono st H.named.1, H.named.2.1, H.named.2.2.mono st⟩, H.mine,
    ⟨nm, Option.map_eq_some_iff.2 ⟨y, find_prefix tk h3, h4⟩, h2⟩, H.pub, by rw [e.1, e.2.1, e.2.2]; exact H.stage⟩
theorem HeldOk.unique {i r h a a' d d'} (H : HeldOk D k s i r h a d) (H' : HeldOk D k' s' i r h a' d') (st : Stable k k') :
    a = a' ∧ d = d' := by
  obtain rfl : a = a' := Option.some.inj ((Notes.attempt_mono st H.named.1).symm.trans H'.named.1)
  exact ⟨rfl, (Prod.mk.inj (Option.some.inj (H.pub.symm.trans H'.pub))).2⟩
/-- The streams that an attempt reads are in the table. -/
theorem HeldOk.cached {i r h a d} (H : HeldOk D k s i r h a d) (l : Labels D k s T t) (hi : i ∉ c.Cs) :
    ∀ b ∈ a.1.req.senders, b ∉ c.Ch → (T (.stream a.1 a.2.1 b i)).isSome := fun b hb hc => by
  obtain ⟨y, h1, h2, h3, -, h5⟩ := H.named.2.2
  have := (l.spoken b y (h1.2 b (h3 ▸ hb) hc)).2.2 a.2.1 (h3 ▸ h5) i (h2.signers.1 ▸ List.mem_toFinset.2 H.mine) hi
  rwa [h3] at this
theorem Joined.frame {e} (h : Joined D k T C e) (st : Stable k k') (le : T.Le T') (lc : C.Le C') : Joined D k' T' C' e := by
  refine ⟨h.rid.mono st, h.dg, fun U i p b hb => List.map_subset _ st.seen (h.links U i p b hb), fun U r p => let ⟨tag, f, e1, e2⟩ := h.coins U r p; ⟨tag, f, e1, le _ _ e2⟩, fun tk u b hb => ?_⟩
  obtain ⟨⟨v, e⟩, v', e'⟩ := And.imp Option.isSome_iff_exists.1 Option.isSome_iff_exists.1 (h.cells tk u b hb)
  rw [lc _ _ _ _ _ _ e, lc _ _ _ _ _ _ e']; exact ⟨rfl, rfl⟩
theorem ProcOk.frame {n e} (h : ProcOk D ω k s T C n e) (r : Reach ω s) (ex : Extends s s') (b : s'.batches[n]? = s.batches[n]?)
    (sp : ∀ g, (n, g) ∈ s'.spent ↔ (n, g) ∈ s.spent) (st : Stable k k') (le : T.Le T') (lc : C.Le C') : ProcOk D ω k' s' T' C' n e := by
  obtain ⟨m, o, h1, h2, h3, ⟨g1, g2, g3, g4⟩, h5, h6, h7, h8⟩ := h
  obtain ⟨y, g5, g6⟩ := Option.map_eq_some_iff.1 g4
  exact ⟨m, o, b ▸ h1, helperKey_stable _ _ _ ex (fun y hy => (r.core.key y hy).counted) h2, h3,
    ⟨g1, g2, g3, Option.map_eq_some_iff.2 ⟨y, find_prefix st.lists.2.2.2.1 g5, g6⟩⟩, h5, fun a => ⟨(h6 a).1, (h6 a).2.frame st le lc⟩,
    ⟨h7.1, fun a b => ex.said.subset (h7.2 a b)⟩, fun g => (h8 g).trans (sp g).symm⟩
theorem Procs.frame (h : Procs D ω k s T C) (r : Reach ω s) (ex : Extends s s') (b : s.batches <+: s'.batches) (sp : s'.spent = s.spent)
    (sd : ∀ a rid V, (a, Said.echo rid V) ∈ s'.said ↔ (a, Said.echo rid V) ∈ s.said) (k1 : k'.procs = k.procs) (k2 : k'.echoes = k.echoes)
    (st : Stable k k') (le : T.Le T') (lc : C.Le C') : Procs D ω k' s' T' C' := by
  refine ⟨fun n e he => ?_, fun a rid V => (sd a rid V).trans (k2 ▸ h.echoes a rid V)⟩
  have ok := h.ok n e (k1 ▸ he)
  refine ok.frame r ex ?_ (fun g => by rw [sp]) st le lc
  obtain ⟨m, o, h1, -⟩ := ok
  obtain ⟨u, hu⟩ := b
  rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
theorem Labels.frame (h : Labels D k s T t) (sd : ∀ a lab, (a, Said.label lab) ∈ s'.said ↔ (a, Said.label lab) ∈ s.said)
    (k1 : k'.labels = k.labels) (k2 : k'.spoken = k.spoken) (st : Stable k k') (le : T.Le T')
    (no : ∀ lab g a j, T' (.stream lab g a j) = T (.stream lab g a j)) (gr : Grows t t') : Labels D k' s' T' t' :=
  ⟨k1 ▸ h.nodup, fun y hy => let ⟨⟨S, f⟩, r⟩ := h.formed y (k1 ▸ hy); ⟨⟨S, f.mono st⟩, gr.read.subset r⟩,
    fun a y hy => let ⟨e1, e2, e3⟩ := h.spoken a y (k2 ▸ hy); ⟨k1 ▸ e1, (sd _ _).2 e2, fun g hg j hj hc => le.isSome (e3 g hg j hj hc)⟩,
    k2 ▸ h.once, fun a lab hl => k2 ▸ h.said a lab ((sd _ _).1 hl), fun lab g a j e => k2 ▸ h.streams lab g a j (no lab g a j ▸ e)⟩
theorem HolderOk.frame {i r z} (h : HolderOk D ω k s i r z) (rc : Reach ω s) (ex : Extends s s') (st : Stable k k')
    (nn : ∀ b ∈ z.live, ∀ m, (b, i, r, m) ∈ k.given → s.nonces[m]? = some (i, true) → s'.nonces[m]? = some (i, true))
    (e : ∀ h ∈ z.held, ∀ a, k.attempt i r h.1 = some a → s'.msg1 a i = s.msg1 a i ∧ s'.e2 a i = s.e2 a i ∧ s'.v3 a i = s.v3 a i) :
    HolderOk D ω k' s' i r z := by
  obtain ⟨hi, h1, ⟨h2, h2'⟩, h3, h4⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨hi, by rw [Links.holderKey_stable rc.core ex hv]; rfl, ⟨h2, fun b hb => ?_⟩, fun u hu => ?_, h4⟩
  · obtain ⟨m, e1, e2⟩ := h2' b hb; exact ⟨m, st.lists.2.2.2.2.subset e1, nn b hb m e1 e2⟩
  · obtain ⟨a, d, H⟩ := h3 u hu; exact ⟨a, d, H.frame st ex.takes (e u hu a H.named.1)⟩
theorem Signers.frame (h : Signers D ω k s) (rc : Reach ω s) (ex : Extends s s') (st : Stable k k') (k2 : k'.signers = k.signers)
    (k3 : k'.stored = k.stored) (k4 : k'.taken = k.taken) (ac : s'.accepted = s.accepted) (nn : s'.nonces = s.nonces) (tk : s'.takes = s.takes)
    (e : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3) : Signers D ω k' s' :=
  ⟨fun i r z hz => (h.ok i r z (k2 ▸ hz)).frame rc ex st (fun _ _ _ _ e => nn ▸ e) fun _ _ _ _ => by simp [e], fun i r => by rw [k3, ac]; exact h.stored i r,
    fun i r l lab m => let ⟨y, h1, h2⟩ := h.taken i r l lab (k4 ▸ m); ⟨y, h1.mono st, tk ▸ h2⟩, fun i lab nm m => k4 ▸ h.takes i lab nm (tk ▸ m)⟩
/-- The crate's signer stays good if its attempts were the model's before. -/
theorem SignerOk.frame {i r z share pk y} (h : SignerOk D ω k s T i r z share pk y) (l : Labels D k s T t) (hi : i ∉ c.Cs) (le : T.Le T')
    (st : Stable k k') (old : ∀ u ∈ z.held, ∃ a d, HeldOk D k s i r u a d) : SignerOk D ω k' s' T' i r z share pk y := by
  obtain ⟨p, sp, h1, h2, h3, h4, h5⟩ := h
  refine ⟨p, sp, h1, h2, h3, h4, forall₂_imp_mem h5 fun u b hb ⟨e1, e2, e3, e4⟩ => ⟨e1, e2, e3, fun a d H => ?_⟩⟩
  obtain ⟨a₀, d₀, H₀⟩ := old b hb
  obtain ⟨rfl, rfl⟩ := H₀.unique H st
  have : ∀ nm, shareAt T' a₀ i nm = shareAt T a₀ i nm := fun nm => by
    unfold shareAt
    congr 1; funext v
    split_ifs with h1 h2
    · rfl
    · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (H₀.cached l hi v h1 h2); rw [le _ _ e, e]
    · rfl
  rw [this]; exact e4 _ _ H₀
/-- The crate's parties other than helper `n` and signer `p` stay good. -/
theorem Parties.frame (h : Parties D ω k s T x) (g : Good D ω k s T C t) (ex : Extends s s') (st : Stable k k') (le : T.Le T')
    (n : Option ℕ) (p : Option (Fin c.N × Run c.p))
    (k1 : ∀ m, some m ≠ n → k'.procs m = k.procs m ∧ x'.procs m = x.procs m ∧ ((k.procs m).isSome → s'.batches[m]? = s.batches[m]?))
    (k2 : ∀ i r, some (i, r) ≠ p → k'.signers i r = k.signers i r ∧ x'.signers i r = x.signers i r)
    (new1 : ∀ m ∈ n, (∀ e ∈ k'.procs m, ∀ mm o, s'.batches[m]? = some mm → helperKey GyreHelped.expand slots ω s' e.j e.r = some o →
      ∃ y, x'.procs m = some y ∧ NodeOk D ω e mm o y) ∧ (k'.procs m = none → x'.procs m = none))
    (new2 : ∀ q ∈ p, (∀ z ∈ k'.signers q.1 q.2, ∀ share pk, holderKey GyreHelped.expand slots ω s' q.1 q.2 = some (share, pk) →
      ∃ y, x'.signers q.1 q.2 = some y ∧ SignerOk D ω k' s' T' q.1 q.2 z share pk y) ∧ (k'.signers q.1 q.2 = none → x'.signers q.1 q.2 = none)) :
    Parties D ω k' s' T' x' := by
  refine ⟨fun m e he mm o h1 h2 => ?_, fun m he => ?_, fun i r z hz share pk hk => ?_, fun i r hz => ?_⟩
  · by_cases c : some m = n
    · exact (new1 m c.symm).1 e he mm o h1 h2
    obtain ⟨e1, e2, e3⟩ := k1 m c
    rw [e1] at he
    obtain ⟨m₀, o₀, g1, g2, -⟩ := g.procs.ok m e he
    obtain rfl : o₀ = o := Option.some.inj ((helperKey_stable _ _ _ ex (fun y hy => (g.reach.core.key y hy).counted) g2).symm.trans h2)
    rw [e2]; exact h.procs m e he mm o₀ (e3 (by rw [he]; rfl) ▸ h1) g2
  · by_cases c : some m = n
    · exact (new1 m c.symm).2 he
    · rw [(k1 m c).2.1]; exact h.noProc m ((k1 m c).1 ▸ he)
  · by_cases c : some (i, r) = p
    · exact (new2 (i, r) c.symm).1 z hz share pk hk
    obtain ⟨e1, e2⟩ := k2 i r c
    rw [e1] at hz
    obtain ⟨hi, g1, -, g3, -⟩ := g.signers.ok i r z hz
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 g1
    obtain rfl : v = (share, pk) := Option.some.inj ((Links.holderKey_stable g.reach.core ex hv).symm.trans hk)
    obtain ⟨y, y1, y2⟩ := h.signers i r z hz share pk hv
    exact ⟨y, e2 ▸ y1, y2.frame g.labels hi le st g3⟩
  · by_cases c : some (i, r) = p
    · exact (new2 (i, r) c.symm).2 hz
    · rw [(k2 i r c).2]; exact h.noSigner i r ((k2 i r c).1 ▸ hz)
theorem Logs.frame {st st' : State c} (h : Logs D k s st) (sb : Stable k k') (tk : s'.takes = s.takes) (m : s'.msg1 = s.msg1)
    (l1 : st.taken ⊆ st'.taken) (l2 : st.answered ⊆ st'.answered) : Logs D k' s' st' := by
  refine ⟨fun i a nm d h1 h2 h3 => ?_, fun a j msg e => ?_⟩
  · obtain ⟨n, S, g1, g2⟩ := h.taken i a nm d (by rwa [State.took, tk] at h1) h2 h3; exact ⟨n, S, g1.mono sb, l1 g2⟩
  · obtain ⟨n, S, g1, g2⟩ := h.answered a j msg (m ▸ e); exact ⟨n, S, g1.mono sb, l2 g2⟩
theorem CoinsOk.frame (h : CoinsOk D k T) (st : Stable k k') (le : T.Le T') (no : ∀ y tag, T' (.coin (.inl y, tag)) = T (.coin (.inl y, tag))) :
    CoinsOk D k' T' := fun ρ V tag v e => by
  obtain ⟨rid, h1, h2, h3⟩ := h ρ V tag v (no (ρ, V) tag ▸ e)
  have p : priorCoin T' ρ V = priorCoin T ρ V := no _ _
  have q : coinPoint D T' ρ rid V tag = coinPoint D T ρ rid V tag := by cases tag <;> simp only [coinPoint, p]
  exact ⟨rid, h1.mono st, p ▸ h2, q ▸ h3⟩
theorem CellsOk.frame (h : CellsOk D k C) (st : Stable k k') : CellsOk D k' C :=
  fun ρ tk u a b v e => let ⟨rid, h1, h2⟩ := h ρ tk u a b v e; ⟨rid, h1.mono st, h2⟩
theorem MasksOk.frame (h : MasksOk D k T) (st : Stable k k') (no : ∀ lab g a j, T' (.stream lab g a j) = T (.stream lab g a j)) :
    MasksOk D k' T' := fun lab g a j v e =>
  let ⟨y, S, h1, h2, h3, h4, h5⟩ := h lab g a j v (no lab g a j ▸ e); ⟨y, S, st.lists.2.1 h1, h2, h3, h4.mono st, h5⟩
theorem PadsOk.frame (h : PadsOk D k T) (st : Stable k k') (no : (∀ y, T' (.pad1 y) = T (.pad1 y)) ∧ (∀ y, T' (.pad2 y) = T (.pad2 y)) ∧
    (∀ y, T' (.pad3 y) = T (.pad3 y)) ∧ ∀ y, T' (.g y) = T (.g y)) : PadsOk D k' T' :=
  ⟨fun a msg w e => let ⟨n, S, h1, h2⟩ := h.one a msg w (no.1 _ ▸ e); ⟨n, S, h1.mono st, h2⟩,
    fun a msg b w e => let ⟨n, S, h1, h2⟩ := h.two a msg b w (no.2.1 _ ▸ e); ⟨n, S, h1.mono st, h2⟩,
    fun y w e => let ⟨n, S, h1, h2⟩ := h.three y w (no.2.2.1 _ ▸ e); ⟨n, S, h1.mono st, h2⟩,
    fun y v e => let ⟨n, S, h1, h2⟩ := h.lock y v (no.2.2.2 _ ▸ e); ⟨n, S, h1.mono st, h2⟩⟩
/-- Keys read the part of key generation alone. -/
theorem KeyPart.helperKey {s₀} (h : KeyPart s₀ s) (j r) :
    helperKey GyreHelped.expand slots ω s₀ j r = helperKey GyreHelped.expand slots (tableOf ω C) s j r := by
  rw [← (keyAgree_base (C := C) r).helperKey_eq GyreHelped.expand slots s j, Engine.helperKey, Engine.helperKey, State.keyProc, State.keyProc, h.same.1]
theorem KeyPart.holderKey {s₀} (h : KeyPart s₀ s) (i r) :
    holderKey GyreHelped.expand slots ω s₀ i r = holderKey GyreHelped.expand slots (tableOf ω C) s i r := by
  rw [← (keyAgree_base (C := C) r).holderKey_eq GyreHelped.expand slots s i]
  unfold Engine.holderKey Engine.helperKey State.keyProc
  rw [h.same.1, h.same.2.2]
theorem tableOf_key (r i) : (tableOf ω C).key r i = ω.key r i := rfl

/-! ## The reduction's reads -/
variable {w : Where c} {B B' : Back c}
theorem go_look {z : Point} {v} (h : Go D.u τ (serveT (serve ω w) (look z) B) t (v, B') t') : v = D.g z ∧ B' = B ∧ Grows t t' := by
  obtain ⟨e, g⟩ := serves_own.1 h
  refine ⟨?_, e, steady_grows.own _ _ _ _ g⟩
  cases z with
  | dig z => exact (go_use.1 g).1
  | mac z => exact (go_use.1 g).1
  | val z =>
    obtain ⟨a, _, g1, g2⟩ := go_bind.1 g
    obtain ⟨b, g3, rfl⟩ := go_map.1 g2
    rw [(go_use.1 g1).1, (go_use.1 g3).1]; rfl
theorem go_keep {r} {z : Point} {v} (h : Go D.u τ (serveT (serve ω w) (keep r z) B) t (v, B') t') :
    v = D.u (.hid r z) ∧ B' = B ∧ t' = t.used D.u (.hid r z) :=
  let ⟨e, g⟩ := serves_own.1 h; ⟨(go_use.1 g).1, e, (go_use.1 g).2⟩
theorem go_fetch {r l v} (h : Go D.u τ (serveT (serve ω w) (fetch r l) B) t (v, B') t') : v = D.fetched r l ∧ B' = B ∧ Grows t t' := by
  induction l generalizing B t v with
  | nil => obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 h; exact ⟨rfl, rfl, .refl _⟩
  | cons x l ih =>
    obtain ⟨z, own⟩ := x
    obtain ⟨a, B₁, t₁, g1, g2⟩ := serves_bind.1 h
    obtain ⟨b, g3, rfl⟩ := serves_map.1 g2
    obtain ⟨rfl, rfl, gr⟩ := ih g3
    cases own
    · obtain ⟨rfl, rfl, gr'⟩ := go_look g1; exact ⟨rfl, rfl, gr'.trans gr⟩
    · obtain ⟨rfl, rfl, rfl⟩ := go_keep g1; exact ⟨rfl, rfl, (grows_used _).trans gr⟩
theorem go_hashed {z v} (h : Go D.u τ (serveT (serve ω w) (hashed k z) B) t (v, B') t') :
    v = (D.u (.dig z), { k with seen := (z, D.u (.dig z)) :: k.seen }) ∧ B' = B ∧ t' = t.used D.u (.dig z) := by
  obtain ⟨a, B₁, t₁, g1, g2⟩ := serves_bind.1 h
  obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 g2
  obtain ⟨e, g⟩ := serves_own.1 g1
  obtain ⟨rfl, rfl⟩ := go_use.1 g
  exact ⟨rfl, e, rfl⟩
theorem go_play {mv v} : Go D.u τ (serveT (serve ω w) (play mv) B) t (v, B') t' ↔ Go D.u τ (back ω w mv B) t (v, B') t' := serves_play
theorem go_moves {p : Moves c α} {v} : Go D.u τ (serveT (serve ω w) (moves p) B) t (v, B') t' ↔ Go D.u τ (serveT (back ω w) p B) t (v, B') t' := by rw [serve_moves]
theorem fetched_hit {r l z own} (h : (z, own) ∈ l) (one : ∀ o, (z, o) ∈ l → o = own) :
    D.fetched r l z = if own then D.u (.hid r z) else D.g z := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨z', own'⟩ := x
    by_cases e : z = z'
    · subst e; rw [Lot.fetched, update_self, one own' List.mem_cons_self]
    · rw [Lot.fetched, update_of_ne e]
      exact ih ((List.mem_cons.1 h).resolve_left fun t => e (congrArg Prod.fst t)) fun o m => one o (List.mem_cons_of_mem _ m)
theorem fetched_miss {r l z} (h : ∀ o, (z, o) ∉ l) : D.fetched r l z = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨z', own'⟩ := x
    rw [Lot.fetched, update_of_ne fun e : z = z' => h own' (by rw [e]; exact List.mem_cons_self)]
    exact ih fun o m => h o (List.mem_cons_of_mem _ m)
/-- The parts of one request. -/
theorem go_step {q v} (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') : ∃ t₁ t₂, Go D.u τ (probes D.zero k q) t () t₁ ∧
    Go D.u τ (served ω D.zero k q B) t₁ ((v, k'), B') t₂ ∧ Grows t₂ t' ∧ t'.read = t₂.read ∧
    t'.named = t₂.named ++ k'.strange.drop k.strange.length ∧ (¬ t'.bad → k'.strange.length < 2 ^ 511) := by
  obtain ⟨_, t₁, g1, g⟩ := go_bind.1 h
  obtain ⟨⟨⟨v₁, k₁⟩, B₁⟩, t₂, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
  obtain ⟨_, t₄, g4, g⟩ := go_bind.1 g
  obtain ⟨e, rfl⟩ := go_pure.1 g
  cases e
  obtain rfl := go_note.1 g3
  obtain rfl := go_flag.1 g4
  exact ⟨t₁, t₂, g1, g2, ⟨List.suffix_rfl, List.suffix_rfl, List.prefix_append _ _, .inl, id⟩, rfl, rfl, fun nb => not_le.1 fun t => nb (.inr t)⟩
end Refine.GyreHelpedBatch.Play.Hashed
