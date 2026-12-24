import Refine.GyreHelpedBatch.Proof.Play.Under
import Refine.GyreHelpedBatch.Proof.EngineTop
import Refine.GyreHelped.Proof.GameEnd
import GyreHelped.Links.Proof.Follow.FactsSame
/-! # The invariant between the book, the record, the table and the crate's parties -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable (ω : Table c.p lock) (T : Tab c) (k : Book c) (s : Rec c) (x : Code c)
/-- The oracles of helper `n` apart from coins and MACs. -/
def base (n : ℕ) (e : Entry c) : Oracles := (dealt key ω e).foldl setValues
  (setDigest O (label "nonce", [ofFn (key e.r (.inl e.j) (.inl e.j)), le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2])
    (nonceAt n e.given.2))
/-- The helper's key in the crate's form. -/
def helperOf (j : Fin c.M) (r : Run c.p) (o : KeyOut c.p lock slots) : HelperKey (c.setting r (o.rho, o.t)) :=
  ⟨j, fun i e => slots.elt (o.levels c.l i e), fun i => ofFn (key r (.inl j) (.inr i)), fun a => ofFn (key r (.inl j) (.inl a))⟩
/-- The dealings in a view. -/
def dealsOf {κ : ℕ} (V : List (Engine.Input κ)) : ℕ := V.countP fun i => decide (i = .dealt)
/-- The model's process holds what the entry holds. -/
structure Live (e : Entry c) (m : Proc c.p c.k) : Prop where
  nonces : m.nonces = some e.ns
  view : m.view = e.y.view
  counts : m.counts = e.y.counts
  got : m.got = e.y.got.map fun v => Sum.elim v fun _ => []
  dealt : m.dealNamed = (List.range e.y.counts.length).map (e.named O key · true)
  taken : m.takeNamed = (List.range e.y.got.length).map (e.named O key · false)
  going : m.halted = false
  deals : e.y.counts.length = dealsOf e.y.view
  own : ∀ v f, m.signAt GyreHelped.expand ω m.view = .list v f → e.own = v.map (·.1)
/-- What a batch leaves, as the sender reads it. -/
abbrev Left (r : Run c.p) (B : ℕ) (y : Batch) (o : Fin B → Circuit.Out c.k Fq) : Prop :=
  List.Forall₂ (GivesOut (ofFn (dig r))) y.parts.val (ofFn o)
/-- The crate's helper, and its sender once it is made. -/
structure NodeOk (n : ℕ) (e : Entry c) (m : Proc c.p c.k) (o : KeyOut c.p lock slots) (y : Node) : Prop where
  pub : IsPublic y.pub (c.setting e.r (o.rho, o.t))
  sk : IsHelperKey y.sk (helperOf key e.j e.r o)
  geo : IsGeometry y.geo c.g
  inv : Inv (base O key ω n e) (e.part key (GyreHelped.expand o.rho)) (@program (calls O)) (Left e.r e.t) y.helper e.y
  fresh : y.sender = none → e.spent = []
  sender : ∀ z ∈ y.sender, e.y.stage = .passed ∧ ∃ outs : Fin e.t → Circuit.Out c.k Fq, HEq (m.signAt GyreHelped.expand ω m.view)
    (Plan.pass outs : Plan c.k Fq _) ∧ IsSender z (P := c.setting e.r (o.rho, o.t))
      ⟨helperOf key e.j e.r o, e.y.rid, ofFn fun g => (readyOf (outs g), decide (g.val ∈ e.spent)), ofFn (dig e.r)⟩
/-- Entry `n` of the book, the model's process `n` and the crate's helper `n`. -/
def ProcOk (n : ℕ) (e : Entry c) : Prop := ∃ m o, s.batches[n]? = some m ∧ helperKey GyreHelped.expand slots ω s e.j e.r = some o ∧
  (m.party = .inl e.j ∧ m.run = e.r ∧ m.task = e.t ∧ m.pk = (o.rho, o.t)) ∧
  (e.y.stage = .start ∨ e.y.stage = .nonces → m = .start (.inl e.j) e.r e.t (o.rho, o.t) ∧ e.y = { Helper.new c.g with stage := e.y.stage } ∧
    n < 2 ^ 255) ∧
  (e.y.stage = .running ∨ e.y.stage = .passed → Live O key ω e m) ∧
  ((e.y.stage = .passed → (m.signAt GyreHelped.expand ω m.view).Passed) ∧ (e.y.stage = .running →
    (∃ f, m.signAt GyreHelped.expand ω m.view = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ s.said)) ∧
  (∀ g, g ∈ e.spent ↔ (n, g) ∈ s.spent) ∧ ∀ y ∈ x.procs n, NodeOk O key ω n e m o y
structure Procs : Prop where
  ok : ∀ n, ∀ e ∈ k.procs n, ProcOk O key ω s x n e
  none : ∀ n, k.procs n = none → x.procs n = none
  echoes : ∀ a rid V, (a, Said.echo rid V) ∈ s.said ↔ (a, rid, V) ∈ k.echoes

/-- A hand-off's bytes name its label. -/
def Formed (y : Spoken c) : Prop := ∃ (q : GyreHelped.Request) (rid : Bytes) (lane : Fin q.groups.length → Fin c.k → Lane),
  q.Fits ∧ q.Rules (c.setting y.2.rid.run 0) ∧ y.1 = [ofFn (dig y.2.rid.run), rid, q.bytes, shownBytes lane] ∧
  y.2.req = requestOf y.2.rid.run q ∧ y.2.pub = ofFn fun p l => ((lane p l).1, (lane p l).d)
structure Labels : Prop where
  nodup : k.labels.Nodup ∧ k.labels.length ≤ 2 ^ 32
  formed : ∀ y ∈ k.labels, Formed y
  spoken : ∀ a y, (a, y) ∈ k.spoken → y ∈ k.labels ∧ (a, Said.label y.2) ∈ s.said ∧
    ∀ g ∈ y.2.req.groups, ∀ j ∈ y.2.req.signers, j ∉ c.Cs → (T (.stream y.2 g a j)).isSome
  said : ∀ a lab, (a, Said.label lab) ∈ s.said → lab.pub ≠ []

/-- The streams from corrupt senders that a take under label number `l` names. -/
def namedAt (i : Fin c.N) (r : Run c.p) (S : List (Fin c.N)) (l : Dig) : ℕ → Fin c.M → Layer.Share lock c.N := fun g a =>
  Share.of S (GyreHelped.masks O (ofFn (key r (.inr i) (.inl a))) a i l g)
/-- The model's share of an attempt, on the table. -/
def shareAt (a : Engine.Name c.p) (i : Fin c.N) (named : ℕ → Fin c.M → Layer.Share lock c.N) : Layer.Share lock c.N :=
  Deal.handoffHeld a.1.req.senders (fun b => if b ∈ a.1.req.senders then
    (if b ∈ c.Ch then named a.2.1 b else (T (.stream a.1 a.2.1 b i)).getD 0) else 0) a.2.2
/-- An attempt of the book is the model's attempt `a` with the public value `d`, in the same stage. -/
structure HeldOk (i : Fin c.N) (r : Run c.p) (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) (a : Engine.Name c.p)
    (d : Vec 6 Fq) : Prop where
  named : k.attempt h.1 = some a ∧ a.1.rid.run = r
  signers : h.2.1.toFinset = a.1.req.signers ∧ i ∈ h.2.1
  took : s.took a i = some (namedAt O key i r h.2.1 h.1.1)
  pub : a.pub = some (false, d)
  stage : s.msg1 a i = h.2.2.msg ∧ s.e2 a i = h.2.2.reply ∧ s.v3 a i = none
  cached : ∀ b ∈ a.1.req.senders, b ∉ c.Ch → (T (.stream a.1 a.2.1 b i)).isSome
/-- The crate's signer, through the specification's. -/
def SignerOk (i : Fin c.N) (r : Run c.p) (z : Holder c) (share : Layer.KeyShare lock c.N) (pk : Rho × Vec 6 Fq)
    (y : gyre_helped.key.Public × sign.Signer) : Prop := IsPublic y.1 (c.setting r pk) ∧ ∃ sp : Signer (c.setting r pk), IsSigner O y.2 sp ∧
  (sp.key.me = i ∧ sp.key.share = share ∧ sp.key.K = ω.key r i ∧ sp.key.holder = (fun a => ofFn (key r (.inr i) (.inr a))) ∧
    sp.key.helper = fun a => ofFn (key r (.inr i) (.inl a))) ∧ sp.nonces = z.live ∧ sp.issued = z.issued ∧
  List.Forall₂ (fun u h => u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk O key T k s i r h a d →
    u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt O key i r h.2.1 h.1.1))) sp.held z.held
def HolderOk (i : Fin c.N) (r : Run c.p) (z : Holder c) : Prop := i ∉ c.Cs ∧ ∃ share pk,
  holderKey GyreHelped.expand slots ω s i r = some (share, pk) ∧
  (z.live.Nodup ∧ ∀ b ∈ z.live, ∃ m, b = ofFn (dig m) ∧ s.nonces[m]? = some (i, true)) ∧
  (∀ h ∈ z.held, ∃ a d, HeldOk O key T k s i r h a d) ∧ (z.held.map fun h => k.attempt h.1).Nodup ∧
  ∀ y ∈ x.signers i r, SignerOk O key ω T k s i r z share pk y
structure Signers : Prop where
  ok : ∀ i r, ∀ z ∈ k.signers i r, HolderOk O key ω T k s x i r z
  none : ∀ i r, k.signers i r = none → x.signers i r = none
  apart : ∀ i r r', ∀ z ∈ k.signers i r, ∀ z' ∈ k.signers i r', r ≠ r' → ∀ b ∈ z.live, b ∉ z'.live
  stored : ∀ i r, (i, r) ∈ k.stored → (holderKey GyreHelped.expand slots ω s i r).isSome
structure Good : Prop where
  reach : Reach ω s
  procs : Procs O key ω k s x
  labels : Labels T k s
  signers : Signers O key ω T k s x

/-- After the moves of a request: no call follows, or the ideal values are in the table, the call returns, and its reply is the
book's. -/
def Follows' (g : F11) (a : Ask c) (v : a.Reply) (h : Hint c) (k' : Book c) (s' : Rec c) : Prop :=
  (h = .skip ∧ Good O key ω T k' s' x) ∨ (h ≠ .skip ∧ ∃ O', Has T (ideal O key ω g a.signer h) O' ∧
    ∃ v' x', @act c key (calls O') ω s' h a x = ok (v', x') ∧ (∀ u ∈ v', u = v) ∧ Good O key ω T k' s' x')
/-- The step for one request. -/
def Step (a : Ask c) : Prop := ∀ ω T k s x g v h k' s', Good O key ω T k s x → Did g ω T (shim O key a k) s (v, h, k') s' →
  Follows' O key ω T x g a v h k' s'

variable {O key ω T k s x} {T' : Tab c} {k' : Book c} {s' : Rec c} {x' : Code c}
/-! ## Frames -/
theorem Good.empty : Good O key ω T .empty .empty ⟨fun _ => none, fun _ _ => none⟩ :=
  ⟨.refl, ⟨fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ _ => (by simp [State.empty, Book.empty])⟩,
    ⟨(by simp [Book.empty]), fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
    ⟨fun _ _ _ h => (by cases h), fun _ _ _ => rfl, fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩⟩
theorem Tab.Le.isSome (le : T.Le T') {y} (h : (T y).isSome) : (T' y).isSome := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h; rw [le _ _ e]; rfl
theorem HeldOk.mono {i r h a d} (H : HeldOk O key T k s i r h a d) (le : T.Le T') : HeldOk O key T' k s i r h a d :=
  { H with cached := fun b hb hc => le.isSome (H.cached b hb hc) }
theorem HeldOk.share {i r h a d} (H : HeldOk O key T k s i r h a d) (le : T.Le T') (nm) : shareAt T' a i nm = shareAt T a i nm := by
  unfold shareAt
  congr 1; funext b
  split_ifs with h1 h2
  · rfl
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (H.cached b h1 h2); rw [le _ _ e, e]
  · rfl
theorem Book.attempt_mono (k1 : k.labels <+: k'.labels) {n a} (h : k.attempt n = some a) : k'.attempt n = some a := by
  obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu⟩ := k1
  exact Option.bind_eq_some_iff.2 ⟨e, by rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1], h2⟩
/-- An entry stays good while its process, its spent groups and its node stay. -/
theorem ProcOk.frame {n e} (h : ProcOk O key ω s x n e) (r : Reach ω s) (ex : Extends s s') (b : s'.batches[n]? = s.batches[n]?)
    (sp : ∀ g, (n, g) ∈ s'.spent ↔ (n, g) ∈ s.spent) (cx : x'.procs n = x.procs n) : ProcOk O key ω s' x' n e := by
  obtain ⟨m, o, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨m, o, b ▸ h1, helperKey_stable _ _ _ ex (fun y hy => (r.core.key y hy).counted) h2, h3, h4, h5,
    ⟨h6.1, fun a b => ex.said.subset (h6.2 a b)⟩,
    fun g => (h7 g).trans (sp g).symm, cx ▸ h8⟩
theorem Procs.frame (h : Procs O key ω k s x) (r : Reach ω s) (ex : Extends s s') (b : s.batches <+: s'.batches) (sp : s'.spent = s.spent)
    (sd : ∀ a rid V, (a, Said.echo rid V) ∈ s'.said ↔ (a, Said.echo rid V) ∈ s.said) (k1 : k'.procs = k.procs) (k2 : k'.echoes = k.echoes)
    (cx : x'.procs = x.procs) : Procs O key ω k' s' x' := by
  refine ⟨fun n e he => ?_, fun n hn => cx ▸ h.none n (k1 ▸ hn), fun a rid V => (sd a rid V).trans (k2 ▸ h.echoes a rid V)⟩
  have ok := h.ok n e (k1 ▸ he)
  refine ok.frame r ex ?_ (fun g => by rw [sp]) (by rw [cx])
  obtain ⟨m, o, h1, -⟩ := ok
  obtain ⟨u, hu⟩ := b
  rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
theorem Labels.frame (h : Labels T k s) (sd : ∀ a lab, (a, Said.label lab) ∈ s'.said ↔ (a, Said.label lab) ∈ s.said)
    (k1 : k'.labels = k.labels) (k2 : k'.spoken = k.spoken) : Labels T k' s' :=
  ⟨k1 ▸ h.nodup, k1 ▸ h.formed, fun a y hy => let ⟨e1, e2, e3⟩ := h.spoken a y (k2 ▸ hy); ⟨k1 ▸ e1, (sd _ _).2 e2, e3⟩,
    fun a lab hl => h.said a lab ((sd _ _).1 hl)⟩
theorem HeldOk.frame {i r h a d} (H : HeldOk O key T k s i r h a d) (k1 : k.labels <+: k'.labels) (tk : s.takes <+: s'.takes)
    (st : s'.msg1 a i = s.msg1 a i ∧ s'.e2 a i = s.e2 a i ∧ s'.v3 a i = s.v3 a i) : HeldOk O key T k' s' i r h a d := by
  refine ⟨⟨Book.attempt_mono k1 H.named.1, H.named.2⟩, H.signers, ?_, H.pub, by rw [st.1, st.2.1, st.2.2]; exact H.stage, H.cached⟩
  obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.1 H.took
  exact Option.map_eq_some_iff.2 ⟨y, find_prefix tk h1, h2⟩
theorem HeldOk.unique {i r h a d a' d'} (H : HeldOk O key T k s i r h a d) (H' : HeldOk O key T' k' s' i r h a' d')
    (k1 : k.labels <+: k'.labels) : a = a' ∧ d = d' := by
  obtain rfl : a = a' := Option.some.inj ((Book.attempt_mono k1 H.named.1).symm.trans H'.named.1)
  exact ⟨rfl, (Prod.mk.inj (Option.some.inj (H.pub.symm.trans H'.pub))).2⟩
theorem forall₂_imp_mem {α β : Type} {R R' : α → β → Prop} {u v} (h : List.Forall₂ R u v) (f : ∀ a, ∀ b ∈ v, R a b → R' a b) :
    List.Forall₂ R' u v := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ _ List.mem_cons_self r) (ih fun a b hb => f a b (List.mem_cons_of_mem _ hb))
/-- The crate's signer stays good if its attempts were the model's before. -/
theorem SignerOk.frame {i r z share pk y} (h : SignerOk O key ω T k s i r z share pk y) (le : T.Le T') (k1 : k.labels <+: k'.labels)
    (old : ∀ u ∈ z.held, ∃ a d, HeldOk O key T k s i r u a d) : SignerOk O key ω T' k' s' i r z share pk y := by
  obtain ⟨p, sp, h1, h2, h3, h4, h5⟩ := h
  refine ⟨p, sp, h1, h2, h3, h4, forall₂_imp_mem h5 fun u b hb ⟨e1, e2, e3, e4⟩ => ⟨e1, e2, e3, fun a d H => ?_⟩⟩
  obtain ⟨a₀, d₀, H₀⟩ := old b hb
  obtain ⟨rfl, rfl⟩ := H₀.unique H k1
  rw [H₀.share le]; exact e4 _ _ H₀
theorem Good.mono (h : Good O key ω T k s x) (le : T.Le T') : Good O key ω T' k s x := by
  refine ⟨h.reach, h.procs, ⟨h.labels.nodup, h.labels.formed, fun a y hy => ?_, h.labels.said⟩,
    ⟨fun i r z hz => ?_, h.signers.none, h.signers.apart, h.signers.stored⟩⟩
  · obtain ⟨e1, e2, e3⟩ := h.labels.spoken a y hy
    exact ⟨e1, e2, fun g hg j hj hc => le.isSome (e3 g hg j hj hc)⟩
  · obtain ⟨hi, share, pk, h1, h2, h3, h4, h5⟩ := h.signers.ok i r z hz
    exact ⟨hi, share, pk, h1, h2, fun u hu => let ⟨a, d, H⟩ := h3 u hu; ⟨a, d, H.mono le⟩, h4,
      fun y hy => (h5 y hy).frame le List.prefix_rfl h3⟩
/-- A signer stays good while its live nonces stay live and the records of its attempts stay. -/
theorem HolderOk.frame {i r z} (h : HolderOk O key ω T k s x i r z) (rc : Reach ω s) (ex : Extends s s') (k1 : k.labels <+: k'.labels)
    (nn : ∀ m, ofFn (dig m) ∈ z.live → s.nonces[m]? = some (i, true) → s'.nonces[m]? = some (i, true))
    (st : ∀ u ∈ z.held, ∀ a ∈ k.attempt u.1, s'.msg1 a i = s.msg1 a i ∧ s'.e2 a i = s.e2 a i ∧ s'.v3 a i = s.v3 a i)
    (cx : x'.signers i r = x.signers i r) : HolderOk O key ω T k' s' x' i r z := by
  obtain ⟨hi, share, pk, h1, ⟨h2, h2'⟩, h3, h4, h5⟩ := h
  refine ⟨hi, share, pk, Links.holderKey_stable rc.core ex h1, ⟨h2, fun b hb => ?_⟩, fun u hu => ?_, ?_,
    fun y hy => (h5 y (cx ▸ hy)).frame (fun _ _ e => e) k1 h3⟩
  · obtain ⟨m, rfl, e⟩ := h2' b hb; exact ⟨m, rfl, nn m hb e⟩
  · obtain ⟨a, d, H⟩ := h3 u hu; exact ⟨a, d, H.frame k1 ex.takes (st u hu a H.named.1)⟩
  · rw [List.map_congr_left fun u hu => ?_]; exact h4
    obtain ⟨a, d, H⟩ := h3 u hu
    rw [Book.attempt_mono k1 H.named.1, H.named.1]
theorem Signers.frame (h : Signers O key ω T k s x) (rc : Reach ω s) (ex : Extends s s') (k1 : k.labels <+: k'.labels)
    (k2 : k'.signers = k.signers) (k3 : k'.stored = k.stored) (nn : s'.nonces = s.nonces)
    (st : s'.msg1 = s.msg1 ∧ s'.e2 = s.e2 ∧ s'.v3 = s.v3) (cx : x'.signers = x.signers) : Signers O key ω T k' s' x' := by
  refine ⟨fun i r z hz => (h.ok i r z (k2 ▸ hz)).frame rc ex k1 (fun m _ e => nn ▸ e) (fun _ _ _ _ => by simp [st]) (by rw [cx]),
    fun i r e => cx ▸ h.none i r (k2 ▸ e), k2 ▸ h.apart, fun i r e => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.stored i r (k3 ▸ e))
  rw [Links.holderKey_stable rc.core ex hv]; rfl
/-- The calls of the game compute their oracles. -/
theorem draws_calls [Wide] (O : Oracles) : Draws (calls O) O := by
  refine ⟨plays_ext O, fun l p _ => (WP.spec_ok _).2 ⟨fun n i => O.values (bytes l.val) (parts p.val) (i + n), rfl, fun n => ?_⟩⟩
  refine (WP.spec_ok _).2 ⟨?_, funext fun i => by simp only [Nat.add_right_comm, Nat.add_assoc]⟩
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))]
  simp only [Nat.zero_add]
end Refine.GyreHelpedBatch.Play
