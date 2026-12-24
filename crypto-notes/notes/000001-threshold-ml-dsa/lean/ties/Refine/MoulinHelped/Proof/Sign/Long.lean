import Refine.MoulinHelped.Proof.Sign.Online
import Refine.MoulinHelped.Statement.Online
open Common MoulinHelped moulin_helped
/-! # The batch after the deposit, and its long phases -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {Gd : ℕ → deposit.Guard → Prop} {H : Here G} {keep : OutputShares} {p : ReadyBatch}
  {b : deposit.Ready}

/-- The batch is ready, and holds either no guard or the guard of each attempt that is left. -/
structure ReadyIn (role : Role) (pub : ℕ → ℕ → Fq) (Gd : ℕ → deposit.Guard → Prop) (b : deposit.Ready) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop where
  batch : ReadyAs role pub b.batch H keep p
  live : b.dropped = false
  guards : b.guards.val = [] ∨ b.guards.val.length = H.l.task.attempts ∧ ∀ τ, p.image τ ≠ none → ∃ g, b.guards.val[τ]? = some (some g) ∧ Gd τ g
  extra : role = .live → alloc.vec.Vec.val b.batch.extra.1 = [] ∧ alloc.vec.Vec.val b.batch.extra.2 = []
/-- What a request leaves as it is. -/
def Same (b' b : deposit.Ready) : Prop :=
  b'.signers = b.signers ∧ b'.keys = b.keys ∧ b'.gram = b.gram ∧ (b'.guards.val = [] ↔ b.guards.val = []) ∧ b'.batch.key = b.batch.key ∧ b'.batch.ch = b.batch.ch ∧
    b'.set = b.set
/-- Ready reads a party's batch through ReadyIn, and holds again once a request has taken its attempts. -/
def Wraps (Ready : deposit.Ready → Here G → OutputShares → ReadyBatch → Prop) : Prop := ∀ b H keep p, Ready b H keep p →
  ∃ pub Gd, ReadyIn .live pub Gd b H keep p ∧ nats b.signers.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·)) ∧ ∀ b' ts, ReadyIn .live pub Gd b' H keep (less p ts) → Same b' b → Ready b' H keep (less p ts)
/-- A batch that a failed step has erased. -/
def Erased (G : Setup) (b : deposit.Ready) : Prop := b.dropped = true ∧ (NoGuards b ∧ (∀ a ∈ b.batch.attempts.val, a = none) ∧
  alloc.vec.Vec.val b.batch.gram = [] ∧ alloc.vec.Vec.val b.batch.s1 = [] ∧ alloc.vec.Vec.val b.batch.ch.pair_keys = []) ∧
  (Usize.max = 2 ^ 64 - 1 ∧ b.batch.ch.is_party = ok true ∧ 2 * b.batch.ch.group.f.val < b.batch.ch.group.old.val.length) ∧
  ∃ (H : Here G) (_ : ReadyBatch), bytes b.batch.ch.session.val = H.l.sid
theorem Loaded.wide {b : sign.Batch} (h : Loaded role b H keep p) : 2 * b.ch.group.f.val < b.ch.group.old.val.length := by
  have g : GroupIs b.ch.group H.l.task := h.ch.group
  have := g.sound.olds_ge h.plain.2.1; have := g.f
  have : b.ch.group.old.val.length = H.l.task.partyList.length := by simpa [nats] using congrArg List.length g.old
  omega
theorem Loaded.party {b : sign.Batch} (h : Loaded .live b H keep p) : b.ch.is_party = ok true :=
  let ⟨_, e, u⟩ := spec_imp_exists h.ch.is_party; e.trans (congrArg ok u)
/-- On 2 f + 1 holders or more, the test at the head of signing passes. -/
theorem enough {g : group.Group} (h : 2 * g.f.val < g.old.val.length) : 2#usize * g.f ⦃ i => decide (g.old.len > i) = true ⦄ := by
  have := g.old.property
  step as ⟨i, e⟩
  simp only [decide_eq_true_eq]; scalar_tac

theorem kind_bytes (k : U8) : bytes (Array.to_slice (Array.make 1#usize [k])).val = [byte k] := by simp [Array.make]
/-- The guards of the named attempts leave the batch. -/
theorem guards_spec (s : sign.Spent) {ts} (es : nats s.numbers.val = ts) (ha : Asked ts) (v : alloc.vec.Vec (Option deposit.Guard))
    (hv : ∀ τ ∈ ts, ∃ g, v.val[τ]? = some (some g) ∧ Gd τ g) :
    moulin_helped.deposit.Ready.spend_loop ⟨0#usize, s.numbers.len⟩ v s (alloc.vec.Vec.new _) ⦃ r => r.2.1 = s ∧ r.1.val.length = v.val.length ∧
      (∀ τ ∉ ts, r.1.val[τ]? = v.val[τ]?) ∧ List.Forall₂ (fun o τ => ∃ g, o = some g ∧ Gd τ g) r.2.2.val ts ⦄ := by
  have ln : s.numbers.val.length = ts.length := by rw [← es]; simp
  have h32 := ha.le
  unfold moulin_helped.deposit.Ready.spend_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (Option deposit.Guard) × alloc.vec.Vec (Option deposit.Guard)) => x.1.val.length = v.val.length ∧
    (∀ τ ∉ ts.take k, x.1.val[τ]? = v.val[τ]?) ∧ List.Forall₂ (fun o τ => ∃ g, o = some g ∧ Gd τ g) x.2.val (ts.take k)) _ _ _ _
    (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, out⟩ hi en ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    replace hi : i.val < ts.length := by simpa [ln] using hi
    have lo : out.val.length ≤ 32 := by rw [e3.length_eq, List.length_take]; omega
    have fresh : ts[i.val] ∉ ts.take i.val := fun u => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem u
      rw [List.getElem_take, ha.nodup.getElem_inj_iff] at ej
      simp at hj; omega
    obtain ⟨g, eg, hg⟩ := hv _ (List.getElem_mem hi)
    rw [← e2 _ fresh] at eg
    obtain ⟨lt, eg⟩ := List.getElem?_eq_some_iff.1 eg
    simp only [moulin_helped.deposit.Ready.spend_loop.body, en, bind_tc_ok]
    step as ⟨n, e4⟩
    replace e4 : n.val = ts[i.val] := by subst es; simp [nats, e4]
    have cn : (UScalar.cast .Usize n).val = ts[i.val] := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    step as ⟨out', el⟩
    rw [List.take_succ_eq_append_getElem hi]
    refine ⟨_, rfl, by simp [eb, e1], fun τ u => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or] at u
      simp only [eb, alloc.vec.Vec.set_val_eq, cn]
      rw [List.getElem?_set_ne (Ne.symm u.2), e2 _ u.1]
    · rw [el]; exact List.rel_append e3 (.cons ⟨g, by rw [eo, ← eg]; simp only [cn], hg⟩ .nil)
  · rintro it it' ⟨x, out⟩ en h
    simp only [moulin_helped.deposit.Ready.spend_loop.body, en, bind_tc_ok]
    rw [show s.numbers.len.val = ts.length by simpa using ln, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
/-- spend takes the attempts of an admitted request, with their guards, and refuses any other request. -/
theorem spend_ready (h : ReadyIn role pub Gd b H keep p) (request m : Slice U8) (hr : request.val.length < 2 ^ 60) (hm : m.val.length < 2 ^ 60) (k : U8) :
    moulin_helped.deposit.Ready.spend (X := X.ext) b request m k ⦃ r => if (bytes m.val).take 1 = [255] then r = (.Err .Task, b) else
      (∀ ts, Admits H p (bytes request.val) (bytes m.val) (byte k) ts → ∃ s gs, r.1 = .Ok (s, gs) ∧ ReadyIn role pub Gd r.2 H keep (less p ts) ∧
        Same r.2 b ∧ LiveIs role keep pub (imageIn p ts) s.live.val ts ∧ ChannelIs role false 0 s.ch (opened X H p.maskedKey ts (bytes m.val) (byte k)) ∧
        nats s.numbers.val = ts ∧ Closed s.ch ∧ (b.guards.val ≠ [] → List.Forall₂ (fun o τ => ∃ g, o = some g ∧ Gd τ g) gs.val ts) ∧
        bytes s.mu.val = muAt X p (bytes m.val)) ∧
      ((∀ ts, ¬ Admits H p (bytes request.val) (bytes m.val) (byte k) ts) → r = (.Err .Task, b)) ⦄ := by
  unfold moulin_helped.deposit.Ready.spend
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (spend_spec (X := X) h.batch request m hr hm (kind_bytes k)) ?_
  rintro ⟨r, b'⟩ hs
  split at hs <;> rename_i first
  · cases hs
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 (if_pos first ▸ rfl)
  obtain ⟨yes, no⟩ := hs
  simp only [if_neg first]
  by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) (byte k) ts
  swap
  · cases no fun ts a => c ⟨ts, a⟩
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun ts a => absurd ⟨ts, a⟩ c, fun _ => rfl⟩
  obtain ⟨ts, a⟩ := c
  obtain ⟨s, rfl, ek, hb', hl, hc, es, cl, ec, ex, eu⟩ := yes ts a
  replace ex (u : role = .live) : alloc.vec.Vec.val b'.extra.1 = [] ∧ alloc.vec.Vec.val b'.extra.2 = [] := (show b'.extra = _ from ex) ▸ h.extra u
  have ask := a.asked h.batch
  have one {ts'} (a' : Admits H p (bytes request.val) (bytes m.val) (byte k) ts') : ts = ts' :=
    Admits.unique a a' h.batch (by rw [bytes_length]; omega)
  simp only [try_ok, bind_tc_ok, uncurry_apply_pair]
  step as ⟨z, hz⟩
  split <;> rename_i u
  · have e : b.guards.val = [] := by simpa [hz] using u
    simp only [bind_tc_ok, uncurry_apply_pair]
    unfold moulin_helped.deposit.Ready.spend_loop
    refine spec_bind (Pₘ := fun r => r = (b.guards, s, alloc.vec.Vec.new _)) (index_loop _ (fun _ x => x = (b.guards, alloc.vec.Vec.new _)) _ _ _ _ le_rfl rfl
      (fun _ _ _ _ c => absurd c (by simp)) ?_) ?_
    · rintro it it' _ en rfl
      simp only [moulin_helped.deposit.Ready.spend_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rintro _ rfl
    refine (spec_ok _).2 ⟨fun ts' a' => ?_, fun u => absurd a (u _)⟩
    obtain rfl := one a'
    exact ⟨_, _, rfl, ⟨hb', h.live, .inl e, ex⟩, ⟨rfl, rfl, rfl, .rfl, ek, ec, rfl⟩, hl, hc, es, cl, fun v => absurd e v, eu⟩
  have e : b.guards.val ≠ [] := by simpa [hz] using u
  obtain ⟨g1, g2⟩ := h.guards.resolve_left e
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (guards_spec (Gd := Gd) s es ask b.guards fun τ u => g2 τ (a.2.2.2 τ u)) ?_
  rintro ⟨v, _, gs⟩ ⟨rfl, l1, l2, l3⟩
  refine (spec_ok _).2 ⟨fun ts' a' => ?_, fun u => absurd a (u _)⟩
  obtain rfl := one a'
  refine ⟨_, _, rfl, ⟨hb', h.live, .inr ⟨l1.trans g1, fun τ u => ?_⟩, ex⟩, ⟨rfl, rfl, rfl, ?_, ek, ec, rfl⟩, hl, hc, es, cl, fun _ => l3, eu⟩
  · have : τ ∉ ts := fun c => u (if_pos c)
    rw [l2 τ this]; exact g2 τ fun c => u ((if_neg this).trans c)
  · rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, l1]
/-- A long phase starts on an admitted request, at a party and at the coordinator's follower. -/
theorem signing_spec (h : ReadyIn role pub Gd b H keep p) (request m : Slice U8) (hr : request.val.length < 2 ^ 60) (hm : m.val.length < 2 ^ 60) :
    moulin_helped.deposit.Ready.signing (X := X.ext) b request m ⦃ r => if (bytes m.val).take 1 = [255] then r = (.Err .Task, b) else
      (∀ ts, Admits H p (bytes request.val) (bytes m.val) 2 ts → ∃ s v, r.1 = .Ok (s, v) ∧
        bytes v.val = sentAt X role (firstSent X H p.maskedKey ts (bytes m.val)) {} ∧ ReadyIn role pub Gd r.2 H keep (less p ts) ∧ Same r.2 b ∧
        SignAt X role pub H keep p ts (muAt X p (bytes m.val)) 0 (fun _ => none) s (firstSent X H p.maskedKey ts (bytes m.val))
          (after1 H.l.task H.l.party p ts (muAt X p (bytes m.val)))) ∧
      ((∀ ts, ¬ Admits H p (bytes request.val) (bytes m.val) 2 ts) → r = (.Err .Task, b)) ⦄ := by
  unfold moulin_helped.deposit.Ready.signing
  refine spec_bind (enough h.batch.toLoaded.wide) fun i ei => ?_
  simp only [ei, req_true, try_ok, bind_tc_ok]
  refine spec_bind (spend_ready (X := X) h request m hr hm _) ?_
  rintro ⟨r, b'⟩ hs
  rw [show byte moulin_helped.deposit.LONG = 2 by unfold moulin_helped.deposit.LONG; rfl] at hs
  split at hs <;> rename_i first
  · cases hs
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 (if_pos first ▸ rfl)
  obtain ⟨yes, no⟩ := hs
  simp only [if_neg first]
  by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) 2 ts
  swap
  · cases no fun ts a => c ⟨ts, a⟩
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨fun ts a => absurd ⟨ts, a⟩ c, fun _ => rfl⟩
  obtain ⟨ts, a⟩ := c
  obtain ⟨s, gs, rfl, hb', same, hl, hc, -, -, -, eu⟩ := yes ts a
  simp only [try_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (start_spec h.batch.toLoaded (a.asked h.batch) hl hc eu) fun r ⟨e1, e2⟩ => (spec_ok _).2 ⟨fun ts' a' => ?_, fun u => absurd a (u _)⟩
  obtain rfl : ts = ts' := Admits.unique a a' h.batch (by rw [bytes_length]; omega)
  exact ⟨_, _, rfl, e1, hb', same, e2⟩
/-- A step that fails erases the batch. -/
theorem after_spec {T : Type} (h : Loaded .live b.batch H keep p) (hx : alloc.vec.Vec.val b.batch.extra.1 = [] ∧ alloc.vec.Vec.val b.batch.extra.2 = []) (r : core.result.Result T Abort) :
    moulin_helped.deposit.Ready.after b r ⦃ e => e.1 = r ∧ if Keeps r then e.2 = b else Erased G e.2 ⦄ := by
  have wipe : moulin_helped.deposit.Ready.after_loop ⟨0#usize, b.batch.attempts.len⟩ b.batch.attempts ⦃ v => ∀ a ∈ v.val, a = none ⦄ := by
    unfold moulin_helped.deposit.Ready.after_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec (Option sign.Attempt)) => v.val.length = b.batch.attempts.val.length ∧
      ∀ i (u : i < v.val.length), i < k → v.val[i] = none) _ _ _ _ (by simp) ⟨rfl, fun _ _ u => absurd u (by simp)⟩ ?_ ?_
    · rintro i it it' v hi en ⟨e1, e2⟩
      have : i.val < v.val.length := by simpa [e1] using hi
      simp only [moulin_helped.deposit.Ready.after_loop.body, en, bind_tc_ok]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, by simp [eb, e1], fun j u w => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      exacts [rfl, e2 j _ (by omega)]
    · rintro it it' v en ⟨e1, e2⟩
      simp only [moulin_helped.deposit.Ready.after_loop.body, en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun a u => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem u
      exact e2 i hi (by simpa [e1] using hi)
  obtain ⟨v, ev, hv⟩ := spec_imp_exists wipe
  unfold moulin_helped.deposit.Ready.after
  have gone : Erased G { b with
      batch := { b.batch with ch := { b.batch.ch with pair_keys := alloc.vec.Vec.new _ }, gram := alloc.vec.Vec.new _, s1 := alloc.vec.Vec.new _, attempts := v }
      keys := (alloc.vec.Vec.new _, alloc.vec.Vec.new _), gram := alloc.vec.Vec.new _, guards := alloc.vec.Vec.new _, dropped := true } :=
    ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, hx⟩, hv, rfl, rfl, rfl⟩, ⟨h.ch.group.sound.max, h.party, h.wide⟩, H, p, h.rid⟩
  have keep {r : core.result.Result T Abort} (k : Keeps r) : ok (r, b) ⦃ e => e.1 = r ∧ if Keeps r then e.2 = b else Erased G e.2 ⦄ := by
    rw [spec_ok, if_pos k]; exact ⟨rfl, rfl⟩
  rcases r with _ | a
  · simp only [bind_tc_ok, uncurry_apply_pair, if_true]; exact keep rfl
  cases a <;> simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, ev, empty_eq, deal.none, Moulin.secret_new] <;>
    first | exact keep rfl | (rw [spec_ok, if_neg (by simp [Keeps])]; exact ⟨rfl, gone⟩)
/-- The step leaves the phase as it is: it goes on, or it is refused as out of place. -/
def Stays {T : Type} (r : core.result.Result (moulin_majority.Step T) Abort) : Prop := r matches .Ok (.Send _) | .Err .Task | .Err .OutOfTurn
theorem stays_iff {T : Type} {r : core.result.Result (moulin_majority.Step T) Abort} : ¬ Stays r ↔ Finishes r ∨ ¬ Keeps r := by
  rcases r with (_ | _) | a
  · simp [Stays, Keeps, Finishes]
  · simp [Stays, Finishes]
  cases a <;> simp [Stays, Keeps, Finishes]
/-- The phase after a step with the result r: s if it stays, and else its erased form e. -/
def stepped {T σ : Type} (r : core.result.Result (moulin_majority.Step T) Abort) (s e : σ) : σ := match r with
  | .Ok (.Send _) | .Err .Task | .Err .OutOfTurn => s | _ => e
theorem stepped_keeps {T σ : Type} {r : core.result.Result (moulin_majority.Step T) Abort} (k : Stays r) (s e : σ) : stepped r s e = s := by
  rcases r with (_ | _) | a
  · rfl
  · simp [Stays] at k
  cases a <;> first | rfl | simp [Stays] at k
theorem stepped_fails {T σ : Type} {r : core.result.Result (moulin_majority.Step T) Abort} (k : ¬ Stays r) (s e : σ) : stepped r s e = e := by
  rcases r with (_ | _) | a
  · exact absurd rfl k
  · rfl
  cases a <;> first | rfl | exact absurd rfl k
/-- A step that ends or fails ends the phase, so each state that has ended may stand for the state after it. -/
theorem steps_stepped {σ β τ : Type} {At : σ → Stage G β → Prop} {ends o r} {s e : σ} (h : Steps At (fun (_ : τ) _ => False) ends o (r, s))
    (k : At s .ended → At e .ended) : Steps At (fun _ _ => False) ends o (r, stepped r s e) := by
  by_cases c : Stays r
  · rwa [stepped_keeps c]
  rw [stepped_fails c]
  unfold Steps at h ⊢
  split at h
  · split at h
    · obtain ⟨_, u, -⟩ := h; exact absurd ((show r = _ from u) ▸ rfl) c
    · obtain ⟨_, _, -, -, u, -⟩ := h; exact u.elim
  · obtain ⟨y, v, u, n, w, z⟩ := h; exact ⟨y, v, u, n, k w, z⟩
  · obtain ⟨a, u, n, w, z⟩ := h; exact ⟨a, u, n, k w, z⟩
/-- An erased phase of six rounds. -/
def erased (s : sign.Signing) : sign.Signing := { s with
  ch := { group := s.ch.group, me := s.ch.me, session := s.ch.session, view := Array.repeat 64#usize 0#u8, round := 1#usize
          pair_keys := alloc.vec.Vec.new _, tail := alloc.vec.Vec.new _
          session_keys := alloc.vec.Vec.new _, fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ }
  live := alloc.vec.Vec.new _, picks := alloc.vec.Vec.new _, own := alloc.vec.Vec.new _ }
theorem erase_eq (s : sign.Signing) : sign.Signing.erase s = ok (erased s) := by
  simp only [sign.Signing.erase, group_clone, channel_new, Moulin.secret_new, bind_tc_ok]; rfl
/-- An erased phase of four rounds. -/
def emptied (s : short.Short) : short.Short := { s with
  ch := { s.ch with pair_keys := alloc.vec.Vec.new _, fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ }
  numbers := alloc.vec.Vec.new _, waiting := alloc.vec.Vec.new _, live := alloc.vec.Vec.new _, last := (alloc.vec.Vec.new _, alloc.vec.Vec.new _) }
theorem short_erase (s : short.Short) : short.Short.erase s = ok (emptied s) := by
  simp only [short.Short.erase, channel.Channel.close, empty_eq, deal.none, Moulin.secret_new, bind_tc_ok]; rfl
/-- The test of session and place, in both kinds of phase. -/
theorem of_batch (c : channel.Channel) (b : deposit.Ready) : (do
    let u ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 b.batch.ch.session c.session
    if u then ok (decide (b.batch.ch.me = c.me)) else ok false) = ok (decide (OfBatch c b)) := by
  rw [Rust.array_eq, bind_tc_ok]
  by_cases u : b.batch.ch.session = c.session
  · rw [if_pos (decide_eq_true u)]; exact congrArg ok (decide_eq_decide.2 ⟨fun v => ⟨u.symm, v.symm⟩, fun v => v.2.symm⟩)
  · rw [if_neg (by simpa using u)]; exact congrArg ok (decide_eq_false fun v => u v.1.symm).symm
theorem long_round (h : ReadyIn .live pub Gd b H keep p) (s : sign.Signing) (y : Slice U8) {Q Q'} (hq : sign.Signing.round (X := X.ext) s b.batch y ⦃ Q ⦄)
    (k : ∀ r e, Q r → (if Keeps r.1 then e = b else Erased G e) → Q' (r.1, stepped r.1 r.2 (erased r.2), e)) :
    moulin_helped.deposit.Long.round (X := X.ext) s b y ⦃ Q' ⦄ := by
  unfold moulin_helped.deposit.Long.round
  rw [if_neg (by simp [h.live])]
  refine spec_bind hq ?_
  rintro ⟨r, s'⟩ u
  refine spec_bind (after_spec h.batch.toLoaded (h.extra rfl) r) ?_
  rintro ⟨r', e⟩ ⟨rfl, w⟩
  have q := k _ e u w
  dsimp only at q w
  split at w <;> rename_i c
  · subst w
    rcases r' with (_ | _) | a
    · simp only [uncurry_apply_pair, h.live, Bool.false_eq_true, if_false, bind_tc_ok]; exact (spec_ok _).2 q
    · simp only [uncurry_apply_pair, h.live, Bool.false_eq_true, if_false, if_true, erase_eq, bind_tc_ok]; exact (spec_ok _).2 q
    · rw [stepped_keeps (by cases a <;> first | rfl | simp [Keeps] at c)] at q
      simp only [uncurry_apply_pair, h.live, Bool.false_eq_true, if_false, bind_tc_ok]; exact (spec_ok _).2 q
  · rw [stepped_fails (stays_iff.2 (.inr c))] at q
    simp only [uncurry_apply_pair, w.1, if_true, erase_eq, bind_tc_ok]
    exact (spec_ok _).2 q
theorem long_map (h : ReadyIn .live pub Gd b H keep p) (s : sign.Signing) (y : Slice U8) {Q Q'} (hq : sign.Signing.round (X := X.ext) s b.batch y ⦃ Q ⦄)
    (k : ∀ r, Q r → Q' (r.1, stepped r.1 r.2 (erased r.2))) : (fun r => (r.1, r.2.1)) <$> moulin_helped.deposit.Long.round (X := X.ext) s b y ⦃ Q' ⦄ := by
  obtain ⟨r, e, u⟩ := spec_imp_exists (long_round h s y (Q' := fun r => Q' (r.1, r.2.1)) hq fun _ _ u _ => k _ u)
  rw [e, ← bind_pure_comp, bind_tc_ok]; exact (spec_ok _).2 u

variable {Ready : deposit.Ready → Here G → OutputShares → ReadyBatch → Prop} (W : Wraps Ready)
include W
theorem Wraps.left (h : Ready b H keep p) : sign.Batch.left b.batch ⦃ r => nats r.val = (List.range H.l.task.attempts).filter (p.image · ≠ none) ⦄ :=
  let ⟨_, _, h, _⟩ := W _ _ _ _ h; left_spec h.batch
theorem Wraps.low (h : Ready b H keep p) {τ} (e : p.image τ ≠ none) : τ < 32 := let ⟨_, _, h, _⟩ := W _ _ _ _ h; (h.batch.low e).2
omit W in
/-- Each start of a long phase tests the role, and then signs or refuses. -/
theorem by_role (request m : Slice U8) (signer c : Bool) (e : b.batch.ch.among b.signers.deref = ok c) (own : b.batch.ch.is_party = ok true) {Q}
    (yes : signer = c → moulin_helped.deposit.Ready.signing (X := X.ext) b request m ⦃ Q ⦄) (no : signer ≠ c → Q (.Err .Task, b)) :
    (if signer then moulin_helped.deposit.Ready.sign_long (X := X.ext) else moulin_helped.deposit.Ready.help_long (X := X.ext)) b request m ⦃ Q ⦄ := by
  have pass (h : moulin_helped.deposit.Ready.signing (X := X.ext) b request m ⦃ Q ⦄) : (do
      let (r1, self1) ← moulin_helped.deposit.Ready.signing (X := X.ext) b request m
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue val => let (signing, first) := val; ok (core.result.Result.Ok (signing, first), self1)
      | .Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (deposit.Long × alloc.vec.Vec U8)
          (core.convert.FromSame Abort) residual
        ok (r2, self1)) ⦃ Q ⦄ := by
    refine spec_bind h ?_
    rintro ⟨r, b'⟩ hs
    cases r
    · erw [uncurry_apply_pair, try_ok, bind_tc_ok]; exact (spec_ok _).2 hs
    · erw [uncurry_apply_pair, try_err, bind_tc_ok]; dsimp only; erw [try_back, bind_tc_ok]; exact (spec_ok _).2 hs
  cases signer <;> cases c <;>
    simp only [Bool.false_eq_true, if_false, if_true, moulin_helped.deposit.Ready.sign_long, moulin_helped.deposit.Ready.help_long, e, own, bind_tc_ok,
      not_false_eq_true, not_true_eq_false, decide_true, decide_false, req_true, req_false, try_ok, try_err, try_back]
  exacts [pass (yes rfl), (spec_ok _).2 (no nofun), (spec_ok _).2 (no nofun), pass (yes rfl)]
theorem Wraps.among (h : Ready b H keep p) : ∃ c, b.batch.ch.among b.signers.deref = ok c ∧ (c = true ↔ H.l.party ∈ H.l.task.signers) := by
  obtain ⟨_, _, h, sg, -⟩ := W _ _ _ _ h
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (h.batch.ch.among (ps := b.signers.deref) (ls := H.l.task.signers.sort (· ≤ ·))
    (fun _ a => List.mem_append_left _ (mem_olds.2 (H.l.task.keepers_old ((Finset.mem_sort _).1 a)))) (by rw [deref_val]; exact sg))
  exact ⟨c, ec, by rw [hc]; simp [rested]⟩
theorem Wraps.long (h : Ready b H keep p) (request m : Slice U8) (l : Line) (signer : Bool) (h1 : request.val.length < 2 ^ 60) (h2 : m.val.length < 2 ^ 60) :
    (if signer then moulin_helped.deposit.Ready.sign_long (X := X.ext) else moulin_helped.deposit.Ready.help_long (X := X.ext)) b request m ⦃ r =>
      if Named (bytes request.val) (bytes m.val) 2 ∧ (signer ↔ H.l.party ∈ H.l.task.signers) then
      Starts (Signs X H keep p) (next X ((onlineRun X.K keep p (bytes request.val)).run H).run l) r.1 ∧
        (if r.1 matches .Ok _ then Ready r.2 H keep (spent p (bytes request.val)) else r.2 = b) else r = (.Err .Task, b) ⦄ := by
  obtain ⟨c, ec, hc⟩ := W.among h
  obtain ⟨pub, Gd, h, -, back⟩ := W _ _ _ _ h
  have hr : (bytes request.val).length < 2 ^ 60 := by rwa [bytes_length]
  refine by_role request m signer c ec h.batch.toLoaded.party (fun role => ?_) fun role => (if_neg fun a => role (Bool.eq_iff_iff.2 (a.2.trans hc.symm))).mpr rfl
  simp only [show (signer ↔ H.l.party ∈ H.l.task.signers) from role ▸ hc, and_true]
  refine spec_mono (signing_spec (X := X) h request m h1 h2) ?_
  rintro ⟨r, b'⟩ hs
  split at hs <;> rename_i first
  · rw [if_neg fun a => a.2.2 first]; exact hs
  obtain ⟨yes, no⟩ := hs
  split <;> rename_i e
  swap
  · exact no fun ts a => e ⟨by rw [a.decode hr]; rfl, show ((decodeParts _).getD []).getD 3 [] = _ by rw [a.decode hr]; rfl, first⟩
  by_cases c : ∃ ts, Admits H p (bytes request.val) (bytes m.val) 2 ts
  · obtain ⟨ts, a⟩ := c
    obtain ⟨s, v, e1, e2, e3, e4, e5⟩ := yes ts a
    dsimp only at e1 e3 e4 ⊢
    rw [online_next a (a.asked h.batch) hr h.batch.toLoaded.old, e1]
    refine ⟨⟨s, v, rfl, by rw [Here.message_getD, e2]; rfl, _, _, _, _, _, _, _, h.batch.past, e5, rfl⟩, ?_⟩
    rw [if_pos rfl, show spent p (bytes request.val) = less p ts by
      simp only [spent, a.decode hr, less]
      rw [show ((some [H.l.sid, counted ts, bytes m.val, [2]]).getD []).getD 1 [] = counted ts from rfl, counted_back ts (a.asked h.batch).low]]
    exact back _ ts e3 e4
  · rw [online_refused e.1 e.2.1 fun ts a => c ⟨ts, a⟩, no fun ts a => c ⟨ts, a⟩]
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
theorem Wraps.longRounds {p'} (h : Ready b H keep p') (e1 : p'.key = p.key) (e2 : p'.A = p.A) (e3 : p'.maskedKey = p.maskedKey) :
    Rounds X none (Signs X H keep p) (fun _ _ => False) (fun _ m e _ => e = .last m ∨ e = .done false ∧ m = [])
      (fun s y _ => (fun r => (r.1, r.2.1)) <$> moulin_helped.deposit.Long.round (X := X.ext) s b y) ∧
    ∀ s k y, Signs X H keep p s k → moulin_helped.deposit.Long.round (X := X.ext) s b y ⦃ r =>
      (if Keeps r.1 then r.2.2 = b else Erased G r.2.2) ∧ (¬ Stays r.1 → ∃ s', r.2.1 = erased s') ⦄ := by
  obtain ⟨pub, Gd, h', -⟩ := W _ _ _ _ h
  have R := signing_rounds (X := X) (h'.batch.toLoaded.of_eq e1 e2 e3)
  refine ⟨⟨fun s k y seed l a g => long_map h' s y (R.waits s k y seed l a g) fun _ u => steps_stepped u fun z => ⟨z.1, rfl⟩,
    fun s y seed a => long_map h' s y (R.ended s y seed a) fun _ u => ⟨u.1, by rw [stepped_keeps (u.1 ▸ rfl)]; exact u.2⟩,
    fun _ _ _ _ _ a => a.elim⟩, fun s k y a => ?_⟩
  have total : sign.Signing.round (X := X.ext) s b.batch y ⦃ _ => True ⦄ := by
    let seed : Array U8 64#usize := arr 64#usize 0
    cases k with
    | waits k => exact spec_mono (R.waits s k y seed { host := ⟨0, 3, fun _ => Rust.fixed 64 seed.val⟩ } a
        ⟨rfl, rfl, nofun, rfl, fun n u => by obtain rfl : n = 0 := by simpa using u
                                             rfl⟩) fun _ _ => trivial
    | confirms => exact a.elim
    | ended => exact spec_mono (R.ended s y seed a) fun _ _ => trivial
  exact long_round h' s y total fun r e _ u => ⟨u, fun c => ⟨_, stepped_fails c _ _⟩⟩
theorem Wraps.other {b' H' keep' p' s k} (y : Slice U8) (h : Ready b H keep p) (h' : Ready b' H' keep' p') (hs : Signs X H keep p s k)
    (ne : H'.l.sid ≠ H.l.sid ∨ H'.l.task.partyList.idxOf H'.l.party ≠ H.l.task.partyList.idxOf H.l.party) :
    moulin_helped.deposit.Long.round (X := X.ext) s b' y ⦃ r => r.1 = .Err .Task ∧ r.2 = (s, b') ⦄ := by
  obtain ⟨_, _, h, -⟩ := W _ _ _ _ h; obtain ⟨_, _, h', -⟩ := W _ _ _ _ h'
  refine long_round h' s y (Q := fun r => r = (.Err .Task, s)) (signing_other h.batch.toLoaded h'.batch.toLoaded hs ne y ▸ (spec_ok _).2 rfl) ?_
  rintro _ e rfl u
  rw [if_pos (by simp [Keeps])] at u
  exact ⟨rfl, u ▸ rfl⟩
omit W in
/-- An erased batch refuses each call. -/
theorem erased_spec (h : Erased G b) : letI := X.ext; (∀ (request m : Slice U8) (signer : Bool), request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
      (if signer then moulin_helped.deposit.Ready.sign_long else moulin_helped.deposit.Ready.help_long) b request m ⦃ r => r = (.Err .Task, b) ⦄) ∧
    (∀ (request m : Slice U8), request.val.length < 2 ^ 60 → m.val.length < 2 ^ 60 →
      moulin_helped.deposit.Ready.sign_short b request m ⦃ r => r = (.Err .Task, b) ⦄) ∧
    (∀ s y, moulin_helped.deposit.Long.round s b y ⦃ r => r.1 = .Err .Task ∧ r.2.2 = b ∧ if OfBatch (sign.Signing.ch s) b then BareLong r.2.1 ∧ OfBatch (sign.Signing.ch r.2.1) b else r.2.1 = s ⦄) ∧
    ∀ s y, moulin_helped.short.Short.round s b y ⦃ r => r.1 = .Err .Task ∧ r.2.2 = b ∧ if OfBatch s.ch b then BareShort r.2.1 ∧ OfBatch r.2.1.ch b else r.2.1 = s ⦄ := by
  obtain ⟨d, ⟨bare, none', -⟩, ⟨mx, own, wide⟩, H, p, sid⟩ := h
  refine ⟨fun request m signer h1 h2 => ?_, fun request m _ _ => ?_, fun s y => ?_, fun s y => ?_⟩
  · obtain ⟨c, ec, -⟩ := spec_imp_exists (has_spec b.signers.deref b.batch.ch.me)
    refine by_role request m signer c ec own (fun _ => ?_) fun _ => rfl
    unfold moulin_helped.deposit.Ready.signing moulin_helped.deposit.Ready.spend
    refine spec_bind (enough wide) fun i ei => ?_
    simp only [ei, req_true, try_ok, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (spend_core (X := X) (role := .live) (pub := 0) (keep := 0) (p := { p with image := fun _ => none }) sid mx
      (fun τ => iff_of_false (by simp) fun ⟨u, e⟩ => by simp [none' _ (List.getElem_mem u)] at e) (fun _ u => absurd rfl u) request m h1 h2
      (kind_bytes _)) ?_
    rintro r hr
    obtain rfl : r = (.Err .Task, b.batch) := by
      split at hr
      exacts [hr, hr.2 fun ts a => a.2.2.2 _ (List.head_mem a.2.1) rfl]
    simp only [try_err, try_back, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · unfold moulin_helped.deposit.Ready.sign_short moulin_helped.deposit.Ready.opening
    simp only [own, req_true, try_ok, bind_tc_ok]
    step as ⟨z, hz⟩
    obtain rfl : z = true := by simp [hz, bare.2.2.2.1]
    simp only [not_true_eq_false, decide_false, req_false, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · unfold moulin_helped.deposit.Long.round
    rw [if_pos d, show sign.Signing.belongs s b.batch = _ from of_batch (sign.Signing.ch s) b, bind_tc_ok]
    by_cases c : OfBatch (sign.Signing.ch s) b
    · simp only [c, decide_true, if_true, erase_eq, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, c⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  · unfold moulin_helped.short.Short.round moulin_helped.short.Short.step moulin_helped.short.Short.belongs moulin_helped.deposit.Ready.after
    rw [show short.Short.spends s b = _ from of_batch s.ch b]
    by_cases c : OfBatch s.ch b
    · simp only [c, d, decide_true, if_true, Bool.false_eq_true, if_false, req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair, short_erase]
      exact (spec_ok _).2 ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, c⟩
    · simp only [c, d, decide_false, if_true, Bool.false_eq_true, if_false, req_false, try_err, try_back, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
end Refine.Helped.Sign
