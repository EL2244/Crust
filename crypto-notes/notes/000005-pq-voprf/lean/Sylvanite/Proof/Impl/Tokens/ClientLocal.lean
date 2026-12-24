import Sylvanite.Proof.Impl.Tokens.ClientRel
import Sylvanite.Proof.Math.Tokens.TraceFull
import Sylvanite.Proof.Impl.Tokens.DirKeys
/-! The statements of Spec/Tokens/Client.lean. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

theorem vec_inj {a b : V} (h : bytesV a.val = bytesV b.val) : a = b := alloc.vec.Vec.ext _ _ (bytesV_inj.1 h)
theorem arr_inj {α n} {a b : Array α n} (h : a.val = b.val) : a = b := Aeneas.Std.Array.ext _ _ h
theorem ok_of {α} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) : ∃ r, x = .ok r ∧ P r := WP.spec_imp_exists h

theorem mem_right {α β} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') {y} (hy : y ∈ l') : ∃ x ∈ l, P x y := by
  induction h with
  | nil => cases hy
  | cons a _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, a⟩
    · obtain ⟨x, hx, p⟩ := ih hy; exact ⟨x, .tail _ hx, p⟩

theorem mem_left {α β} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') {x} (hx : x ∈ l) : ∃ y ∈ l', P x y :=
  mem_right (P := fun y x => P x y) h.flip hx

/-! ### Actions and events -/

section
variable {a : machine.Action} {ev : machine.Event}

theorem byte_eq {r : U8} {s : U8} (h : r.val = s.val) : r = s := UScalar.eq_of_val_eq h

theorem inv_read {r} (h : actionV a = .read r) : ∃ x, a = .Read x ∧ x.val = r := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩
theorem inv_swap {r o n} (h : actionV a = .swap r o n) : ∃ x y z, a = .Swap x y z ∧ x.val = r ∧ vV y = o ∧ vV z = n := by
  cases a <;> cases h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
theorem inv_list (h : actionV a = .list) : a = .List := by cases a <;> cases h; rfl
theorem inv_fail {e} (h : actionV a = .fail e) : ∃ x, a = .Fail x := by cases a <;> cases h; exact ⟨_, rfl⟩

theorem inv_flag {b} (h : Event.flag b = (eventV ev).plain) : ev = .Flag b := by cases ev <;> cases h; rfl
theorem inv_bytes {b} (h : Event.bytes b = (eventV ev).plain) : ∃ x, ev = .Bytes x ∧ vV x = b := by
  cases ev <;> cases h; exact ⟨_, rfl, rfl⟩
theorem inv_wallet {o w} (h : Event.wallet o w = (eventV ev).wallet) : ∃ x, ev = .Bytes x ∧ vV x = o ∧ decWallet o = w := by
  cases ev
  case Bytes x => simp only [eventV, BEvent.wallet] at h; split at h <;> cases h; exact ⟨_, rfl, rfl, rfl⟩
  all_goals cases h
theorem inv_nonces {l} (h : Event.nonces l = (eventV ev).nonces) :
    ∃ x, ev = .Bytes x ∧ (vV x).length % 32 = 0 ∧ chunks (vV x) = l := by
  cases ev
  case Bytes x => simp only [eventV, BEvent.nonces] at h; split at h <;> cases h; exact ⟨_, rfl, ‹_›, rfl⟩
  all_goals cases h

variable {a' : MAct}

theorem of_blind {xs t} (h : BAction.blind xs t = a'.bytes) : ∃ ys, a' = .blind ys t ∧ xs = ys.map Inp.bytes := by
  cases a' <;> cases h; exact ⟨_, rfl, rfl⟩
theorem of_post {u f b l} (h : BAction.post u f b l = a'.bytes) : a' = .post u f b l := by cases a' <;> cases h; rfl
theorem of_get {u l} (h : BAction.get u l = a'.bytes) : a' = .get u l := by cases a' <;> cases h; rfl
theorem of_header {b} (h : BAction.header b = a'.bytes) : ∃ x, a' = .header x ∧ b = x.header := by
  cases a' <;> cases h; exact ⟨_, rfl, rfl⟩

theorem kinds_eq (h : actionV a = a'.bytes) : Runs.isBlind a = a'.isBlind ∧ Runs.isPost a = a'.isPost ∧
    Runs.isFinalize a = a'.isFinalize ∧ Runs.isRandom a = a'.isRandom := by
  cases a <;> cases a' <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases h

theorem failure_iff (c : accept.Config) (h : actionV a = a'.bytes) :
    Runs.Failure c (a, ev) ↔ Failure (cfgV c) (a', evOf a' ev) := by
  cases a <;> cases a' <;> try first | exact Iff.rfl | (exfalso; cases h; done)
  case Blind.blind =>
    simp only [Runs.Failure, Failure, evOf]
    cases ev
    case Bytes b =>
      simp only [eventV, BEvent.plain, Event.toBytes, vV_eq, len_bytesV, cfgV, kindV]
      by_cases q : b.val.length ≤ c.kind.max_request.val <;> simp [q]
    all_goals exact ⟨fun _ _ => nofun, fun _ => nofun⟩
  case Finalize.finalize =>
    simp only [Runs.Failure, Failure, evOf]
    cases ev
    case Outputs l => simp [eventV, BEvent.plain, cfgV, kindV, asV]
    all_goals exact ⟨fun _ _ => nofun, fun _ => nofun⟩
end

theorem held_eq {l l'} (h : List.Forall₂ HistRel l l') : Runs.held l = slot l' := by
  induction h with
  | nil => rfl
  | @cons x y _ _ a _ ih =>
    obtain ⟨a0, e⟩ := x
    obtain ⟨a', e'⟩ := y
    obtain ⟨h1, rfl⟩ : actionV a0 = a'.bytes ∧ e' = e.map (evOf a') := a
    cases a0 <;> cases a' <;> try first | exact ih | (exfalso; cases h1; done)
    all_goals cases h1; rcases e with _ | _ | (_ | _) | _ | _ | _ <;> rfl

variable {c : accept.Config} {o : Runs.Run} {o' : MObj}
set_option linter.unusedSectionVars false

theorem Rel.count (h : Rel c o o') {p} {p' : MAct → Bool} (hp : ∀ a a', actionV a = a'.bytes → p a = p' a') :
    o.count p = (o'.cur.filter fun x => p' x.1).length := by
  have := h.cur
  unfold Runs.Run.count
  generalize o.cur = l at this
  generalize o'.cur = l' at this
  induction this with
  | nil => rfl
  | cons a _ ih => simp only [List.countP_cons, List.filter_cons, hp _ _ a.1, ih]; split <;> simp

theorem Rel.pair (h : Rel c o o') {a' ev'} (hx : (a', ev') ∈ o'.cur) :
    ∃ a ev, (a, ev) ∈ o.cur ∧ actionV a = a'.bytes ∧ ev' = evOf a' ev :=
  let ⟨x, hx, p⟩ := mem_right h.cur hx; ⟨x.1, x.2, hx, p⟩

theorem Rel.fails (h : Rel c o o') : (∃ x ∈ o.cur, Runs.Failure c x) ↔ ∃ x ∈ o'.cur, Failure (cfgV c) x := by
  constructor
  · rintro ⟨x, hx, f⟩
    obtain ⟨y, hy, p, q⟩ := mem_left h.cur hx
    exact ⟨y, hy, by rw [← y.eta, q]; exact (failure_iff c p).1 f⟩
  · rintro ⟨y, hy, f⟩
    obtain ⟨x, hx, p, q⟩ := mem_right h.cur hy
    exact ⟨x, hx, (failure_iff c p).2 (by rw [← q]; exact f)⟩

/-! ### The directory and the challenge -/

theorem Rel.uses (h : Rel c o o') {d'} (hu : o'.Uses (cfgV c) d') : ∃ d, consV d = d' ∧ Runs.Uses c o d := by
  obtain ⟨t, m', q⟩ := hu
  obtain ⟨a, ev, m, ha, he⟩ := h.pair m'
  obtain rfl := inv_list ha
  obtain ⟨x, rfl, rfl⟩ := inv_bytes he
  obtain ⟨r, e, g⟩ := ok_of (c_list c x.deref o.now)
  rw [deref_val', ← h.now] at g
  replace g := g.trans q
  rcases r with d | _ <;> cases g
  exact ⟨d, rfl, x, m, e⟩

theorem Rel.till (h : Rel c o o') : till (cfgV c) o'.now = Runs.till c o := by rw [h.now]; rfl

theorem Rel.current (h : Rel c o o') (d) {e'} (he : Picked (cfgV c) o'.now (consV d) e') :
    ∃ e, entryV e = e' ∧ (∃ t : U64, t.val = Runs.begun c o ∧ directory.current d c.kind.value t = .ok (some e)) ∧
      Runs.till c o ≤ e.not_after.val := by
  have b : Runs.begun c o < 2 ^ 64 := (Nat.sub_le ..).trans_lt (by scalar_tac)
  obtain ⟨r, hr, q⟩ := ok_of (c_current d c.kind.value (.ofNatCore _ b))
  obtain ⟨he, hz⟩ := he
  rw [h.till] at hz
  rw [h.now] at he
  obtain ⟨e, rfl, rfl⟩ := Option.map_eq_some_iff.1 (q.trans he)
  exact ⟨e, rfl, ⟨_, rfl, hr⟩, hz⟩

theorem cellV_inj : Function.Injective cellV := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2⟩ := Cell.mk.inj h
  rw [show a = a' from vec_inj h1, show b = b' from vec_inj h2]

theorem acceptable_iff (hc : ConfigOk (cfgV c)) (og : S) (x : auth.Offer) (y) :
    Acceptable (cfgV c) (bytesV og.val) (offerV x) (cellV y) ↔ Runs.Acceptable c og x y := by
  obtain ⟨r, e1, q1⟩ := ok_of (c_bare og)
  have i1 : cellV y ∈ (cfgV c).cells ↔ y ∈ c.cells.val := List.mem_map_of_injective cellV_inj
  have i2 (m : y ∈ c.cells.val) : L.allows (cellV y).info (bytesV og.val) = true ↔
      message.allows_origin y.info.deref og = .ok true := by
    obtain ⟨b, e2, q2⟩ := ok_of (c_allows y.info.deref og
      (by have := (hc.cells.2 _ (i1.2 m)).1; simp [cellV] at this ⊢; omega))
    rw [deref_val'] at q2
    rw [e2, L_allows]; exact q2.symm.trans (by simp)
  have i4 : ∀ v : V, vV v = [] ↔ v.val = [] := fun v => List.map_eq_nil_iff
  constructor
  · intro A
    exact ⟨fun l hl => A.origins _ (Option.mem_map_of_mem _ hl), UScalar.eq_of_val_eq A.kind, vec_inj A.issuer,
      ⟨i1.1 A.cell.1, vec_inj A.cell.2⟩, (i2 (i1.1 A.cell.1)).1 A.info, (i4 _).1 A.context,
      fun t => (A.ext t).imp (i4 _).1 vec_inj, r, e1, fun q => A.named (q1.symm.trans ((i4 r).2 q))⟩
  · intro A
    refine ⟨fun l hl => ?_, congrArg UScalar.val A.kind, congrArg vV A.issuer, ⟨i1.2 A.cell.1, congrArg vV A.cell.2⟩,
      (i2 A.cell.1).2 A.info, (i4 _).2 A.context, fun t => (A.ext t).imp (i4 _).2 (congrArg vV), ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hl; exact A.origins y hy
    · obtain ⟨y, e, n⟩ := A.named
      obtain rfl : r = y := by simpa [e1] using e
      exact fun q => n ((i4 r).1 (q1.trans q))

theorem Rel.for_iff (h : Rel c o o') (i y) : o'.For (cfgV c) i (cellV y) ↔ Runs.For c o i y := by
  obtain ⟨os, e1, q1⟩ := ok_of (c_offers o.field)
  have A := acceptable_iff h.ok o.origin
  have op (n : U8) : o'.op = n.val ↔ o.op = n := by rw [h.op]; exact ⟨byte_eq, congrArg _⟩
  have all (x) : (∀ z, ¬ Acceptable (cfgV c) (bytesV o.origin.val) (offerV x) z) ↔
      ∀ z, ¬ Runs.Acceptable c o.origin x z :=
    ⟨fun q z a => q _ ((A ..).2 a), fun q z a => let ⟨u, _, e⟩ := List.mem_map.1 a.cell.1; q u ((A ..).1 (e ▸ a))⟩
  have tk : (cfgV c).cells.take i = (c.cells.val.take i).map cellV := List.map_take.symm
  refine and_congr ?_ (or_congr (and_congr (op 1#u8) ?_) (and_congr (op 0#u8) ?_))
  · rw [show (cfgV c).cells[i]? = _ from List.getElem?_map]
    exact ⟨fun q => let ⟨_, a, b⟩ := Option.map_eq_some_iff.1 q; cellV_inj b ▸ a, fun q => by rw [q]; rfl⟩
  · rw [h.field, bytesV, List.map_map]; rfl
  rw [h.field, ← q1, h.origin, First, tk]
  constructor
  · rintro ⟨pre', x', post', hx, a, b, d⟩
    obtain ⟨pre, rest, e3, rfl, q⟩ := List.map_eq_append_iff.1 hx
    obtain ⟨x, post, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 q
    exact ⟨os, pre, x, post, e1, e3, (A ..).1 a, fun z hz q => b _ (List.mem_map_of_mem hz) ((A ..).2 q),
      fun u hu => (all u).1 (d _ (List.mem_map_of_mem hu))⟩
  · rintro ⟨os', pre, x, post, e2, e3, a, b, d⟩
    cases Result.ok_injective (e1.symm.trans e2)
    refine ⟨pre.map offerV, offerV x, post.map offerV, by simp [e3], (A ..).2 a, fun z hz q => ?_, fun u hu => ?_⟩
    · obtain ⟨z, m, rfl⟩ := List.mem_map.1 hz; exact b z m ((A ..).1 q)
    · obtain ⟨u, m, rfl⟩ := List.mem_map.1 hu; exact (all u).2 (d u m)

theorem Rel.for (h : Rel c o o') {i y'} (f : o'.For (cfgV c) i y') : ∃ y, cellV y = y' ∧ Runs.For c o i y := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? f.1)
  exact ⟨y, rfl, (h.for_iff ..).1 f⟩

theorem Rel.chose (h : Rel c o o') {dg ext} (hc : o'.Chose (cfgV c) dg ext) : Runs.Chose c o dg ext := by
  obtain ⟨i, y', f, rfl, rfl⟩ := hc
  obtain ⟨y, rfl, g⟩ := h.for f
  exact ⟨i, y, g, rfl, rfl⟩

theorem Rel.keyOk (h : Rel c o o') {p e'} (hk : KeyOk (cfgV c) o' p e') :
    ∃ d e, entryV e = e' ∧ Runs.Current c o d e ∧ Runs.Chose c o p.digest p.ext := by
  obtain ⟨⟨-, -, d', hu, hkey, -, hch⟩, he, -, a, b⟩ := hk
  obtain ⟨d, rfl, u⟩ := h.uses hu
  obtain ⟨e, rfl, q, z⟩ := h.current d (hkey.2 _ he)
  exact ⟨d, e, rfl, ⟨u, q, z, entryOk_wf a, UScalar.eq_of_val_eq b⟩, h.chose hch⟩

theorem Rel.counted (h : Rel c o o') (hc : Counted (cfgV c) o') : Runs.Counted c o := by
  obtain ⟨old, t, h1, h2, h3⟩ := hc
  obtain ⟨a, ev, m, ha, he⟩ := h.pair h3
  obtain ⟨x, y, z, rfl, hx, rfl, hz⟩ := inv_swap ha
  obtain rfl := inv_flag he
  obtain rfl : x = 3#u8 := byte_eq hx
  obtain ⟨r, e1, q1⟩ := ok_of (c_read_times y.deref)
  obtain ⟨r', e2, q2⟩ := ok_of (c_read_times z.deref)
  rw [deref_val'] at q1 q2
  obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 (q1.trans h1)
  rw [h.now] at h2 hz
  have ok : Rec.TimesOk (recent (u.val.map (·.val)) o.now.val ++ [o.now.val]) := by
    have := h.ok.failures
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with q | q
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_filter.1 q).1
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hs
      split <;> scalar_tac
    · rw [List.mem_singleton.1 q]; scalar_tac
  rw [← vV_eq, hz] at q2
  obtain ⟨u', rfl, q⟩ := Option.map_eq_some_iff.1 (q2.trans (Rec.readTimes_enc ok))
  exact ⟨y, z, u, u', m, e1, e2, h2, q⟩

theorem Rel.lists (h : Rel c o o') : Runs.inputs o.cur = (ins o'.cur).map Inp.bytes ∧ Runs.results o.cur = results o'.cur ∧
    Runs.outputs o.cur = outsOf o'.cur ∧ ∀ y ∈ outsOf o'.cur, y.length = num(digestBytes) := by
  have := h.cur
  generalize o.cur = l at this
  generalize o'.cur = l' at this
  induction this with
  | nil => exact ⟨rfl, rfl, rfl, nofun⟩
  | @cons x y _ _ a _ ih =>
    obtain ⟨a0, e⟩ := x
    obtain ⟨a', e'⟩ := y
    obtain ⟨h1, rfl⟩ : actionV a0 = a'.bytes ∧ e' = evOf a' e := a
    cases a0 <;> cases a' <;> try first | exact ih | (exfalso; cases h1; done)
    case Blind.blind =>
      obtain ⟨q, -⟩ := BAction.blind.inj h1
      refine ⟨by rw [Runs.inputs, ins, List.map_append, ih.1, ← q]; rfl, ?_, ih.2.2⟩
      cases e <;> first | exact ih.2.1 | exact congrArg (· ++ _) ih.2.1
    case Finalize.finalize =>
      refine ⟨ih.1, ih.2.1, ?_⟩
      cases e
      case Outputs ys =>
        refine ⟨congrArg (· ++ _) ih.2.2.1, fun y hy => (List.mem_append.1 hy).elim (ih.2.2.2 y) fun q => ?_⟩
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 q; simp
      all_goals exact ih.2.2

theorem Rel.drawn (h : Rel c o o') {ns} (hd : Drawn (cfgV c) o' ns) : ∀ n ∈ ns, n.length = 32 := by
  obtain ⟨a, ev, -, -, qe⟩ := h.pair hd.1
  obtain ⟨r, -, h32, rfl⟩ := inv_nonces qe
  intro n hn
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
  have := List.mem_range.1 hj
  rw [List.length_take, List.length_drop]; omega

theorem input_of {p e n} (h : n.length = 32) : Runs.Input c p.digest e (inp (cfgV c) p (entryV e) n).bytes := ⟨n, h, rfl⟩

theorem responses_length {ks x y z} (p : getResponses ks x = some (y, z)) : y.length = ks.length := by
  induction ks generalizing x y with
  | nil => cases p; rfl
  | cons k ks ih =>
    obtain ⟨u, -, q⟩ := Option.bind_eq_some_iff.1 p
    obtain ⟨⟨v, w⟩, q', e⟩ := Option.map_eq_some_iff.1 q
    cases e; exact congrArg (· + 1) (ih q')

theorem split_some {b k n l} (h : L.split b k n = .ok l) : readResponses (List.replicate n k) b = some l := by
  change orElse _ (readResponses (List.replicate n k) b) = _ at h
  cases q : readResponses (List.replicate n k) b <;> rw [q] at h <;> cases h; rfl

theorem split_length {b k n l} (h : L.split b k n = .ok l) : l.length = n := by
  obtain ⟨x, -, q⟩ := Option.bind_eq_some_iff.1 (split_some h)
  obtain ⟨⟨y, z⟩, p, q'⟩ := Option.bind_eq_some_iff.1 q
  have : y = l := by dsimp only at q'; split at q' <;> cases q'; rfl
  exact this ▸ (responses_length p).trans List.length_replicate

theorem Rel.more (h : Rel c o o') : More (cfgV c) o' o'.pos o'.act :=
  h.reach.more h.ok.batch.1 fun _ _ _ _ => split_length

/-! ### The statements -/

theorem rust_blindOk : Runs.BlindOk := by
  intro c o xs tag hr ha
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨ys, ha', e1⟩ := of_blind (ha ▸ h.act :)
  obtain ⟨hi, p, e', ns, r, hp⟩ := h.reach.at ha'
  have g := h.more
  rw [hp] at hi g
  obtain ⟨h1, ⟨hk, hs⟩, h2, -, -, hc, hd, -, -, hall⟩ := hi
  obtain ⟨rfl, ht⟩ := Action.blind.inj h1
  obtain ⟨d, e, rfl, cur, ch⟩ := h.keyOk hk
  refine ⟨d, e, p.digest, cur, (held_eq h.hist).trans hs, by rw [show Runs.str tag = _ from ht]; exact ch,
    h.counted hc, fun xs' tag' hm => ?_⟩
  have fin : ∀ {zs : List (Inp Bytes)}, vsV xs'.val = zs.map Inp.bytes →
      (∀ z ∈ zs, ∃ n ∈ ns, inp (cfgV c) p (entryV e) n = z) → ∀ x ∈ xs'.val, Runs.Input c p.digest e (Runs.str x) := by
    intro zs q hz x hx
    obtain ⟨z, m, q'⟩ := List.mem_map.1 (q ▸ show vV x ∈ vsV xs'.val from List.mem_map_of_mem hx)
    obtain ⟨n, hn, rfl⟩ := hz z m
    rw [show Runs.str x = _ from q'.symm]; exact input_of (h.drawn hd n hn)
  rcases List.mem_cons.1 hm with q | q
  · rw [ha] at q; cases q
    exact ⟨rfl, fin e1 fun z hz => let ⟨n, a, b⟩ := List.mem_map.1 hz; ⟨n, List.mem_of_mem_drop (List.mem_of_mem_take a), b⟩⟩
  · obtain ⟨⟨_, ev⟩, m, rfl⟩ := List.mem_map.1 q
    obtain ⟨⟨a', ev'⟩, m', q, -⟩ := mem_left h.cur m
    obtain ⟨zs, rfl, e2⟩ := of_blind q
    exact ⟨vec_inj ((hall _ _ _ m').1.trans ht.symm), fin e2 fun z hz =>
      let ⟨n, a, b⟩ := List.mem_map.1 (g.2 ▸ mem_ins m' z hz); ⟨n, List.mem_of_mem_take a, b⟩⟩

theorem rust_oneTry : Runs.OneTry := by
  intro c o hr
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨a, b, d, e⟩ := oneTry _ _ _ _ _ h.ok.batch.1 (fun _ _ _ _ => split_length) _ h.reach
  obtain ⟨k1, k2, k3, -⟩ := kinds_eq h.act
  rw [k1, k2, k3, h.count fun _ _ q => (kinds_eq q).1, h.count fun _ _ q => (kinds_eq q).2.1,
    h.count fun _ _ q => (kinds_eq q).2.2.1, h.fails]
  refine ⟨fun q => ?_, fun q => ⟨?_, d q⟩, fun q => ?_⟩
  · simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    exact ⟨fun x hx => (q.elim a b x hx).1, fun x hx => (q.elim a b x hx).2⟩
  · cases hx : o'.act <;> simp only [hx, Action.isFinalize, reduceCtorEq] at q
    obtain ⟨hi, _, _, _, _, _, _, hp⟩ := h.reach.at hx
    rw [hp] at hi
    obtain ⟨-, -, -, -, -, -, -, _, _, _, _, _, m, -⟩ := hi
    exact (List.length_pos_of_mem (List.mem_filter.2 ⟨m, rfl⟩)).ne'
  · obtain ⟨x, q⟩ := e q; exact inv_fail (q ▸ h.act :)

theorem rust_postOk : Runs.PostOk := by
  intro c o u f b l hr ha
  obtain ⟨o', h⟩ := reach_rel hr
  have ha' := of_post (ha ▸ h.act :)
  obtain ⟨hi, p, e', ns, hp⟩ := h.reach.at ha'
  have g := h.more
  rw [hp] at hi g
  obtain ⟨-, hk, -, -, -, n⟩ := hi
  obtain ⟨⟨_, q⟩, -⟩ := g
  obtain ⟨d, e, rfl, cur, ch⟩ := h.keyOk hk
  have k : o.count Runs.isBlind = max 1 (cfgV c).count := (h.count fun _ _ q => (kinds_eq q).1).trans n
  refine ⟨by omega, d, e, p.digest, p.ext, cur, ch, (Action.post.inj (ha'.symm.trans q)).2.2.1.trans ?_⟩
  rw [h.lists.2.1, k, sent]
  exact if_congr (by omega) rfl rfl

theorem rust_urlOk : Runs.UrlOk := by
  intro c o hr
  obtain ⟨o', h⟩ := reach_rel hr
  have n : ∀ v : V, v.val ≠ [] ↔ vV v ≠ [] := fun v => by simp [bytesV]
  refine ⟨fun u f b l ha => ?_, fun u l ha => ?_⟩
  · have := (urlOk _ _ _ _ _ _ h.reach).1 _ _ _ _ (of_post (ha ▸ h.act :))
    split
    · rw [if_pos (show (cfgV c).requestUrl ≠ [] from (n _).1 ‹_›)] at this; exact vec_inj this
    · rw [if_neg (show ¬ (cfgV c).requestUrl ≠ [] from mt (n _).2 ‹_›)] at this; exact this
  · obtain ⟨hi, p, e', x, hp⟩ := h.reach.at (of_get (ha ▸ h.act :))
    rw [hp] at hi
    obtain ⟨d, e, rfl, cur, -⟩ := h.keyOk hi.2.1
    refine ⟨d, e, cur, (Action.get.inj hi.1).1.trans ?_⟩
    simp only [n]; rfl

theorem on_wallet {a} {a' : MAct} (e : actionV a = a'.bytes) (h : a'.onWallet) : Runs.OnWallet a := by
  cases a' <;> first | cases h | skip
  · obtain ⟨x, rfl, q⟩ := inv_read e; exact .inl (congrArg _ (byte_eq q))
  · obtain ⟨x, y, z, rfl, q, -⟩ := inv_swap e; exact .inr ⟨y, z, by rw [byte_eq (s := 2#u8) q]⟩

theorem of_wallet {a} {a' : MAct} (e : actionV a = a'.bytes) (n : a' ≠ .read 2 ∧ ∀ x y, a' ≠ .swap 2 x y)
    (h : Runs.OnWallet a) : a'.onWallet := by
  rcases h with rfl | ⟨x, y, rfl⟩ <;> cases a' <;> first | rfl | (cases e; done) | skip
  · exact absurd (congrArg _ (BAction.read.inj e).symm) n.1
  · exact (n.2 _ _ (by rw [← (BAction.swap.inj e).1]; rfl)).elim

theorem Rel.posted (h : Rel c o o') (p : ∃ x ∈ o'.cur, x.1.isPost) : o.count Runs.isPost ≠ 0 := by
  obtain ⟨x, m, q⟩ := p
  rw [h.count fun _ _ q => (kinds_eq q).2.1]
  exact (List.length_pos_of_mem (List.mem_filter.2 ⟨m, q⟩)).ne'

theorem rust_silent : Runs.Silent := by
  intro c o hr
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨a, b⟩ := silent _ _ _ _ _ _ h.reach
  refine ⟨fun n => (a fun q => n (byte_eq (h.op ▸ q))).imp (on_wallet h.act) fun e => ?_,
    fun q w => h.posted (b (by rw [h.op, q]; rfl) (of_wallet h.act (act_shape h.reach) w))⟩
  have := h.act
  revert e this
  cases o'.act <;> cases o.act <;> simp [Action.ends, actionV, Action.bytes]

theorem rust_oncePerVisit : Runs.OncePerVisit := by
  refine ⟨fun c o mv n hr hm s => ?_, fun c o field origin now n hr hm => ?_⟩ <;> obtain ⟨o', h⟩ := reach_rel hr
  · obtain ⟨n', e, h'⟩ := h.move mv
    obtain rfl : n' = n := Option.some.inj (e.symm.trans hm)
    exact (congrArg Memory.shown h'.mem).trans ((oncePerVisit _ _ _ _ _ o').1 _ ((congrArg Memory.shown h.mem).symm.trans s))
  · obtain ⟨n', e, h'⟩ := h.move (.begin 0#u8 field origin now)
    obtain rfl : n' = n := Option.some.inj (e.symm.trans hm)
    have := (oncePerVisit _ _ _ _ (cfgV c) o').2 (bytesV field.val) (bytesV origin.val) now.val
    have a := h'.act
    rw [← h.mem] at this
    change if o.mem.shown then _ else _ at this
    split at this
    · rw [if_pos ‹_›]
      obtain ⟨_, q⟩ := this
      exact inv_fail (a.trans (congrArg Action.bytes q))
    · rw [if_neg ‹_›]
      refine fun q => (congrArg Memory.shown h'.mem).trans (this ?_)
      rw [q] at a
      revert a
      simp only [moveOf, Obj.move]
      erw [start, if_neg (by decide), if_pos rfl]
      split
      · nofun
      · split
        · nofun
        · intro; rfl

theorem rust_oncePerPeriod : Runs.OncePerPeriod := by
  intro c o hr _ ha
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨k1, k2, -⟩ := kinds_eq h.act
  obtain ⟨-, i, y', old, t, f, h1, h2, h3⟩ := oncePerPeriod _ _ _ _ _ _ h.reach
    (ha.imp (k1 ▸ ·) (.imp (k2 ▸ ·) fun ⟨_, _, q⟩ => ⟨_, _, of_get (q ▸ h.act :)⟩))
  obtain ⟨y, -, f⟩ := h.for f
  obtain ⟨a, ev, m, ha, he⟩ := h.pair h3
  obtain ⟨x, v, z, rfl, hx, rfl, hz⟩ := inv_swap ha
  obtain rfl := inv_flag he
  obtain rfl : x = 0#u8 := byte_eq hx
  obtain ⟨r, e1, q1⟩ := ok_of (c_read_times v.deref)
  obtain ⟨r', e2, q2⟩ := ok_of (c_read_times z.deref)
  rw [deref_val'] at q1 q2
  obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 (q1.trans h1)
  rw [h.now] at h2 hz
  have len : (cfgV c).cells.length = c.cells.length := List.length_map _
  have ok : Rec.TimesOk (marked (u.val.map (·.val)) (cfgV c).cells.length i (tick (cfgV c) o.now.val)) := by
    refine ⟨by have := h.ok.cells.1; simp only [marked, List.length_map, List.length_range] at this ⊢; omega, fun t ht => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    split
    · exact lt_of_le_of_lt (min_le_right ..) (by decide)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases u.val[j]? <;> simp; scalar_tac
  rw [← vV_eq, hz] at q2
  obtain ⟨u', rfl, q⟩ := Option.map_eq_some_iff.1 (q2.trans (Rec.readTimes_enc ok))
  exact ⟨i, y, v, z, u, u', f, m, e1, e2, h2, len ▸ q⟩

theorem credV_inj : Function.Injective credV := by
  rintro ⟨⟨a, b, c, d, e⟩, f, g⟩ ⟨⟨a', b', c', d', e'⟩, f', g'⟩ h
  simp only [credV, credOf, tokenV, Cred.mk.injEq, Inp.mk.injEq, vV_eq, bytesV_inj] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  rw [UScalar.eq_of_val_eq h1, arr_inj h2, arr_inj h3, arr_inj h4, arr_inj h5,
    alloc.vec.Vec.ext _ _ h6, UScalar.eq_of_val_eq h7]

theorem pair_wf (g : record.Held) : (credV g).pair.1.WF := by
  simp [Token.WF, Cred.pair, credV, credOf, Inp.token, tokenV]; scalar_tac

theorem row_ok (g : record.Held) (h : (credV g).ext.length ≤ 256) : Rec.HeldOk (credV g).row :=
  ⟨pair_wf g, h, by show g.ends.val < _; scalar_tac⟩

theorem Rel.live (h : Rel c o o') {p : Plan} (e : p.now = o'.now) (y) :
    p.Live (cfgV c).kind.value (credV y) ↔ Runs.Live c o.now y :=
  and_congr ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩ (by rw [e, h.now]; rfl)

theorem rust_showOk : Runs.ShowOk := by
  intro c o hd hr ha
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨x, ha', e⟩ := of_header (ha ▸ h.act :)
  obtain ⟨hi, hp⟩ := h.reach.at ha'
  have g := h.more
  rw [show o'.pos = .idle from hp] at g hi
  obtain ⟨h0, p, old, w', v, ⟨⟨-, hn, hch, ht⟩, wl⟩, hq, m1, hv, hpk, m2⟩ := g x ha'
  · obtain ⟨hl, ⟨hr, hf⟩, -⟩ := pick_some hpk
    replace ht := ht.trans h.till
    have live := h.live hn
    obtain ⟨a, ev, n1, qa, qe⟩ := h.pair m1
    obtain ⟨r, rfl, hr2⟩ := inv_read qa
    obtain ⟨y, rfl, rfl, dec⟩ := inv_wallet qe
    obtain ⟨a, ev, n2, qa, qe⟩ := h.pair m2
    obtain ⟨s, y', z, rfl, hs, hy, hz⟩ := inv_swap qa
    obtain rfl := inv_flag qe
    obtain rfl : r = 2#u8 := byte_eq hr2
    obtain rfl : s = 2#u8 := byte_eq hs
    obtain rfl := vec_inj hy
    obtain ⟨w, e1, q1⟩ := ok_of (c_read_wallet y'.deref)
    obtain ⟨w₁, e3, q3⟩ := ok_of (c_read_wallet z.deref)
    rw [deref_val', ← vV_eq] at q1 q3
    obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 (q1.trans dec)
    have ok := dec_ok dec.symm
    have sb := pick_sub (cfgV c).kind.value p (walletV w).held
    obtain ⟨a', b', s1, s2, s3⟩ := pick_split hpk
    generalize (pick (cfgV c).kind.value p (walletV w).held).2 = rest at *
    have : decWallet (Wallet.bytes ⟨v, rest⟩) = some ⟨v, rest⟩ := by
      rw [decWallet, Wallet.bytes, Rec.readWallet_enc ⟨by simp only [top] at hv ⊢; omega, ?_, ?_⟩]
      · simp only [Option.map_some, List.map_map]; congr; exact List.map_id' _
      · have := sb.length_le; simp [walletV] at this ⊢; scalar_tac
      · intro t ht
        obtain ⟨t, hm, rfl⟩ := List.mem_map.1 ht
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (sb.subset hm)
        exact row_ok g (ok.2 _ (List.mem_map_of_mem hg))
    rw [hz, this] at q3
    obtain ⟨w₁, rfl, q4⟩ := Option.map_eq_some_iff.1 q3
    obtain ⟨a, t, e4, rfl, q⟩ := List.map_eq_append_iff.1 s1
    obtain ⟨g, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 q
    refine ⟨byte_eq (h.op ▸ h0), (credV g).pair.1, (credV g).ext, e, pair_wf g, hl.1, ?_, fun x hx =>
      let ⟨y, hy, q, _⟩ := mem_left h.cur hx; on_wallet q (wl y hy), _, _, w, w₁,
      a, g, b, n1, n2, e1, e3, e4, ?_, (live g).1 hl, ht ▸ hr, rfl, rfl, fun y hy q => s2 _ (List.mem_map_of_mem hy)
        ⟨(live y).2 q.1, ht ▸ q.2.1, q.2.2.1.trans hf.1, q.2.2.2.trans hf.2⟩⟩
    · rw [show (credV g).pair.1.digest = _ from hf.1, hf.2]; exact h.chose ⟨_, hch⟩
    · apply List.map_injective_iff.2 credV_inj
      rw [show w₁.held.val.map credV = rest from congrArg Wallet.held q4, s3, ← List.map_append, List.filter_map]
      exact congrArg _ (List.filter_congr fun y _ => by simp [live])

end Sylvanite.Impl.Tok.Cl
