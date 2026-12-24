import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MakingShare
/-! # Key generation: the later calls -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Key (keepAt moveSent passed after24 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
open Refine.MoulinHelpedSealed.Keys (Fails outer getD_nats points_of isStored blocks_of zip_map pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (piece_at list_all ofFn_blockAt lookup_self)
variable {G : Setup} {α : Type}

namespace Machine
variable (M : Machine G) (Beside : Wallet G → Held G → Here G → Place G → Prop)
/-- The code s stands for the process a: the inner state, the sum that is due, and the secret of the draw up to round 23. -/
def MakingAt (b : Wallet G) (s : moulin_helped.sealed.KeyGen) (stored : Bool) (a : Held G) : Prop :=
  ∃ H pl, InnerAt M.X (M.seeds M.i) M.home a.about.1 s.inner H pl ∧ Beside b a H pl ∧ stored = isStored pl ∧
    Waits s.layer ((M.beneath b a).dueAt a.proc) ∧
    (a.proc.depth ≤ 22 → bytes (show Octets from s.layer.secret).val = List.ofFn ((M.beneath b a).secret a.proc.source))
variable {M Beside} {b : Wallet G} {a c : Held G} {H H' : Here G} {pl pl' : Place G} {d : Bench G} {p : ℕ} {y inner : Bytes}
  {Mv : Wallet G → moulin_helped.sealed.Reshare → Bool → Held G → Prop} {s : moulin_helped.sealed.KeyGen} {stored : Bool} {rid : Option Dig} {age : ℕ}
theorem lasts (B : M.Besides Beside) : Lasts (M.MakingAt Beside) := fun b b' _ _ a e ⟨H, pl, n, h, st, due, sec⟩ => by
  have := ((wishes G M b).2.2.2.1 b' a.ring e (B.standing _ _ _ _ h).owns).2.2 a.about.1 [] []
  exact ⟨H, pl, n, B.lasts _ _ _ _ _ e h, st, by rw [beneath, this]; exact due, by rw [beneath, this]; exact sec⟩
/-- The answer where the code ends in silence. -/
def endsAt (M : Machine G) (d : Bench G) (p : ℕ) (rid : Option Dig) (age : ℕ) (w : Word G := .nothing) : Option (Said G × Bench G) :=
  some ({ word := w, mark := rid.map (MoulinHelped.Task.keygen M.home, ·, age) },
    { d with procs := update d.procs p (some (.using ⟨.keygen M.home, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none)) })
theorem agrees_ends {At o wd} (S : M.Seated b At Mv (.making s stored rid age) a) (D : Ends wd a o) (hw : wd = .nothing ∨ wd = .octets [1] := by exact .inl rfl) :
    M.Agrees b At Mv d p a (.reply y) (M.endsAt d p rid age wd) o := by
  obtain ⟨c, rfl, l, t, z, r⟩ := D
  obtain ⟨ht, hr, ha, -⟩ := S
  have e : rid = if c.proc.depth = 0 then none else some c.proc.rid := by
    rw [hr]
    by_cases u : a.proc.depth = 0
    · rw [if_pos u, if_pos (z.2 u)]
    · rw [if_neg u, if_neg fun v => u (z.1 v), r u]
  refine ⟨.using ⟨.keygen M.home, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none, [], ?_, .inl ⟨rfl, (t.trans ht).symm, e, ?_, by show (_ && _) = false; rw [l]; rfl⟩, .nil, nofun⟩
  · rw [endsAt, List.append_nil, t, ht, ← ha, e]; rcases hw with rfl | rfl <;> split <;> rfl
  · rw [e, ha]; dsimp only; split <;> simp [*]
theorem placing_key {ρ} (h : c.proc.t = .keygen ρ) (w) : M.placing c w = w := by
  cases w <;> try rfl
  exact if_neg (by rw [h]; nofun)
/-- The keys under which the channel seats the members. -/
def keysAt (M : Machine G) (b : Wallet G) (s : moulin_helped.sealed.KeyGen) (a : Held G) : Party G → Dig :=
  if a.proc.depth = 0 then M.heldBy s.inner.inner.ch else M.listed b a.ring
theorem row_all (h : M.Standing b a H) : Fixed.row a.proc = M.all := by rw [Fixed.row, taggers_all h.task]
/-- The reply y has passed the outer tests, the layer has given the seed and stands at l, and the inner round has the value q. -/
structure Hands (M : Machine G) (b : Wallet G) (a : Held G) (s : moulin_helped.sealed.KeyGen) (y inner : Bytes) (l : sealed.party.Layer) (q : Helped.Key.Gave) : Prop where
  (spent : Waits l none) (secret : a.proc.depth < 22 → l.secret = s.layer.secret)
  round : let R := (M.beneath b a).readingFor a.proc inner
    (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ x, q.1 = .Ok (.Done x m)) → HelpedLayer.Fits R M.i (M.keysAt b s a) q.2.inner.ch M.all [] m) →
      spec (moulin_helped.sealed.KeyGen.round (X := M.X.ext) s (slice y)) fun r => r.2.inner = q.2 ∧ match q.1 with
        | .Err a => r.1 = .Err a ∧ r.2.layer = l
        | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ Leaves R M.i (M.keysAt b s a) M.hedge q.2.inner.ch M.all [] false (bytes m.val) (bytes out.val) l r.2.layer
        | .Ok (.Done x m) => ∃ out, r.1 = .Ok (.Done x out) ∧ Leaves R M.i (M.keysAt b s a) M.hedge q.2.inner.ch M.all [] false (bytes m.val) (bytes out.val) l r.2.layer
variable {l : sealed.party.Layer} {s' : moulin_helped.keygen.KeyGen}
theorem Hands.aborts {u} (t : M.Hands b a s y inner l (.Err u, s')) : feeds M.X M.i d p (.making s false rid age) (.reply y) = M.endsAt d p rid age := by
  obtain ⟨⟨r, z⟩, q, -, rfl, -⟩ := spec_imp_exists (t.round (by simp))
  simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok q _
variable (I : Helped.ShutKey.InnerClaim G M.X) (B : M.Besides Beside)
include I B
/-- A message that leaves, and the state of the layer after it. -/
theorem leaves {q} {m : Octets} {r o} (h : Beside b a H pl) (t : M.Hands b a s y inner l (q, s')) (sn : M.Sends b a c (bytes m.val) r o)
    (n' : InnerAt M.X (M.seeds M.i) M.home a.about.1 s' H' pl') (h' : Beside b c H' pl')
    (sec : a.proc.depth ≤ 22 → bytes (show Octets from s.layer.secret).val = List.ofFn ((M.beneath b a).secret a.proc.source)) :
    let R := (M.beneath b a).readingFor a.proc inner
    HelpedLayer.Fits R M.i (M.keysAt b s a) s'.inner.ch M.all [] m ∧ HelpedLayer.digest s'.inner.ch.session = c.proc.rid ∧ ∃ w, o = some (w, c, r) ∧
      ∀ (out : Octets) l', Leaves R M.i (M.keysAt b s a) M.hedge s'.inner.ch M.all [] false (bytes m.val) (bytes out.val) l l' →
        .octets (bytes out.val) = printed M.i (formOf M.W) (faceOf c.proc.memory 0) (M.placing c w) ∧ ∀ k, M.MakingAt Beside b ⟨s', l'⟩ (isStored pl') { c with proc.age := k } := by
  intro R
  obtain ⟨bd, bs, ab, keep, w, rfl, pr⟩ := sn
  rw [← ab] at n'
  have sa := B.standing _ _ _ _ h; have sc := B.standing _ _ _ _ h'
  rw [← placing_key sc.task w] at pr
  have sh := I.shown _ _ _ _ _ _ n'
  obtain ⟨_, ch⟩ := sh.ch
  have c0 : c.proc.depth ≠ 0 := by omega
  have bg := sc.begun c0
  have n0 : H'.l.n ≠ 0 := sc.depth ▸ c0
  have rd : s'.inner.ch.round.val = a.proc.depth + 2 := by have := ch.round; rw [sh.start, ← sc.depth] at this; exact (Nat.add_zero _).symm.trans (this.trans (by omega))
  have sec' {l' : sealed.party.Layer} (e : l'.secret = l.secret) (u : c.proc.depth ≤ 22) :
      bytes (show Octets from l'.secret).val = List.ofFn ((M.beneath b c).secret c.proc.source) := by
    rw [e, t.secret (by omega), sec (by omega), bs]; rw [beneath, beneath, ab]; rfl
  refine ⟨fun three => ?_, Fixed.digest_of ((ch.session n0).trans bg.1), w, rfl, fun out l' lv => ?_⟩
  · have z : a.proc.depth ≠ 0 := by omega
    rw [keysAt, if_neg z, ← (keep z).2.1]
    exact ⟨seated_listed ch sh.task sc c0 rfl, by rw [← Rust.bytes_length]; exact (keep z).2.2⟩
  by_cases z : a.proc.depth = 0
  · rw [HelpedLayer.Leaves, if_neg (by omega)] at lv
    exact ⟨by rw [pr, if_pos z, lv.1], fun k => ⟨H', pl', n', B.aged _ _ _ _ k h', rfl, by
      show Waits l' ((M.beneath b c).dueAt c.proc)
      rw [Fixed.dueAt, if_pos (show c.proc.depth ≤ 1 by omega), lv.2]; exact t.spent, sec' (by rw [lv.2])⟩⟩
  have tg : HelpedLayer.tagging s'.inner.ch M.all [] = taggers c.proc.t c.proc.depth := by
    have kd : s'.inner.ch.group.kind = .KeyGen := ch.group.kind.trans (by rw [sh.task]; rfl)
    rw [HelpedLayer.tagging, if_neg (by rw [kd]; exact fun u => nomatch u.1), List.append_nil, sort_toFinset, taggers_all sc.task]
  have e : M.beneath b c = M.beneath b a := by rw [beneath, ab, (keep z).2.1]
  have ins : ∀ j ∈ taggers c.proc.t c.proc.depth, (M.beneath b a).In j := fun j u => by rwa [taggers_all sc.task] at u
  have ks : ∀ j ∈ taggers c.proc.t c.proc.depth, j ≠ (M.beneath b a).i → M.keysAt b s a j = (M.beneath b a).key j := fun j _ u => by
    rw [keysAt, if_neg z]; exact if_neg u
  rw [HelpedLayer.Leaves, if_pos (by omega), HelpedLayer.Seals, tg, show HelpedLayer.digest s'.inner.ch.view = _ from Fixed.digest_of ((ch.view n0).trans bg.2.1)] at lv
  have e₁ := Fixed.read_view_close (F := M.beneath b a) (purpose := []) (common := fun _ => []) (own := fun _ _ => (unframe inner).2) (listed := Fixed.row a.proc)
    (hedge := M.hedge) sa.member ins ks c.proc.th false (bytes m.val)
  have e₂ := Fixed.read_due (F := M.beneath b a) (purpose := []) (common := fun _ => []) (own := fun _ _ => (unframe inner).2) (listed := Fixed.row a.proc)
    sa.member ins ks c.proc.th
  refine ⟨by rw [pr, if_neg z, Fixed.printed_sealed, lv.1, e]; exact congrArg (fun u => Word.octets (closedBytes u)) e₁, fun k => ⟨H', pl', n', B.aged _ _ _ _ k h', rfl, ?_, sec' lv.2.2⟩⟩
  show Waits l' ((M.beneath b c).dueAt c.proc)
  rw [e, Fixed.dueAt, if_neg (show ¬ c.proc.depth ≤ 1 by omega)]
  exact e₂ ▸ lv.2.1
/-- A message after which a round is due. -/
theorem goes_on {m : Octets} {o} (S : M.Seated b (M.MakingAt Beside) Mv (.making s false rid age) a) (h : Beside b a H pl) (t : M.Hands b a s y inner l (.Ok (.Send m), s'))
    (sn : M.Sends b a c (bytes m.val) none o) (n' : InnerAt M.X (M.seeds M.i) M.home a.about.1 s' H' pl') (h' : Beside b c H' pl') (ns : isStored pl' = false)
    (sec : a.proc.depth ≤ 22 → bytes (show Octets from s.layer.secret).val = List.ofFn ((M.beneath b a).secret a.proc.source)) :
    M.Agrees b (M.MakingAt Beside) Mv d p a (.reply y) (feeds M.X M.i d p (.making s false rid age) (.reply y)) o := by
  obtain ⟨ft, id, w, rfl, lv⟩ := leaves I B h t sn n' h' sec
  obtain ⟨⟨r, x⟩, q, h1, out, rfl, h2⟩ := spec_imp_exists (t.round fun m' u => (show m = m' by simp_all) ▸ ft)
  obtain ⟨x, xl⟩ := x
  obtain rfl : x = s' := h1
  obtain ⟨e, at'⟩ := lv out _ h2
  have c0 : c.proc.depth ≠ 0 := by have := sn.1; omega
  have tc := (B.standing _ _ _ _ h').task
  refine ⟨.making ⟨x, xl⟩ false (some c.proc.rid) (age + 1), [], ?_, ⟨tc, (if_neg c0).symm, by rw [S.2.2.1]; exact (if_neg c0).symm, by rw [never_falls S.1, Bool.not_false, Bool.and_true]; exact ns ▸ at' _⟩, .nil, nofun⟩
  simp only [feeds, Bool.false_eq_true, if_false]
  refine (after_ok q _).trans ?_
  dsimp only
  rw [id, e, if_neg c0, tc, List.append_nil, S.2.2.1]; rfl
/-- The round that returns the share. -/
theorem stores (hS : M.Ok) {m : Octets} {x key v o} (S : M.Seated b (M.MakingAt Beside) Mv (.making s false rid age) a) (h : Beside b a H pl)
    (t : M.Hands b a s y inner l (.Ok (.Done x m), s')) (z : a.proc.depth ≠ 0) (home : key.committee = M.home)
    (sn : M.Sends b a c (bytes m.val) (some (renamed a.proc.rid key, v, ⟨fun j => if j ∈ G.members key.committee then a.ring j else none, ∅⟩)) o)
    (n' : InnerAt M.X (M.seeds M.i) M.home a.about.1 s' H' .stored) (h' : Beside b c H' .stored) {H₁ : Here G}
    (hx : ShareIs M.X x H₁.l.party key a.about.1 (Helped.Key.storedAt H₁ key v)) (hp : H₁.l.party = H'.l.party) (hd : H₁.l.digest = H'.l.digest) (hk : H₁.keys = H'.keys)
    (sec : a.proc.depth ≤ 22 → bytes (show Octets from s.layer.secret).val = List.ofFn ((M.beneath b a).secret a.proc.source)) :
    M.Agrees b (M.MakingAt Beside) Mv d p a (.reply y) (feeds M.X M.i d p (.making s false rid age) (.reply y)) o := by
  obtain ⟨ft, id, w, rfl, lv⟩ := leaves I B h t sn n' h' sec
  obtain ⟨⟨r, u⟩, q, h1, out, rfl, h2⟩ := spec_imp_exists (t.round fun m' u => (show m = m' by simp_all) ▸ ft)
  obtain ⟨u, ul⟩ := u
  obtain rfl : u = s' := h1
  obtain ⟨e, at'⟩ := lv out _ h2
  have c0 : c.proc.depth ≠ 0 := by have := sn.1; omega
  have sc := B.standing _ _ _ _ h'
  obtain ⟨er, eg, -⟩ := sn.2.2.2.1 z
  obtain ⟨wr, x', e₁, e₂, e₃, e₄, e₅, hd⟩ := holds hS sc c0 (rid := c.proc.rid) home (sn.2.2.1 ▸ hx) (hp.trans sc.party) hd hk
  rw [← er, ← eg]
  refine ⟨.making ⟨u, ul⟩ true (some c.proc.rid) (age + 1), [(renamed c.proc.rid key, x')], ?_,
    ⟨sc.task, (if_neg c0).symm, by rw [S.2.2.1]; exact (if_neg c0).symm, by rw [never_falls S.1, Bool.not_false, Bool.and_true]; exact at' _⟩, .cons hd .nil, fun _ u => by rw [List.mem_singleton.1 u, listing_key sc.task]; exact e₅⟩
  simp only [feeds, Bool.false_eq_true, if_false]
  refine (after_ok q _).trans ((after_ok e₁ _).trans ((after_ok e₂ _).trans ?_))
  dsimp only [Option.map_some]
  rw [id, e, if_neg c0, Option.elim_some, Option.elim_some, listing_key sc.task, sc.task, S.2.2.1, e₃, e₄, e₅]; rfl
theorem making_reply (hS : M.Ok) (kp : M.Keeps b) (once : Once b) (hy : y.length < 2 ^ 60) (S : M.Seated b (M.MakingAt Beside) Mv (.making s stored rid age) a) :
    M.Agrees b (M.MakingAt Beside) Mv d p a (.reply y) (feeds M.X M.i d p (.making s stored rid age) (.reply y)) (M.takes b d.armed a (.reply y)) := by
  obtain ⟨H, pl, n, h, rfl, due, sec⟩ := S.2.2.2
  have sa := B.standing _ _ _ _ h
  have sh := I.shown _ _ _ _ _ _ n
  obtain ⟨_, ch⟩ := sh.ch
  have hb := slice_bytes hy hS.wide
  have seat (inner) : HelpedLayer.Seated ((M.beneath b a).readingFor a.proc inner) s.inner.inner.ch M.all [] M.i (M.keysAt b s a) := by
    unfold keysAt; split
    exacts [seated_held ch sh.task sa.party rfl, seated_listed ch sh.task sa ‹_› rfl]
  have ls (inner) : ((M.beneath b a).readingFor a.proc inner).listed = M.all ++ [] := (row_all sa).trans (List.append_nil _).symm
  have C (inner) := claims hS ((M.beneath b a).readingFor a.proc inner) M.i (M.keysAt b s a) M.hedge
  have last {r} (st : isStored pl = true) (q : moulin_helped.sealed.KeyGen.confirm (X := M.X.ext) s (slice y) = .ok r) :
      feeds M.X M.i d p (.making s (isStored pl) rid age) (.reply y) = M.endsAt d p rid age (verdict r) := by
    simp only [feeds, st, if_true]; exact after_ok q _
  rcases outer (F := M.beneath b a) (a := a.proc) (M.keysAt b s a) hy (by rw [row_all sa]; exact (mem_sort _).2 sa.member) with ⟨inner, r, ps, ne, T⟩ | ⟨f, inner, u, T⟩
  swap
  · obtain ⟨k₁, k₂⟩ := HelpedLayer.made_refuses (incoming := slice y) (C inner).layer (seat inner) (ls inner) due (hb.symm ▸ T)
    have e : feeds M.X M.i d p (.making s (isStored pl) rid age) (.reply y) = M.endsAt d p rid age := by
      cases st : isStored pl with
      | true => obtain ⟨_, q, rfl⟩ := spec_imp_exists k₂; exact st ▸ last st q
      | false => obtain ⟨⟨x, z⟩, q, rfl⟩ := spec_imp_exists k₁; simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok q _
    rw [e, takes_fails sa _ f]
    exact agrees_ends S ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  have ln := congrArg List.length ps.whole
  simp only [List.length_append] at ln
  have mx := HelpedLayer.wide_max hS.wide
  let tail : Octets := .from (unbytes (r.flatMap List.ofFn)) (by rw [unbytes_length]; omega)
  have et : bytes tail.val = r.flatMap List.ofFn := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have ec : bytes (slice inner).val = inner := slice_bytes (by omega) hS.wide
  have nt : tail.val ≠ [] := fun u => by
    have := congrArg List.length et
    rw [u, HelpedLayer.flat_length fun x : Dig => x] at this
    exact ne (List.length_eq_zero_iff.1 (by simp at this; simpa using this))
  obtain ⟨k₁, k₂⟩ := HelpedLayer.made_passes (incoming := slice y) (cut := slice inner) (inner := inner) (tail := tail) (C inner).layer (seat inner) (ls inner) due (by rw [hb, et]; exact T)
    (bytes_injective (by rw [ec, bytes_take, hb, ps.whole, List.append_assoc, List.take_left]))
  have n₁ := I.listed _ _ _ _ _ _ tail n
  have rd : s.inner.inner.ch.round.val = a.proc.depth + 1 := by have := ch.round; rw [sh.start, ← sa.depth] at this; exact this
  obtain ⟨seed, l, ew, sp, sc, sd⟩ : ∃ seed l, sealed.party.Layer.wide_seed (X := M.X.ext) { s.layer with due := alloc.vec.Vec.new U8 } { s.inner.inner.ch with tail := tail } (slice inner) = .ok (seed, l) ∧
      Waits l none ∧ (a.proc.depth < 22 → l.secret = s.layer.secret) ∧ (a.proc.depth = 22 → HelpedLayer.digest seed =
        (M.beneath b a).asks (.seeds a.proc.source ((M.beneath b a).point (.hash (.view a.proc.th (unframe inner).1 r)))) 0) := by
    by_cases z : a.proc.depth = 22
    · have st := seat inner
      obtain ⟨⟨seed, l⟩, q, rfl, e⟩ := spec_imp_exists ((C inner).layer.wide { s.inner.inner.ch with tail := tail } _ [] { s.layer with due := alloc.vec.Vec.new U8 } none _ (slice inner)
        ⟨st.rising, st.few, st.old, st.new, st.number, st.me, st.keys⟩ due.spent (by show s.inner.inner.ch.round.val = 23; omega) (sec z.le) nt)
      refine ⟨seed, _, q, due.spent, fun u => by omega, fun _ => e.trans ?_⟩
      have few : r.length < 2 ^ 32 := by rw [ps.count, taggers_all sa.task]; have := hS.laid.card_le M.home; omega
      have : (unframe inner).1.length < 2 ^ 60 := by simp only [unframe, List.length_take, List.length_drop]; omega
      rw [Fixed.asks_seeds, Fixed.point_seeds sa.member, Fixed.point_view (by omega) few, ec, et,
        show bytes s.inner.inner.ch.view.val = _ from (ch.view (by rw [← sa.depth]; omega)).trans (sa.begun (by omega)).2.1]
      rfl
    · obtain ⟨⟨seed, l⟩, q, -, rfl⟩ := spec_imp_exists ((C inner).layer.wideElse { s.inner.inner.ch with tail := tail } { s.layer with due := alloc.vec.Vec.new U8 } (slice inner)
        (.inl (by show s.inner.inner.ch.round.val ≠ 23; omega)))
      exact ⟨seed, _, q, due.spent, fun _ => rfl, fun u => (z u).elim⟩
  have mq := B.replies b a H pl s.inner d.armed y inner r (HelpedLayer.digest seed) kp once h sh hy ps sd
  cases st : isStored pl with
  | true =>
    obtain ⟨v, q, cr⟩ := spec_imp_exists (I.confirm _ _ _ _ H pl (slice inner) n₁ nt)
    rw [← st, last st (k₁.trans q)]
    obtain rfl : pl = .stored := by cases pl <;> first | rfl | cases st
    try dsimp only at mq
    try dsimp only at cr
    rw [ec, show Helped.unframe inner = unframe inner from rfl] at cr
    generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cr
    rcases z with x | x
    · rcases v with _ | _
      · obtain ⟨-, _, u⟩ := cr.1 rfl; cases u
      · exact agrees_ends S mq
    · cases cr.2 ⟨rfl, x, rfl⟩; exact agrees_ends S mq (.inr rfl)
  | false =>
  rw [st] at S
  obtain ⟨q, eq, cq⟩ := spec_imp_exists (I.round _ _ _ _ H pl (slice inner) seed n₁ nt)
  have t : M.Hands b a s y inner l q := ⟨sp, sc, k₂ seed l q ew eq⟩
  dsimp only at mq cq
  rw [ec, et, show Helped.unframe inner = unframe inner from rfl] at cq
  generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cq
  generalize M.takes b d.armed a (.reply y) = w at mq ⊢
  obtain ⟨r', s'⟩ := q
  obtain ⟨x, wd⟩ | x := z
  · obtain ⟨-, u, er, -⟩ := cq
    obtain rfl : r' = _ := er
    rw [t.aborts]; exact agrees_ends S mq
  have cnt := sh.count
  dsimp only at mq cq
  rw [show Rust.fixed 64 seed.val = HelpedLayer.digest seed from rfl] at cq
  cases pl with
  | stored => cases st
  | early k =>
    simp only [Helped.ShutKey.Goes', Helped.ShutKey.EarlyGoes'] at cq; simp only [Goes] at mq
    generalize k _ _ = f at cq mq
    cases f with
    | ask u => exact cq.elim
    | fail => obtain rfl : r' = _ := cq.1; rw [t.aborts]; exact agrees_ends S mq
    | send u k' =>
      obtain ⟨so, m, er, em, -, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨c, sn, h'⟩ := mq so
      exact goes_on I B S h t (em ▸ sn) n' h' rfl sec
    | done κ =>
      obtain ⟨m, er, em, -, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨c, sn, h'⟩ := mq
      exact goes_on I B S h t (em ▸ sn) n' h' rfl sec
  | late sid keep k =>
    simp only [Helped.ShutKey.Goes', Helped.ShutKey.LateGoes'] at cq; simp only [Goes] at mq
    generalize Helped.Key.answered M.X (k _ _) = f at cq mq
    cases f with
    | done u => exact cq.elim
    | fail => obtain rfl : r' = _ := cq.1; rw [t.aborts]; exact agrees_ends S mq
    | send u k' =>
      obtain ⟨so, m, er, em, -, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨c, sn, h'⟩ := mq so
      exact goes_on I B S h t (em ▸ sn) n' h' rfl sec
    | ask u k' =>
      cases u <;> try exact cq.elim
      obtain ⟨ek, kf, x', m, er, hx, em, -, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨-, c, sn, h'⟩ := mq ek
      exact stores I B hS S h t (by rw [sa.depth]; have := cnt.1; omega) (by rw [kf]) (em ▸ sn) n' h' hx rfl rfl rfl sec
theorem making_feeds (hS : M.Ok) : M.Fed (M.MakingAt Beside) Mv 1 := fun b d p s a y sh kp ep mk _ S => by
  obtain ⟨s, stored, rid, age⟩ | _ | e := s
  rotate_left
  · cases mk
  · cases mk
  obtain ⟨H, pl, -, h, -⟩ := S.2.2.2
  rw [(wishes G M b).2.2.2.2 d.armed a y (.inl (by rw [S.1]; nofun))]
  dsimp only
  intro once
  cases y with
  | reply y => exact making_reply I B hS kp once sh S
  | _ => rw [takes_other (B.standing _ _ _ _ h) _ (by intro _ u; cases u)]; exact ⟨_, by rw [← ep, update_eq_self]; rfl, S, fun _ => by rw [never_falls S.1]; nofun⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
