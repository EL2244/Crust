import Refine.MoulinSealedBound.ChosenMoves.Proof.MovingLayer
import Refine.MoulinSealedBound.Keys.Proof.MakingShare
/-! # Resharing: the later calls -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs Here ChannelIs placeOf blockAt partyList CommitteeIs taskParts TaskIs greeted keyIn SharedIs keyHashAt)
open Refine.Moulin.ShutKey (keyAfter greeting)
open Refine.Moulin.ShutMove (InnerAt Shown listedKey MoveClaim)
open Refine.Moulin.Shut (bareCh)
open Refine.Moulin.Reshare (Pos kept summing afterSum afterGreet moved storing' afterStore)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Refine.MoulinSealed (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets first Reading)
open Aeneas.Std.WP
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}
open Machine.Move (Besides Standing Passes Drops Sends Goes GoesLate dueAt sealedOf)

def movedOn : Pos G → Bool | .stored _ => true | _ => false
theorem move_key {X : Tables} {x j key y z} (h : ShareIs (G := G) X x j key y z) (ρ rid no) : keyOf ρ rid no x = ⟨code rid, no, ρ, key.rho, key.t⟩ := by
  obtain ⟨-, -, -, t, e⟩ := h.shared
  have a : block 32 (bytes x.public.key.bytes.val) 0 = key.rho := funext fun k => by
    rw [e]; simp only [block, PK.encode_form, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have c : (fun n : Fin (6 * 256) => (((x.public.key.t.val.map (·.val)).getD n 0 : ℕ) : Fq)) = key.t := funext fun n => by
    rw [show x.public.key.t.val.map (·.val) = _ from t, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
    exact ZMod.natCast_zmod_val _
  rw [keyOf, a, c]
section
variable {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
theorem move_all (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) : placed (.reshare S key ρ) (everyone (.reshare S key ρ)) = partyList (.reshare S key ρ : MoulinMajority.Task G) := by
  rw [Sealed.OnBytes.ChosenMoves.placed, everyone, union_sdiff_cancel_right (MoulinMajority.disjoint_old_new ok), union_inter_cancel_right]; rfl
theorem move_news : placed (.reshare S key ρ) (Task.reshare S key ρ : MoulinMajority.Task G).receivers = (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := by
  rw [Sealed.OnBytes.ChosenMoves.placed, Finset.sdiff_self, inter_self, sort_empty]; rfl
theorem move_mem {j} : j ∈ partyList (.reshare S key ρ : MoulinMajority.Task G) ↔ j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G) := by
  rw [Moulin.mem_partiesOf, everyone, mem_union]
end
/-- The keys that a channel holds by place. -/
def heldAt (t : MoulinMajority.Task G) (c : channel.Channel) (j : Party G) : Dig := block 64 (bytes (show Octets from c.pair_keys).val) (placeOf t j)
theorem sits_held {c : channel.Channel} {e} {H : Here G} (ch : ChannelIs .live e 0 (bareCh c) H) :
    Sits c H.l.task.partyList H.l.task.receiverList H.l.party (heldAt H.l.task c) := by
  have g := ch.group; have ln := ((if_pos rfl).mp ch.keys).1
  have nd : (partyList H.l.task).Nodup := g.sound.nodup
  refine ⟨nd, g.sound.size_le, g.old, ⟨g.new.trans (by simp [Task.receiverList]), g.joining⟩, ?_, ?_⟩
  · rw [show c.me.val = placeOf H.l.task H.l.party from ch.me.trans (if_neg nofun)]; exact Moulin.party_at ch.member
  · have ln' : (bytes (show Octets from c.pair_keys).val).length = 64 * (partyList H.l.task).length := by rw [bytes_length]; exact ln
    conv_lhs => rw [← blocks_flat _ _ ln']
    exact (flat_places nd fun p => List.ofFn (block 64 (bytes (show Octets from c.pair_keys).val) p)).symm
theorem held_eq {c : channel.Channel} {e} {H : Here G} (ch : ChannelIs .live e 0 (bareCh c) H) {j} (m : j ∈ partyList H.l.task) (ne : j ≠ H.l.party) {k : Dig}
    (h : H.keys j = List.ofFn k) : heldAt H.l.task c j = k := by
  have ln := ((if_pos rfl).mp ch.keys).1
  have lt : placeOf H.l.task j < (partyList H.l.task).length := List.idxOf_lt_length_of_mem m
  refine List.ofFn_injective ((Keys.Machine.ofFn_blockAt ?_).trans ((((if_pos rfl).mp ch.keys).2 j m ne (by rw [h]; simp)).trans h))
  rw [bytes_length, show (show Octets from c.pair_keys).val.length = _ from ln]; omega

namespace Machine
variable (M : Machine G) (Beside : Wallet G → Refine.Moulin.Reshare.Fixed G → Held G → Here G → Pos G → Prop)
/-- The code s stands for the process a: the inner state, and the sum that is due. -/
def MovingAt (b : Wallet G) (s : sealed.party.Reshare) (stored : Bool) (a : Held G) : Prop :=
  ∃ q H y, InnerAt M.X q s.inner H y ∧ Beside b q a H y ∧ stored = movedOn y ∧ Waits s.layer (dueAt M b a)
variable {M Beside} {b : Wallet G} {q : Refine.Moulin.Reshare.Fixed G} {a c : Held G} {H H' : Here G} {pos pos' : Pos G} {d : Bench G} {p : ℕ} {y inner : Bytes}
  {s : sealed.party.Reshare} {t : MoulinMajority.Task G} {stored : Bool} {rid : Option Dig} {age : ℕ} {MakingAt : Wallet G → sealed.party.KeyGen → Bool → Held G → Prop}
theorem move_due (Wp : WishPart) {b'} (g : Grows b b') (o : M.Owns b a.ring) : dueAt M b' a = dueAt M b a := by
  have := ((Wp G M b).2.2.2.1 b' a.ring g o).2.1
  unfold dueAt Move.markFrom; simp only [this]
theorem move_lasts (Wp : WishPart) (B : Besides M Beside) : Lasts (M.MovingAt Beside) := fun _ _ _ _ _ g ⟨q, H, y, n, h, st, due⟩ =>
  ⟨q, H, y, n, B.lasts _ _ _ _ _ _ g h, st, (move_due Wp g (B.standing _ _ _ _ _ h).owns).symm ▸ due⟩
/-- The answer where the code ends with the word w. -/
def moveEnds (d : Bench G) (p : ℕ) (t : MoulinMajority.Task G) (w : Word G) (rid : Option Dig) (age : ℕ) : Option (Said G × Bench G) :=
  some ({ word := w, mark := rid.map (t, ·, age) }, { d with procs := update d.procs p (some (.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none)) })
theorem move_silent {At o wd} (ht : a.proc.t = t) (hr : rid = if a.proc.depth = 0 then none else some a.proc.rid) (ha : age = a.proc.age) (D : Move.Ends wd a o)
    (hw : wd = .nothing ∨ wd = .octets [1] := by exact .inl rfl) : M.Agrees b MakingAt At d p a (.reply y) (moveEnds d p t wd rid age) o := by
  obtain ⟨c, rfl, l, tc, z, r⟩ := D
  have e : rid = if c.proc.depth = 0 then none else some c.proc.rid := by
    rw [hr]
    by_cases u : a.proc.depth = 0
    · rw [if_pos u, if_pos (z.2 u)]
    · rw [if_neg u, if_neg fun v => u (z.1 v), r u]
  refine ⟨.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none, [], ?_, .inl ⟨rfl, (tc.trans ht).symm, e, ?_, l⟩, .nil, nofun⟩
  · rw [moveEnds, List.append_nil, tc, ht, ← ha, e]; rcases hw with rfl | rfl <;> split <;> rfl
  · rw [e, ha]; dsimp only; split <;> simp [*]
theorem move_row (s : Standing M b q a H) : Move.row a = partyList q.t := by rw [Move.row, s.task]; exact move_all s.ok
/-- The share of a new party, written and read back, is the record of the process c. -/
theorem move_holds (hS : M.Ok) (s : Standing M b q c H') (d : c.proc.depth ≠ 0) (new : M.i ∈ q.t.receivers) {x v}
    (h : ShareIs M.X x H.l.party { q.key with committee := q.ρ } q.new (Moulin.Reshare.storedAt q H v)) (hp : H.l.party = M.i) (hd : H.l.digest = H'.l.digest) (hk : H.keys = H'.keys) :
    letI := M.X.ext; let key : KeyInfo := { moved q.key q.ρ with runNo := code c.proc.rid }
    ∃ w x', committee.Share.write x = .ok w ∧ committee.Share.read (slice (bytes w.val)) = .ok (some x') ∧ keyOf M.home c.proc.rid q.key.keyNo x' = key ∧
      bytes x'.public.name.val = List.ofFn c.proc.th ∧ M.Holds b (key, x') (List.ofFn c.proc.th, key, v, ⟨fun j => if j ∈ G.members q.ρ then c.ring j else none, ∅⟩) ∧
      bytes x'.public.committee.bytes.val = q.new := by
  intro key
  have hm : M.home = q.ρ := (mem_filter.1 new).2
  let F := M.under b q.new ⟨fun j => if j ∈ G.members q.ρ then c.ring j else none, ∅⟩ (List.ofFn c.proc.th) [(M.i, key, v)]
  have hi : M.i ∈ G.members M.home := mem_filter.2 ⟨mem_univ _, rfl⟩
  have ls : M.Listed q.new M.home := hm ▸ s.listed
  have g : F.Good := ⟨⟨hS.laid, ls.formed, fun _ => List.length_ofFn, hS.wide⟩, hS.sized,
    fun y m => by rw [List.mem_singleton.1 m]; exact hm.symm, fun y m _ => by rw [List.mem_singleton.1 m]; exact ⟨h.rest, hi⟩⟩
  have bg := s.begun d
  have inj := (hS.laid.ok.2 M.home).1.injOn
  have h₁ := h.renumber (key' := key) rfl rfl rfl
  rw [hp] at h₁
  have h₂ : ShareIs M.X x M.i key F.N.committee (record F.N M.i F.store key v) := by
    refine ⟨?_, ⟨by simp only [record], by simp only [record]⟩, h₁.home, h₁.index, h₁.modP, h₁.modQ, h₁.rest, h₁.keys.trans (List.flatMap_congr fun p m => ?_), record_sized _ _ _ _ _⟩
    · have := h₁.shared
      rwa [show (Moulin.Reshare.storedAt q H v).view = List.ofFn c.proc.th from hd.trans bg.2.1] at this
    have m' : p + 1 ∈ (G.members M.home).image G.point := by
      rw [hS.laid.dense]; have := List.mem_range.1 m; rw [show key.committee = M.home from hm.symm] at this; exact mem_Icc.2 ⟨by omega, this⟩
    obtain ⟨j, hj, e⟩ := mem_image.1 m'
    have cm : G.members (G.committee H.l.party) = G.members M.home := by rw [hp]
    rw [← e]
    refine Eq.trans ?_ (Fixed.record_key (F := F) g hi hj).symm
    simp only [Moulin.Reshare.storedAt, Fixed.listedKey]
    by_cases u : j = M.i
    · rw [dif_neg, if_pos (show j = F.i from u)]; · simp
      rintro ⟨k, mk, ek⟩
      rw [cm, hp] at mk
      exact ne_of_mem_erase mk ((inj (mem_of_mem_erase mk) hj ek).trans u)
    · have ex : ∃ k ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point k = G.point j := ⟨j, by rw [cm, hp]; exact mem_erase.2 ⟨u, hj⟩, rfl⟩
      rw [dif_pos ex, inj (cm ▸ mem_of_mem_erase ex.choose_spec.1) hj ex.choose_spec.2, hk, bg.2.2 j (mem_union_right _ (hm ▸ hj :)) u, if_neg (show ¬ j = F.i from u)]
      show _ = List.ofFn (M.keyAt b j (if _ then _ else _))
      rw [if_pos (hm ▸ hj)]
  have S := Moulin.storage M.X hS.laid
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (S.write x M.i _ _ _ h₂)
  obtain ⟨r, er, -, -, rd⟩ := spec_imp_exists (S.read (slice (bytes w.val)))
  obtain ⟨x', rfl, h₃⟩ := rd x M.i _ _ _ h₂ ((bytes_slice' (by rw [bytes_length]; exact w.property)).trans bw)
  have eb : bytes x'.public.committee.bytes.val = q.new := h₃.shared.2.1.1
  exact ⟨w, x', ew, er, by rw [move_key h₃, hm]; rfl, h₃.shared.1, ⟨rfl, h₃.shared.1.symm, Keys.points_of h₃, fun j k m => s.owns j k (by
    dsimp only at m; split at m; exacts [m, nomatch m]), by rw [eb]; exact ls, by rw [eb]; exact g, fun j u => if_neg (hm ▸ u), by rw [eb]; exact h₃⟩, eb⟩

/-- The reply has passed the outer tests, and the inner round has the value r. -/
structure MoveHands (M : Machine G) (q : Refine.Moulin.Reshare.Fixed G) (a : Held G) (s : sealed.party.Reshare) (y : Bytes) (r : Moulin.Reshare.Out) : Prop where
  kept : ∀ z, r.1 = .Ok z → a.proc.depth ≠ 0 → r.2.ch.round.val = a.proc.depth + 2 ∧ r.2.ch.group.kind = .Reshare ∧ digest r.2.ch.session = a.proc.rid ∧
    Sits r.2.ch q.t.partyList q.t.receiverList M.i (heldAt q.t s.inner.ch)
  round : (∀ m, (r.1 = .Ok (.Send m) ∨ ∃ u, r.1 = .Ok (.Done u m)) → 3 ≤ r.2.ch.round.val →
      Sits r.2.ch q.t.partyList q.t.receiverList M.i (heldAt q.t s.inner.ch) ∧ 48 + m.val.length ≤ 2 ^ 25) →
    ∃ v, sealed.party.Reshare.round (X := M.X.ext) s (slice y) = .ok v ∧ let z := { s.layer with due := alloc.vec.Vec.new U8 }; match r.1 with
      | .Err a => v.1 = .Err a
      | .Ok (.Send m) => v.2.inner = r.2 ∧ ∃ out, v.1 = .Ok (.Send out) ∧
          Parts M.X (Move.num a) (heldAt q.t s.inner.ch) M.i r.2.ch q.t.partyList q.t.receiverList false (bytes m.val) (bytes out.val) z v.2.layer
      | .Ok (.Done (some u) m) => v.2.inner = r.2 ∧ ∃ out, v.1 = .Ok (.Done (some u) out) ∧
          Parts M.X (Move.num a) (heldAt q.t s.inner.ch) M.i r.2.ch q.t.partyList q.t.receiverList false (bytes m.val) (bytes out.val) z v.2.layer
      | .Ok (.Done none m) => v.2.inner.ch.session = r.2.ch.session ∧ ∃ out z', v.1 = .Ok (.Done none out) ∧
          Parts M.X (Move.num a) (heldAt q.t s.inner.ch) M.i r.2.ch q.t.partyList q.t.receiverList true (bytes m.val) (bytes out.val) z z'
variable {s' : reshare.Reshare}
theorem MoveHands.aborts {u} (h : M.MoveHands q a s y (.Err u, s')) : feeds M.X M.i d p (.moving s t false rid age) (.reply y) = moveEnds d p t .nothing rid age := by
  obtain ⟨⟨r, z⟩, e, rfl⟩ := h.round (by simp)
  simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok e _
/-- A message that leaves, and the sum that is due after it. -/
theorem move_leaves {last m out r o l l'} (sa : Standing M b q a H) (sh : Shown M.X q s.inner H pos) (sn : Sends M b a c last m r o)
    (first : a.proc.depth = 0 → s'.ch.round.val = 2) (later : a.proc.depth ≠ 0 → s'.ch.round.val = a.proc.depth + 2 ∧ s'.ch.group.kind = .Reshare ∧ digest s'.ch.view = c.proc.th)
    (w : Waits l none) (v : Parts M.X (Move.num a) (heldAt q.t s.inner.ch) M.i s'.ch q.t.partyList q.t.receiverList last m out l l') :
    ∃ x, o = some (x, c, r) ∧ .octets out = printed M.i (formOf M.W) (faceOf c.proc.memory 0) (M.placing c x) ∧ Waits l' (dueAt M b c) := by
  obtain ⟨ct, cd, -, -, keep, x, rfl, pr⟩ := sn
  refine ⟨x, rfl, ?_⟩
  unfold Parts at v
  dsimp only at v
  by_cases z : a.proc.depth = 0
  · rw [if_neg (by rw [first z]; omega)] at v
    exact ⟨by rw [pr, if_pos z, v.1], by rw [dueAt, if_pos (by omega), v.2]; exact w⟩
  obtain ⟨rd, kd, vw⟩ := later z
  have pe : (if s'.ch.group.kind = .Reshare ∧ 7 ≤ s'.ch.round.val then q.t.receiverList else q.t.partyList ++ q.t.receiverList).filter (· ≠ M.i) = Move.peers M c := by
    rw [Move.peers, ct, sa.task, cd, rd]
    congr 1
    by_cases u : 6 ≤ a.proc.depth + 1
    · rw [if_pos ⟨kd, by omega⟩]; exact ((congrArg (Sealed.OnBytes.ChosenMoves.placed q.t) (if_pos u)).trans move_news).symm
    · rw [if_neg fun k => u (by omega)]; exact ((congrArg (Sealed.OnBytes.ChosenMoves.placed q.t) (if_neg u)).trans (move_all sa.ok)).symm
  have ks : ∀ j ∈ Move.peers M c, heldAt q.t s.inner.ch j = M.keyAt b j (c.ring j) := fun j u => by
    rw [← pe] at u
    obtain ⟨u, ne⟩ := List.mem_filter.1 u
    have u' : j ∈ partyList q.t := by split at u; exacts [List.mem_append_right _ u, u]
    have ne : j ≠ M.i := by simpa using ne
    rw [(keep z).2.1, ← sh.task]
    exact held_eq sh.ch (sh.task ▸ u') (sa.party ▸ ne) ((sa.begun z).2.2 j (move_mem.1 u') ne)
  have nu : Move.num a = Move.num c := by funext j; rw [Move.num, Move.num, ct]
  rw [if_pos (by omega), pe, vw, closing_congr ks, dueOf_congr ks, nu] at v
  exact ⟨by rw [pr, if_neg z, v.1]; rfl, by rw [dueAt, if_neg (by omega)]; exact v.2⟩
variable (I : MoveClaim G M.X) (B : Besides M Beside)
include I B
theorem move_after {last m r o z} (t : M.MoveHands q a s y (.Ok z, s')) (sn : Sends M b a c last m r o) (n' : InnerAt M.X q s' H' pos') (h' : Beside b q c H' pos') :
    digest s'.ch.session = c.proc.rid ∧ (a.proc.depth = 0 → s'.ch.round.val = 2) ∧
      (a.proc.depth ≠ 0 → s'.ch.round.val = a.proc.depth + 2 ∧ s'.ch.group.kind = .Reshare ∧ digest s'.ch.view = c.proc.th) := by
  have sc := B.standing _ _ _ _ _ h'; have sh := I.shown _ _ _ _ n'
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  have n0 : H'.l.n ≠ 0 := sc.depth ▸ c0
  refine ⟨Fixed.digest_of ((sh.ch.session n0).trans (sc.begun c0).1), fun u => ?_, fun u => ⟨(t.kept _ rfl u).1, (t.kept _ rfl u).2.1, Fixed.digest_of ((sh.ch.view n0).trans (sc.begun c0).2.1)⟩⟩
  have := sh.ch.round
  rw [sh.plain.1, ← sc.depth, sn.2.1, u] at this; exact this
/-- A message after which a round is due. -/
theorem move_on {m : Octets} {o} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos) (sh : Shown M.X q s.inner H pos) (lit : s.layer.on = true)
    (k : M.MoveHands q a s y (.Ok (.Send m), s')) (sn : Sends M b a c false (bytes m.val) none o) (n' : InnerAt M.X q s' H' pos') (h' : Beside b q c H' pos')
    (ns : movedOn pos' = false) : M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h
  obtain ⟨id, f₁, f₂⟩ := move_after I B k sn n' h'
  obtain ⟨⟨r, x, xl⟩, e, rfl, out, rfl, v⟩ := k.round fun m' u three => by
    have z : a.proc.depth ≠ 0 := fun z => by have := f₁ z; dsimp only at three; omega
    exact ⟨(k.kept _ rfl z).2.2.2, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, du⟩ := move_leaves sa sh sn f₁ f₂ (l := { s.layer with due := alloc.vec.Vec.new U8 }) ⟨lit, rfl⟩ v
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  refine ⟨.moving ⟨x, xl⟩ t false (some c.proc.rid) (age + 1), [], ?_,
    ⟨sn.1.trans S.1, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, q, H', pos', n', B.aged _ _ _ _ _ _ h', ns.symm, du⟩, .nil, nofun⟩
  simp only [feeds, Bool.false_eq_true, if_false]
  refine (after_ok e _).trans ?_
  dsimp only
  rw [id, pr, if_neg c0, sn.1, S.1, List.append_nil, S.2]; rfl
omit I in
/-- The last message of an old party. -/
theorem move_last {m : Octets} {o} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos) (sh : Shown M.X q s.inner H pos) (lit : s.layer.on = true)
    (k : M.MoveHands q a s y (.Ok (.Done none m), s')) (sn : Sends M b a c true (bytes m.val) none o) (z : a.proc.depth ≠ 0) (vw : digest s'.ch.view = c.proc.th) :
    M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h
  obtain ⟨k₁, k₂, id, k₄⟩ := k.kept _ rfl z
  obtain ⟨⟨r, x, xl⟩, e, es, out, xl', rfl, v⟩ := k.round fun m' u _ => ⟨k₄, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, -⟩ := move_leaves sa sh sn (fun u => (z u).elim) (fun _ => ⟨k₁, k₂, vw⟩) (l := { s.layer with due := alloc.vec.Vec.new U8 }) ⟨lit, rfl⟩ v
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  refine ⟨.using ⟨t, some c.proc.rid, age + 1, .dropped⟩ none, [], ?_, .inl ⟨rfl, (sn.1.trans S.1).symm, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, sn.2.2.1⟩, .nil, nofun⟩
  simp only [feeds, Bool.false_eq_true, if_false]
  refine (after_ok e _).trans ?_
  dsimp only at id es ⊢
  rw [es, id, pr, if_neg c0, sn.1, S.1, List.append_nil, S.2, (sn.2.2.2.2.1 z).1]; rfl
/-- The round that returns the share of a new party. -/
theorem move_stores (hS : M.Ok) {m : Octets} {x v o keep} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos) (sh : Shown M.X q s.inner H pos)
    (lit : s.layer.on = true) (k : M.MoveHands q a s y (.Ok (.Done (some x) m), s')) (z : a.proc.depth ≠ 0) (new : M.i ∈ q.t.receivers)
    (sn : Sends M b a c false (bytes m.val) (some ({ moved q.key q.ρ with runNo := code a.proc.rid }, v, ⟨fun j => if j ∈ G.members q.ρ then a.ring j else none, ∅⟩)) o)
    (n' : InnerAt M.X q s' H' (.stored keep)) (h' : Beside b q c H' (.stored keep)) {H₁ : Here G}
    (hx : ShareIs M.X x H₁.l.party { q.key with committee := q.ρ } q.new (Moulin.Reshare.storedAt q H₁ v)) (hp : H₁.l.party = H'.l.party) (hd : H₁.l.digest = H'.l.digest)
    (hk : H₁.keys = H'.keys) : M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h; have sc := B.standing _ _ _ _ _ h'
  obtain ⟨id, f₁, f₂⟩ := move_after I B k sn n' h'
  obtain ⟨⟨r, u, ul⟩, e, rfl, out, rfl, pv⟩ := k.round fun m' u _ => ⟨(k.kept _ rfl z).2.2.2, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, du⟩ := move_leaves sa sh sn f₁ f₂ (l := { s.layer with due := alloc.vec.Vec.new U8 }) ⟨lit, rfl⟩ pv
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  obtain ⟨er, eg, -⟩ := sn.2.2.2.2.1 z
  obtain ⟨wr, x', e₁, e₂, e₃, e₄, hd, e₅⟩ := move_holds hS sc c0 new hx (hp.trans sc.party) hd hk
  have e₆ : bytes x'.public.committee.bytes.val = Sealed.OnBytes.ChosenMoves.listing c.proc.t c.about M.i := by
    rw [e₅, sc.fixed.1, Sealed.OnBytes.ChosenMoves.listing, if_pos (sc.task ▸ new)]
  rw [← er, ← eg]
  refine ⟨.moving ⟨u, ul⟩ t true (some c.proc.rid) (age + 1), [(_, x')], ?_,
    ⟨sn.1.trans S.1, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, q, H', _, n', B.aged _ _ _ _ _ _ h', rfl, du⟩, .cons hd .nil, fun y m => by rw [List.mem_singleton.1 m]; exact e₆⟩
  simp only [feeds, Bool.false_eq_true, if_false]
  refine (after_ok e _).trans ((after_ok e₁ _).trans ((after_ok e₂ _).trans ?_))
  obtain rfl : t = q.t := S.1.symm.trans sa.task
  dsimp only [Option.map_some, Sealed.OnBytes.ChosenMoves.keyIn, Option.elim_some] at id ⊢
  rw [id, pr, if_neg c0, ← e₆, sc.task, S.2, e₃, e₄]; rfl
theorem move_late (hS : M.Ok) {H₁ keep f r o} (S : a.proc.t = t ∧ age = a.proc.age) (hr : rid = if a.proc.depth = 0 then none else some a.proc.rid)
    (h : Beside b q a H pos) (sh : Shown M.X q s.inner H pos) (lit : s.layer.on = true) (k : M.MoveHands q a s y r) (z : a.proc.depth ≠ 0)
    (vw : ∀ u, r.1 = .Ok u → List.ofFn (digest r.2.ch.view) = H₁.l.digest) (cq : Moulin.ShutMove.WentLate' M.X q H₁ keep f r) (mq : GoesLate M b Beside q a H₁ keep f o) :
    M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  obtain ⟨r', s'⟩ := r
  cases f with
  | done u => exact cq.elim
  | fail => obtain rfl : r' = _ := cq.1; rw [k.aborts]; exact move_silent S.1 hr S.2 mq
  | send u k' =>
    obtain ⟨so, m, em, c⟩ := cq
    obtain ⟨c', sn, dg, nx⟩ := mq so
    by_cases la : (H₁.sending (u.body keep) u.echo u.lists u.spread u.step).IsLast
    · obtain rfl : r' = _ := ((if_pos la).mp c).1
      rw [decide_eq_true la, ← em] at sn
      exact move_last B S h sh lit k sn z (List.ofFn_injective ((vw _ rfl).trans dg))
    · obtain ⟨rfl, n'⟩ : r' = _ ∧ _ := (if_neg la).mp c
      rw [decide_eq_false la, ← em] at sn
      exact move_on I B S h sh lit k sn n' (nx la) rfl
  | ask u k' =>
    cases u <;> try exact cq.elim
    obtain ⟨kf, ek, m, x, er, em, n', hx⟩ := cq
    obtain rfl : r' = _ := er
    obtain ⟨-, new, c, sn, h'⟩ := mq kf ek
    rw [kf, ← em] at sn
    exact move_stores I B hS S h sh lit k z new sn n' h' hx rfl rfl rfl
theorem move_reply (Wp : WishPart) (hS : M.Ok) (kp : M.Keeps b) (hy : y.length < 2 ^ 60)
    (S : M.Seated b MakingAt (M.MovingAt Beside) (.moving s t stored rid age) a) (once : Once (M.steps b d.armed a (.reply y)).2) :
    M.Agrees (M.steps b d.armed a (.reply y)).2 MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t stored rid age) (.reply y))
      (M.steps b d.armed a (.reply y)).1 := by
  obtain ⟨ht, hr, ha, q, H, pos, n, h, rfl, due⟩ := S
  have sa := B.standing _ _ _ _ _ h
  have sh := I.shown _ _ _ _ n
  have st := sits_held sh.ch
  rw [sh.task, sa.party] at st
  have cnt := sh.count
  have dis := disjoint_left.1 (MoulinMajority.disjoint_old_new sa.ok)
  have no : ∀ j ∈ q.t.partyList, Move.num a j = le 2 (G.point j) := fun j m => by rw [Move.num, Sealed.OnBytes.ChosenMoves.number, sa.task, if_neg (dis ((mem_sort _).1 m))]; rfl
  have nn : ∀ j ∈ q.t.receiverList, Move.num a j = le 2 (G.point j + 128) := fun j m => by rw [Move.num, Sealed.OnBytes.ChosenMoves.number, sa.task, if_pos ((mem_sort _).1 m)]
  have drops : (∀ inner l, ¬ Passes M b a y inner l) → Drops a (M.steps b d.armed a (.reply y)).1 := fun f => by
    rw [B.fails b q a H pos d.armed y h hy f]; exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  cases sd : movedOn pos with
  | true =>
    obtain ⟨keep, rfl⟩ : ∃ keep, pos = .stored keep := by cases pos <;> first | exact ⟨_, rfl⟩ | cases sd
    have rw' := move_row sa
    have ends {r} (e : sealed.party.Reshare.confirm (X := M.X.ext) s (slice y) = .ok r) :
        feeds M.X M.i d p (.moving s t true rid age) (.reply y) = moveEnds d p t (verdict r) rid age := by simp only [feeds, if_true]; exact after_ok e _
    by_cases f : ∃ inner l, Passes M b a y inner l
    swap
    · obtain ⟨-, u, e⟩ := move_refuses (X := M.X) hS.wide st due hy fun inner l u => f ⟨inner, l, u.whole, by rw [rw']; exact u.count, by rw [rw']; exact u.own⟩
      rw [ends e]; exact move_silent ht hr ha (drops fun inner l u => f ⟨inner, l, u⟩)
    obtain ⟨inner, l, ps⟩ := f
    obtain ⟨tail, -, nt, ec, k₁, -⟩ := move_passes (X := M.X) hS.wide st due hy ⟨ps.whole, by have := ps.count; rwa [rw'] at this, by have := ps.own; rwa [rw'] at this⟩ no nn
    obtain ⟨r, e, cr⟩ := spec_imp_exists (I.confirm _ _ H _ (slice inner) (I.listed _ _ _ _ tail n) nt)
    have mq := B.replies b q a H _ s.inner d.armed y inner l 0 kp h sh hy ps once
    dsimp only at mq cr
    rw [ec, show Moulin.unframe inner = unframe inner from rfl] at cr
    rw [ends (k₁.trans e)]
    generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cr
    rcases z with x | x
    · rcases r with _ | _
      · obtain ⟨-, _, u⟩ := cr.1 rfl; cases u
      · exact move_silent ht hr ha mq
    · cases cr.2 ⟨rfl, x, rfl⟩; exact move_silent ht hr ha mq (.inr rfl)
  | false =>
  have d5 : a.proc.depth ≤ 5 := by
    rw [sa.depth]
    cases pos with
    | early => exact cnt.1.trans (by decide)
    | late => exact cnt.2
    | stored => cases sd
  have rw' := move_row sa
  by_cases f : ∃ inner l, Passes M b a y inner l
  swap
  · obtain ⟨⟨u, z, e⟩, -⟩ := move_refuses (X := M.X) hS.wide st due hy fun inner l u => f ⟨inner, l, u.whole, by rw [rw']; exact u.count, by rw [rw']; exact u.own⟩
    have : feeds M.X M.i d p (.moving s t false rid age) (.reply y) = moveEnds d p t .nothing rid age := by
      simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok e _
    rw [this]; exact move_silent ht hr ha (drops fun inner l u => f ⟨inner, l, u⟩)
  obtain ⟨inner, l, ps⟩ := f
  obtain ⟨tail, et, nt, ec, -, k₂⟩ := move_passes (X := M.X) hS.wide st due hy ⟨ps.whole, by have := ps.count; rwa [rw'] at this, by have := ps.own; rwa [rw'] at this⟩ no nn
  obtain ⟨r, eq, cq⟩ := spec_imp_exists (I.round _ _ H pos (slice inner) 0 (I.listed _ _ _ _ tail n) nt)
  have rd : s.inner.ch.round.val = a.proc.depth + 1 := by have := sh.ch.round; rw [sh.plain.1, ← sa.depth] at this; exact this
  have kept (z) (e : r.1 = .Ok z) (u : a.proc.depth ≠ 0) := move_keeps (G := G) hS.wide (x' := r.2) (z := z) (eq.trans (by rw [← e])) nt (by show s.inner.ch.round.val ≠ 1; omega)
  have k : M.MoveHands q a s y r := ⟨fun z e u => by
    obtain ⟨a₁, a₂, a₃, -, a₅⟩ := kept z e u
    exact ⟨a₁.trans (by show s.inner.ch.round.val + 1 = _; omega), by rw [a₃]; exact sh.ch.group.kind.trans (by rw [sh.task]; rfl),
      by rw [a₂]; exact Fixed.digest_of ((sh.ch.session (sa.depth ▸ u)).trans (sa.begun u).1), a₅ _ _ _ _ ⟨st.apart, st.few, st.old, st.new, st.me, st.keys⟩⟩, k₂ r eq⟩
  have mq := B.replies b q a H pos s.inner d.armed y inner l 0 kp h sh hy ps once
  have h₂ := B.lasts _ _ _ _ _ _ ((Wp G M b).2.1 _ (a.reads M.i M.W (.reply y) >>= a.take M.i M.W d.armed)).2 h
  change Beside (M.steps b d.armed a (.reply y)).2 _ _ _ _ at h₂
  dsimp only at mq cq
  rw [ec, et, show Moulin.unframe inner = unframe inner from rfl] at cq
  generalize M.steps b d.armed a (.reply y) = w at mq h₂ ⊢
  generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cq
  obtain ⟨x, wd⟩ | x := z
  · obtain ⟨r', s'⟩ := r
    obtain ⟨-, u, er, -⟩ := cq
    obtain rfl : r' = _ := er
    rw [k.aborts]; exact move_silent ht hr ha mq
  have vw (u : a.proc.depth ≠ 0) (z) (e : r.1 = .Ok z) :
      List.ofFn (digest r.2.ch.view) = (keyAfter M.X H q.kem 0 x (unframe inner).1 (l.flatMap List.ofFn)).l.digest := by
    have n0 : H.l.n ≠ 0 := sa.depth ▸ u
    rw [(kept z e u).2.2.2.1, ec]
    show _ = Moulin.Shut.shutView ..
    rw [Moulin.Shut.shutView, if_neg n0, ← et, ← sh.ch.view n0]; rfl
  dsimp only at mq cq
  cases pos with
  | stored => cases sd
  | late keep k' => exact move_late I B hS ⟨ht, ha⟩ hr h₂ sh due.1 k (by rw [sa.depth]; have := cnt.1; omega) (vw (by rw [sa.depth]; have := cnt.1; omega)) cq mq
  | early k' lock =>
    simp only [Moulin.ShutMove.Went'] at cq; simp only [Goes] at mq
    have zero (u : a.proc.depth = 0) : ∀ r l, k' r l = afterGreet H.l.task H.l.party r l := by
      obtain ⟨_, _, at', -⟩ := n
      have n0 : H.l.n = 0 := sa.depth ▸ u
      cases at' <;> first | exact fun _ _ => rfl | (exfalso; simp only [Moulin.ShutMove.reparts] at *; omega)
    generalize ek : k' _ _ = f at cq mq
    cases f with
    | ask u => exact cq.elim
    | fail => exact cq.elim
    | send u k'' =>
      obtain ⟨r', s'⟩ := r
      obtain ⟨-, m, er, em, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨c, sn, h'⟩ := mq
      exact move_on I B ⟨ht, ha⟩ h₂ sh due.1 k (em ▸ sn) n' h' (by rfl)
    | done κ =>
      have z : a.proc.depth ≠ 0 := fun u => by rw [zero u] at ek; cases ek
      exact move_late I B hS ⟨ht, ha⟩ hr h₂ sh due.1 k z (by exact vw z) cq.2 (mq cq.1)
theorem move_feeds (Wp : WishPart) (hS : M.Ok) : M.Fed MakingAt (M.MovingAt Beside) 3 := fun b d p s a y sh kp _ mk _ S => by
  obtain _ | ⟨s, t, stored, rid, age⟩ | ⟨e, kept⟩ := s
  · cases mk
  swap; · cases mk
  obtain ⟨q, H, pos, -, h, -⟩ := S.2.2.2
  intro z once
  cases y with
  | reply y => exact move_reply I B Wp hS kp sh S once
  | _ =>
    have e : z = (none, b) := B.others _ _ _ _ _ _ _ h (by simp)
    rw [e]; rfl
end Machine
end Refine.MoulinSealedBound.ChosenMoves
