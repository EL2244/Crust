import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MovingLayer
import Refine.MoulinHelpedSealed.Keys.Proof.MakingShare
/-! # Resharing: the later calls -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs Here ChannelIs placeOf blockAt partyList CommitteeIs taskParts TaskIs greeted keyIn SharedIs keyHashAt)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey MoveClaim)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet moved storing' afterStore)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets first Reading)
open Aeneas.Std.WP
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}
open Machine.Move (Besides Standing Resting Passes Drops Sends Goes GoesLate dueAt sealedOf)
open Refine.Helped.ShutMove (Coded)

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
theorem move_all (ok : (Task.reshare S key ρ : MoulinHelped.Task G).Ok) : placed (.reshare S key ρ) (everyone (.reshare S key ρ)) = partyList (.reshare S key ρ : MoulinHelped.Task G) := by
  rw [Sealed.OnBytes.ChosenMoves.placed, everyone, union_sdiff_cancel_right (MoulinHelped.disjoint_old_new ok), union_inter_cancel_right]; rfl
theorem move_news : placed (.reshare S key ρ) (Task.reshare S key ρ : MoulinHelped.Task G).receivers = (Task.reshare S key ρ : MoulinHelped.Task G).receiverList := by
  rw [Sealed.OnBytes.ChosenMoves.placed, Finset.sdiff_self, inter_self, sort_empty]; rfl
theorem move_mem {j} : j ∈ partyList (.reshare S key ρ : MoulinHelped.Task G) ↔ j ∈ everyone (.reshare S key ρ : MoulinHelped.Task G) := by
  rw [Helped.mem_partiesOf, everyone, mem_union]
end
/-- The keys that a channel holds by place. -/
def heldAt (t : MoulinHelped.Task G) (c : channel.Channel) (j : Party G) : Dig := block 64 (bytes (show Octets from c.pair_keys).val) (placeOf t j)
theorem sits_held {c : channel.Channel} {e} {H : Here G} (ch : ChannelIs .live e 0 (bareCh c) H) :
    Sits c H.l.task.partyList H.l.task.receiverList H.l.party (heldAt H.l.task c) := by
  have g := ch.group; have ln := ((if_pos rfl).mp ch.keys).1
  have nd : (partyList H.l.task).Nodup := g.sound.nodup
  refine ⟨nd, g.sound.size_le, g.old, ⟨g.new.trans (by simp [Task.receiverList]), g.joining⟩, ?_, ?_⟩
  · rw [show c.me.val = placeOf H.l.task H.l.party from ch.me.trans (if_neg nofun)]; exact Helped.party_at ch.member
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
variable (M : Machine G) (Beside : Wallet G → Refine.Helped.Reshare.Fixed G → Held G → Here G → Pos G → Prop)
/-- The channel stands for the process a past the first reply: its places, the keys toward those that tag, its round and its hashes. -/
structure Tuned (b : Wallet G) (q : Refine.Helped.Reshare.Fixed G) (ch : channel.Channel) (keys : Party G → Dig) (a : Held G) : Prop where
  (sits : Sits ch q.t.partyList q.t.receiverList M.i keys) (tags : ∀ j ∈ Move.peers M a, keys j = M.keyAt b j (a.ring j)) (round : ch.round.val = a.proc.depth + 1)
  (kind : ch.group.kind = .Reshare) (rid : digest ch.session = a.proc.rid) (th : digest ch.view = a.proc.th)
/-- The code s stands for the process a: the sum that is due, and the inner state or the channel of an old party that only tags. -/
def MovingAt (b : Wallet G) (s : moulin_helped.sealed.Reshare) (stored : Bool) (a : Held G) : Prop := Waits s.layer (dueAt M b a) ∧
  ((s.idle = false ∧ ∃ q H y, InnerAt M.X q s.inner H y ∧ Beside b q a H y ∧ stored = movedOn y) ∨
    s.idle = true ∧ stored = false ∧ ∃ q keys, Resting M b q a ∧ M.Tuned b q s.inner.ch keys a)
variable {M Beside} {b : Wallet G} {q : Refine.Helped.Reshare.Fixed G} {a c : Held G} {H H' : Here G} {pos pos' : Pos G} {d : Bench G} {p : ℕ} {y inner : Bytes}
  {s : moulin_helped.sealed.Reshare} {t : MoulinHelped.Task G} {stored : Bool} {rid : Option Dig} {age : ℕ} {MakingAt : Wallet G → moulin_helped.sealed.KeyGen → Bool → Held G → Prop}
theorem move_due (Wp : WishPart) {b'} (g : Grows b b') (o : M.Owns b a.ring) : dueAt M b' a = dueAt M b a := by
  have := ((Wp G M b).2.2.2.1 b' a.ring g o).2.1
  unfold dueAt Move.markFrom; simp only [this]
theorem move_lasts (Wp : WishPart) (B : Besides M Beside) : Lasts (M.MovingAt Beside) := fun b b' s _ a g ⟨due, h⟩ => by
  rcases h with ⟨id, q, H, y, n, h, st⟩ | ⟨id, st, q, keys, r, u⟩
  · exact ⟨(move_due Wp g (B.standing _ _ _ _ _ h).owns).symm ▸ due, .inl ⟨id, q, H, y, n, B.lasts _ _ _ _ _ _ g h, st⟩⟩
  · exact ⟨(move_due Wp g r.owns).symm ▸ due, .inr ⟨id, st, q, keys, (B.rests b q a [] .stop r).2.1 b' g, u.sits,
      fun j m => (u.tags j m).trans (((Wp G M b).2.2.2.1 b' a.ring g r.owns).2.1 j).symm, u.round, u.kind, u.rid, u.th⟩⟩
theorem move_still (h : a.proc.t = q.t) (y : Feed) (w) : a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) w = false := by
  unfold Sealed.OnBytes.ChosenMoves.Seat.reads
  dsimp only
  rw [if_neg (by rw [h]; nofun), Hop.eval_pure]
  cases y <;> dsimp only <;> repeat' split
  all_goals rfl
/-- The answer where the code ends with the word w. -/
def moveEnds (d : Bench G) (p : ℕ) (t : MoulinHelped.Task G) (w : Word G) (rid : Option Dig) (age : ℕ) : Option (Said G × Bench G) :=
  some ({ word := w, mark := rid.map (t, ·, age) }, { d with procs := update d.procs p (some (.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none)) })
theorem move_silent {At o wd} (ht : a.proc.t = t) (hr : rid = if a.proc.depth = 0 then none else some a.proc.rid) (ha : age = a.proc.age) (D : Move.Ends wd a o)
    (hw : wd = .nothing ∨ wd = .octets [1] := by exact .inl rfl) : M.Agrees b MakingAt At d p a (.reply y) (moveEnds d p t wd rid age) o := by
  obtain ⟨c, rfl, l, tc, z, r⟩ := D
  have e : rid = if c.proc.depth = 0 then none else some c.proc.rid := by
    rw [hr]
    by_cases u : a.proc.depth = 0
    · rw [if_pos u, if_pos (z.2 u)]
    · rw [if_neg u, if_neg fun v => u (z.1 v), r u]
  refine ⟨.using ⟨t, rid, if rid.isSome then age + 1 else 0, .dropped⟩ none, [], ?_, .inl ⟨rfl, (tc.trans ht).symm, e, ?_, by show (c.proc.live && _) = false; rw [l]; rfl⟩, .nil, nofun⟩
  · rw [moveEnds, List.append_nil, tc, ht, ← ha, e]; rcases hw with rfl | rfl <;> split <;> rfl
  · rw [e, ha]; dsimp only; split <;> simp [*]
theorem move_row (ta : a.proc.t = q.t) (ok : q.t.Ok) : Move.row a = partyList q.t := by rw [Move.row, ta]; exact move_all ok
/-- The share of a new party, written and read back, is the record of the process c. -/
theorem move_holds (hS : M.Ok) (s : Standing M b q c H') (d : c.proc.depth ≠ 0) (new : M.i ∈ q.t.receivers) {x v}
    (h : ShareIs M.X x H.l.party { q.key with committee := q.ρ } q.new (Helped.Reshare.storedAt q H v)) (hp : H.l.party = M.i) (hd : H.l.digest = H'.l.digest) (hk : H.keys = H'.keys) :
    letI := M.X.ext; let key : KeyInfo := { moved q.key q.ρ with runNo := code c.proc.rid }
    ∃ w x', committee.Share.write x = .ok w ∧ moulin_helped.committee.read_share (slice (bytes w.val)) = .ok (some x') ∧ keyOf M.home c.proc.rid q.key.keyNo x' = key ∧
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
      rwa [show (Helped.Reshare.storedAt q H v).view = List.ofFn c.proc.th from hd.trans bg.2.1] at this
    have m' : p + 1 ∈ (G.members M.home).image G.point := by
      rw [hS.laid.dense]; have := List.mem_range.1 m; rw [show key.committee = M.home from hm.symm] at this; exact mem_Icc.2 ⟨by omega, this⟩
    obtain ⟨j, hj, e⟩ := mem_image.1 m'
    have cm : G.members (G.committee H.l.party) = G.members M.home := by rw [hp]
    rw [← e]
    refine Eq.trans ?_ (Fixed.record_key (F := F) g hi hj).symm
    simp only [Helped.Reshare.storedAt, Fixed.listedKey]
    by_cases u : j = M.i
    · rw [dif_neg, if_pos (show j = F.i from u)]; · simp
      rintro ⟨k, mk, ek⟩
      rw [cm, hp] at mk
      exact ne_of_mem_erase mk ((inj (mem_of_mem_erase mk) hj ek).trans u)
    · have ex : ∃ k ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point k = G.point j := ⟨j, by rw [cm, hp]; exact mem_erase.2 ⟨u, hj⟩, rfl⟩
      rw [dif_pos ex, inj (cm ▸ mem_of_mem_erase ex.choose_spec.1) hj ex.choose_spec.2, hk, bg.2.2 j (mem_union_right _ (hm ▸ hj :)) u, if_neg (show ¬ j = F.i from u)]
      show _ = List.ofFn (M.keyAt b j (if _ then _ else _))
      rw [if_pos (hm ▸ hj)]
  have S := Helped.storage M.X hS.laid
  obtain ⟨w, ew, bw⟩ := spec_imp_exists (S.write x M.i _ _ _ h₂)
  obtain ⟨r, er, -, -, rd⟩ := spec_imp_exists (S.read (slice (bytes w.val)))
  obtain ⟨x', rfl, h₃⟩ := rd x M.i _ _ _ h₂ ((bytes_slice' (by rw [bytes_length]; exact w.property)).trans bw)
  have eb : bytes x'.public.committee.bytes.val = q.new := h₃.shared.2.1.1
  exact ⟨w, x', ew, er, by rw [move_key h₃, hm]; rfl, h₃.shared.1, ⟨rfl, h₃.shared.1.symm, Keys.points_of h₃, fun j k m => s.owns j k (by
    dsimp only at m; split at m; exacts [m, nomatch m]), by rw [eb]; exact ls, by rw [eb]; exact g, fun j u => if_neg (hm ▸ u), by rw [eb]; exact h₃⟩, eb⟩

/-- The reply has passed the outer tests, and the inner round has the value r. -/
def MoveHands (M : Machine G) (q : Refine.Helped.Reshare.Fixed G) (a : Held G) (s : moulin_helped.sealed.Reshare) (y : Bytes) (r : Helped.Reshare.Out) : Prop := ∀ keys,
  (∀ m, (r.1 = .Ok (.Send m) ∨ ∃ u, r.1 = .Ok (.Done u m)) → 3 ≤ r.2.ch.round.val → Sits r.2.ch q.t.partyList q.t.receiverList M.i keys ∧ 48 + m.val.length ≤ 2 ^ 25) →
    ∃ v, moulin_helped.sealed.Reshare.step (X := M.X.ext) s (slice y) = .ok v ∧ v.2.inner = r.2 ∧ let z := { s.layer with due := alloc.vec.Vec.new U8 }; match r.1 with
      | .Err a => v.1 = .Err a
      | .Ok (.Send m) => ∃ out, v.1 = .Ok (.Send out) ∧ v.2.idle = false ∧
          Parts M.X (Move.num a) keys M.i r.2.ch q.t.partyList q.t.receiverList false (bytes m.val) (bytes out.val) z v.2.layer
      | .Ok (.Done u m) => ∃ out, v.1 = .Ok (if u.isNone then .Send out else .Done u out) ∧ v.2.idle = u.isNone ∧
          Parts M.X (Move.num a) keys M.i r.2.ch q.t.partyList q.t.receiverList false (bytes m.val) (bytes out.val) z v.2.layer
variable {s' : moulin_helped.reshare.Reshare}
theorem MoveHands.aborts {u} (h : M.MoveHands q a s y (.Err u, s')) (f : ∃ z, s'.forget = .ok z) :
    feeds M.X M.i d p (.moving s t false rid age) (.reply y) = moveEnds d p t .nothing rid age := by
  obtain ⟨⟨r, z⟩, e, ei, rfl⟩ := h 0 (by simp)
  obtain ⟨w, f⟩ := f
  simp only [feeds, Bool.false_eq_true, if_false]
  exact after_ok (@HelpedLayer.round_after _ _ M.X.ext _ _ w e fun _ => by rw [show z.inner = s' from ei]; exact f) _
theorem peers_eq (ta : c.proc.t = q.t) (ok : q.t.Ok) :
    Move.peers M c = (if 6 ≤ c.proc.depth then q.t.receiverList else q.t.partyList ++ q.t.receiverList).filter (· ≠ M.i) := by
  rw [Move.peers, ta]
  congr 1
  by_cases u : 6 ≤ c.proc.depth
  · rw [if_pos u]; exact (congrArg (Sealed.OnBytes.ChosenMoves.placed q.t) (if_pos u)).trans move_news
  · rw [if_neg u]; exact (congrArg (Sealed.OnBytes.ChosenMoves.placed q.t) (if_neg u)).trans (move_all ok)
/-- A message that leaves, and the sum that is due after it. -/
theorem move_leaves {last m out r o l l' ch keys} (ta : a.proc.t = q.t) (ok : q.t.Ok) (sn : Sends M b a c last m r o) (u : M.Tuned b q ch keys c)
    (w : a.proc.depth = 0 → Waits l none) (v : Parts M.X (Move.num a) keys M.i ch q.t.partyList q.t.receiverList last m out l l') :
    ∃ x, o = some (x, c, r) ∧ .octets out = printed M.i (formOf M.W) (faceOf c.proc.memory 0) (M.placing c x) ∧ Waits l' (dueAt M b c) := by
  obtain ⟨ct, cd, -, -, keep, x, rfl, pr⟩ := sn
  refine ⟨x, rfl, ?_⟩
  have rd := u.round
  unfold Parts at v
  dsimp only at v
  by_cases z : a.proc.depth = 0
  · rw [if_neg (by omega)] at v
    exact ⟨by rw [pr, if_pos z, v.1], by rw [dueAt, if_pos (by omega), v.2]; exact w z⟩
  have pe : (if ch.group.kind = .Reshare ∧ 7 ≤ ch.round.val then q.t.receiverList else q.t.partyList ++ q.t.receiverList).filter (· ≠ M.i) = Move.peers M c := by
    rw [peers_eq (ct.trans ta) ok]
    exact congrArg _ (if_congr ⟨fun k => by omega, fun k => ⟨u.kind, by omega⟩⟩ rfl rfl)
  have nu : Move.num a = Move.num c := by funext j; rw [Move.num, Move.num, ct]
  rw [if_pos (by omega), pe, u.th, closing_congr u.tags, dueOf_congr u.tags, nu] at v
  exact ⟨by rw [pr, if_neg z, v.1]; rfl, by rw [dueAt, if_neg (by omega)]; exact v.2⟩
/-- A channel in the state K beside the process c. -/
theorem tuned_of {ch e} {K : Here G} (h : ChannelIs .live e 0 (bareCh ch) K) (kt : K.l.task = q.t) (kp : K.l.party = M.i) (st : K.l.start = 0) (tc : c.proc.t = q.t) (ok : q.t.Ok)
    (dp : c.proc.depth = K.l.n) (n0 : K.l.n ≠ 0) (sid : K.l.sid = List.ofFn c.proc.rid) (dg : K.l.digest = List.ofFn c.proc.th)
    (ks : ∀ j ∈ everyone q.t, j ≠ M.i → (6 ≤ K.l.n → j ∈ q.t.receivers) → K.keys j = List.ofFn (M.keyAt b j (c.ring j))) : M.Tuned b q ch (heldAt q.t ch) c := by
  have sits := sits_held h
  rw [kt, kp] at sits
  refine ⟨sits, fun j u => ?_, ?_, h.group.kind.trans (by rw [kt]; rfl), Fixed.digest_of ((h.session n0).trans sid), Fixed.digest_of ((h.view n0).trans dg)⟩
  · rw [peers_eq tc ok, dp] at u
    obtain ⟨u, ne⟩ := List.mem_filter.1 u
    have ne : j ≠ M.i := by simpa using ne
    have u' : j ∈ partyList q.t := by split at u; exacts [List.mem_append_right _ u, u]
    rw [← kt]
    exact held_eq h (kt ▸ u') (kp ▸ ne) (ks j (move_mem.1 u') ne fun k => by rw [if_pos k] at u; exact (mem_sort _).1 u)
  · have := h.round
    rw [st, ← dp] at this; exact this
variable (I : MoveClaim G M.X) (B : Besides M Beside)
include I B
theorem move_after (c0 : c.proc.depth ≠ 0) (n' : InnerAt M.X q s' H' pos') (h' : Beside b q c H' pos') (five : H'.l.n = 5 → ChannelIs .live false 0 (bareCh s'.ch) H') :
    M.Tuned b q s'.ch (heldAt q.t s'.ch) c := by
  have sc := B.standing _ _ _ _ _ h'; have sh := I.shown _ _ _ _ n'
  have n0 : H'.l.n ≠ 0 := sc.depth ▸ c0
  have bg := sc.begun c0
  have plain {e} (k : ChannelIs .live e 0 (bareCh s'.ch) H') := tuned_of (b := b) k sh.task sc.party sh.plain.1 sc.task sc.ok sc.depth n0 bg.1 bg.2.1 fun j m ne _ => bg.2.2 j m ne
  by_cases f : H'.l.n = 5
  · exact plain (five f)
  obtain ⟨K, rfl | ⟨le, rfl⟩, k⟩ := sh.ch
  · exact plain k
  · refine tuned_of (K := Helped.Reshare.forgot H') k sh.task sc.party sh.plain.1 sc.task sc.ok sc.depth n0 bg.1 bg.2.1 fun j m ne u => Eq.trans (if_neg fun o => ?_) (bg.2.2 j m ne)
    exact disjoint_left.1 (MoulinHelped.disjoint_old_new sc.ok) (sh.task ▸ o) (u (show 6 ≤ H'.l.n by omega))
/-- A message after which a round is due. -/
theorem move_on {m : Octets} {o} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos) (lit : s.layer.on = true)
    (k : M.MoveHands q a s y (.Ok (.Send m), s')) (sn : Sends M b a c false (bytes m.val) none o) (n' : InnerAt M.X q s' H' pos') (h' : Beside b q c H' pos')
    (five : H'.l.n = 5 → ChannelIs .live false 0 (bareCh s'.ch) H') (ns : movedOn pos' = false) :
    M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  have u := move_after I B c0 n' h' five
  have rd := u.round; have dp := (B.standing _ _ _ _ _ h').depth
  obtain ⟨⟨r, x, xl, xi⟩, e, rfl, out, rfl, rfl, v⟩ := k _ fun m' w three => by
    have z : a.proc.depth ≠ 0 := fun z => by have := sn.2.1; dsimp only at three; omega
    exact ⟨u.sits, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, du⟩ := move_leaves sa.task sa.ok sn u (l := { s.layer with due := alloc.vec.Vec.new U8 }) (fun _ => ⟨lit, rfl⟩) v
  obtain ⟨x', ex, nx, sx⟩ : ∃ x', moulin_helped.sealed.Reshare.round (X := M.X.ext) s (slice y) = .ok (.Ok (.Send out), ⟨x', xl, false⟩) ∧ InnerAt M.X q x' H' pos' ∧ x'.ch.session = x.ch.session := by
    by_cases six : x.ch.round.val = 6
    · obtain ⟨z, ez, nz, _, rfl⟩ := spec_imp_exists (I.forget _ _ _ _ n' (by dsimp only at rd; omega))
      exact ⟨_, (@HelpedLayer.round_after _ _ M.X.ext _ _ _ e fun _ => ez).trans (by rw [if_pos six]), nz, rfl⟩
    · exact ⟨x, (@HelpedLayer.round_after _ _ M.X.ext _ _ x e fun k => absurd k six).trans (by rw [if_neg six]), n', rfl⟩
  refine ⟨.moving ⟨x', xl, false⟩ t false (some c.proc.rid) (age + 1), [], ?_,
    ⟨sn.1.trans S.1, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, ?_⟩, .nil, nofun⟩
  · simp only [feeds, Bool.false_eq_true, if_false]
    refine (after_ok ex _).trans ?_
    dsimp only
    rw [sx, u.rid, pr, if_neg c0, sn.1, S.1, List.append_nil, S.2]; rfl
  · rw [move_still sa.task, Bool.not_false, Bool.and_true]; exact ⟨du, .inl ⟨rfl, q, H', pos', nx, B.aged _ _ _ _ _ _ h', ns.symm⟩⟩
omit I in
/-- The term of an old party, after which it only tags. -/
theorem move_term {m : Octets} {o} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos) (lit : s.layer.on = true)
    (k : M.MoveHands q a s y (.Ok (.Done none m), s')) (sn : Sends M b a c false (bytes m.val) none o) (rs : Resting M b q c) (d3 : c.proc.depth = 3) {keys} (u : M.Tuned b q s'.ch keys c) :
    M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h
  have z : a.proc.depth ≠ 0 := by have := sn.2.1; omega
  have c0 : c.proc.depth ≠ 0 := by omega
  have rd := u.round
  obtain ⟨⟨r, x, xl, xi⟩, e, rfl, out, rfl, rfl, v⟩ := k _ fun m' _ _ => ⟨u.sits, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, du⟩ := move_leaves sa.task sa.ok sn u (l := { s.layer with due := alloc.vec.Vec.new U8 }) (fun _ => ⟨lit, rfl⟩) v
  replace e : moulin_helped.sealed.Reshare.step (X := M.X.ext) s (slice y) = .ok (.Ok (.Send out), ⟨x, xl, true⟩) := e
  have six : ¬ x.ch.round.val = 6 := by dsimp only at rd; omega
  have ex := (@HelpedLayer.round_after _ _ M.X.ext _ _ x e fun k => absurd k six).trans (by rw [if_neg six])
  refine ⟨.moving ⟨x, xl, true⟩ t false (some c.proc.rid) (age + 1), [], ?_,
    ⟨sn.1.trans S.1, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, ?_⟩, .nil, nofun⟩
  · simp only [feeds, Bool.false_eq_true, if_false]
    refine (after_ok ex _).trans ?_
    dsimp only
    rw [u.rid, pr, if_neg c0, sn.1, S.1, List.append_nil, S.2]; rfl
  · rw [move_still sa.task, Bool.not_false, Bool.and_true]; exact ⟨du, .inr ⟨rfl, rfl, q, keys, (B.rests b q c [] .stop rs).1 _, u.sits, u.tags, u.round, u.kind, u.rid, u.th⟩⟩
/-- The round that returns the share of a new party. -/
theorem move_stores (hS : M.Ok) {m : Octets} {x v o keep} (S : a.proc.t = t ∧ age = a.proc.age) (h : Beside b q a H pos)
    (lit : s.layer.on = true) (k : M.MoveHands q a s y (.Ok (.Done (some x) m), s')) (z : a.proc.depth ≠ 0) (new : M.i ∈ q.t.receivers)
    (sn : Sends M b a c false (bytes m.val) (some ({ moved q.key q.ρ with runNo := code a.proc.rid }, v, ⟨fun j => if j ∈ G.members q.ρ then a.ring j else none, ∅⟩)) o)
    (n' : InnerAt M.X q s' H' (.stored keep)) (h' : Beside b q c H' (.stored keep)) {H₁ : Here G}
    (hx : ShareIs M.X x H₁.l.party { q.key with committee := q.ρ } q.new (Helped.Reshare.storedAt q H₁ v)) (hp : H₁.l.party = H'.l.party) (hd : H₁.l.digest = H'.l.digest)
    (hk : H₁.keys = H'.keys) : M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  have sa := B.standing _ _ _ _ _ h; have sc := B.standing _ _ _ _ _ h'
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  have n8 : H'.l.n = 8 := (I.shown _ _ _ _ n').count
  have tu := move_after I B c0 n' h' fun e => by omega
  have rd := tu.round; have dp := sc.depth
  obtain ⟨⟨r, u, ul, ui⟩, e, rfl, out, rfl, rfl, pv⟩ := k _ fun m' u _ => ⟨tu.sits, (show m = m' by simp_all) ▸ (bytes_length m.val ▸ (sn.2.2.2.2.1 z).2.2)⟩
  obtain ⟨w, rfl, pr, du⟩ := move_leaves sa.task sa.ok sn tu (l := { s.layer with due := alloc.vec.Vec.new U8 }) (fun _ => ⟨lit, rfl⟩) pv
  replace e : moulin_helped.sealed.Reshare.step (X := M.X.ext) s (slice y) = .ok (.Ok (.Done (some x) out), ⟨u, ul, false⟩) := e
  have six : ¬ u.ch.round.val = 6 := by dsimp only at rd; omega
  have ex := (@HelpedLayer.round_after _ _ M.X.ext _ _ u e fun k => absurd k six).trans (by rw [if_neg six])
  obtain ⟨er, eg, -⟩ := sn.2.2.2.2.1 z
  obtain ⟨wr, x', e₁, e₂, e₃, e₄, hd, e₅⟩ := move_holds hS sc c0 new hx (hp.trans sc.party) hd hk
  have e₆ : bytes x'.public.committee.bytes.val = Sealed.OnBytes.ChosenMoves.listing c.proc.t c.about M.i := by
    rw [e₅, sc.fixed.1, Sealed.OnBytes.ChosenMoves.listing, if_pos (sc.task ▸ new)]
  rw [← er, ← eg]
  refine ⟨.moving ⟨u, ul, false⟩ t true (some c.proc.rid) (age + 1), [(_, x')], ?_,
    ⟨sn.1.trans S.1, (if_neg c0).symm, by rw [S.2]; exact (if_neg c0).symm, ?_⟩, .cons hd .nil, fun y m => by rw [List.mem_singleton.1 m]; exact e₆⟩
  · simp only [feeds, Bool.false_eq_true, if_false]
    refine (after_ok ex _).trans ((after_ok e₁ _).trans ((after_ok e₂ _).trans ?_))
    obtain rfl : t = q.t := S.1.symm.trans sa.task
    have id := tu.rid
    dsimp only [Option.map_some, Sealed.OnBytes.ChosenMoves.keyIn, Option.elim_some] at id ⊢
    rw [id, pr, if_neg c0, ← e₆, sc.task, S.2, e₃, e₄]; rfl
  · rw [move_still sa.task, Bool.not_false, Bool.and_true]; exact ⟨du, .inl ⟨rfl, q, H', _, n', B.aged _ _ _ _ _ _ h', rfl⟩⟩
theorem move_late (hS : M.Ok) {H₁ keep f r o} (S : a.proc.t = t ∧ age = a.proc.age) (hr : rid = if a.proc.depth = 0 then none else some a.proc.rid)
    (h : Beside b q a H pos) (lit : s.layer.on = true) (k : M.MoveHands q a s y r) (z : a.proc.depth ≠ 0)
    (e₁ : H₁.l.task = q.t ∧ H₁.l.party = M.i ∧ H₁.l.start = 0 ∧ H₁.l.sid = H.l.sid ∧ H₁.keys = H.keys)
    (cq : Helped.ShutMove.WentLate' M.X q H₁ keep f r) (mq : GoesLate M b Beside q a H₁ keep f o) :
    M.Agrees b MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y)) o := by
  obtain ⟨r', s'⟩ := r
  cases f with
  | done u => exact cq.elim
  | fail => obtain rfl : r' = _ := cq.1; rw [k.aborts cq.2]; exact move_silent S.1 hr S.2 mq
  | send u k' =>
    obtain ⟨so, m, em, c⟩ := cq
    obtain ⟨c', sn, dg, nx⟩ := mq
    rw [← em] at sn
    by_cases la : (H₁.sending (u.body keep) u.echo u.lists u.spread u.step).IsLast
    · obtain ⟨rfl, n3, -, ch⟩ : r' = _ ∧ _ := (if_pos la).mp c
      obtain ⟨rs, d3⟩ := (if_pos la).mp nx
      have sa := B.standing _ _ _ _ _ h
      have bg := sa.begun z
      obtain ⟨er, eg, -⟩ := sn.2.2.2.2.1 z
      exact move_term B S h lit k sn rs d3 (tuned_of ch e₁.1 e₁.2.1 e₁.2.2.1 rs.task rs.ok (d3.trans n3.symm) (show H₁.l.n ≠ 0 by omega)
        (e₁.2.2.2.1.trans (er ▸ bg.1)) dg fun j m ne _ => (congrFun e₁.2.2.2.2 j).trans (eg ▸ bg.2.2 j m ne))
    · obtain ⟨rfl, n', five⟩ : r' = _ ∧ _ := (if_neg la).mp c
      exact move_on I B S h lit k sn n' ((if_neg la).mp nx) five rfl
  | ask u k' =>
    cases u <;> try exact cq.elim
    obtain ⟨kf, ek, m, x, er, em, n', hx⟩ := cq
    obtain rfl : r' = _ := er
    obtain ⟨-, new, c, sn, h'⟩ := mq kf ek
    rw [kf, ← em] at sn
    exact move_stores I B hS S h lit k z new sn n' h' hx rfl rfl rfl
omit I B in
theorem move_nums (ta : a.proc.t = q.t) (ok : q.t.Ok) : (∀ j ∈ q.t.partyList, Move.num a j = le 2 (G.point j)) ∧ ∀ j ∈ q.t.receiverList, Move.num a j = le 2 (G.point j + 128) :=
  have dis := disjoint_left.1 (MoulinHelped.disjoint_old_new ok)
  ⟨fun j m => by rw [Move.num, Sealed.OnBytes.ChosenMoves.number, ta, if_neg (dis ((mem_sort _).1 m))]; rfl,
    fun j m => by rw [Move.num, Sealed.OnBytes.ChosenMoves.number, ta, if_pos ((mem_sort _).1 m)]⟩
omit I in
/-- A reply to an old party that only tags. -/
theorem move_rest (hS : M.Ok) (hy : y.length < 2 ^ 60) (ht : a.proc.t = t) (hr : rid = if a.proc.depth = 0 then none else some a.proc.rid) (ha : age = a.proc.age)
    (due : Waits s.layer (dueAt M b a)) (id : s.idle = true) (rs : Resting M b q a) {keys} (u : M.Tuned b q s.inner.ch keys a) :
    M.Agrees (M.steps b d.armed a (.reply y)).2 MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t false rid age) (.reply y))
      (M.steps b d.armed a (.reply y)).1 := by
  obtain ⟨fl, ps⟩ := (B.rests b q a d.armed (.reply y) rs).2.2.2 y rfl hy
  have rw' := move_row rs.task rs.ok
  have dp := rs.depth; have rd := u.round
  obtain ⟨dd, ed⟩ : ∃ dd, dueAt M b a = some dd := ⟨_, if_neg (by omega)⟩
  by_cases f : ∃ inner l, Passes M b a y inner l
  swap
  · obtain ⟨⟨v, z, e⟩, -⟩ := move_refuses (X := M.X) hS.wide u.sits due hy (fun inner l v => f ⟨inner, l, v.whole, by rw [rw']; exact v.count, by rw [rw']; exact v.own⟩)
      fun _ => ⟨by rw [ed]; nofun, by omega⟩
    have : feeds M.X M.i d p (.moving s t false rid age) (.reply y) = moveEnds d p t .nothing rid age := by
      simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok e _
    rw [this, fl fun inner l v => f ⟨inner, l, v⟩]; exact move_silent ht hr ha ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  obtain ⟨inner, l, pa⟩ := f
  obtain ⟨eb, c, sn, th, rc⟩ := ps inner l pa
  obtain ⟨no, nn⟩ := move_nums rs.task rs.ok
  obtain ⟨out, ch, z, e, st, g, se, rn, vw, pt⟩ := move_idles (X := M.X) hS.wide u.sits (ed ▸ due) hy
    ⟨ed ▸ pa.whole, by have := pa.count; rwa [rw'] at this, by have := pa.own; rwa [rw', ed] at this⟩ no nn id (by omega)
  have z0 : a.proc.depth ≠ 0 := by omega
  have c0 : c.proc.depth ≠ 0 := by have := sn.2.1; omega
  obtain ⟨er, eg, -⟩ := sn.2.2.2.2.1 z0
  have el : decide (s.inner.ch.round.val = 5) = decide (a.proc.depth = 4) := decide_eq_decide.2 (by omega)
  have tc : M.Tuned b q ch keys c := ⟨st, fun j m => by
      rw [eg]; refine u.tags j ?_
      rw [peers_eq rs.task rs.ok, if_neg (by omega)]; rwa [peers_eq (sn.1.trans rs.task) rs.ok, if_neg (by have := sn.2.1; omega)] at m,
    by have := sn.2.1; omega, g ▸ u.kind, by rw [se, u.rid, er], List.ofFn_injective (by
      rw [th, vw, ← u.th, show List.ofFn (digest s.inner.ch.view) = bytes s.inner.ch.view.val from (HelpedLayer.digest_bytes _)]; rfl)⟩
  rw [el] at e pt
  rw [eb]
  generalize (M.steps b d.armed a (.reply y)).1 = o at sn
  obtain ⟨w, rfl, pr, du⟩ := move_leaves rs.task rs.ok sn tc (fun v => absurd v z0) pt
  obtain ⟨kk, ek⟩ := Sits.forget (x := { s.inner with ch := ch }) M.X st
  have ex := @HelpedLayer.round_after _ _ M.X.ext _ _ _ e fun _ => ek
  rcases dp with d3 | d4
  · rw [decide_eq_false (by omega), if_neg (show ¬ ch.round.val = 6 by omega), if_neg Bool.false_ne_true] at ex
    refine ⟨.moving ⟨{ s.inner with ch := ch }, z, true⟩ t false (some c.proc.rid) (age + 1), [], ?_,
      ⟨sn.1.trans ht, (if_neg c0).symm, by rw [ha]; exact (if_neg c0).symm, ?_⟩, .nil, nofun⟩
    · simp only [feeds, Bool.false_eq_true, if_false]
      refine (after_ok ex _).trans ?_
      dsimp only
      rw [tc.rid, pr, if_neg c0, sn.1, ht, List.append_nil, ha]; rfl
    · rw [move_still rs.task, Bool.not_false, Bool.and_true]; exact ⟨du, .inr ⟨rfl, rfl, q, keys, (B.rests b q c [] .stop (rc d3)).1 _, tc.sits, tc.tags, tc.round, tc.kind, tc.rid, tc.th⟩⟩
  · rw [decide_eq_true d4, if_pos (show ch.round.val = 6 by omega), if_pos rfl] at ex
    refine ⟨.using ⟨t, some c.proc.rid, age + 1, .dropped⟩ none, [], ?_, .inl ⟨rfl, (sn.1.trans ht).symm, (if_neg c0).symm, by rw [ha]; exact (if_neg c0).symm, ?_⟩, .nil, nofun⟩
    · simp only [feeds, Bool.false_eq_true, if_false]
      refine (after_ok ex _).trans ?_
      dsimp only
      rw [tc.rid, pr, if_neg c0, sn.1, ht, List.append_nil, ha]; rfl
    · show (c.proc.live && _) = false
      rw [sn.2.2.1, decide_eq_true d4]; rfl
theorem move_reply (Wp : WishPart) (hS : M.Ok) (kp : M.Keeps b) (hy : y.length < 2 ^ 60)
    (S : M.Seated b MakingAt (M.MovingAt Beside) (.moving s t stored rid age) a) (once : Once (M.steps b d.armed a (.reply y)).2) :
    M.Agrees (M.steps b d.armed a (.reply y)).2 MakingAt (M.MovingAt Beside) d p a (.reply y) (feeds M.X M.i d p (.moving s t stored rid age) (.reply y))
      (M.steps b d.armed a (.reply y)).1 := by
  obtain ⟨ht, hr, ha, due, ⟨id, q, H, pos, n, h, rfl⟩ | ⟨id, rfl, q, keys, rs, u⟩⟩ := S
  swap; · exact move_rest B hS hy ht hr ha due id rs u
  have sa := B.standing _ _ _ _ _ h
  have sh := I.shown _ _ _ _ n
  obtain ⟨K, cd, kc⟩ := sh.ch
  have st := sits_held kc
  rw [show K.l = H.l by rcases cd with rfl | ⟨-, rfl⟩ <;> rfl, sh.task, sa.party] at st
  have cnt := sh.count
  obtain ⟨no, nn⟩ := move_nums sa.task sa.ok
  have drops : (∀ inner l, ¬ Passes M b a y inner l) → Drops a (M.steps b d.armed a (.reply y)).1 := fun f => by
    rw [B.fails b q a H pos d.armed y h hy f]; exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
  have rw' := move_row sa.task sa.ok
  have idle : s.idle = true → dueAt M b a ≠ none ∧ s.inner.ch.round.val < 2 ^ 32 := fun u => by rw [id] at u; cases u
  cases sd : movedOn pos with
  | true =>
    obtain ⟨keep, rfl⟩ : ∃ keep, pos = .stored keep := by cases pos <;> first | exact ⟨_, rfl⟩ | cases sd
    have ends {r} (e : moulin_helped.sealed.Reshare.confirm (X := M.X.ext) s (slice y) = .ok r) :
        feeds M.X M.i d p (.moving s t true rid age) (.reply y) = moveEnds d p t (verdict r) rid age := by simp only [feeds, if_true]; exact after_ok e _
    by_cases f : ∃ inner l, Passes M b a y inner l
    swap
    · obtain ⟨-, u, e⟩ := move_refuses (X := M.X) hS.wide st due hy (fun inner l u => f ⟨inner, l, u.whole, by rw [rw']; exact u.count, by rw [rw']; exact u.own⟩) idle
      rw [ends e]; exact move_silent ht hr ha (drops fun inner l u => f ⟨inner, l, u⟩)
    obtain ⟨inner, l, ps⟩ := f
    obtain ⟨tail, -, nt, ec, k₁, -⟩ := move_passes (X := M.X) hS.wide st due hy ⟨ps.whole, by have := ps.count; rwa [rw'] at this, by have := ps.own; rwa [rw'] at this⟩ no nn
    obtain ⟨r, e, cr⟩ := spec_imp_exists (I.confirm _ _ H _ (slice inner) (I.listed _ _ _ _ tail n) nt)
    have mq := B.replies b q a H _ s.inner d.armed y inner l 0 kp h sh hy ps once
    dsimp only at mq cr
    rw [ec, show Helped.unframe inner = unframe inner from rfl] at cr
    rw [ends (k₁.trans e)]
    generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cr
    rcases z with x | x
    · rcases r with _ | _
      · obtain ⟨-, _, u⟩ := cr.1 rfl; cases u
      · exact move_silent ht hr ha mq
    · cases cr.2 ⟨rfl, x, rfl⟩; exact move_silent ht hr ha mq (.inr rfl)
  | false =>
  by_cases f : ∃ inner l, Passes M b a y inner l
  swap
  · obtain ⟨⟨u, z, e⟩, -⟩ := move_refuses (X := M.X) hS.wide st due hy (fun inner l u => f ⟨inner, l, u.whole, by rw [rw']; exact u.count, by rw [rw']; exact u.own⟩) idle
    have : feeds M.X M.i d p (.moving s t false rid age) (.reply y) = moveEnds d p t .nothing rid age := by
      simp only [feeds, Bool.false_eq_true, if_false]; exact after_ok e _
    rw [this]; exact move_silent ht hr ha (drops fun inner l u => f ⟨inner, l, u⟩)
  obtain ⟨inner, l, ps⟩ := f
  obtain ⟨tail, et, nt, ec, -, k₂⟩ := move_passes (X := M.X) hS.wide st due hy ⟨ps.whole, by have := ps.count; rwa [rw'] at this, by have := ps.own; rwa [rw'] at this⟩ no nn
  obtain ⟨r, eq, cq⟩ := spec_imp_exists (I.round _ _ H pos (slice inner) 0 (I.listed _ _ _ _ tail n) nt)
  have k : M.MoveHands q a s y r := fun keys => k₂ r keys id eq
  have mq := B.replies b q a H pos s.inner d.armed y inner l 0 kp h sh hy ps once
  have h₂ := B.lasts _ _ _ _ _ _ ((Wp G M b).2.1 _ (a.reads M.i M.W (.reply y) >>= a.take M.i M.W d.armed)).2 h
  change Beside (M.steps b d.armed a (.reply y)).2 _ _ _ _ at h₂
  dsimp only at mq cq
  rw [ec, et, show Helped.unframe inner = unframe inner from rfl] at cq
  generalize M.steps b d.armed a (.reply y) = w at mq h₂ ⊢
  generalize H.testAt M.X (unframe inner).1 (unframe inner).2 = z at mq cq
  obtain ⟨x, wd⟩ | x := z
  · obtain ⟨r', s'⟩ := r
    obtain ⟨fg, u, er, -⟩ := cq
    obtain rfl : r' = _ := er
    rw [k.aborts fg]; exact move_silent ht hr ha mq
  have tk := Helped.took_afterAt M.X H (Helped.ShutKey.host q.kem 0) x (unframe inner).1
  have e₁ (n0 : H.l.n ≠ 0) : let H₁ := keyAfter M.X H q.kem 0 x (unframe inner).1 (l.flatMap List.ofFn)
      H₁.l.task = q.t ∧ H₁.l.party = M.i ∧ H₁.l.start = 0 ∧ H₁.l.sid = H.l.sid ∧ H₁.keys = H.keys :=
    ⟨tk.t.trans sh.task, tk.party.trans sa.party, (show (H.afterAt M.X _ x _).l.start = H.l.start by rw [tk.link]; rfl).trans sh.plain.1,
      (show (H.afterAt M.X _ x _).l.sid = H.ridAt M.X x by rw [tk.link]; rfl).trans (if_neg n0), (tk.kept n0).2.1⟩
  dsimp only at mq cq
  cases pos with
  | stored => cases sd
  | late keep k' => exact move_late I B hS ⟨ht, ha⟩ hr h₂ due.1 k (by rw [sa.depth]; have := cnt.1; omega) (e₁ (by have := cnt.1; omega)) cq mq
  | early k' lock =>
    simp only [Helped.ShutMove.Went'] at cq; simp only [Goes] at mq
    have zero (u : a.proc.depth = 0) : ∀ r l, k' r l = afterGreet H.l.task H.l.party r l := by
      obtain ⟨-, _, _, K', ck, at', -⟩ := n
      have n0 : H.l.n = 0 := sa.depth ▸ u
      obtain rfl : K' = H := ck.resolve_right fun v => by omega
      cases at' <;> first | exact fun _ _ => rfl | (exfalso; simp only [Helped.ShutMove.reparts] at *; omega)
    generalize ek : k' _ _ = f at cq mq
    cases f with
    | ask u => exact cq.elim
    | fail => exact cq.elim
    | send u k'' =>
      obtain ⟨r', s'⟩ := r
      obtain ⟨-, m, er, em, n'⟩ := cq
      obtain rfl : r' = _ := er
      obtain ⟨c, sn, h'⟩ := mq
      exact move_on I B ⟨ht, ha⟩ h₂ due.1 k (em ▸ sn) n' h' (fun e => by have := (I.shown _ _ _ _ n').count.1; omega) (by rfl)
    | done κ =>
      have z : a.proc.depth ≠ 0 := fun u => by rw [zero u] at ek; cases ek
      exact move_late I B hS ⟨ht, ha⟩ hr h₂ due.1 k z (by exact e₁ (sa.depth ▸ z)) cq.2 (mq cq.1)
theorem move_feeds (Wp : WishPart) (hS : M.Ok) : M.Fed MakingAt (M.MovingAt Beside) 3 := fun b d p s a y sh kp ep mk _ S => by
  obtain _ | ⟨s, t, stored, rid, age⟩ | e := s
  · cases mk
  swap; · cases mk
  intro z once
  have yes (y : Feed) (c : y matches .reply _) : ∃ u, y = .reply u := by cases y <;> first | exact ⟨_, rfl⟩ | cases c
  have no (y : Feed) (c : ¬ (y matches .reply _)) : feeds M.X M.i d p (.moving s t stored rid age) y = some ({}, d) := by cases y <;> first | rfl | exact absurd rfl c
  rcases (fun y : Feed => (Classical.em (y matches .reply _)).imp (yes y) id) y with ⟨u, rfl⟩ | ny
  · exact move_reply I B Wp hS kp sh S once
  have e : z = (none, b) ∧ ∃ q : Refine.Helped.Reshare.Fixed G, a.proc.t = q.t := by
    obtain ⟨-, ⟨-, q, H, pos, -, h, -⟩ | ⟨-, -, q, -, rs, -⟩⟩ := S.2.2.2
    exacts [⟨B.others _ _ _ _ _ _ _ h ny, q, (B.standing _ _ _ _ _ h).task⟩, ⟨(B.rests b q a d.armed y rs).2.2.1 ny, q, rs.task⟩]
  obtain ⟨e, q, tq⟩ := e
  rw [e]
  refine ⟨_, ?_, S, fun _ => ?_⟩
  · rw [← ep, update_eq_self]; exact no y ny
  · rw [move_still tq]; nofun
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
