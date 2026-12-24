import Refine.MoulinSealedBound.ChosenMoves.Proof.MovingTask
import Refine.MoulinSealedBound.ChosenMoves.Proof.Wishes
import Refine.MoulinSealedBound.Keys.Inner.MoveClaim
/-! # Resharing: the first call, and the whole claim -/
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

namespace Machine
variable {M : Machine G} {b : Wallet G} {d : Bench G} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {view old new : Bytes} {shared : committee.Shared} {c : committee.Committee}
theorem keys_in (hS : M.Ok) (hc : CommitteeIs (G := G) c ρ new) :
    MoulinSealed.KeysIn c #(G.members ρ) ∧ MoulinSealed.Own c ∧ ∀ j ∈ G.members ρ, MoulinSealed.keyOf c (G.point j) = Making.keyAt new j := by
  have := hS.laid.card_le ρ
  refine ⟨⟨hc.2.2.2.1.1, by rw [← Rust.bytes_length c.bytes.val, hc.1, show new.length = _ from hc.2.1.2.1]; omega, by
      have e := congrArg (·.getD 1 0) (show new.take 3 = _ from hc.2.1.1)
      rw [hc.1, show new.getD 1 0 = (new.take 3).getD 1 0 by simp [List.getD_eq_getElem?_getD], e]; exact Nat.mod_eq_of_lt (by omega)⟩,
    by have := (MoulinSealed.own_eq _).symm.trans hc.own; simpa using Result.ok_injective this, fun j m => ?_⟩
  rw [MoulinSealed.keyOf, hc.1]; rfl
/-- Bytes of the form of one committee have the form of each committee that they are approved for. -/
theorem Listed.again (hS : Laid G) {σ} (l : M.Listed new σ) (a : Approved M.pk new ρ) : M.Listed new ρ := by
  obtain ⟨i, hi⟩ := l.manned; obtain ⟨j, hj⟩ := a.1
  have s := sizes hS hi; have s' := sizes hS hj
  have e : [G.threshold σ, #(G.members σ)].map (Fin.ofNat 256) = [G.threshold ρ, #(G.members ρ)].map (Fin.ofNat 256) := by
    rw [← a.2.1, show new.take 2 = (new.take 3).take 2 by rw [List.take_take]; rfl, show new.take 3 = _ from l.formed.1]; rfl
  simp only [List.map_cons, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  have f := l.formed
  rw [show G.threshold σ = G.threshold ρ by omega, show #(G.members σ) = #(G.members ρ) by omega] at f
  exact ⟨f, a.1, a.2.2⟩
/-- The code reads the task, or it is none that moves this key to this committee. -/
theorem move_task (hS : M.Ok) (hs : SharedIs (G := G) M.X shared view key old) (hc : CommitteeIs (G := G) c ρ new) (lo : M.Listed old key.committee) (ln : M.Listed new ρ)
    (hl : task.length < 2 ^ 60) : letI := M.X.ext
    sealed.party.Reshare.task (slice task) shared c = .ok (.Err .Task) ∧ (∀ S, ¬ M.Takes task view S key ρ old new) ∨
    ∃ S tk c', sealed.party.Reshare.task (slice task) shared c = .ok (.Ok c') ∧ M.Takes task view S key ρ old new ∧
      TaskIs tk (.reshare S key ρ : MoulinMajority.Task G) (taskParts M.X old new view (.reshare S key ρ : MoulinMajority.Task G)) ∧
      c' = { tk with parts := c'.parts, sealed := true } ∧ owned c'.parts.val = M.partsOf view S key ρ old new := by
  obtain ⟨k₁, o₁, e₁⟩ := keys_in hS hs.2.1
  obtain ⟨k₂, o₂, e₂⟩ := keys_in hS hc
  have C := ((MoulinSealed.refines hS.wide G).1 ⟨M.X, [], fun _ => [], G.point, fun _ => [], fun _ _ => [], [], fun x => x.law.support_nonempty.some⟩).1 M.i 0 0
  obtain ⟨no, yes⟩ := C.starts.move (slice task) shared c _ _ k₁ k₂
  have hb := slice_bytes hl hS.wide
  have at' {ρ a} (m : a ∈ Icc 1 #(G.members ρ)) : ∃ j ∈ G.members ρ, G.point j = a := mem_image.1 (hS.laid.dense ρ ▸ m)
  have pt {ρ j} (m : j ∈ G.members ρ) : G.point j ∈ Icc 1 #(G.members ρ) := hS.laid.dense ρ ▸ mem_image_of_mem _ m
  by_cases ap : ∀ a ∈ Icc 1 #(G.members ρ), ∀ b ∈ Icc 1 #(G.members key.committee), MoulinSealed.keyOf c a ≠ MoulinSealed.keyOf shared.committee b
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (no (.inl fun v => ap v.2.2))
    refine .inl ⟨q, fun S t => ap fun a ha b hb e => ?_⟩
    obtain ⟨j, hj, rfl⟩ := at' ha; obtain ⟨k, hk, rfl⟩ := at' hb
    rw [e₂ j hj, e₁ k hk] at e
    exact t.cross j hj k hk e
  have cross (j) (hj : j ∈ G.members ρ) (k) (hk : k ∈ G.members key.committee) : Making.keyAt new j ≠ Making.keyAt old k := by rw [← e₂ j hj, ← e₁ k hk]; exact ap _ (pt hj) _ (pt hk)
  have ne : key.committee ≠ ρ := fun e => by
    obtain ⟨i, hi⟩ := ln.manned
    obtain ⟨s1, s2, -⟩ := sizes hS.laid hi
    have cap := (hS.laid.ok.2 ρ).2.1
    obtain ⟨j, hj⟩ : (G.members ρ \ G.corrupt).Nonempty := card_pos.1 (by have := card_sdiff_add_card_inter (G.members ρ) G.corrupt; unfold Setup.f at cap; omega)
    exact cross j (mem_sdiff.1 hj).1 j (e ▸ (mem_sdiff.1 hj).1) ((ln.keys j hj).trans (lo.keys j (e ▸ hj)).symm)
  by_cases sf : encode [text "sealed"] <:+ task
  swap
  · obtain ⟨r, q, rfl⟩ := spec_imp_exists (no (.inr (by rwa [hb])))
    exact .inl ⟨q, fun S t => sf ⟨_, (t.bytes.trans (encode_append ..)).symm⟩⟩
  obtain ⟨inner, ei⟩ := sf
  have li : inner.length < 2 ^ 60 := by rw [← ei, List.length_append] at hl; omega
  have hn := slice_bytes li hS.wide
  obtain ⟨o, eo, some', back⟩ := spec_imp_exists (Moulin.read_reshare_spec M.X hS.wide hS.laid hs hc ne (slice inner))
  have q := yes (slice inner) o ⟨o₁, o₂, ap⟩ (by rw [hb, hn, ei]) eo
  rw [hn] at some' back
  cases o with
  | none =>
    refine .inl ⟨q, fun S t => ?_⟩
    obtain ⟨_, m, -⟩ := some' S ⟨t.ok, t.hashes, List.append_cancel_right (ei.trans (t.bytes.trans (encode_append ..)))⟩
    cases m
  | some tk =>
    obtain ⟨S, ok, hh, e⟩ := back rfl
    obtain ⟨_, ⟨⟩, ht⟩ := some' S ⟨ok, hh, e⟩
    obtain ⟨c', ec', h1, h2⟩ := spec_imp_exists (C.layer.marks tk (by
      have := congrArg List.length ht.bytes; have := ht.count.2; simp only [owned, List.length_map] at *; omega))
    exact .inr ⟨S, tk, c', q.trans (by rw [Option.elim_some, ec']; exact bind_tc_ok ..), ⟨lo, ln, cross, ok, hh, by rw [encode_append, ← ei, e]⟩, ht, by rw [h1], by rw [h2, ht.bytes]⟩
/-- The code builds the public part of a sharing. -/
theorem sharing_eq {β : Type} (hc : CommitteeIs (G := G) c key.committee old) (hv : view.length = 64) (f : committee.Shared → Option β) :
    ∃ x, SharedIs (G := G) M.X x view key old ∧ sharing M.X view c key f = f x := by
  obtain ⟨A, eA, hA⟩ := spec_imp_exists (Moulin.Fips.expand_spec (X := M.X.core) (arr 32#usize key.rho) (A := M.X.ora (.a key.rho))
    (by rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _]; exact M.X.expands _))
  rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _] at hA
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Moulin.Fips.new_spec (T := key.t) hA
    (t := .from (List.ofFn fun n => ⟨BitVec.ofNat _ (key.t n).val⟩) (by rw [List.length_ofFn]; scalar_tac)) (by
      show nats _ = _
      rw [alloc.vec.Vec.from_val, nats, List.map_ofFn]
      exact congrArg List.ofFn (funext fun n => Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by norm_num [q, UScalarTy.numBits])))))
  exact ⟨⟨arr _ (block 64 view 0), c, k⟩, ⟨(Moulin.bytes_arr64 _).trans (ofFn_block hv), hc, hk⟩, (after_ok eA _).trans (after_ok ek _)⟩
theorem Takes.wired (h : M.Takes task view S key ρ old new) (hS : M.Ok) (hv : view.length = 64) : M.W.shape (M.partsOf view S key ρ old new)
    (Task.reshare S key ρ : MoulinMajority.Task G).committee (target (.reshare S key ρ : MoulinMajority.Task G)) = some (.reshare S ⟨0, 0, key.committee, 0, 0⟩ ρ, view) := h.shape hS hv
variable {Beside : Wallet G → Refine.Moulin.Reshare.Fixed G → Held G → Here G → Pos G → Prop} {MakingAt : Wallet G → sealed.party.KeyGen → Bool → Held G → Prop}
/-- The start on both sides: the first message, and the mirror after it. -/
theorem move_begun (Wp : WishPart) (Fp : FurtherPart) (hS : M.Ok) (B : Move.Besides M Beside) (la : Lasts MakingAt) (h : M.Takes task view S key ρ old new) (vd : M.Valid S key ρ old new)
    (hv : view.length = 64) (hl : task.length < 2 ^ 60) (kp : M.Keeps b) (mi : M.Mirrors b MakingAt (M.MovingAt Beside) d d') (fr : d'.procs p = none)
    (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {v κ keys} (s : Source) (hd : d'.holds M.i M.W (.reshare S key ρ) (M.partsOf view S key ρ old new) = some (v, κ))
    (ow : M.Owns b κ) (nw : κ.new = G.members ρ) (ins : ∀ j ∉ G.members key.committee, κ j = none) (fresh : M.i ∈ G.members ρ → (∀ j, κ j = none) ∧ ∀ j, keys j = [])
    (olds : M.i ∈ S → ∀ j ∈ S, j ≠ M.i → keys j = List.ofFn (M.keyAt b j (κ j))) {z : sealed.party.Reshare} {m : Octets} (w : Waits z.layer none) :
    let t : MoulinMajority.Task G := .reshare S key ρ; let n := List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64)))
    let H := greeting M.X M.i t (M.partsOf view S key ρ old new) n (List.ofFn (Move.secretOf M s)) (listedKey ρ old new) keys
    bytes m.val = n ++ (greeted t M.i).flatMap (fun j => (H.sent j).1) → InnerAt M.X ⟨S, key, ρ, new, M.seeds M.i, v⟩ z.inner H (.early (afterGreet t M.i) false) →
    let r := M.runs b (d'.step M.i M.W (.inr (.start p t s (M.partsOf view S key ρ old new) (old, new)))); Once r.2 →
    m.val.length = 64 + 1568 * #(mates M.i t) ∧ ({ greets m with trusts := if M.i ∈ S then none else some (view, key) } : Said G) = r.1.1 ∧
      M.Mirrors r.2 MakingAt (M.MovingAt Beside) { d with procs := update d.procs p (some (.moving z t false none 0)) } r.1.2 ∧ r.1.1.stored = none := by
  intro t n H ey at'
  have gs (j) (m : j ∈ greeted t M.i) : j ∈ everyone t := by
    unfold greeted at m; dsimp only [t] at m; split at m
    exacts [mem_union_right _ ((mem_sort _).1 m), move_mem.1 (List.mem_of_mem_erase m)]
  have gm (j) : j ∈ greeted t M.i ↔ j ∈ mates M.i t := by
    rw [move_greeted h.ok hi, Sealed.OnBytes.ChosenMoves.placed, List.mem_append, mem_sort, mem_sort, mem_sdiff, mem_inter]; tauto
  let b₁ := M.learnt b old new key.committee ρ
  let deal (j : Party G) : Deal G := ⟨bare t, M.partsOf view S key ρ old new, listedKey ρ old new j⟩
  let y := M.moveSent b₁.tops s deal
  let b₂ : Wallet G := { b₁ with made := b.made ++ (greeted t M.i).flatMap (M.moveMade b₁.tops s deal) }
  rw [h.runs Wp Fp hS hv kp fr hi s hd]
  intro r one
  have kn : M.Knows b₂ old key.committee ∧ M.Knows b₂ new ρ := knows_learnt (b := b) ⟨rfl, List.prefix_append .., List.prefix_rfl⟩ one
  have st (j) (m : j ∈ greeted t M.i) : (H.sent j).1.length = 1568 ∧ encaps M.X.K (listedKey ρ old new j) (M.moveCoins b₁.tops s deal j) = (block 1568 (H.sent j).1 0, (H.sent j).2) := by
    have : H.sent j = M.X.K.enc (listedKey ρ old new j) (M.moveCoins b₁.tops s deal j) := by
      rw [moveCoins, move_coins hS h (h.names (b := b₂) hS hv hl kn.1 kn.2) hi (gs j m)]; exact if_pos m
    rw [this]
    exact ⟨hS.sized.made _ _ (vd j ((gm j).1 m)), Prod.ext (funext fun k => by simp [encaps, RealKem.asCt, Sealed.OnBytes.block]) rfl⟩
  have sl (j) (m : j ∈ greeted t M.i) : M.W.sealed (Sealed.OnBytes.ChosenMoves.listing t (old, new) j) j (y j) = (block 1568 (H.sent j).1 0, if j ∈ G.corrupt then (H.sent j).2 else 0) := by
    have e := (st j m).2
    unfold Wire.sealed; split
    · next c =>
      have hp : head (y j) = M.moveCoins b₁.tops s deal j := by rw [show y j = pad _ from if_pos c]; exact funext fun n => dif_pos n.2
      rw [hp]; exact (congrArg (encaps M.X.K · _) (listed_eq j).symm).trans e
    · next c => rw [h.honest (gs j m) c] at e; rw [show y j = _ from if_neg c, e]
  have g : Grows b b₂ := ⟨rfl, List.prefix_append .., (grows_learnt b old new key.committee ρ).2.2⟩
  have mg := move_grown Wp la (move_lasts Wp B) g mi
  refine ⟨?_, ?_, ⟨mi.armed, mg.shares, fun p' => ?_⟩, rfl⟩
  · rw [← Rust.bytes_length, ey, List.length_append, MoulinSealedBound.length_flat _ _ 1568 fun j m => (st j m).1, move_greeted h.ok hi, Sealed.OnBytes.ChosenMoves.placed, List.length_append,
      length_sort, length_sort, card_sdiff_add_card_inter, List.length_ofFn]
  · have l64 : n.length = 64 := List.length_ofFn
    have hd (z : Dig) (l : Bytes) : block 64 (List.ofFn z ++ l) 0 = z := funext fun k => by
      simp only [Sealed.OnBytes.block, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [greets]
    rw [ey, List.drop_left' l64, List.length_append, l64, Nat.add_sub_cancel_left, Keys.blocks_of _ (by decide) _ fun j m => (st j m).1, hd,
      List.map_congr_left fun j m => show block 1568 (H.sent j).1 0 = (M.W.sealed (Sealed.OnBytes.ChosenMoves.listing t (old, new) j) j (y j)).1 by rw [sl j m]]
  by_cases e : p' = p
  swap; · simp only [r, update_of_ne e]; exact mg.procs p'
  subst e
  simp only [r, update_self]
  obtain ⟨o', ka, -⟩ := (Wp G M b).2.2.2.1 _ κ g ow
  have F := B.first _ S key ρ view v κ keys s (fun j => (((greeted t M.i).map fun j => (j, y j)).lookup j).getD 0) old new h.ok hi hv h.before h.after kn.1 kn.2 h.ok.2.2.2.1.symm o' nw ins fresh
    (fun a j m ne => by rw [ka]; exact olds a j m ne)
  rw [move_nonce Fp] at F
  refine .some ⟨rfl, rfl, rfl, _, H, _, at', F fun j m => ?_, rfl, w⟩
  have m' := (gm j).2 m
  rw [Keys.Machine.lookup_self _ m']
  show List.ofFn (M.W.sealed _ j (y j)).1 = (H.sent j).1 ∧ if j ∈ G.corrupt then (M.W.sealed _ j (y j)).2 = (H.sent j).2 else ((j, y j), (H.sent j).2) ∈ _
  rw [sl j m']
  refine ⟨ofFn_block (st j m').1, ?_⟩
  split
  · rfl
  next c =>
  have e := (st j m').2; rw [h.honest (gs j m') c] at e
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨j, m', by rw [moveMade, if_neg c, e]; exact List.mem_singleton_self _⟩)
/-- The shelf of the code names the share that the desk holds. -/
theorem shelf_find (d : Bench G) (nm : Bytes) : (shelf d).lookup nm = (d.shares.find? fun x => bytes x.2.public.name.val = nm).map fun x => (x.1, bytes x.2.public.committee.bytes.val) := by
  unfold shelf
  induction d.shares with
  | nil => rfl
  | cons x l ih =>
    by_cases e : bytes x.2.public.name.val = nm
    · simp [e]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne (Ne.symm e), List.find?_cons, decide_eq_false e]; exact ih
set_option maxHeartbeats 1000000 in
theorem move_opens (Wp : WishPart) (Fp : FurtherPart) (hS : M.Ok) (I : MoveClaim G M.X) (B : Move.Besides M Beside) (la : Lasts MakingAt) :
    M.Opens MakingAt (M.MovingAt Beside) 3 := by
  intro b d d' p task period u joins old new ⟨hl, h64, lo, ln⟩ kd kp mi
  have n3 : joins.isSome ∨ part task 1 = [3] := by by_contra n; rw [kindOf, if_neg n] at kd; split at kd <;> cases kd
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have fx : Rust.fixed 64 (arr 64#usize (M.seeds M.i)).val = M.seeds M.i := fixed_arr 64#usize _
  have own : Moulin.ownKey M.X (arr _ (M.seeds M.i)) = M.pk M.i := by rw [Moulin.ownKey, fx]; rfl
  have big := usize_big
  obtain ⟨k, hk⟩ : ∃ k, k = joins.or (((shelf d).lookup (part task 5)).map (·.1)) := ⟨_, rfl⟩
  obtain ⟨kind, hn⟩ : ∃ kind, kind = ((part task 1).headD 0).val := ⟨_, rfl⟩
  obtain ⟨ρ₀, h₀⟩ : ∃ ρ₀, ρ₀ = if kind = 1 then G.committee M.i else k.elim 0 (·.committee) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = if kind ≠ 3 then ρ₀ else if joins.isSome then G.committee M.i else
    (univ.filter fun j => Making.Lists M.pk new (G.committee j)).min.elim ρ₀ G.committee := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = if kind = 1 ∨ joins.isSome then old else ((shelf d).lookup (part task 5)).elim [] (·.2) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = if kind = 3 then new else y := ⟨_, rfl⟩
  have od : M.order (shelf d) (.open p task period u joins old new) = Hop.eval M.octet (startOn M.pk M.X.K M.i p ((decodeParts task).getD [])
      (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ (y, y')) := by rw [hy', hy, hρ, h₀, hn, hk]; rfl
  dsimp only
  rw [od]
  by_cases t3 : part task 1 = [3]
  swap
  · have jn := n3.resolve_right t3
    have e : Hop.eval M.octet (startOn M.pk M.X.K M.i p ((decodeParts task).getD []) (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ (y, y')) = .copy p p := by
      rw [eval_start]; exact if_neg fun v => t3 (v.2.1 jn)
    rw [e, move_self]
    refine fun _ => ⟨({}, d), ?_, rfl, mi, rfl, rfl⟩
    obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 jn
    simp only [opens]
    split; · rfl
    obtain ⟨x, ex, -⟩ := spec_imp_exists
      ((((MoulinSealed.refines hS.wide G).1 ⟨M.X, [], fun _ => [], G.point, fun _ => [], fun _ _ => [], [], fun x => x.law.support_nonempty.some⟩).1 M.i 0 0).layer.source
        (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
    rw [after_ok ex]
  obtain rfl : kind = 3 := by rw [hn, t3]; rfl
  rw [if_neg (by decide)] at h₀; rw [if_neg (by decide)] at hρ
  obtain rfl : y' = new := hy'.trans (if_pos rfl)
  have no (h : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u joins old y' = some ({}, d))
      (c : d.procs p = none → ∀ key ∈ k, ∀ S, M.Takes task (part task 5) S key ρ y y' → M.Valid S key ρ y y' → ¬ (joins.isSome ↔ M.i ∉ S)) :
      let z := M.runs b (d'.step M.i M.W (.inr (Hop.eval M.octet (startOn M.pk M.X.K M.i p ((decodeParts task).getD [])
        (period + 2 ^ 64 * 3 + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ (y, y')))))
      Once z.2 → ∃ w, opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u joins old y' = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt (M.MovingAt Beside) w.2 z.1.2 ∧
        w.2.shares = d.shares ∧ w.1.stored = none := by
    rw [move_refused hS n3 (fun key m => by rw [h₀, Option.mem_def.1 m]; rfl) fun v => c (fr.1 v)]; exact fun _ => ⟨_, h, rfl, mi, rfl, rfl⟩
  by_cases ep : d.procs p = none
  swap; · exact no (by simp only [opens, if_pos ep]) fun v => (ep v).elim
  let R : Reading G := ⟨M.X, [3, if joins.isSome then 1 else 0], M.pk, G.point, fun _ => [], fun _ _ => [], [], fun x => x.law.support_nonempty.some⟩
  have C := ((MoulinSealed.refines hS.wide G).1 R).1 M.i 0 M.hedge
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (C.layer.source (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
  rw [show digest (arr 64#usize u) = u from fixed_arr 64#usize _, show digest (arr 64#usize M.hedge) = M.hedge from fixed_arr 64#usize _] at hx
  let s := moveSource period u joins.isSome
  have dr := move_drawn (M := M) (period := period) (u := u) hS (jn := joins.isSome) (R := R) rfl rfl rfl 0
  let drawn : Octets := .from (unbytes (List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))) ++ List.ofFn (Move.secretOf M s))) (by rw [unbytes_length]; simp; omega)
  have ed : bytes drawn.val = List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))) ++ List.ofFn (Move.secretOf M s) := by rw [alloc.vec.Vec.from_val, bytes_unbytes]
  have rk : R.key M.i = (R.X.K.gen (digest (arr 64#usize (M.seeds M.i)))).1 := by rw [show digest (arr 64#usize (M.seeds M.i)) = _ from fx]; rfl
  have valid {S key ρ o n} (t : M.Takes task (part task 5) S key ρ o n) (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) :
      (∀ j ∈ greeted (.reshare S key ρ : MoulinMajority.Task G) M.i, M.X.K.key (listedKey ρ o n j)) ↔ M.Valid S key ρ o n := forall_congr' fun j => imp_congr_left (by
    rw [move_greeted t.ok hi, Sealed.OnBytes.ChosenMoves.placed, List.mem_append, mem_sort, mem_sort, mem_sdiff, mem_inter]; tauto)
  have one {S S' key ρ o n} (hv : (part task 5).length = 64) (t : M.Takes task (part task 5) S key ρ o n) (t' : M.Takes task (part task 5) S' key ρ o n) : S' = S := by
    have := (t.shape hS hv).symm.trans (Option.some.inj ((t.decode hl).symm.trans (t'.decode hl)) ▸ t'.shape hS hv)
    cases this; rfl
  rcases joins with _ | key
  swap
  · obtain rfl : k = some key := hk
    obtain rfl : ρ₀ = key.committee := h₀
    obtain rfl : ρ = M.home := hρ
    obtain rfl : y = old := hy.trans (if_pos (.inr rfl))
    have hv := h64 rfl
    have pre {β : Type} (f : committee.Committee → committee.Shared → Option β) (r : Option β) :
        (∃ c shared, CommitteeIs (G := G) c M.home y' ∧ SharedIs (G := G) M.X shared (part task 5) key y ∧ M.Listed y key.committee ∧ M.Listed y' M.home ∧
          (reading M.pk y' M.home r fun c => reading M.pk y key.committee r fun old => sharing M.X (part task 5) old key (f c)) = f c shared) ∨
        (reading M.pk y' M.home r fun c => reading M.pk y key.committee r fun old => sharing M.X (part task 5) old key (f c)) = r ∧ ∀ S, ¬ M.Takes task (part task 5) S key M.home y y' := by
      rcases reading_cases hS ln M.home r _ with ⟨c, hc, l₁, e⟩ | ⟨n, e⟩ <;> rw [e]
      swap; · exact .inr ⟨rfl, fun S t => n t.after⟩
      rcases reading_cases hS lo key.committee r _ with ⟨old, ho, l₂, e⟩ | ⟨n, e⟩ <;> rw [e]
      swap; · exact .inr ⟨rfl, fun S t => n t.before⟩
      obtain ⟨shared, hs, e⟩ := sharing_eq ho hv (f c)
      exact .inl ⟨c, shared, hc, hs, l₂, l₁, rfl.trans e ▸ rfl⟩
    let goes (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) : Option (Said G × Bench G) := after r fun
      | .Ok (z, m) => match (decodeParts task).bind (shape (G := G) · key.committee M.home) with
        | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates M.i (.reshare S key M.home)) then
            some ({ greets m with trusts := some (part task 5, key) }, { d with procs := update d.procs p (some (.moving z (.reshare S key M.home) false none 0)) }) else none
        | _ => none
      | .Err _ => some ({}, d)
    have op : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u (some key) y y' = reading M.pk y' M.home (some ({}, d)) fun c =>
        reading M.pk y key.committee (some ({}, d)) fun old => sharing M.X (part task 5) old key fun shared =>
          goes (sealed.party.Reshare.take (X := M.X.ext) shared c (arr _ (M.seeds M.i)) (slice task) x) := by
      simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_pos t3]; rfl
    rcases pre (fun c shared => goes (sealed.party.Reshare.take (X := M.X.ext) shared c (arr _ (M.seeds M.i)) (slice task) x)) (some ({}, d)) with ⟨c, shared, hc, hs, l₁, l₂, e⟩ | ⟨e, n⟩
    swap; · exact no (op.trans e) fun _ _ m S t => by cases m; exact (n S t).elim
    rcases move_task hS hs hc l₁ l₂ hl with ⟨q, n⟩ | ⟨S, tk, c', q, t, ht, h1, h2⟩
    · obtain ⟨r, er, rfl⟩ := spec_imp_exists (C.starts.take shared c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q)
      exact no (op.trans (e.trans (after_ok er _))) fun _ _ m S t => by cases m; exact (n S t).elim
    have hi : M.i ∈ (Task.reshare S key M.home : MoulinMajority.Task G).receivers := M.at_home
    have out : M.i ∉ S := fun m => disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) m hi
    obtain ⟨g, eg, cg⟩ := spec_imp_exists ((I.start shared c S key _ _ _ _ (arr _ (M.seeds M.i)) tk c' drawn.deref _ _ hs hc t.ok.2.2.2.1.symm ht h1 h2 ed (by simp) (by simp)).2.1
      M.i hi ((t.honest (mem_union_right _ hi) hS.honest).trans own.symm))
    have Tk := C.starts.take shared c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q drawn g hS.sized hx rk (by rw [h1, ht.group.kind]; rfl) (ed.trans dr.symm) eg
    by_cases vd : M.Valid S key M.home y y'
    swap
    · obtain rfl := (if_neg fun v => vd ((valid t (mem_union_right _ hi)).1 v)).mp cg
      obtain ⟨r, er, rfl⟩ := spec_imp_exists Tk
      exact no (op.trans (e.trans (after_ok er _))) fun _ _ m S' t' v => by cases m; exact (vd (one hv t t' ▸ v)).elim
    obtain ⟨z, rfl, -, nw⟩ := (if_pos ((valid t (mem_union_right _ hi)).2 vd)).mp cg
    obtain ⟨⟨z', m⟩, ez, ey, n⟩ := spec_imp_exists nw
    obtain ⟨r, er, ly, rfl, w⟩ := spec_imp_exists (Tk z' m ez)
    rw [fx] at n
    have := move_begun (z := ⟨z', ly⟩) Wp Fp hS B la t vd hv hl kp mi (fr.2 ep) (mem_union_right _ hi) (v := 0) (κ := ⟨fun _ => none, G.members M.home⟩) s
      (by unfold Desk.holds; rw [t.wired hS hv]; exact (if_pos rfl).trans (if_neg out)) nofun rfl (fun _ _ => rfl)
      (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun m => (out m).elim) w ey n
    rw [t.decode hl, Option.getD_some, t.starts hS hv hl vd (jn := (some key).isSome) (iff_of_true rfl out)]
    intro oc
    replace this := this oc
    refine ⟨(_, _), op.trans (e.trans ((after_ok er _).trans ?_)), this.2.1, this.2.2.1, rfl, rfl⟩
    simp only [t.decode hl, Option.bind_some, t.shape hS hv, if_neg out, if_pos this.1]
  · have n1 : part task 1 ≠ [1] := by rw [t3]; decide
    have fd := Keys.find_named (f := fun x : KeyInfo × committee.Share => bytes x.2.public.name.val) (fun _ _ h => Holds.named h) (part task 5) mi.shares
    rw [Option.none_or, shelf_find] at hk
    rw [if_neg (by simp), shelf_find] at hy
    rcases ek : d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) with _ | ⟨key, share⟩ <;>
      rcases ey : d'.named.lookup (part task 5) with _ | ⟨key', v, κ⟩ <;> rw [ek, ey] at fd <;> cases fd
    · exact no (by simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_neg n1, ek]) fun _ _ m => by rw [hk, ek] at m; cases m
    rename_i hh
    obtain rfl : key' = key := hh.key
    rw [ek] at hk hy
    obtain rfl : k = some key' := hk
    obtain rfl : ρ₀ = key'.committee := h₀
    replace hy : y = bytes share.public.committee.bytes.val := hy
    have home : key'.committee = M.home := hh.good.home _ (List.mem_singleton_self _)
    have hs' : ShareIs M.X share M.i key' y _ := hy ▸ hh.share
    have l₁ : M.Listed y key'.committee := by rw [hy, home]; exact hh.listed
    have hv : (part task 5).length = 64 := hh.good.suits.named key'
    replace hρ : ρ = (univ.filter fun j => Making.Lists M.pk y' (G.committee j)).min.elim key'.committee G.committee := hρ
    let goes (ρ : ℕ) (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) : Option (Said G × Bench G) := after r fun
      | .Ok (z, m) => match (decodeParts task).bind (shape (G := G) · key'.committee ρ) with
        | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates M.i (.reshare S key' ρ)) then
            some ({ greets m with trusts := none }, { d with procs := update d.procs p (some (.moving z (.reshare S key' ρ) false none 0)) }) else none
        | _ => none
      | .Err _ => some ({}, d)
    have op : opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none old y' = (univ.filter fun j => Approved M.pk y' (G.committee j)).min.elim (some ({}, d)) fun j =>
        reading M.pk y' (G.committee j) (some ({}, d)) fun new => goes (G.committee j) (sealed.party.Reshare.give (X := M.X.ext) share new (arr _ (M.seeds M.i)) (slice task) x) := by
      simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_neg n1, ek, if_pos t3]; rfl
    have same {σ} (l : M.Listed y' σ) : (univ.filter fun j => Approved M.pk y' (G.committee j)) = univ.filter fun j => Making.Lists M.pk y' (G.committee j) :=
      filter_congr fun j _ => ⟨fun a => (l.again hS.laid a).lists hS.laid, approved_of⟩
    rcases em : (univ.filter fun j => Approved M.pk y' (G.committee j)).min with _ | j <;> rw [em] at op
    · refine no op fun _ _ m S t => ?_
      obtain ⟨i, hi⟩ := t.after.manned
      have := Finset.min_eq_top.1 em
      exact (notMem_empty i (this ▸ mem_filter.2 ⟨mem_univ _, by rw [(mem_filter.1 hi).2]; exact approved_of (t.after.lists hS.laid)⟩)).elim
    rcases reading_cases hS ln (G.committee j) (some (({} : Said G), d)) fun new =>
      goes (G.committee j) (sealed.party.Reshare.give (X := M.X.ext) share new (arr _ (M.seeds M.i)) (slice task) x) with ⟨c, hc, l₂, e⟩ | ⟨n, e⟩
    swap; · exact no (op.trans e) fun _ _ m S t => (n (t.after.again hS.laid (mem_filter.1 (mem_of_min em)).2)).elim
    rw [← same l₂, em] at hρ
    obtain rfl : ρ = G.committee j := hρ
    have sd : SharedIs (G := G) M.X share.public (part task 5) key' y := hs'.shared
    rcases move_task hS sd hc l₁ l₂ hl with ⟨q, n⟩ | ⟨S, tk, c', q, t, ht, h1, h2⟩
    · obtain ⟨r, er, rfl⟩ := spec_imp_exists (C.starts.give share c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q)
      exact no (op.trans (e.trans (after_ok er _))) fun _ _ m S t => by cases m; exact (n S t).elim
    have hg : Moulin.GroupIs c'.group (.reshare S key' (G.committee j) : MoulinMajority.Task G) := by rw [h1]; exact ht.group
    obtain ⟨held, eh, -⟩ := spec_imp_exists (Moulin.placed_spec M.X hS.laid hs' hg rfl)
    have St := I.start share.public c S key' _ _ _ _ (arr _ (M.seeds M.i)) tk c' drawn.deref _ _ sd hc t.ok.2.2.2.1.symm ht h1 h2 ed (by simp) (by simp)
    have Gv := C.starts.give share c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q held drawn
    have pur : R.purpose = [MoulinSealed.kindByte c'.group.kind, 0] := by rw [hg.kind]; rfl
    have mine : M.i ∈ G.members key'.committee := home ▸ M.at_home
    by_cases mem : M.i ∈ S
    swap
    · obtain ⟨g, eg, rfl⟩ := spec_imp_exists (St.1 false held fun k m a => mem (by
        have km : k ∈ G.members key'.committee := t.ok.1 m
        rw [listedKey, if_neg fun v => t.ok.2.2.2.1 (v.symm.trans (mem_filter.1 km).2), own, ← l₁.keys _ (mem_sdiff.2 ⟨mine, hS.honest⟩)] at a
        exact ((listed_iff hS.laid).1 l₁).2 km mine a ▸ m))
      obtain ⟨r, er, rfl⟩ := spec_imp_exists (Gv _ hS.sized hx rk pur (ed.trans dr.symm) eh eg)
      refine no (op.trans (e.trans (after_ok er _))) fun _ _ m S' t' _ v => ?_
      cases m
      exact Bool.false_ne_true (v.2 (one hv t t' ▸ mem))
    have hi : M.i ∈ everyone (.reshare S key' (G.committee j) : MoulinMajority.Task G) := mem_union_left _ mem
    obtain ⟨g, eg, cg⟩ := spec_imp_exists (St.2.2 share M.i _ held hs' mem ((t.honest hi hS.honest).trans own.symm) eh)
    by_cases vd : M.Valid S key' (G.committee j) y y'
    swap
    · obtain rfl := (if_neg fun v => vd ((valid t hi).1 v)).mp cg
      obtain ⟨r, er, rfl⟩ := spec_imp_exists (Gv _ hS.sized hx rk pur (ed.trans dr.symm) eh eg)
      exact no (op.trans (e.trans (after_ok er _))) fun _ _ m S' t' v => by cases m; exact (vd (one hv t t' ▸ v)).elim
    obtain ⟨z, rfl, me, nw⟩ := (if_pos ((valid t hi).2 vd)).mp cg
    obtain ⟨⟨z', m⟩, ez, ey', n⟩ := spec_imp_exists nw
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (hg.point_spec z.1.me)
    rw [me, Moulin.party_at (move_mem.2 hi)] at ha
    obtain ⟨r, er, ly, rfl, w⟩ := spec_imp_exists ((Gv _ hS.sized hx rk pur (ed.trans dr.symm) eh eg a ea).2 z' m (UScalar.eq_of_val_eq (ha.trans hs'.index.symm)) ez)
    rw [fx] at n
    have ne : M.i ∉ G.members (G.committee j) := disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) mem
    have := move_begun (z := ⟨_, ly⟩) Wp Fp hS B la t vd hv hl kp mi (fr.2 ep) hi (v := v) (κ := ⟨κ, G.members (G.committee j)⟩) s
      (by unfold Desk.holds; rw [t.wired hS hv]
          exact (if_pos rfl).trans ((if_pos mem).trans (by rw [ey]; exact if_pos rfl)))
      hh.owns rfl (fun k a => hh.inside k (home ▸ a)) (fun a => (ne a).elim) (fun _ k a c => by
        have hk : k ∈ G.members M.home := home ▸ t.ok.1 a
        refine (if_neg fun v => disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) a (mem_filter.2 ⟨mem_univ _, v⟩)).trans ?_
        exact (Fixed.record_key hh.good M.at_home hk).trans (congrArg List.ofFn (if_neg c))) w ey' n
    rw [t.decode hl, Option.getD_some, t.starts hS hv hl vd (jn := (none : Option KeyInfo).isSome) (iff_of_false Bool.false_ne_true (not_not.2 mem))]
    intro oc
    replace this := this oc
    refine ⟨(_, _), op.trans (e.trans ((after_ok er _).trans ?_)), this.2.1, this.2.2.1, rfl, rfl⟩
    simp only [t.decode hl, Option.bind_some, t.shape hS hv, if_pos mem, if_pos this.1]
end Machine
/-- Resharing, from the values of wishes and the claims on replies. -/
theorem movingPart (Wp : WishPart) (Fp : FurtherPart) (R : MoveReplies) : MovingPart := fun G M hS =>
  let ⟨_, B⟩ := R G M hS; have I := Moulin.ShutMove.moving G M.X hS.laid hS.sized hS.wide
  ⟨_, Machine.move_lasts Wp B, fun _ la => ⟨Machine.move_opens Wp Fp hS I B la, Machine.move_feeds I B Wp hS, nofun⟩⟩
theorem moving_of (R : MoveReplies) : MovingPart := movingPart wishes further R
end Refine.MoulinSealedBound.ChosenMoves
