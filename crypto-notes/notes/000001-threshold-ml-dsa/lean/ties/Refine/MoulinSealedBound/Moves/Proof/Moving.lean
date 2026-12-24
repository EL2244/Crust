import Refine.MoulinSealedBound.Moves.Proof.MovingTask
import Refine.MoulinSealedBound.Moves.Proof.Wishes
import Refine.MoulinSealedBound.Keys.Inner.MoveClaim
/-! # Resharing: the first call, and the whole claim -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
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
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {view : Bytes} {shared : committee.Shared} {c : committee.Committee}
theorem keys_in (hS : Suits M.T G M.X.K) (hc : CommitteeIs (G := G) c ρ (M.T.bytes M.pk ρ)) :
    MoulinSealed.KeysIn c #(G.members ρ) ∧ MoulinSealed.Own c ∧ ∀ j ∈ G.members ρ, MoulinSealed.keyOf c (G.point j) = M.pk j := by
  have := hS.laid.card_le ρ
  refine ⟨⟨hc.2.2.2.1.1, by rw [← Rust.bytes_length c.bytes.val, hc.1, Machine.bytes_length hS]; omega, by rw [hc.1]; exact Nat.mod_eq_of_lt (by omega)⟩,
    by have := (MoulinSealed.own_eq _).symm.trans hc.own; simpa using Result.ok_injective this, fun j m => ?_⟩
  rw [MoulinSealed.keyOf, hc.1]; exact key_in hS m
/-- The code reads the task, or it is none that moves this key to this committee. -/
theorem move_task (hS : Suits M.T G M.X.K) (hs : SharedIs (G := G) M.X shared view key (M.T.bytes M.pk key.committee)) (hc : CommitteeIs (G := G) c ρ (M.T.bytes M.pk ρ))
    (hl : task.length < 2 ^ 60) : letI := M.X.ext
    sealed.party.Reshare.task (slice task) shared c = .ok (.Err .Task) ∧ (∀ S, ¬ M.Takes task view S key ρ) ∨
    ∃ S tk c', sealed.party.Reshare.task (slice task) shared c = .ok (.Ok c') ∧ M.Takes task view S key ρ ∧
      TaskIs tk (.reshare S key ρ : MoulinMajority.Task G) (taskParts M.X (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) view (.reshare S key ρ : MoulinMajority.Task G)) ∧
      c' = { tk with parts := c'.parts, sealed := true } ∧ owned c'.parts.val = M.partsOf view S key ρ := by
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
    have := t.apart (mem_coe.2 (mem_union_right _ hj)) (mem_coe.2 (mem_union_left _ hk)) e
    exact t.ok.2.2.2.1 ((mem_filter.1 hj).2.symm.trans (this ▸ (mem_filter.1 hk).2))
  have cross {j k} (hj : j ∈ G.members ρ) (hk : k ∈ G.members key.committee) : M.pk j ≠ M.pk k := by rw [← e₂ j hj, ← e₁ k hk]; exact ap _ (pt hj) _ (pt hk)
  have ne : key.committee ≠ ρ := fun e => by obtain ⟨j, hj⟩ := hc.2.2.1; exact cross hj (e ▸ hj) rfl
  have inj : Set.InjOn M.pk (G.members key.committee ∪ G.members ρ : Finset _) := fun j hj k hk e => by
    rcases mem_union.1 (mem_coe.1 hj) with hj | hj <;> rcases mem_union.1 (mem_coe.1 hk) with hk | hk
    exacts [apart_of hS hs.2.1.2.1 hj hk e, (cross hk hj e.symm).elim, (cross hj hk e).elim, apart_of hS hc.2.1 hj hk e]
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
    exact .inr ⟨S, tk, c', q.trans (by rw [Option.elim_some, ec']; exact bind_tc_ok ..), ⟨inj, ok, hh, by rw [encode_append, ← ei, e]⟩, ht, by rw [h1], by rw [h2, ht.bytes]⟩
/-- The code builds the public part of a sharing. -/
theorem sharing_eq {β : Type} (hc : CommitteeIs (G := G) c key.committee (M.T.bytes M.pk key.committee)) (hv : view.length = 64) (f : committee.Shared → Option β) :
    ∃ x, SharedIs (G := G) M.X x view key (M.T.bytes M.pk key.committee) ∧ sharing M.X view c key f = f x := by
  obtain ⟨A, eA, hA⟩ := spec_imp_exists (Moulin.Fips.expand_spec (X := M.X.core) (arr 32#usize key.rho) (A := M.X.ora (.a key.rho))
    (by rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _]; exact M.X.expands _))
  rw [show Rust.fixed 32 (arr 32#usize key.rho).val = key.rho from fixed_arr 32#usize _] at hA
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Moulin.Fips.new_spec (T := key.t) hA
    (t := .from (List.ofFn fun n => ⟨BitVec.ofNat _ (key.t n).val⟩) (by rw [List.length_ofFn]; scalar_tac)) (by
      show nats _ = _
      rw [alloc.vec.Vec.from_val, nats, List.map_ofFn]
      exact congrArg List.ofFn (funext fun n => Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by norm_num [q, UScalarTy.numBits])))))
  exact ⟨⟨arr _ (block 64 view 0), c, k⟩, ⟨(Moulin.bytes_arr64 _).trans (ofFn_block hv), hc, hk⟩, (after_ok eA _).trans (after_ok ek _)⟩
theorem Takes.wired (h : M.Takes task view S key ρ) (hS : Suits M.T G M.X.K) (hv : view.length = 64) : (wire G).shape (M.partsOf view S key ρ)
    (Task.reshare S key ρ : MoulinMajority.Task G).committee (target (.reshare S key ρ : MoulinMajority.Task G)) = some (.reshare S ⟨0, 0, key.committee, 0, 0⟩ ρ, view) := h.shape hS hv
variable {Beside : Wallet G → Refine.Moulin.Reshare.Fixed G → Held G → Here G → Pos G → Prop} {MakingAt : Wallet G → sealed.party.KeyGen → Bool → Held G → Prop}
/-- The start on both sides: the first message, and the mirror after it. -/
theorem move_begun (Wp : WishPart) (Fp : FurtherPart) (hS : Suits M.T G M.X.K) (B : Move.Besides M Beside) (la : Lasts MakingAt) (h : M.Takes task view S key ρ)
    (hv : view.length = 64) (hl : task.length < 2 ^ 60) (kp : M.Keeps b) (mi : M.Mirrors b MakingAt (M.MovingAt Beside) d d') (fr : d'.procs p = none)
    (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {v κ keys} (s : Source) (hd : d'.holds M.i (wire G) (.reshare S key ρ) (M.partsOf view S key ρ) = some (v, κ))
    (ow : M.Owns b κ) (nw : κ.new = G.members ρ) (ins : ∀ j ∉ G.members key.committee, κ j = none) (fresh : M.i ∈ G.members ρ → (∀ j, κ j = none) ∧ ∀ j, keys j = [])
    (olds : M.i ∈ S → ∀ j ∈ S, j ≠ M.i → keys j = List.ofFn (M.keyAt b j (κ j))) {z : sealed.party.Reshare} {m : Octets} (w : Waits z.layer none) :
    let t : MoulinMajority.Task G := .reshare S key ρ; let n := List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64)))
    let H := greeting M.X M.i t (M.partsOf view S key ρ) n (List.ofFn (Move.secretOf M s)) (listedKey ρ (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ)) keys
    bytes m.val = n ++ (greeted t M.i).flatMap (fun j => (H.sent j).1) → InnerAt M.X ⟨S, key, ρ, M.T.bytes M.pk ρ, M.seeds M.i, v⟩ z.inner H (.early (afterGreet t M.i) false) →
    let r := M.runs b (d'.step M.i (wire G) (.inr (.start p t s (M.partsOf view S key ρ))))
    m.val.length = 64 + 1568 * #(mates M.i t) ∧ ({ greets m with trusts := if M.i ∈ S then none else some (view, key) } : Said G) = r.1.1 ∧
      M.Mirrors r.2 MakingAt (M.MovingAt Beside) { d with procs := update d.procs p (some (.moving z t false none 0)) } r.1.2 := by
  intro t n H ey at'
  have gs (j) (m : j ∈ greeted t M.i) : j ∈ everyone t := by
    unfold greeted at m; dsimp only [t] at m; split at m
    exacts [mem_union_right _ ((mem_sort _).1 m), move_mem.1 (List.mem_of_mem_erase m)]
  let y := M.moveSent b.tops s ⟨bare t, M.partsOf view S key ρ⟩
  have st (j) (m : j ∈ greeted t M.i) : (H.sent j).1.length = 1568 ∧ y j = (block 1568 (H.sent j).1 0, (H.sent j).2) := by
    have : H.sent j = M.X.K.enc (M.pk j) (M.more b.tops (.coins (Move.secretOf M s) ⟨bare t, M.partsOf view S key ρ⟩ M.i j)) := by
      rw [move_coins hS (h.names hS hv hl) h.ok hi (gs j m), ← listed_key hS (gs j m) h.ok]; exact if_pos m
    rw [this]
    exact ⟨hS.sized.made _ _ (hS.valid _), Prod.ext (funext fun k => by simp [y, moveSent, encaps, RealKem.asCt, Sealed.OnBytes.block]) rfl⟩
  rw [h.runs Wp Fp hS hv hl kp fr hi s hd]
  have g : Grows b { b with made := b.made ++ (greeted t M.i).map fun j => ((j, (y j).1), (y j).2) } := ⟨rfl, List.prefix_append .., List.prefix_rfl⟩
  have mg := move_grown Wp la (move_lasts Wp B) g mi
  refine ⟨?_, ?_, mi.armed, mg.shares, fun p' => ?_⟩
  · rw [← Rust.bytes_length, ey, List.length_append, MoulinSealedBound.length_flat _ _ 1568 fun j m => (st j m).1, move_greeted h.ok hi, Sealed.OnBytes.Moves.placed, List.length_append,
      length_sort, length_sort, card_sdiff_add_card_inter, List.length_ofFn]
  · have l64 : n.length = 64 := List.length_ofFn
    have hd (z : Dig) (l : Bytes) : block 64 (List.ofFn z ++ l) 0 = z := funext fun k => by
      simp only [Sealed.OnBytes.block, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [greets]
    rw [ey, List.drop_left' l64, List.length_append, l64, Nat.add_sub_cancel_left, Keys.blocks_of _ (by decide) _ fun j m => (st j m).1, hd,
      List.map_congr_left fun j m => show block 1568 (H.sent j).1 0 = (y j).1 by rw [(st j m).2]]
  by_cases e : p' = p
  swap; · simp only [update_of_ne e]; exact mg.procs p'
  subst e
  simp only [update_self]
  obtain ⟨o', ka, -⟩ := (Wp G M b).2.2.2.1 _ κ g ow
  have F := B.first _ S key ρ view v κ keys s (fun j => (((greeted t M.i).zip ((greeted t M.i).map fun j => (y j).1)).lookup j).getD 0) h.ok hi hv
    (formed_of hS (h.apart.mono (coe_subset.2 subset_union_left))) (formed_of hS (h.apart.mono (coe_subset.2 subset_union_right))) o' nw ins fresh
    (fun a j m ne => by rw [ka]; exact olds a j m ne)
  rw [move_nonce Fp] at F
  refine .some ⟨rfl, rfl, rfl, _, H, _, at', F fun j m => ?_, rfl, w⟩
  have m' : j ∈ greeted t M.i := by
    rw [move_greeted h.ok hi, Sealed.OnBytes.Moves.placed, List.mem_append, mem_sort, mem_sort, mem_sdiff, mem_inter]; tauto
  rw [Keys.zip_map, Keys.Machine.lookup_self _ m']
  show List.ofFn (y j).1 = (H.sent j).1 ∧ ((j, (y j).1), (H.sent j).2) ∈ _
  rw [(st j m').2]
  exact ⟨ofFn_block (st j m').1, List.mem_append_right _ (List.mem_map.2 ⟨j, m', by rw [(st j m').2]⟩)⟩
theorem move_opens (Wp : WishPart) (Fp : FurtherPart) (hS : Suits M.T G M.X.K) (I : MoveClaim G M.X) (B : Move.Besides M Beside) (la : Lasts MakingAt) :
    M.Opens MakingAt (M.MovingAt Beside) 3 := by
  intro b d d' p task period u joins ⟨hl, h64⟩ kd kp mi
  have n3 : joins.isSome ∨ part task 1 = [3] := by by_contra n; rw [kindOf, if_neg n] at kd; split at kd <;> cases kd
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.procs p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have fx : Rust.fixed 64 (arr 64#usize (M.seeds M.i)).val = M.seeds M.i := fixed_arr 64#usize _
  have own : Moulin.ownKey M.X (arr _ (M.seeds M.i)) = M.pk M.i := by rw [Moulin.ownKey, fx]; rfl
  have big := usize_big
  obtain ⟨k, hk⟩ : ∃ k, k = joins.or ((d'.named.map fun y => (y.1, y.2.1)).lookup (part task 5)) := ⟨_, rfl⟩
  obtain ⟨kind, hn⟩ : ∃ kind, kind = ((part task 1).headD 0).val := ⟨_, rfl⟩
  obtain ⟨ρ₀, h₀⟩ : ∃ ρ₀, ρ₀ = if kind = 1 then G.committee M.i else k.elim 0 (·.committee) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = if kind ≠ 3 then ρ₀ else if joins.isSome then G.committee M.i else
    (univ.filter fun j => M.cx (G.committee j) = part task 6).min.elim ρ₀ G.committee := ⟨_, rfl⟩
  have od : M.order d' (.open p task period u joins) = Hop.eval M.octet (startOn M.pk M.i p ((decodeParts task).getD [])
      (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ) := by rw [hρ, h₀, hn, hk]; rfl
  dsimp only
  rw [od]
  by_cases t3 : part task 1 = [3]
  swap
  · have jn := n3.resolve_right t3
    have e : Hop.eval M.octet (startOn M.pk M.i p ((decodeParts task).getD []) (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ) = .copy p p := by
      unfold startOn; rw [if_neg fun v => t3 (v.2.1 jn)]; rfl
    rw [e, move_self]
    refine ⟨({}, d), ?_, rfl, mi⟩
    obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 jn
    simp only [opens]
    split; · rfl
    obtain ⟨x, ex, -⟩ := spec_imp_exists
      ((((MoulinSealed.refines hS.wide G).1 ⟨M.X, [], fun _ => [], G.point, fun _ => [], fun _ _ => [], [], fun x => x.law.support_nonempty.some⟩).1 M.i 0 0).layer.source
        (arr _ u) (arr _ M.hedge) ⟨BitVec.ofFin period⟩)
    rcases reading_cases hS (G.committee M.i) _ _ with ⟨c, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    rw [after_ok ex]
  obtain rfl : kind = 3 := by rw [hn, t3]; rfl
  rw [if_neg (by decide)] at h₀; rw [if_neg (by decide)] at hρ
  have no (h : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u joins = some ({}, d))
      (c : d.procs p = none → ∀ key ∈ k, ∀ S, M.Takes task (part task 5) S key ρ → ¬ (joins.isSome ↔ M.i ∉ S)) :
      let z := M.runs b (d'.step M.i (wire G) (.inr (Hop.eval M.octet (startOn M.pk M.i p ((decodeParts task).getD [])
        (period + 2 ^ 64 * 3 + 2 ^ 72 * joins.isSome.toNat, u) k joins.isSome ρ₀ ρ))))
      ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u joins = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt (M.MovingAt Beside) w.2 z.1.2 := by
    rw [move_refused Wp Fp hS n3 (fun key m => by rw [h₀, Option.mem_def.1 m]; rfl) fun v => c (fr.1 v)]; exact ⟨_, h, rfl, mi⟩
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
  have valid {S key ρ} (t : M.Takes task (part task 5) S key ρ) : ∀ j ∈ greeted (.reshare S key ρ : MoulinMajority.Task G) M.i,
      M.X.K.key (listedKey ρ (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) j) := fun j m => by
    have : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G) := by
      unfold greeted at m; dsimp only at m; split at m
      exacts [mem_union_right _ ((mem_sort _).1 m), move_mem.1 (List.mem_of_mem_erase m)]
    rw [listed_key hS this t.ok]; exact hS.valid _
  rcases joins with _ | key
  swap
  · obtain rfl : k = some key := hk
    obtain rfl : ρ₀ = key.committee := h₀
    obtain rfl : ρ = M.home := hρ
    have hv := h64 rfl
    have pre {β : Type} (f : committee.Committee → committee.Shared → Option β) (r : Option β) :
        (∃ c shared, CommitteeIs (G := G) c M.home (M.T.bytes M.pk M.home) ∧ SharedIs (G := G) M.X shared (part task 5) key (M.T.bytes M.pk key.committee) ∧
          (reading M.T M.pk M.home r fun c => reading M.T M.pk key.committee r fun old => sharing M.X (part task 5) old key (f c)) = f c shared) ∨
        (reading M.T M.pk M.home r fun c => reading M.T M.pk key.committee r fun old => sharing M.X (part task 5) old key (f c)) = r ∧ ∀ S, ¬ M.Takes task (part task 5) S key M.home := by
      rcases reading_cases hS M.home r _ with ⟨c, hc, -, e⟩ | ⟨n, e⟩ <;> rw [e]
      swap; · exact .inr ⟨rfl, fun S t => n ⟨t.ok.2.2.2.2.2, t.apart.mono (coe_subset.2 subset_union_right)⟩⟩
      rcases reading_cases hS key.committee r _ with ⟨old, ho, -, e⟩ | ⟨n, e⟩ <;> rw [e]
      swap; · exact .inr ⟨rfl, fun S t => n ⟨t.olds, t.apart.mono (coe_subset.2 subset_union_left)⟩⟩
      obtain ⟨shared, hs, e⟩ := sharing_eq ho hv (f c)
      exact .inl ⟨c, shared, hc, hs, rfl.trans e ▸ rfl⟩
    let goes (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) : Option (Said G × Bench G) := after r fun
      | .Ok (z, m) => match (decodeParts task).bind (shape (G := G) · key.committee M.home) with
        | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates M.i (.reshare S key M.home)) then
            some ({ greets m with trusts := some (part task 5, key) }, { d with procs := update d.procs p (some (.moving z (.reshare S key M.home) false none 0)) }) else none
        | _ => none
      | .Err _ => some ({}, d)
    have op : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u (some key) = reading M.T M.pk M.home (some ({}, d)) fun c =>
        reading M.T M.pk key.committee (some ({}, d)) fun old => sharing M.X (part task 5) old key fun shared =>
          goes (sealed.party.Reshare.take (X := M.X.ext) shared c (arr _ (M.seeds M.i)) (slice task) x) := by
      simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_pos t3]; rfl
    rcases pre (fun c shared => goes (sealed.party.Reshare.take (X := M.X.ext) shared c (arr _ (M.seeds M.i)) (slice task) x)) (some ({}, d)) with ⟨c, shared, hc, hs, e⟩ | ⟨e, n⟩
    swap; · exact no (op.trans e) fun _ _ m S t => by cases m; exact (n S t).elim
    rcases move_task hS hs hc hl with ⟨q, n⟩ | ⟨S, tk, c', q, t, ht, h1, h2⟩
    · obtain ⟨r, er, rfl⟩ := spec_imp_exists (C.starts.take shared c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q)
      exact no (op.trans (e.trans (after_ok er _))) fun _ _ m S t => by cases m; exact (n S t).elim
    have hi : M.i ∈ (Task.reshare S key M.home : MoulinMajority.Task G).receivers := M.at_home
    have out : M.i ∉ S := fun m => disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) m hi
    obtain ⟨g, eg, cg⟩ := spec_imp_exists ((I.start shared c S key _ _ _ _ (arr _ (M.seeds M.i)) tk c' drawn.deref _ _ hs hc t.ok.2.2.2.1.symm ht h1 h2 ed (by simp) (by simp)).2.1
      M.i hi ((listed_key hS (mem_union_right _ hi) t.ok).trans own.symm))
    obtain ⟨z, rfl, -, nw⟩ := (if_pos (valid t)).mp cg
    obtain ⟨⟨z', m⟩, ez, ey, n⟩ := spec_imp_exists nw
    obtain ⟨r, er, y, rfl, w⟩ := spec_imp_exists (C.starts.take shared c (arr _ (M.seeds M.i)) (slice task) x (period, u) _ q drawn _ hS.sized hx rk
      (by rw [h1, ht.group.kind]; rfl) (ed.trans dr.symm) eg z' m ez)
    rw [fx] at n
    have := move_begun (z := ⟨z', y⟩) Wp Fp hS B la t hv hl kp mi (fr.2 ep) (mem_union_right _ hi) (v := 0) (κ := ⟨fun _ => none, G.members M.home⟩) s
      (by unfold Desk.holds; rw [t.wired hS hv]; exact (if_pos rfl).trans (if_neg out)) nofun rfl (fun _ _ => rfl)
      (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun m => (out m).elim) w ey n
    rw [t.decode hl, Option.getD_some, t.starts hS hv hl (jn := (some key).isSome) (iff_of_true rfl out)]
    refine ⟨(_, _), op.trans (e.trans ((after_ok er _).trans ?_)), this.2.1, this.2.2⟩
    simp only [t.decode hl, Option.bind_some, t.shape hS hv, if_neg out, if_pos this.1]
  · have n1 : part task 1 ≠ [1] := by rw [t3]; decide
    have fd := Keys.find_named (f := fun x : KeyInfo × committee.Share => bytes x.2.public.name.val) (fun _ _ h => Holds.named h) (part task 5) mi.shares
    rw [Option.none_or, Keys.lookup_map] at hk
    have fl : (univ.filter fun j => List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk (G.committee j)]) = part task 6) = univ.filter fun j => M.cx (G.committee j) = part task 6 :=
      filter_congr fun j _ => by rw [cx_at]
    rcases reading_cases hS M.home (some (({} : Said G), d)) (fun _ => (none : Option (Said G × Bench G))) with ⟨c₀, hc₀, inj, -⟩ | ⟨n, -⟩
    swap
    · refine no ?_ fun _ key m S t _ => n ⟨⟨_, M.at_home⟩, ?_⟩
      · simp only [opens, if_neg (not_not.2 ep)]
        rcases reading_cases hS M.home _ _ with ⟨_, hc, inj, -⟩ | ⟨-, e⟩
        exacts [(n ⟨hc.2.2.1, inj⟩).elim, e]
      · rw [hk] at m
        obtain ⟨y, ey, rfl⟩ := Option.mem_map.1 m
        rw [Option.mem_def.1 ey] at fd
        generalize d.shares.find? _ = o at fd
        cases fd with | some hh => exact (show y.1.committee = M.home from hh.key ▸ hh.good.home _ (List.mem_singleton_self _)) ▸ t.apart.mono (coe_subset.2 subset_union_left)
    have rd {β : Type} (r : Option β) (f : Option β) : (reading M.T M.pk M.home r fun _ => f) = f := by
      rcases reading_cases hS M.home r (fun _ => f) with ⟨_, -, -, e⟩ | ⟨n, -⟩
      exacts [e, (n ⟨hc₀.2.2.1, inj⟩).elim]
    rcases ek : d.shares.find? (fun x => bytes x.2.public.name.val = part task 5) with _ | ⟨key, share⟩ <;>
      rcases ey : d'.named.lookup (part task 5) with _ | ⟨key', v, κ⟩ <;> rw [ek, ey] at fd <;> cases fd
    · exact no (by simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_neg n1, ek]; exact rd _ _) fun _ _ m => by rw [hk, ey] at m; cases m
    rename_i hh
    obtain rfl : key' = key := hh.key
    rw [ey] at hk
    obtain rfl : k = some key' := hk
    obtain rfl : ρ₀ = key'.committee := h₀
    have home : key'.committee = M.home := hh.good.home _ (List.mem_singleton_self _)
    have hs := hh.share
    have hv : (part task 5).length = 64 := hh.good.suits.named key'
    replace hρ : ρ = (univ.filter fun j => M.cx (G.committee j) = part task 6).min.elim key'.committee G.committee := hρ
    let goes (ρ : ℕ) (r : Result (core.result.Result (sealed.party.Reshare × alloc.vec.Vec U8) Abort)) : Option (Said G × Bench G) := after r fun
      | .Ok (z, m) => match (decodeParts task).bind (shape (G := G) · key'.committee ρ) with
        | some (.reshare S _ _, _) => if m.val.length = 64 + 1568 * #(mates M.i (.reshare S key' ρ)) then
            some ({ greets m with trusts := none }, { d with procs := update d.procs p (some (.moving z (.reshare S key' ρ) false none 0)) }) else none
        | _ => none
      | .Err _ => some ({}, d)
    have op : opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u none = (univ.filter fun j => M.cx (G.committee j) = part task 6).min.elim (some ({}, d)) fun j =>
        reading M.T M.pk (G.committee j) (some ({}, d)) fun new => goes (G.committee j) (sealed.party.Reshare.give (X := M.X.ext) share new (arr _ (M.seeds M.i)) (slice task) x) := by
      simp only [opens, if_neg (not_not.2 ep), after_ok ex, if_neg n1, ek, if_pos t3, fl]; exact rd _ _
    rcases em : (univ.filter fun j => M.cx (G.committee j) = part task 6).min with _ | j <;> rw [em] at hρ op
    · exact no op fun _ _ m S t => by cases m; exact (t.ok.2.2.2.1 hρ).elim
    obtain rfl : ρ = G.committee j := hρ
    rcases reading_cases hS (G.committee j) (some (({} : Said G), d)) fun new =>
      goes (G.committee j) (sealed.party.Reshare.give (X := M.X.ext) share new (arr _ (M.seeds M.i)) (slice task) x) with ⟨c, hc, -, e⟩ | ⟨n, e⟩
    swap; · exact no (op.trans e) fun _ _ m S t => by cases m; exact (n ⟨t.ok.2.2.2.2.2, t.apart.mono (coe_subset.2 subset_union_right)⟩).elim
    have hs' : ShareIs M.X share M.i key' (M.T.bytes M.pk key'.committee) _ := (congrArg (fun ρ => ShareIs M.X share M.i key' (M.T.bytes M.pk ρ) _) home).mpr hs
    have sd : SharedIs (G := G) M.X share.public (part task 5) key' (M.T.bytes M.pk key'.committee) := hs'.shared
    rcases move_task hS sd hc hl with ⟨q, n⟩ | ⟨S, tk, c', q, t, ht, h1, h2⟩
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
        rw [listed_key hS (mem_union_left _ m) t.ok, own] at a
        exact t.apart (mem_coe.2 (mem_union_left _ (t.ok.1 m))) (mem_coe.2 (mem_union_left _ mine)) a ▸ m))
      obtain ⟨r, er, rfl⟩ := spec_imp_exists (Gv _ hS.sized hx rk pur (ed.trans dr.symm) eh eg)
      refine no (op.trans (e.trans (after_ok er _))) fun _ _ m S' t' v => ?_
      cases m
      have := (t.shape hS hv).symm.trans (Option.some.inj ((t.decode hl).symm.trans (t'.decode hl)) ▸ t'.shape hS hv)
      cases this
      exact Bool.false_ne_true (v.2 mem)
    have hi : M.i ∈ everyone (.reshare S key' (G.committee j) : MoulinMajority.Task G) := mem_union_left _ mem
    obtain ⟨g, eg, cg⟩ := spec_imp_exists (St.2.2 share M.i _ held hs' mem ((listed_key hS hi t.ok).trans own.symm) eh)
    obtain ⟨z, rfl, me, nw⟩ := (if_pos (valid t)).mp cg
    obtain ⟨⟨z', m⟩, ez, ey', n⟩ := spec_imp_exists nw
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (hg.point_spec z.1.me)
    rw [me, Moulin.party_at (move_mem.2 hi)] at ha
    obtain ⟨r, er, y, rfl, w⟩ := spec_imp_exists ((Gv _ hS.sized hx rk pur (ed.trans dr.symm) eh eg a ea).2 z' m (UScalar.eq_of_val_eq (ha.trans hs'.index.symm)) ez)
    rw [fx] at n
    have ne : M.i ∉ G.members (G.committee j) := disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) mem
    have := move_begun (z := ⟨_, y⟩) Wp Fp hS B la t hv hl kp mi (fr.2 ep) hi (v := v) (κ := ⟨κ, G.members (G.committee j)⟩) s
      (by unfold Desk.holds; rw [t.wired hS hv]
          exact (if_pos rfl).trans ((if_pos mem).trans (by rw [ey]; exact if_pos rfl)))
      hh.owns rfl (fun k a => hh.inside k (home ▸ a)) (fun a => (ne a).elim) (fun _ k a c => by
        have hk : k ∈ G.members M.home := home ▸ t.ok.1 a
        refine (if_neg fun v => disjoint_left.1 (MoulinMajority.disjoint_old_new t.ok) a (mem_filter.2 ⟨mem_univ _, v⟩)).trans ?_
        exact (Fixed.record_key hh.good M.at_home hk).trans (congrArg List.ofFn (if_neg c))) w ey' n
    rw [t.decode hl, Option.getD_some, t.starts hS hv hl (jn := (none : Option KeyInfo).isSome) (iff_of_false Bool.false_ne_true (not_not.2 mem))]
    refine ⟨(_, _), op.trans (e.trans ((after_ok er _).trans ?_)), this.2.1, this.2.2⟩
    simp only [t.decode hl, Option.bind_some, t.shape hS hv, if_pos mem, if_pos this.1]
end Machine
/-- Resharing, from the values of wishes and the claims on replies. -/
theorem movingPart (Wp : WishPart) (Fp : FurtherPart) (R : MoveReplies) : MovingPart := fun G M hS =>
  let ⟨_, B⟩ := R G M hS; have I := Moulin.ShutMove.moving G M.X hS.laid hS.sized hS.wide
  ⟨_, Machine.move_lasts Wp B, fun _ la => ⟨Machine.move_opens Wp Fp hS I B la, Machine.move_feeds I B Wp hS, nofun⟩⟩
theorem moving_of (R : MoveReplies) : MovingPart := movingPart wishes further R
end Refine.MoulinSealedBound.Moves
