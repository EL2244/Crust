import Refine.MoulinHelpedSealed.ChosenMoves.Proof.UsingFeeds
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Committee
/-! # The call that signs a key file follows the game -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner gvOf toldOf
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here hashed)
open Refine.Helped.Short (ShortAt sentAs sizeAt placeAs picked Signer GuardIs)
open Refine.Helped.Sign (chosen gvOf Asked pickAt muAt less Erased Free ReadyIn Same)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V : Type}
namespace Online
open Aeneas.Std.WP
variable {F : Fixed G V} {b : moulin_helped.deposit.Ready} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option Going)} {y : Bytes}
theorem part_short {n} (hy : y.length < n) (i) : (part y i).length < n := by
  rw [Refine.Helped.part]
  rcases v : decodeParts y with _ | l
  · simp; omega
  · rcases w : l[i]? with _ | z
    · simp [List.getD_eq_getElem?_getD, w]; omega
    · have := Byte.length_lt_of_mem (List.mem_of_getElem? w)
      rw [Byte.decode_sound _ _ v] at this
      simpa [List.getD_eq_getElem?_getD, w] using this.trans_lt hy
/-- Four rounds that the code has started are the phase of the process. -/
theorem fast_agrees (g : F.Good) (h : Held F b a H0 c0 p) (hs : ∀ k, Slot F (Quick F) H0 c0.own p a k (phases k)) (st : Sits s a) {pub}
    (rd : ReadyIn .live pub (GuardIs H0.l.task (additiveShares H0.l.task H0.l.party c0.own)) b H0 c0.own p) (mem : H0.l.party ∈ H0.l.task.signers)
    (sn : Signer .live b H0 c0.own (additiveShares H0.l.task H0.l.party c0.own) p ∧ b.guards.val ≠ []) {msg ts} (ad : Free p ts) (lm : msg.length < 2 ^ 60) (free : phases k = none)
    {rq : Request (types G V)} (er : rq = ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, a.t.signers, msg, .attempts ts⟩) (ar : rq ∈ d.armed) {sg b'} {v : alloc.vec.Vec U8}
    (ev : let H' := sentAs F.X .live (additiveShares H0.l.task H0.l.party c0.own) (Helped.Sign.opened F.X H0 p.maskedKey ts msg 1) (Helped.Short.first p ts)
      bytes v.val = Helped.sentAt F.X .live H' H'.l.last ∧ ReadyIn .live pub (GuardIs H0.l.task (additiveShares H0.l.task H0.l.party c0.own)) b' H0 c0.own (less p ts) ∧ Same b' b ∧
        ShortAt F.X .live pub H0 c0.own (additiveShares H0.l.task H0.l.party c0.own) p ts (muAt F.X p msg) 0 0 sg H'
          (Helped.Short.after1 H0.l.task (placeAs .live H0) p ts (muAt F.X p msg))) (y₀) :
    F.Agrees BatchAt (ReadyAt F (Quick F)) d q a (.sign k y₀) (some ((.octets (bytes v.val), s.rid.map (s.t, ·, s.age)),
      { d with procs := update d.procs q (some ⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' (update phases k (some (some (.short sg))))⟩) }))
      (F.runs (a.take F.i F.D F.store.1 d.armed (.fast k rq))) := by
  obtain ⟨ev, rd', sm, sa⟩ := ev
  subst er
  set rq : Request (types G V) := ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, a.t.signers, msg, .attempts ts⟩
  have mi : F.i ∈ a.t.signers := by rw [signers_eq h, ← h.party.2]; exact mem
  have ask := ad.asked rd.batch
  have em := (slot_none (hs k)).1 free
  rw [(takes_fast h d.armed rq rfl ⟨rfl, rfl⟩).trans (if_pos ⟨⟨mi, ar⟩, em, ask.ne, ask.le, ad.2⟩)]
  dsimp only
  rw [runs_padded]
  set th := F.point (.hash (.opening a.th true ts msg)) with eth
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  have sn0 {c : Sessions.Phase G} (e : c.transcript = (briefed F.i c0 ts msg).transcript) : SinceFast c ts [] := ⟨ask.ne, nofun, msg, _, congrArg (·.past) e⟩
  set H1 := Helped.Sign.opened F.X H0 p.maskedKey ts msg 1
  have hv : List.ofFn th = H1.contextAt F.X (Helped.Short.first (G := G) p ts).step := by
    rw [eth, Fixed.point_opening (by omega) (by have := ask.le; omega) fun τ z => by have := ask.low τ z; omega, ← h.th]; rfl
  obtain ⟨s1, s2, s3⟩ := sent_parts (H := H1) (f := Helped.Short.first p ts) g h mem rfl rfl rfl (additiveShares H0.l.task H0.l.party c0.own) trivial hv
  have own : additiveShares (briefed F.i c0 ts msg).transcript.task F.i (briefed F.i c0 ts msg).own = additiveShares H0.l.task H0.l.party c0.own := by
    rw [h.party.2, ← ct]; rfl
  dsimp only
  rw [own, (sn0 rfl).attempts]
  set c : Sessions.Phase G := { briefed F.i c0 ts msg with
    wait := some fun x l => mute (Helped.Short.after1 H0.l.task (placeAs .live H0) p ts (muAt F.X p msg) x l), log := [(Helped.Short.first p ts, {})] }
  have inS : F.i ∈ H0.l.task.signers.sort (· ≤ ·) := (Finset.mem_sort _).2 (h.party.2 ▸ mem)
  have lf : (linkOf (faceAt c) F.i).fields = [.sum (H0.l.task.signers.sort (· ≤ ·)) (Helped.Short.formOf (sizeAt H0 ts 0 0))] :=
    ((sn0 (c := c) rfl).link rfl _).trans (ct ▸ fast_fields (live := 0) (r := 0) ask.ne sn.1.some (by decide) fun z => absurd rfl z)
  have rb : Helped.Short.Ready b' H0 c0.own (less p ts) := ⟨pub, rd', by
    rw [if_pos mem]; exact ⟨sn.1.same sm rd'.batch.toLoaded rd'.live, fun z => sn.2 (sm.2.2.2.1.1 z)⟩⟩
  refine agrees (fd := .sign k y₀) h st ⟨rfl, rfl, rfl⟩ ?_ (ready_put (k := k) (h.spend rb c _ _ _ (by rw [sign_stands]; simp [h.live])) hs rfl ⟨rfl, rfl, rfl⟩
    (fun j z => ⟨(update_of_ne (show j + 1 ≠ k + 1 by omega) _ _).trans (update_of_ne (Nat.succ_ne_zero j) _ _), (update_of_ne z _ _).trans (update_of_ne z _ _),
      update_of_ne z _ _⟩)
    ⟨p, c, _, ⟨rfl, rfl, rfl⟩, update_self .., update_self .., mem, pub, ts, _, 0, _, _, _, Helped.Short.first p ts, [], sa, rfl, ct, rfl, rfl, sn0 rfl, rfl,
      by simp only [update_self]; exact s3, s2, rfl, rfl, rfl, nofun⟩)
  rw [Feed.slot, face_up]
  refine congrArg Word.octets (ev.trans ((message_sum sa.fields (by rw [sa.phase.party, h.party.2]; exact inS) (sa.phase.t ▸ sn.1.plain.2.1) _).trans
    (Eq.trans ?_ (clear_sum F lf inS _ (show c0.transcript.task.receivers = ∅ from ct ▸ sn.1.plain.2.1)).symm)))
  rw [s1]
  refine congrArg _ ((shown_false ..).trans (Eq.trans ?_ (leaves_false ..).symm))
  rw [zero_mul]; rfl
end Online
end Refine.MoulinHelpedSealed
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word Proc printed Input)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types holding)
open Refine.Helped (slice part ShareIs)
open Refine.Helped.Sign (Free reportOf report_spec message_spec file_sign file_bare)
open Refine.MoulinHelpedSealed.Keys (readyAt signs batches printed_free)
open Aeneas.Std.WP
variable {G : Setup}
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt}
theorem three_pass {F : Fixed G Unit} {a : Proc G} {k} {y : Bytes} (h : ((decodeParts y).getD []).length = 3) : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = .pass := by
  simp only [Proc.reads]
  show (match decodeParts y, a.t.afterCommit with | some [rid, count, msg, [kind]], .batch _ key _ => _ | _, _ => _ : Input G Unit) = _
  split
  · next e _ => rw [e] at h; cases h
  · rfl
theorem filed_cases (a : Proc G) (k y) : filed M.W a (.sign k y) .pass = .pass ∨ ∃ r, filed M.W a (.sign k y) .pass = .fast k r := by
  simp only [filed]; split
  · split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem nats_slice {y : Bytes} (h : y.length < 2 ^ 60) (hw : System.Platform.numBits = 64) : nats (slice y).val = y.map (·.val) := by
  conv_rhs => rw [← slice_bytes h hw]
  simp [bytes, nats, Function.comp_def]
theorem using_files (w : WishPart) (hM : M.Ok) : M.Files MakingAt MovingAt := by
  intro b d p e kept a k hp S₀
  have same : update d.procs p (some (.using e kept)) = d.procs := by rw [← hp, update_eq_self]
  rcases id S₀ with ⟨dr, S⟩ | ⟨S, key, K, nm, cm, ht, ow, hκ, hz, g, S', ⟨x, rfl, hx⟩, p₃, p₅, p₀, pg, pn⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    have no (report y) : files M.X M.i d p k report y (.using e kept) = some ({}, d) := by cases kept <;> simp only [files, st]
    refine ⟨fun y _ _ => ⟨_, by simp only [feeds, MoulinHelpedSealed.feeds, st, Option.map_some], S₀⟩, fun report y _ _ => ?_⟩
    dsimp only; rw [steps_dead w dead, no]
    exact ⟨_, by rw [same], S₀, fun l => by simp [dead] at l⟩
  obtain ⟨F, eF⟩ : ∃ F, F = M.under b cm a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have pass (armed) : F.runs (a.proc.take F.i F.D F.store.1 armed .pass) = none := by rw [Proc.take]; split <;> rfl
  refine ⟨fun y sh three => ?_, fun report y lr ly => ?_⟩
  · have ef : feeds M.X M.i d p (.using e (some x)) (.sign k y) = (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e (.sign k y)).map fun z =>
        ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · (some x))) }) := by
      obtain ⟨t, r, n, st⟩ := e
      cases et; subst eF; rfl
    rw [← eF] at g S'
    have A : F.Agrees F.BatchAt (readyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc (.sign k y)
        (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e (.sign k y)) (F.takes d.armed a.proc (.sign k y)) := by
      rcases st : e.stands with x | ⟨z, ph⟩ | _
      exacts [batches F g _ p e x _ _ sh rfl st S', signs F g _ _ p e z ph _ _ sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) rfl st S']
    rw [Fixed.takes, three_pass three, pass] at A
    obtain ⟨s, es, v, -⟩ := A
    have gr := group_next (armed := d.armed) (y := .sign k y) g S' sh pg es (update_self ..)
    refine ⟨.using s (some x), ?_, .inr ⟨S, key, K, nm, cm, ht, ow, hκ, hz, eF ▸ ⟨g, v, ⟨x, rfl, eF ▸ hx⟩, p₃, p₅, p₀, gr, feeds_named (d := ⟨d.armed, fun _ => some e⟩) rfl es (update_self ..) pn⟩⟩⟩
    rw [ef, es, Option.map_some]; dsimp only; rw [update_self]; rfl
  intro y'
  set msg : Bytes := 255 :: List.ofFn (M.X.hashOf "holds" [report]) with emsg
  have lm : msg.length = 65 := by rw [emsg, List.length_cons, List.length_ofFn]
  have dc : decodeParts (encode [y, msg, report]) = some [y, msg, report] := Refine.Helped.Code.decodeParts_encode (by
    refine (Refine.Helped.Code.encode_le_room ?_).trans_lt ?_
    · simp only [Refine.Helped.Code.short_cons, lm]; exact ⟨by omega, by omega, by omega, Refine.Helped.Code.short_nil⟩
    · simp only [Refine.Helped.Code.roomOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lm]; omega)
  have rp : F.runs (a.proc.reads F.i F.D F.store.1 y') = .pass := three_pass (by rw [dc]; rfl)
  have model : M.steps b d.armed a y' = ((F.runs (a.proc.take F.i F.D F.store.1 d.armed (filed M.W a.proc y' .pass))).map fun z => (z.1, { a with proc := z.2 }, none), b) := by
    rw [(w G M b).2.2.2.2 d.armed a y' (.inl (by rw [ht]; simp)), takes_filed hM hz ht hκ nm, ← eF, rp]
  have fb (u) : a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y')) u = false := by
    rw [falls_filed hM hz ht hκ nm, ← eF]; dsimp only; rw [rp]
    obtain v | ⟨r, v⟩ := filed_cases (M := M) a.proc k (encode [y, msg, report]) <;> rw [show filed M.W a.proc y' .pass = _ from v] <;> rfl
  have quiet (u : files M.X M.i d p k report y (.using e (some x)) = some ({}, d)) (v : F.runs (a.proc.take F.i F.D F.store.1 d.armed (filed M.W a.proc y' .pass)) = none) :
      M.Agrees (M.steps b d.armed a y').2 MakingAt MovingAt d p a y' (files M.X M.i d p k report y (.using e (some x))) (M.steps b d.armed a y').1 := by
    rw [model, v, u]; exact ⟨_, by rw [same], S₀, fun _ => by rw [fb]; nofun⟩
  have dead (u : a.proc.live = false) : F.runs (a.proc.take F.i F.D F.store.1 d.armed (filed M.W a.proc y' .pass)) = none := by simp only [Proc.take, u]; rfl
  rw [← eF] at g S' hx
  rcases st : e.stands with z | ⟨z, ph⟩ | _
  · refine quiet (by simp only [files, st]) ?_
    obtain ⟨-, _, _, _, pl, -, h⟩ : F.BatchAt z a.proc := by have := S'.2.2.2; rwa [st] at this
    obtain u | ⟨r, u⟩ := filed_cases (M := M) a.proc k (encode [y, msg, report]) <;> rw [show filed M.W a.proc y' .pass = _ from u]
    · exact pass _
    · have : MoulinHelped.Sealed.OnBytes.pool a.proc.memory = none := by
        have := h.placed
        cases pl
        · simp [MoulinHelped.Sealed.OnBytes.pool, this.2.1]
        · obtain ⟨_, v, -⟩ := this; simp [MoulinHelped.Sealed.OnBytes.pool, v.phases]
        · obtain ⟨_, _, v, -⟩ := this; simp [MoulinHelped.Sealed.OnBytes.pool, v.phases]
        · obtain ⟨_, v, -⟩ := this; simp [MoulinHelped.Sealed.OnBytes.pool, v.load, v.open']
        · obtain ⟨_, v, -⟩ := this; simp [MoulinHelped.Sealed.OnBytes.pool, v.load, v.open']
      simp only [Proc.take, Proc.fast, this]; generalize r.aux = q; split_ifs <;> cases q <;> rfl
  swap
  · exact quiet (by simp only [files, st]) (dead (by have := S'.2.2.2; rwa [st] at this))
  have fi : F.i = M.i := by rw [eF]; rfl
  have fx : F.X = M.X := by rw [eF]; rfl
  obtain ⟨S₁, K₁, ea⟩ : ∃ S₁ K₁, a.proc.t.afterCommit = .batch S₁ key K₁ := by rw [ht]; rcases K with ⟨_, _ | _, _, _⟩ <;> exact ⟨_, _, rfl⟩
  let ts := y.map (·.val); let old := part report 5
  let rq : Request (types G Unit) := ⟨holding G Unit (formOf M.W).level [key] key, a.proc.t.signers, msg, .attempts ts⟩
  have lo : old.length < 2 ^ 60 := (Online.part_short lr 5).trans (by norm_num)
  have lo' : (slice old).val.length < 2 ^ 60 := by rw [← Rust.bytes_length, slice_bytes lo hM.wide]; exact lo
  have own : reportOf M.X F.N.committee nm key = fun o => encode [a.proc.parts.getD 3 [], a.proc.parts.getD 5 [], List.ofFn key.rho,
      MoulinHelped.pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), a.proc.parts.getD 0 [], o] := by rw [p₃, p₅, p₀, eF]; rfl
  have vw : (record F.N M.i F.store key a.share).view = nm := by rw [eF]; rfl
  obtain ⟨v₁, e₁, r₁⟩ := spec_imp_exists (report_spec (X := M.X) hM.laid hM.wide hx.shared (slice old) lo')
  rw [slice_bytes lo hM.wide, vw] at r₁
  obtain ⟨v₂, e₂, r₂⟩ := spec_imp_exists (message_spec (X := M.X) (slice report))
  rw [slice_bytes (by omega) hM.wide, ← emsg] at r₂
  have lq : (fileRequest z y msg 1).length < 2 ^ 60 := by
    refine (Refine.Helped.Code.encode_le_room ?_).trans_lt ?_
    · simp only [Refine.Helped.Code.short_cons, lm, Rust.bytes_length, List.length_cons]; exact ⟨by simp, by omega, by omega, by simp, Refine.Helped.Code.short_nil⟩
    · simp [Refine.Helped.Code.roomOf, lm]; omega
  have lq' : (slice (fileRequest z y msg 1)).val.length < 2 ^ 60 := by rwa [← Rust.bytes_length, slice_bytes lq hM.wide]
  have other (er : reportOf M.X F.N.committee nm key old ≠ report) : files M.X M.i d p k report y (.using e (some x)) = some ({}, d) := by
    simp only [files, st, show e.t.afterCommit = _ from S'.1 ▸ ea]
    rw [after_ok e₁, r₁, if_pos er]
  have code {res z'} (e₃ : moulin_helped.deposit.Ready.sign_own_file (X := M.X.ext) z (slice (fileRequest z y msg 1)) x (slice old) = .ok (res, z')) :
      files M.X M.i d p k report y (.using e (some x)) = if reportOf M.X F.N.committee nm key old ≠ report then some ({}, d) else
      if ph k = none ∧ (M.i ∈ a.proc.t.signers → rq ∈ d.armed) then
        match res with
        | .Ok (s, m) => some ({ word := .octets (bytes m.val), mark := e.rid.map (e.t, ·, e.age) }, { d with
            procs := update d.procs p (some (.using ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready z' (update ph k (some (some (.short s))))⟩ (some x))) })
        | .Err _ => some ({}, { d with procs := update d.procs p (some (.using { e with stands := .ready z' ph } (some x))) }) else some ({}, d) := by
    simp only [files, st, show e.t.afterCommit = _ from S'.1 ▸ ea, show keyIn e.t = some key by rw [et]; rfl, Option.toList_some, show e.t.signers = a.proc.t.signers by rw [S'.1]]
    rw [after_ok e₁, r₁]
    refine if_congr Iff.rfl rfl ?_
    rw [after_ok e₂, r₂]
    refine if_congr Iff.rfl ?_ rfl
    rw [after_ok e₃]; rcases res with ⟨_, _⟩ | _ <;> rfl
  have refuses (e₃ : moulin_helped.deposit.Ready.sign_own_file (X := M.X.ext) z (slice (fileRequest z y msg 1)) x (slice old) = .ok (.Err .Task, z)) :
      files M.X M.i d p k report y (.using e (some x)) = some ({}, d) := by
    rw [code e₃]
    have : ({ d with procs := update d.procs p (some (.using { e with stands := .ready z ph } (some x))) } : Bench G) = d := by rw [← st, same]
    simp only [this, ite_self]
  have R : readyAt F z ph a.proc := by have := S'.2.2.2; rwa [st] at this
  rcases R with ⟨H, c0, pl, h, hs⟩ | ⟨lv, er⟩
  swap
  · exact quiet (refuses (file_bare hM.laid hx (pg z ph st er.1) ea er.2.1.1.2.2.2.1 _ _ lq' lo')) (dead lv)
  obtain ⟨pub, rd, sn⟩ := h.code
  obtain ⟨S₂, K₂, Z, eH⟩ := rd.batch.task
  obtain rfl : key = pl.key := by have := ea.symm.trans (h.task.2.symm.trans eH); cases this; rfl
  have rq' : rq = ⟨holding G Unit F.N.level (F.store.1.map (·.2.1)) pl.key, a.proc.t.signers, msg, .attempts ts⟩ := by rw [eF]; rfl
  have fl : filed M.W a.proc y' .pass = if reportOf M.X F.N.committee nm pl.key old = report then .fast k rq else .pass := by
    show filed M.W a.proc (.sign k (encode [y, msg, report])) .pass = _
    simp only [filed, dc, ea]
    refine if_congr ⟨fun ⟨o, v⟩ => ?_, fun v => ⟨old, v.symm.trans (congrFun own old)⟩⟩ (by rw [show keyIn a.proc.t = some pl.key by rw [ht]; rfl]; rfl) rfl
    have : old = o := by
      simp only [old, Refine.Helped.part]
      rw [v, Refine.Helped.Code.decodeParts_encode (v ▸ by omega)]; rfl
    rw [this, v]; exact congrFun own o
  have tf := Online.takes_fast (k := k) h d.armed rq rfl (by rw [rq']; exact ⟨rfl, rfl⟩)
  by_cases mem : H.l.party ∈ H.l.task.signers
  swap
  · rw [if_neg mem] at sn
    refine quiet (refuses (file_bare hM.laid hx rd.batch.ch.group eH sn.1.2.2.2.1 _ _ lq' lo')) ?_
    rw [fl]; split
    · exact tf.trans (if_neg fun u => mem (by rw [h.party.2, ← Online.signers_eq h]; exact u.1.1))
    · exact pass _
  rw [if_pos mem] at sn
  have mi : M.i ∈ a.proc.t.signers := by rw [Online.signers_eq h, ← fi, ← h.party.2]; exact mem
  have hi : F.In F.i := Online.home_of g h (h.party.2 ▸ H.l.task.keepers_old mem)
  by_cases er : reportOf M.X F.N.committee nm pl.key old = report
  swap
  · exact quiet (other er) (by rw [fl, if_neg er]; exact pass _)
  rw [st] at pn
  obtain ⟨⟨res, z'⟩, e₃, r₃⟩ := spec_imp_exists (file_sign (X := M.X) hM.laid rd sn.1 sn.2 (share := x) (by rw [h.party.2, fi]; exact hx)
    (fun j m n => by
      rw [h.party.2] at n
      rw [h.keys j (by rw [← Online.after_parties, ← h.task.2]; exact m) n, ← fi, Fixed.record_key g hi (Online.home_of g h m), Fixed.listedKey, if_neg n])
    (h.party.2 ▸ h.mine) (by rw [h.party.2, fi]; exact if_pos rfl) ⟨(congrArg Prod.fst pn).trans (by rw [eF]; rfl), (congrArg Prod.snd pn).trans vw.symm⟩
    (slice (fileRequest z y msg 1)) (slice y) (slice old) lo' (by rw [← Rust.bytes_length, slice_bytes (by omega) hM.wide]; omega) lq' (by
      rw [slice_bytes lq hM.wide, slice_bytes lo hM.wide, vw, er, ← emsg, Refine.Helped.Sign.counted_nats, ← Rust.bytes_length, slice_bytes (by omega) hM.wide]; rfl))
  rw [slice_bytes lo hM.wide, vw, nats_slice (by omega) hM.wide] at r₃
  rw [er, ← emsg] at r₃
  rw [if_pos er] at fl
  by_cases u : ph k = none ∧ (M.i ∈ a.proc.t.signers → rq ∈ d.armed)
  swap
  · refine quiet (by rw [code e₃, if_neg (not_not.2 er), if_neg u]) ?_
    rw [fl]; exact tf.trans (if_neg fun v => u ⟨(Online.slot_none (hs k)).2 v.2.1, fun _ => v.1.2⟩)
  by_cases ad : Free pl ts
  swap
  · cases r₃.2 ad
    refine quiet (refuses e₃) ?_
    rw [fl]; exact tf.trans (if_neg fun v => ad ⟨v.2.2.1, v.2.2.2.2⟩)
  obtain ⟨sg, v, rfl, ev⟩ := r₃.1 ad
  rw [model, fl, code e₃, if_neg (not_not.2 er), if_pos u]
  have A := Online.fast_agrees (BatchAt := F.BatchAt) (d := ⟨d.armed, fun _ => some e⟩) (q := p) (s := e) g h hs ⟨S'.1, S'.2.1, S'.2.2.1⟩ rd mem sn ad (by omega) u.1
    rq' (u.2 mi) (by rw [fx]; exact ev) (encode [y, msg, report])
  have pk {o} (u : F.runs (a.proc.take F.i F.D F.store.1 d.armed (.fast k rq)) = some o) : o.2.parts = a.proc.parts := parts_kept u
  generalize F.runs (a.proc.take F.i F.D F.store.1 d.armed (.fast k rq)) = o at A pk
  rcases o with _ | ⟨wd, c⟩
  · obtain ⟨_, es, -⟩ := A
    have := congrArg (fun o => o.map (·.1.1)) es; cases this
  obtain ⟨s, es, v⟩ := A
  obtain ⟨e₄, e₅⟩ := Prod.mk.inj (Option.some.inj es)
  obtain rfl : _ = s := by have := congrArg (fun u : MoulinHelpedSealed.Bench G Unit => u.procs p) e₅; simpa using this
  have ct : c.t = .batch S pl.key K := v.1.symm.trans et
  have pc : c.parts = a.proc.parts := pk rfl
  rw [Online.sign_stands] at v
  refine ⟨.using ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready z' (update ph k (some (some (.short sg))))⟩ (some x), [], ?_, ?_, .nil, nofun⟩
  · obtain ⟨e₆, e₇⟩ := Prod.mk.inj e₄
    rw [placing_batch (c := { a with proc := c }) ct]; dsimp only
    rw [List.append_nil, e₆, e₇, eF, under_form, printed_free]; rfl
  · rw [fb]; subst eF
    exact .inr ⟨S, pl.key, K, nm, cm, ct, ow, hκ, hz, g, v, ⟨x, rfl, hx⟩, pc ▸ p₃, pc ▸ p₅, pc ▸ p₀, (fun _ _ e' dr => by cases e'; rw [ev.2.1.live] at dr; cases dr), by simp only [Naming] at pn ⊢; rwa [own_named e₃]⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
