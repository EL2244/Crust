import Refine.MoulinSealedBound.ChosenMoves.Proof.UsingFeeds
import Refine.MoulinSealedBound.ChosenMoves.Proof.FileStart
import Refine.MoulinSealedBound.ChosenMoves.Proof.Committee
/-! # The call that signs a key file follows the game -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin.Sign
open Refine.Moulin (mem_olds hashed)
open Aeneas.Std.WP
variable {G : Setup} {V : Type}
namespace Online
variable {F : Fixed G V} {b : sign.Batch} {a : Proc G} {H0 : Here G} {c0 : Sessions.Phase G} {p : ReadyBatch} {k : ℕ}
  {BatchAt} {d : Bench G V} {q : ℕ} {s : Seat G} {phases : ℕ → Option (Option sign.Signing)} {y : Bytes}
theorem part_short {n} (hy : y.length < n) (i) : (part y i).length < n := by
  rw [Refine.Moulin.part]
  rcases v : decodeParts y with _ | l
  · simp; omega
  · rcases w : l[i]? with _ | z
    · simp [List.getD_eq_getElem?_getD, w]; omega
    · have := Byte.length_lt_of_mem (List.mem_of_getElem? w)
      rw [Byte.decode_sound _ _ v] at this
      simpa [List.getD_eq_getElem?_getD, w] using this.trans_lt hy
/-- A phase that the code has started is the phase of the process. -/
theorem phase_agrees (g : F.Good) (h : F.Loaded b a H0 c0 p) (hs : ∀ k, Slot F H0 c0.own p a k (phases k))
    (st : s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age) {pub} (rd : ReadyAs .live pub b H0 c0.own p) {S K} (et : H0.l.task = .batch S p.key ⟨K, 0, 0⟩)
    {msg ts} (ad : Admits H0 p y msg ts) (lm : msg.length < 2 ^ 60) (free : phases k = none) {rq : Request (types G V)}
    (er : rq = ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, S, msg, .attempts ts⟩) (ar : rq ∈ d.armed) {sg b'} {v : alloc.vec.Vec U8}
    (ev : bytes v.val = Refine.Moulin.sentAt F.X .live (firstSent F.X H0 ts msg) {}) (rd' : ReadyAs .live pub b' H0 c0.own (less p ts))
    (sa : SignAt F.X .live pub H0 c0.own p ts (muAt F.X p msg) 0 (fun _ => none) sg (firstSent F.X H0 ts msg) (after1 H0.l.task H0.l.party p ts (muAt F.X p msg))) (y₀) :
    F.Agrees BatchAt (ReadyAt F) d q a (.sign k y₀) (some ((.octets (bytes v.val), s.rid.map (s.t, ·, s.age)),
      { d with procs := update d.procs q (some ⟨s.t, s.rid, if s.rid.isSome then s.age + 1 else 0, .ready b' (update phases k (some (some sg)))⟩) }))
      (F.runs (a.take F.i F.D F.store.1 d.armed (.sign k rq))) := by
  have ea : a.t.afterCommit = .batch S p.key ⟨K, 0, 0⟩ := h.task.2.symm.trans et
  subst er
  set rq : Request (types G V) := ⟨holding G V F.N.level (F.store.1.map (·.2.1)) p.key, S, msg, .attempts ts⟩
  have ask := ad.asked rd
  rw [(takes_sign h ea d.armed rq rfl ⟨rfl, rfl⟩).trans (if_pos ⟨ar, (slot_none (hs k)).1 free, ask.ne, ask.le, ad.2.2⟩)]
  dsimp only
  set th := F.point (.hash (.opening a.th ts msg)) with eth
  have ct : c0.transcript.task = H0.l.task := h.task.1.trans h.task.2.symm
  set c : Sessions.Phase G := { MoulinMajority.Sealed.Core.opened F.i c0 ts msg with
    wait := some fun x l => shut (after1 c0.transcript.task F.i p ts (muAt F.X p msg) x l), log := [({ echo := c0.transcript.task.parties }, {})] }
  have sn : Since c ts [] := ⟨ask.ne, nofun, msg, _, rfl⟩
  have fs : (firstSent F.X H0 ts msg).l.fields = [.echo "sign" H0.l.task.partyList H0.l.task.partyList] := sa.phase.fields ask
  obtain ⟨-, lk⟩ := sn.link (m := { echo := c0.transcript.task.parties }) (b := {}) rfl
  have bs : Beside F c (firstSent F.X H0 ts msg) th { echo := c0.transcript.task.parties } :=
    ⟨⟨rfl, h.party.2⟩, ct, rfl, congrArg Task.parties ct.symm, rfl, rfl, fun j => (lk j).1.trans (by rw [fs, ← ct]; rfl), fun j => (lk j).2,
      by rw [eth, Fixed.point_opening (by omega) (by have := ask.le; omega) fun τ z => by have := ask.low τ z; omega, ← h.th]; rfl,
      fun j hj => h.keys j (by rw [← after_parties, ← h.task.2]; exact hj), fun j hj => home_of g h hj, ⟨S, _, K, et⟩, h.party.2 ▸ rd.toLoaded.old,
      rd.ch.group.sound, Nat.zero_le _⟩
  have sh : Shape (firstSent F.X H0 ts msg) 0 := .quiet rfl fs rfl rfl rfl rfl
  refine agrees (fd := .sign k y₀) (w := .octets (bytes v.val)) (w' := .clear {} (tagsAt F th (faceAt c) (.sent {}))) (m := update (update a.memory.phases 0 (some { c0 with result := some (some (less p ts)) })) (k + 1) (some c)) h st
    (by rw [Feed.slot, face_up]; exact congrArg Word.octets (ev.trans (clear_eq bs sh rfl).symm))
    ⟨H0, { c0 with result := some (some (less p ts)) }, less p ts, ⟨⟨pub, rd'⟩, h.live, h.begun, (update_of_ne (Nat.succ_ne_zero k).symm (some c) (update a.memory.phases 0 _)).trans (update_self ..), h.batch, h.ok,
      h.party, h.task, ⟨h.ended.1, rfl⟩, h.quiet, h.rid, h.th, h.keys, h.mine⟩, fun j => ?_⟩
  by_cases e : j = k
  · subst e
    rw [update_self]
    exact ⟨pub, p, ts, _, 0, _, _, _, c, _, [], sa, ⟨rfl, rfl, rfl⟩, update_self .., rfl, by rw [← ct, h.party.2], sn, rfl, by simp only [update_self]; exact bs, sh, rfl⟩
  · rw [update_of_ne e]
    exact (hs j).keep ((update_of_ne (show j + 1 ≠ k + 1 by omega) (some c) (update a.memory.phases 0 _)).trans (update_of_ne (Nat.succ_ne_zero j) _ a.memory.phases)) (update_of_ne e ..) ⟨rfl, rfl, rfl⟩
end Online
end Refine.MoulinSealedBound
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word Proc printed Input)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (slice part ShareIs)
open Refine.Moulin.Sign
open Refine.MoulinSealedBound.Keys (signs batches printed_free)
open Aeneas.Std.WP
variable {G : Setup}
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt}
theorem four_pass {F : Fixed G Unit} {a : Proc G} {k} {y : Bytes} (h : ((decodeParts y).getD []).length = 4) : F.runs (a.reads F.i F.D F.store.1 (.sign k y)) = .pass := by
  simp only [Proc.reads]
  show (match decodeParts y, a.t.afterCommit with | some [rid, count, msg], .batch S key _ => _ | _, _ => _ : Input G Unit) = _
  split
  · next e _ => rw [e] at h; cases h
  · rfl
theorem using_files (w : WishPart) (hM : M.Ok) : M.Files MakingAt MovingAt := by
  intro b d p e kept a k hp S
  have same : update d.procs p (some (.using e kept)) = d.procs := by rw [← hp, update_eq_self]
  rcases S with ⟨dr, S⟩ | ⟨S, key, K, nm, cm, ht, ow, hκ, hz, g, S', ⟨x, rfl, hx⟩, p₃, p₅, p₀⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    have no (report y) : files M.X d p k report y (.using e kept) = some ({}, d) := by cases kept <;> simp only [files, st]
    refine ⟨fun y _ _ => by simp only [feeds, MoulinSealedBound.feeds, st, Option.map_some, same], fun report y _ _ => ?_⟩
    dsimp only; rw [steps_dead w dead, no]; split <;> rfl
  obtain ⟨F, eF⟩ : ∃ F, F = M.under b cm a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have pass (armed) : F.runs (a.proc.take F.i F.D F.store.1 armed .pass) = none := by rw [Proc.take]; split <;> rfl
  refine ⟨fun y sh four => ?_, fun report y lr ly => ?_⟩
  · have ef : feeds M.X M.i d p (.using e (some x)) (.sign k y) = (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e (.sign k y)).map fun z =>
        ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · (some x))) }) := by
      obtain ⟨t, r, n, st⟩ := e
      cases et; subst eF; rfl
    rw [← eF] at g S'
    have A : F.Agrees F.BatchAt (Online.ReadyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc (.sign k y)
        (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e (.sign k y)) (F.takes d.armed a.proc (.sign k y)) := by
      rcases st : e.stands with x | ⟨z, ph⟩ | _
      exacts [batches F g _ p e x _ _ sh rfl st S', signs F g _ _ p e z ph _ _ sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) st S']
    rw [Fixed.takes, four_pass four, pass] at A
    rw [ef, show MoulinSealedBound.feeds F.N F.X F.store _ p e _ = _ from A]
    simp only [Option.map_some, same]
  intro parts y'
  have model (c : parts.length = 3) : M.steps b d.armed a y' = ((F.runs (a.proc.take F.i F.D F.store.1 d.armed (filed M.W a.proc y' .pass))).map fun z => (z.1, { a with proc := z.2 }, none), b) ∧
      decodeParts (encode (parts ++ [report])) = some (parts ++ [report]) ∧ encode parts = y := by
    have ey : encode parts = y := by
      rcases u : decodeParts y with _ | l
      · simp only [parts, u] at c; cases c
      · simp only [parts, u]; exact Byte.decode_sound _ _ u
    have dc : decodeParts (encode (parts ++ [report])) = some (parts ++ [report]) := Refine.Moulin.Code.decodeParts_encode (by have := four_length ey ly lr; omega)
    refine ⟨?_, dc, ey⟩
    rw [(w G M b).2.2.2.2 d.armed a y' (.inl (by rw [ht]; simp)), takes_filed hM hz ht hκ nm, ← eF, four_pass (by rw [dc]; simp [c])]
  have quiet (u : files M.X d p k report y (.using e (some x)) = some ({}, d)) (v : parts.length = 3 → parts.getD 2 [] = 255 :: List.ofFn (M.X.hashOf "holds" [report]) →
      F.runs (a.proc.take F.i F.D F.store.1 d.armed (filed M.W a.proc y' .pass)) = none) :
      if parts.length = 3 ∧ parts.getD 2 [] = 255 :: List.ofFn (M.X.hashOf "holds" [report]) then
        M.Agrees (M.steps b d.armed a y').2 MakingAt MovingAt d p a y' (files M.X d p k report y (.using e (some x))) (M.steps b d.armed a y').1
      else files M.X d p k report y (.using e (some x)) = some ({}, d) := by
    split
    · next c => rw [(model c.1).1, v c.1 c.2]; exact u
    · exact u
  rw [← eF] at g S' hx
  rcases st : e.stands with z | ⟨z, ph⟩ | _
  · refine quiet (by simp only [files, st]) fun _ _ => ?_
    obtain ⟨-, _, _, _, _, -, h⟩ : F.BatchAt z a.proc := by have := S'.2.2.2; rwa [st] at this
    have two : filed M.W a.proc y' .pass = .pass ∨ ∃ r, filed M.W a.proc y' .pass = .sign k r := by
      simp only [y', filed]; split
      · split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
      · exact .inl rfl
    obtain u | ⟨r, u⟩ := two <;> rw [u]
    · exact pass _
    · simp only [Proc.take, h.stands.2.1, Bool.false_eq_true, false_and, if_false, ite_self]; rfl
  swap
  · refine quiet (by simp only [files, st]) fun _ _ => ?_
    have dead : a.proc.live = false := by have := S'.2.2.2; rwa [st] at this
    simp only [Proc.take, dead]; rfl
  obtain ⟨H, c0, pl, h, hs⟩ : Online.ReadyAt F z ph a.proc := by have := S'.2.2.2; rwa [st] at this
  obtain ⟨pub, rd⟩ := h.code
  obtain ⟨S₁, K₁, eH⟩ := rd.task
  have ea : a.proc.t.afterCommit = .batch S₁ pl.key ⟨K₁, 0, 0⟩ := h.task.2.symm.trans eH
  obtain rfl : key = pl.key := by rw [ht] at ea; rcases K with ⟨_, _ | _, _⟩ <;> cases ea <;> rfl
  have fi : F.i = M.i := by rw [eF]; rfl
  have fx : F.X = M.X := by rw [eF]; rfl
  have hi : F.In F.i := (g.own (M.i, pl.key, a.share) (by rw [eF]; exact List.mem_singleton_self _) fi.symm).2
  let ts := (part y 1).tail.map (·.val); let old := part report 5
  let rq : Request (types G Unit) := ⟨holding G Unit (formOf M.W).level [pl.key] pl.key, S₁, part y 2, .attempts ts⟩
  have rq' : rq = ⟨holding G Unit F.N.level (F.store.1.map (·.2.1)) pl.key, S₁, part y 2, .attempts ts⟩ := by rw [eF]; rfl
  have lo : old.length < 2 ^ 60 := (Online.part_short lr 5).trans (by norm_num)
  have own : reportOf M.X F.N.committee nm pl.key = fun o => encode [a.proc.parts.getD 3 [], a.proc.parts.getD 5 [], List.ofFn pl.key.rho,
      MoulinMajority.pack [(true, 1536)] (ofQ (Moulin.Engine.nth pl.key.t)), a.proc.parts.getD 0 [], o] := by rw [p₃, p₅, p₀, eF]; rfl
  have vw : (record F.N M.i F.store pl.key a.share).view = nm := by rw [eF]; rfl
  obtain ⟨v₁, e₁, r₁⟩ := spec_imp_exists (report_spec (X := M.X) hM.laid hM.wide hx.shared (slice old) (by rw [← Rust.bytes_length, slice_bytes lo hM.wide]; exact lo))
  rw [slice_bytes lo hM.wide, vw] at r₁
  obtain ⟨⟨res, z'⟩, e₂, r₂⟩ := spec_imp_exists (file_sign (X := M.X) hM.laid rd (share := x) (by rw [h.party.2, fi]; exact hx)
    (fun j m n => by
      rw [h.party.2] at n
      rw [h.keys j (by rw [← Online.after_parties, ← h.task.2]; exact m) n, ← fi, Fixed.record_key g hi (Online.home_of g h m), Fixed.listedKey, if_neg n])
    (h.party.2 ▸ h.mine) (by rw [h.party.2, fi]; exact if_pos rfl) (slice old) (slice y) (by rw [← Rust.bytes_length, slice_bytes lo hM.wide]; exact lo)
    (by rw [← Rust.bytes_length, slice_bytes (by omega) hM.wide]; omega))
  rw [slice_bytes lo hM.wide, slice_bytes (by omega) hM.wide, vw] at r₂
  have code : files M.X d p k report y (.using e (some x)) = if ph k = none ∧ rq ∈ d.armed then (if reportOf M.X F.N.committee nm pl.key old ≠ report then some ({}, d) else
      match res with
      | .Ok (s, m) => some ({ word := .octets (bytes m.val), mark := e.rid.map (e.t, ·, e.age) }, { d with
          procs := update d.procs p (some (.using ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready z' (update ph k (some (some s)))⟩ (some x))) })
      | .Err _ => some ({}, { d with procs := update d.procs p (some (.using { e with stands := .ready z' ph } (some x))) })) else some ({}, d) := by
    simp only [files, st, show e.t.afterCommit = _ from S'.1 ▸ ea, show keyIn e.t = some pl.key by rw [et]; rfl, Option.toList_some]
    refine if_congr Iff.rfl ?_ rfl
    rw [after_ok e₁, r₁]
    refine if_congr Iff.rfl rfl ?_
    rw [after_ok e₂]; rcases res with ⟨_, _⟩ | _ <;> rfl
  have dec {m u} (v : Admits H pl y m u) : decodeParts y = some [H.l.sid, counted u, m] := by
    have := Refine.Moulin.Code.decodeParts_encode (p := [H.l.sid, counted u, m]) (v.1 ▸ by omega)
    rwa [← v.1] at this
  have sameTs {m u} (v : Admits H pl y m u) : u = ts ∧ m = part y 2 := by
    simp only [ts, Refine.Moulin.part, dec v]; exact ⟨(counted_back u (v.asked rd).low).symm, rfl⟩
  by_cases good : (ph k = none ∧ rq ∈ d.armed) ∧ reportOf M.X F.N.committee nm pl.key old = report ∧ Admits H pl y (255 :: List.ofFn (M.X.hashOf "holds" [report])) ts
  · obtain ⟨u, er, ad⟩ := good
    rw [er] at r₂
    obtain ⟨sg, v, rfl, ev, rd', sa⟩ := r₂.1 ts ad
    have pt : parts = [H.l.sid, counted ts, 255 :: List.ofFn (M.X.hashOf "holds" [report])] := by simp only [parts, dec ad]; rfl
    have c : parts.length = 3 ∧ parts.getD 2 [] = 255 :: List.ofFn (M.X.hashOf "holds" [report]) := by rw [pt]; exact ⟨rfl, rfl⟩
    obtain ⟨m₁, m₂, -⟩ := model c.1
    have fl : filed M.W a.proc y' .pass = .sign k rq := by
      simp only [y', filed, m₂]
      simp only [pt, List.cons_append, List.nil_append, ea, counted_back ts (ad.asked rd).low]
      rw [if_pos ⟨h.rid, trivial, old, er.symm.trans (congrFun own old)⟩, ht]
      simp only [rq, ← (sameTs ad).2]; rfl
    rw [if_pos c, m₁, fl, code, if_pos u, if_neg (not_not.2 er)]
    have A := Online.phase_agrees (BatchAt := F.BatchAt) (d := ⟨d.armed, fun _ => some e⟩) (q := p) (s := e) g h hs ⟨S'.1, S'.2.1, S'.2.2.1⟩ rd eH ad (by rw [List.length_cons, List.length_ofFn]; norm_num) u.1
      (rq'.trans (by rw [← (sameTs ad).2])) u.2 (by rw [fx]; exact ev) rd' (by rw [fx]; exact sa) (encode (parts ++ [report]))
    have pk {o} (u : F.runs (a.proc.take F.i F.D F.store.1 d.armed (.sign k rq)) = some o) : o.2.parts = a.proc.parts := parts_kept u
    generalize F.runs (a.proc.take F.i F.D F.store.1 d.armed (.sign k rq)) = o at A pk
    rcases o with _ | ⟨wd, c⟩
    · have := congrArg (fun o => o.map (·.1.1)) A; cases this
    obtain ⟨s, es, v⟩ := A
    obtain ⟨e₃, e₄⟩ := Prod.mk.inj (Option.some.inj es)
    obtain rfl : _ = s := by have := congrArg (fun u : MoulinSealedBound.Bench G Unit => u.procs p) e₄; simpa using this
    have ct : c.t = .batch S pl.key K := v.1.symm.trans et
    refine ⟨.using ⟨e.t, e.rid, if e.rid.isSome then e.age + 1 else 0, .ready z' (update ph k (some (some sg)))⟩ (some x), [], ?_, ?_, .nil, nofun⟩
    · obtain ⟨e₅, e₆⟩ := Prod.mk.inj e₃
      rw [placing_batch (c := { a with proc := c }) ct]; dsimp only
      rw [List.append_nil, e₅, e₆, eF, under_form, printed_free]; rfl
    · subst eF; exact .inr ⟨S, pl.key, K, nm, cm, ct, ow, hκ, hz, g, v, ⟨x, rfl, hx⟩, (show c.parts = _ from pk rfl) ▸ ⟨p₃, p₅, p₀⟩⟩
  refine quiet ?_ fun c₁ c₂ => ?_
  · rw [code]
    by_cases u : ph k = none ∧ rq ∈ d.armed
    swap; · exact if_neg u
    by_cases er : reportOf M.X F.N.committee nm pl.key old = report
    swap; · exact (if_pos u).trans (if_pos er)
    rw [if_pos u, if_neg (not_not.2 er)]
    rw [er] at r₂
    cases r₂.2 fun t ad => good ⟨u, er, (sameTs ad).1 ▸ ad⟩
    show some (_, { d with procs := update d.procs p (some (.using { e with stands := .ready z ph } (some x))) }) = _
    rw [← st, same]
  obtain ⟨-, m₂, m₃⟩ := model c₁
  obtain ⟨r, n, m, pt⟩ : ∃ r n m, parts = [r, n, m] := List.length_eq_three.1 c₁
  have dy : decodeParts y = some [r, n, m] := by
    rcases u : decodeParts y with _ | l <;> simp only [parts, u, Option.getD_some, Option.getD_none] at pt
    · cases pt
    · rw [pt]
  have tn : n.tail.map (·.val) = ts := by simp only [ts, Refine.Moulin.part, dy]; rfl
  have mm : m = part y 2 := by simp only [Refine.Moulin.part, dy]; rfl
  simp only [y', filed, m₂]
  simp only [pt, List.cons_append, List.nil_append, ea, tn]
  split
  swap; · exact pass _
  next v =>
  obtain ⟨v₁, v₂, o, v₃⟩ := v
  rw [show (⟨holding G Unit (formOf M.W).level (keyIn a.proc.t).toList pl.key, S₁, m, .attempts ts⟩ : Request (types G Unit)) = rq by rw [ht, mm]; rfl]
  refine (Online.takes_sign h ea d.armed rq rfl (by rw [rq']; exact ⟨rfl, rfl⟩)).trans (if_neg fun u => good ⟨⟨(Online.slot_none (hs k)).2 u.2.1, u.1⟩, ?_, ?_, u.2.2.1, u.2.2.2.2⟩)
  · have : old = o := by
      simp only [old, Refine.Moulin.part]
      rw [v₃, Refine.Moulin.Code.decodeParts_encode (v₃ ▸ by omega)]; rfl
    rw [this, v₃]; exact congrFun own o
  · rw [← m₃, pt, h.rid, ← v₁, ← v₂, ← c₂, pt]; rfl
end Machine
end Refine.MoulinSealedBound.ChosenMoves
