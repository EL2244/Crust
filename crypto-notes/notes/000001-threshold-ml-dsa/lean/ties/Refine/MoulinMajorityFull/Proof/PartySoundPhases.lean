import Refine.MoulinMajorityFull.Proof.PartySoundOnline
import Refine.MoulinMajorityFull.Proof.PartySoundStart
import Refine.MoulinMajorityFull.Proof.PartySoundStarts
open Common Refine.MoulinMajorityFull.Online Rust
open MoulinMajority moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundReady
variable {G : Setup}

theorem returned_some {β : Type} {r : Result β} {y : β} (h : returned r = some y) : r = ok y := by
  unfold returned at h
  split at h
  · next e => cases h; exact e.choose_spec
  · cases h

theorem flat_le_one : ∀ l : List ℕ, (∀ x ∈ l, x < 256) → (l.flatMap (_root_.MoulinMajority.le 1)).map (·.val) = l
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := flat_le_one l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.map_append, ih]
    simp [_root_.MoulinMajority.le, Nat.mod_eq_of_lt hx]

theorem counted_tail {l : List ℕ} (h : Rising l) : (counted l).tail.map (·.val) = l := by
  have hl : (_root_.MoulinMajority.le 1 l.length).length = 1 := by simp [_root_.MoulinMajority.le]
  rw [counted, List.tail_append_of_ne_nil (by intro e; rw [e] at hl; simp at hl)]
  have : (_root_.MoulinMajority.le 1 l.length).tail = [] := by
    match hh : _root_.MoulinMajority.le 1 l.length with
    | [_] => rfl
    | [] => rw [hh] at hl; simp at hl
    | _ :: _ :: _ => rw [hh] at hl; simp at hl
  rw [this, List.nil_append]
  exact flat_le_one l h.2.2

theorem phases_of (hw : System.Platform.numBits = 64) (Y : Rust.Ext) {rb : batch.Ready} {H : Here G}
    {keep : OutputShares} {dL : Duty G} {pool : ReadyBatch} {data tries msg : Bytes} {wv : Signing} {rb' : batch.Ready}
    (hr : ReadyIs rb H keep pool) (ht : (Parts.ops Y).take rb true tries msg = some (.ok (wv, rb')))
    (hdec : decodeParts data = some [H.l.sid, tries, msg]) (hcnt : tries = counted (tries.tail.map (·.val))) :
    ∃ R : core.result.Result (DoneQ batch.Ready) EndQ → Line → Last Bool × Here G → Prop,
      (∀ t L b, R t L b → ∃ o, t = .Ok o) ∧ (∀ o L b, R (.Ok o) L b → ∃ l, o = .online l ∧ onlineView b.1 = .online l) ∧
      ∀ past h, ShortPast (Line.start past (some h)) →
        Meets Y.toTables id endKindQ (Parts.run Y (.online rb' tries msg wv) (Line.start past (some h)))
          ((onlineRun Y.K dL keep pool data).run H) (Line.start past (some h)) R := by
  obtain ⟨htask, ⟨z, htr⟩, hbase, h32⟩ := hr
  simp only [Parts.ops] at ht
  split at ht
  · next w t hv =>
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    have hv' := returned_some hv
    obtain ⟨s, es, hv'⟩ := okKeeps_bind_eq hv'
    obtain ⟨m, em, hv'⟩ := okKeeps_bind_eq hv'
    have hvs : bytes s.val = tries := by
      unfold vec at es; split at es
      · cases Result.ok_injective es; simp [alloc.vec.Vec.from_val]
      · exact absurd es Aeneas.Std.fail_not_ok
    have hvm : bytes m.val = msg := by
      unfold vec at em; split at em
      · cases Result.ok_injective em; simp [alloc.vec.Vec.from_val]
      · exact absurd em Aeneas.Std.fail_not_ok
    have hds : bytes (alloc.vec.Vec.deref s).val = tries := by simpa [alloc.vec.Vec.deref] using hvs
    have hdm : bytes (alloc.vec.Vec.deref m).val = msg := by simpa [alloc.vec.Vec.deref] using hvm
    have hspec := take_spec (X := Y) htr true (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m)
    rw [hv'] at hspec
    simp only [spec_ok] at hspec
    set ns := (risingIn (bytes (alloc.vec.Vec.deref s).val)).getD [] with hns
    split at hspec
    swap
    · exact absurd hspec.1 (by simp)
    next hcond =>
    obtain ⟨w', hw', hwave, -, -⟩ := hspec
    cases hw'
    obtain ⟨-, hne, -⟩ := hcond
    have hris : risingIn tries = some ns := by
      rw [hns, hds] at *
      cases e : risingIn tries with
      | none => rw [e] at hne; simp at hne
      | some l => simp
    obtain ⟨hrise, hcl⟩ := risingIn_eq_some.1 hris
    have htail : tries.tail.map (·.val) = ns := by rw [← hcl]; exact counted_tail hrise
    obtain ⟨b', eb', -⟩ := spec_imp_exists (link.Base.online_spec (X := Y) rb.base (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m))
    have hdi : Parts.DutyIs Y (.online { rb with attempts := t } tries msg w) (.Signing b' w) :=
      ⟨_, _, hds, hdm, eb', rfl⟩
    refine ⟨fun r L v => ∃ r0, (∃ o y, r0 = .Ok (.Signing o) ∧ y.line = L ∧ Signed (.Ok o) y v) ∧ r = SoundStart.mapRes r0,
      ?_, ?_, fun past h hsp => ?_⟩
    · rintro r L v ⟨r0, ⟨o, y, rfl, -⟩, rfl⟩; exact ⟨_, rfl⟩
    · rintro o' L v ⟨r0, ⟨o, y, rfl, -, hs⟩, he⟩
      simp only [SoundStart.mapRes, Parts.doneQ, core.result.Result.Ok.injEq] at he
      subst he
      unfold Signed at hs
      rcases hv : v.1 with b | m <;> rw [hv] at hs
      · obtain ⟨-, he2⟩ := hs
        cases he2
        exact ⟨none, rfl, by simp [onlineView]⟩
      · obtain ⟨y', he2, hm⟩ := hs
        cases he2
        exact ⟨some m, by simp [hm], by simp [onlineView]⟩
    rw [SoundStarts.run_eq Y hdi]
    refine SoundStart.meets_mapRun_q ?_
    refine meets_onlineRun (Y := Y.toTables) Y.K dL keep pool data H _ H.l.sid tries msg hdec ⟨rfl, hcnt⟩ ?_
    rw [htail]
    have hlink := online_link (X := Y) hbase htask.bare (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m) (Line.start past (some h))
    rw [eb', bind_tc_ok, hds, hdm] at hlink
    have hlen : ns.length = tries.tail.length := by rw [← htail, List.length_map]
    exact runOn_online_meets (X := Y) (H := { H with l := onlineLink H.l 0 _ tries.tail.length }) (Line.start past (some h)) b' w
      hlink htask.ok hsp htask.bare rfl rfl hlen.symm rfl hne htask.n2 htask.tok htask.np htask.small htask.old
      hrise.1 (fun τ hτ => h32 τ (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        obtain ⟨tr, img, -, himg, -⟩ := hwave.attempts.2 i hi
        rw [himg]; rfl)) hrise.2.1 htask.notMake htask.keys64 htask.shows hw htask.noNew htask.k0 htask.size
      (by rw [hdm] at hwave; exact hwave)
  · simp at ht
  · simp at ht

theorem onlineKeeps_of (Y : Rust.Ext) {rb : batch.Ready} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    {tries msg : Bytes} {wv : Signing} {rb' : batch.Ready}
    (hr : ReadyIs rb H keep pool) (ht : (Parts.ops Y).take rb true tries msg = some (.ok (wv, rb'))) :
    ReadyIs rb' H keep (Pool.less pool ((risingIn tries).getD [])) ∧ (Parts.ops Y).sid rb' = (Parts.ops Y).sid rb ∧
      (Parts.ops Y).keyShare rb' = (Parts.ops Y).keyShare rb := by
  obtain ⟨htask, ⟨z, htr⟩, hbase, h32⟩ := hr
  simp only [Parts.ops] at ht
  split at ht
  · next w t hv =>
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    have hv' := returned_some hv
    obtain ⟨s, es, hv'⟩ := okKeeps_bind_eq hv'
    obtain ⟨m, em, hv'⟩ := okKeeps_bind_eq hv'
    have hvs : bytes s.val = tries := by
      unfold vec at es; split at es
      · cases Result.ok_injective es; simp [alloc.vec.Vec.from_val]
      · exact absurd es Aeneas.Std.fail_not_ok
    have hds : bytes (alloc.vec.Vec.deref s).val = tries := by simpa [alloc.vec.Vec.deref] using hvs
    have hspec := take_spec (X := Y) htr true (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m)
    rw [hv'] at hspec
    simp only [spec_ok] at hspec
    split at hspec
    swap
    · exact absurd hspec.1 (by simp)
    obtain ⟨w', -, -, htr', -⟩ := hspec
    rw [hds] at htr'
    refine ⟨⟨htask, ⟨z, htr'⟩, hbase, fun τ hτ => h32 τ ?_⟩, rfl, rfl⟩
    simp only [Pool.less] at hτ
    split at hτ
    · simp at hτ
    · exact hτ
  · simp at ht
  · simp at ht

theorem phases_at (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (X : Tables) {rb : batch.Ready} {H : Here G} {keep : OutputShares} {dL : Duty G} {pool : ReadyBatch} {data tries msg : Bytes}
    {wv : Signing} {rb' : batch.Ready}
    (hr : ReadyIs rb H keep pool) (ht : (Parts.ops (E X)).take rb true tries msg = some (.ok (wv, rb')))
    (hdec : decodeParts data = some [H.l.sid, tries, msg]) (hcnt : tries = counted (tries.tail.map (·.val))) :
    ∃ R : core.result.Result (DoneQ batch.Ready) EndQ → Line → Last Bool × Here G → Prop,
      (∀ t L b, R t L b → ∃ o, t = .Ok o) ∧ (∀ o L b, R (.Ok o) L b → ∃ l, o = .online l ∧ onlineView b.1 = .online l) ∧
      ∀ past h, ShortPast (Line.start past (some h)) →
        Meets X id endKindQ (Parts.run (E X) (.online rb' tries msg wv) (Line.start past (some h)))
          ((onlineRun X.K dL keep pool data).run H) (Line.start past (some h)) R := by
  have h := phases_of (dL := dL) hw (E X) hr ht hdec hcnt
  rw [hE X] at h
  exact h

theorem returned_ok {β : Type} (y : β) : returned (ok y : Result β) = some y := by
  have e : ∃ x, (ok y : Result β) = ok x := ⟨y, rfl⟩
  unfold returned; rw [dif_pos e]
  exact congrArg some (Result.ok_injective e.choose_spec).symm

theorem risingIn_of_attemptsOk {pool : ReadyBatch} {tries : Bytes} {ts : List ℕ} (h : AttemptsOk pool tries ts)
    (h32 : ∀ τ, (pool.image τ).isSome → τ < 32) : risingIn tries = some ts := by
  obtain ⟨hc, rfl, hne, hpw, him⟩ := h
  have hlt : ∀ x ∈ tries.tail.map (·.val), x < 32 := fun x hx => h32 x (Option.isSome_iff_ne_none.2 (him x hx))
  have hlen : (tries.tail.map (·.val)).length ≤ 32 := by
    have hsub : (tries.tail.map (·.val)).toFinset ⊆ Finset.range 32 := fun x hx => by
      simpa using hlt x (List.mem_toFinset.1 hx)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hpw.imp (fun h => Nat.ne_of_lt h))] at this
    simpa using this
  refine risingIn_eq_some.2 ⟨⟨by omega, hpw, fun x hx => by have := hlt x hx; omega⟩, hc.symm⟩

theorem readyAs_of (Y : Rust.Ext) {k : Moulin.Proof.Class} {rb : batch.Ready} {pool : ReadyBatch}
    (h : ∃ keep z, AttemptsIs rb.attempts pool k (some keep) z) (h32 : ∀ τ, (pool.image τ).isSome → τ < 32) :
    ReadyAs (Parts.ops Y) rb pool := by
  refine ⟨fun b pl => (∃ keep z, AttemptsIs b.attempts pl k (some keep) z) ∧ ∀ τ, (pl.image τ).isSome → τ < 32, ⟨h, h32⟩, ?_⟩
  rintro b pl ⟨⟨keep, z, htr⟩, hb32⟩ tries msg hm ht
  let st : alloc.vec.Vec U8 := alloc.vec.Vec.from (unbytes tries) (by simpa [unbytes] using ht)
  let sm : alloc.vec.Vec U8 := alloc.vec.Vec.from (unbytes msg) (by simpa [unbytes] using hm)
  have hst : bytes (alloc.vec.Vec.deref st).val = tries := by simp [st, alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
  have hsm : bytes (alloc.vec.Vec.deref sm).val = msg := by simp [sm, alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
  have hvec : (vec tries >>= fun s => vec msg >>= fun m =>
      (haveI := Y; Attempts.take b.attempts true (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m))) =
      Attempts.take b.attempts true (alloc.vec.Vec.deref st) (alloc.vec.Vec.deref sm) := by
    unfold vec; rw [dif_pos ht, dif_pos hm]; simp only [bind_tc_ok]; rfl
  let out : core.result.Result Signing End × Attempts → Option (Except EndQ (Signing × batch.Ready)) :=
    fun v => match v with | (.Ok w, t) => some (Except.ok (w, { b with attempts := t })) | (.Err e, _) => some (Except.error (Parts.endQ e))
  have htake' : ∀ v, Attempts.take b.attempts true (alloc.vec.Vec.deref st) (alloc.vec.Vec.deref sm) = ok v →
      (Parts.ops Y).take b true tries msg = out v := by
    intro v ev
    show (match Parts.value (vec tries >>= fun s => vec msg >>= fun m =>
      (haveI := Y; Attempts.take b.attempts true (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref m))) with
      | some (.Ok w, t) => some (Except.ok (w, { b with attempts := t })) | some (.Err e, _) => some (Except.error (Parts.endQ e))
      | none => none) = _
    rw [Parts.value, hvec, ev, returned_ok]
    rcases v with ⟨w | e, t⟩ <;> rfl
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (take_spec (X := Y) htr true (alloc.vec.Vec.deref st) (alloc.vec.Vec.deref sm))
  have htake := htake' v ev
  rw [hst] at hv
  refine ⟨by rw [htake]; rcases v with ⟨w | e, t⟩ <;> rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨w, b', hw⟩
    rw [htake] at hw
    split at hv
    · next hc =>
      obtain ⟨-, hne, him⟩ := hc
      set ns := (risingIn tries).getD [] with hns
      have hris : risingIn tries = some ns := by
        cases e : risingIn tries with
        | none => exact absurd (by simp [hns, e]) hne
        | some l => simp [hns, e]
      obtain ⟨hrise, hcl⟩ := risingIn_eq_some.1 hris
      have htl : tries.tail.map (·.val) = ns := by have := counted_tail hrise; rwa [hcl] at this
      refine ⟨ns, ?_, htl.symm, hne, hrise.2.1, fun τ hτ => Option.isSome_iff_ne_none.1 (him τ hτ)⟩
      rw [htl]; exact hcl.symm
    · obtain ⟨h1, -⟩ := hv
      rcases v with ⟨w' | e, t⟩
      · cases h1
      · simp [out] at hw
  · rintro ⟨ts, hok⟩
    have hris := risingIn_of_attemptsOk hok hb32
    rw [hris] at hv
    obtain ⟨-, -, hne, -, him⟩ := hok
    rw [if_pos ⟨rfl, hne, fun n hn => Option.isSome_iff_ne_none.2 (him n hn)⟩] at hv
    obtain ⟨w, hw1, -⟩ := hv
    rcases v with ⟨w' | e, t⟩
    · exact ⟨w', _, by rw [htake]⟩
    · cases hw1
  · intro w b' ts hw hok
    have hris := risingIn_of_attemptsOk hok hb32
    rw [hris] at hv
    rw [htake] at hw
    obtain ⟨-, -, hne, -, him⟩ := hok
    rw [if_pos ⟨rfl, hne, fun n hn => Option.isSome_iff_ne_none.2 (him n hn)⟩] at hv
    obtain ⟨w'', hw1, -, htr', -⟩ := hv
    rcases v with ⟨w' | e, t⟩
    · simp only [out, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨-, rfl⟩ := hw
      refine ⟨⟨keep, z, htr'⟩, fun τ hτ => hb32 τ ?_⟩
      simp only at hτ ⊢
      split at hτ
      · simp at hτ
      · exact hτ
    · cases hw1
end SoundReady
end Refine.MoulinMajorityFull
