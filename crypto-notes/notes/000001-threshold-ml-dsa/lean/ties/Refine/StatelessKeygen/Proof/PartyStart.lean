import Refine.StatelessKeygen.Proof.Sound
import Refine.StatelessKeygen.Proof.Constants
import Refine.StatelessKeygen.Proof.Rebuild
import Refine.StatelessKeygen.Proof.ReadDisk
import Refine.StatelessKeygen.Proof.WriteDisk
import Refine.StatelessKeygen.Proof.PartyABase
/-! # The calls that make a party, the naming of a coordinator and the published key -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Refine.Stateless (branch_ok branch_err try_err)
section
variable [Outside] {C : Calls} (law : Laws C)

/-- A party on a disk, with no view and no final state. -/
structure Fresh (E : Setting) (j : Usize) (d : keygen.disk.Disk) (x : keygen.Party) (p : Party) : Prop where
  purpose : owned x.ids.val = E.ids ∧ bytes x.purpose.val = E.π ∧ p.disk.π = E.π ∧ p.disk.rules = E.rules
  own : x.me = j ∧ d.me = j ∧ j.val < 4 ∧ bytes x.sk.val = p.sk
  disk : x.disk = d ∧ p.disk = toDisk d
  served : ∀ i < 4, strings (x.served.val[i]!).val = p.served i ∧ (p.served i).length ≤ 4
  empty : x.run = none ∧ x.done = none ∧ p.view = none ∧ p.final = none
omit [Outside] in
theorem Fresh.holds {E j d x p} (h : Fresh E j d x p) (g : GoodDisk d) (n : (toDisk d).last = none) : Holds E x p := by
  obtain ⟨h1, h2, h3, h4⟩ := h.empty
  obtain ⟨rfl, e⟩ := h.disk
  refine ⟨h.purpose, ⟨h.own.1.trans h.own.2.1.symm, h.own.2.2.2⟩, ⟨e.symm, g⟩, h.served, by rw [h1, h3]; trivial,
    by rw [h2, h4]; trivial, ?_, ?_⟩ <;> simp [e, n, h4]
omit [Outside] in
theorem Gives.imp {α β : Type} {r : core.result.Result α Abort} {e : Except Abort β} {R S : α → β → Prop} (h : Gives r e R)
    (f : ∀ a b, e = .ok b → R a b → S a b) : Gives r e S := by
  cases r <;> cases e <;> first | exact h | exact f _ _ rfl h
omit [Outside] in
theorem except_ok_bind {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
include law
theorem on_spec (w : Words64) (j : Usize) (u : keygen.seeds.Purpose) (sk : Slice U8) (d : keygen.disk.Disk)
    (ht : u.task.val.length < 2 ^ 48) (hi : ∀ x ∈ u.identities.val, x.val.length < 2 ^ 48) :
    keygen.Party.on j u sk d ⦃ r =>
      Gives r (C.on j.val (toPurpose u) (bytes sk.val) (toDisk d)) (Fresh (C.env (toPurpose u)) j d) ⦄ := by
  have h4 := parties
  have stop (h : ¬ (j.val < 4 ∧ C.Serves (toPurpose u) ∧ C.secretName (bytes sk.val) = some (C.nameOf (toPurpose u).ids[j.val]!) ∧
      (toDisk d).rules = (toPurpose u).rules ∧ (toDisk d).π = C.digest (toPurpose u) ∧ (toDisk d).me = j.val)) :
      (ok (.Err .Key) : Result (core.result.Result keygen.Party Abort)) ⦃ r =>
        Gives r (C.on j.val (toPurpose u) (bytes sk.val) (toDisk d)) (Fresh (C.env (toPurpose u)) j d) ⦄ :=
    (spec_ok _).2 (by rw [Calls.on, if_neg h]; rfl)
  unfold keygen.Party.on
  split
  · exact stop fun h => by scalar_tac
  have lt : j.val < 4 := by scalar_tac
  step with well_formed_spec law u as ⟨b, eb⟩
  cases b
  · exact stop fun h => by simpa using eb.2 h.2.1
  simp only [if_true]
  step with law.secretName sk as ⟨o, eo⟩
  cases o with
  | none => exact stop fun h => by rw [← eo] at h; simp at h
  | some tr =>
    dsimp only
    step as ⟨v, ev⟩
    have hv : v.val.length < 2 ^ 48 := hi v (ev ▸ List.getElem_mem _)
    step with law.nameOf v.deref (by simp only [Brief, deref_val]; omega) as ⟨a, ea⟩
    have key : (toPurpose u).ids[j.val]! = bytes v.deref.val := by
      rw [toPurpose, owned_getElem!, ev, getElem!_pos _ j.val (by simpa using lt), deref_val]
    rw [array_eq, bind_tc_ok]
    split
    swap
    · rename_i c
      exact stop fun h => by
        have := h.2.2.1; rw [← eo, key, ← ea] at this
        exact c (by simpa using bytes_arr_inj.1 (Option.some.inj this))
    rename_i c1
    step with purpose_digest_spec law w u ht hi as ⟨pi, ep⟩
    split
    · rename_i c
      exact stop fun h => by have : d.rules.val = u.rules.val := h.2.2.2.1; simp [UScalar.eq_equiv, this] at c
    rename_i c2
    rw [array_ne, bind_tc_ok]
    split
    · rename_i c
      exact stop fun h => by
        have : bytes d.purpose.val = bytes pi.val := h.2.2.2.2.1.trans ep.symm
        simp [bytes_arr_inj.1 this] at c
    rename_i c3
    split
    · rename_i c
      exact stop fun h => by have : d.me.val = j.val := h.2.2.2.2.2; simp [UScalar.eq_equiv, this] at c
    rename_i c4
    rw [array_copy, bind_tc_ok]
    step as ⟨v1, ev1⟩
    have e1 : tr = a := by simpa using c1
    have e2 : d.rules.val = u.rules.val := by simpa [UScalar.eq_equiv] using c2
    have e3 : d.purpose = pi := by simpa using c3
    have e4 : d.me = j := UScalar.eq_of_val_eq (by simpa using c4)
    have e5 : (toDisk d).π = C.digest (toPurpose u) := by rw [← ep, ← e3]; rfl
    rw [Calls.on, if_pos ⟨lt, eb.1 rfl, by rw [← eo, key, ← ea, e1]; rfl, e2, e5, congrArg UScalar.val e4⟩]
    refine ⟨⟨rfl, ep, e5, e2.trans (eb.1 rfl).1⟩, ⟨rfl, e4, lt, by rw [ev1]⟩, ⟨rfl, rfl⟩, fun i hi => ?_, rfl, rfl, rfl, rfl⟩
    interval_cases i <;> simp [strings]
variable (w : Words64) (j : Usize) (u : keygen.seeds.Purpose) (sk : Slice U8)
  (hu : u.task.val.length < 2 ^ 48 ∧ ∀ x ∈ u.identities.val, x.val.length < 2 ^ 48) (hs : sk.val.length < 2 ^ 48)
include w hu hs
theorem drawn_spec (d : U8) (fresh) : keygen.Party.drawn j u sk d fresh ⦃ r =>
    Gives r (C.drawn j.val (toPurpose u) (bytes sk.val) d.val (bytes fresh.val)) (Holds (C.env (toPurpose u))) ⦄ := by
  unfold keygen.Party.drawn
  step with purpose_digest_spec law w u hu.1 hu.2 as ⟨pi, ep⟩
  step with purpose_seed_spec law w sk pi d fresh hs as ⟨σ, eσ⟩
  step with disk_start_spec u.rules pi j d _ σ as ⟨x, ex, gx, _⟩
  rw [Stateless.array_wipe]
  refine spec_mono (on_spec law w j u sk x hu.1 hu.2) fun r h => ?_
  have e : toDisk x = .start (toPurpose u).rules (C.digest (toPurpose u)) j.val d.val (0 < d.val)
      (C.purposeSeed (bytes sk.val) (C.digest (toPurpose u)) d.val (bytes fresh.val)) := by
    rw [ex, eσ, ep]; congr 1
  rw [Calls.drawn, ← e]
  exact Gives.imp h fun a b _ f => f.holds (gx f.own.2.2.1) (by rw [ex]; rfl)
theorem new_spec (fresh) : keygen.Party.new j u sk fresh ⦃ r =>
    Gives r (C.drawn j.val (toPurpose u) (bytes sk.val) 0 (bytes fresh.val)) (Holds (C.env (toPurpose u))) ⦄ :=
  drawn_spec law w j u sk hu hs 0#u8 fresh
theorem redraw_spec (d : U8) (fresh) : keygen.Party.redraw j u sk d fresh ⦃ r =>
    Gives r (C.redraw j.val (toPurpose u) (bytes sk.val) d.val (bytes fresh.val)) (Holds (C.env (toPurpose u))) ⦄ := by
  unfold keygen.Party.redraw Calls.redraw
  rw [draws]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
  rw [if_neg (by scalar_tac)]
  exact drawn_spec law w j u sk hu hs d fresh
omit hs in
theorem after_loss_spec (x : Slice U8) : keygen.Party.after_loss j u sk x ⦃ r =>
    Gives r (C.afterLoss j.val (toPurpose u) (bytes sk.val) (bytes x.val)) (Holds (C.env (toPurpose u))) ⦄ := by
  unfold keygen.Party.after_loss Calls.afterLoss
  step with disk_head_spec law x as ⟨r, er⟩
  have start (d) (h : C.readHead (bytes x.val) = .ok d) : d.last = none := by
    unfold Calls.readHead at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h
  cases r <;> cases e : C.readHead (bytes x.val) <;> rw [e] at er <;> try exact er.elim
  · rename_i d b
    obtain ⟨rfl, g⟩ := er
    simp only [branch_ok, bind_tc_ok]
    refine spec_mono (on_spec law w j u sk { d with lost := true } hu.1 hu.2) fun r h => ?_
    exact Gives.imp h fun a b _ f => f.holds ⟨g.me, g.named, g.mark, g.commits, g.last⟩ (start (toDisk d) e)
  · simp only [branch_err, bind_tc_ok, try_err]
    exact (spec_ok _).2 er
omit hs in
theorem restore_spec (x : Slice U8) (hx : x.val.length < 2 ^ 48) : keygen.Party.restore j u sk x ⦃ r =>
    Gives r (C.restore j.val (toPurpose u) (bytes sk.val) (bytes x.val)) (Holds (C.env (toPurpose u))) ⦄ := by
  unfold keygen.Party.restore Calls.restore
  step with disk_decode_spec law x hx as ⟨r, er⟩
  cases r <;> cases e : C.readDisk (bytes x.val) <;> rw [e] at er <;> try exact er.elim
  swap
  · simp only [branch_err, bind_tc_ok, try_err]
    exact (spec_ok _).2 er
  rename_i d b
  obtain ⟨rfl, g⟩ := er
  simp only [branch_ok, bind_tc_ok]
  step with on_spec law w j u sk d hu.1 hu.2 as ⟨r1, er1⟩
  rw [except_ok_bind]
  cases r1 <;> cases e1 : C.on j.val (toPurpose u) (bytes sk.val) (toDisk d) <;> rw [e1] at er1 <;> try exact er1.elim
  swap
  · simp only [branch_err, bind_tc_ok, try_err]
    exact (spec_ok _).2 er1
  rename_i y p
  have f : Fresh (C.env (toPurpose u)) j d y p := er1
  obtain ⟨e2, e3⟩ := f.disk
  have hπ : bytes d.purpose.val = (C.env (toPurpose u)).π := by rw [← f.purpose.2.2.1, e3]; rfl
  simp only [branch_ok, bind_tc_ok, except_ok_bind, e2, e3]
  step with disk_sound_spec (E := C.env (toPurpose u)) law d y.ids f.purpose.1 hπ g as ⟨b, eb⟩
  cases b
  · exact (spec_ok _).2 (by rw [if_pos fun h => by simpa using eb.2 h]; rfl)
  have sound := eb.1 rfl
  rw [if_neg (not_not.2 sound)]
  simp only [if_true]
  cases ec : d.committed with
  | none =>
    have n : (toDisk d).last = none := by
      have := sound.1; cases el : (toDisk d).last <;> simp_all [toDisk]
    have c : (toDisk d).commits = none := by simp [toDisk, ec]
    simp only [c]
    exact (spec_ok _).2 (f.holds g n)
  | some c =>
    have hc : (toDisk d).commits = some (toList c.list, toHeld c.bytes, toSigs c.commits) := by simp [toDisk, ec]
    cases el : d.last with
    | none =>
      have n : (toDisk d).last = none := by simp [toDisk, el]
      simp only [hc, n]
      exact (spec_ok _).2 (f.holds g n)
    | some l =>
      have hl : (toDisk d).last = some (toLast l) := by simp [toDisk, el]
      obtain ⟨g1, g2, -⟩ := g.commits c ec
      have gl := g.last l el
      simp only [hc, hl]
      step with rebuild_spec (E := C.env (toPurpose u)) law d c.list c.bytes l.replies.deref hπ g.me g1 g2
        (fun v hv => (gl.1.2 v (by simpa using hv)).1) as ⟨r2, er2⟩
      rw [deref_val, show vectors l.replies.val = (toLast l).replies from rfl] at er2
      cases r2 <;> cases e4 : (C.env (toPurpose u)).derive (toList c.list) (toHeld c.bytes) (toLast l).replies <;>
        rw [e4] at er2 <;> try exact er2.elim
      swap
      · exact (spec_ok _).2 rfl
      rename_i dn fin
      have fit : RepliesFit (toLast l).replies := by
        by_contra n
        simp [Setting.derive, n] at e4
      dsimp only
      step with last_sound_spec (E := C.env (toPurpose u)) law l y.ids y.purpose j dn.kd dn.body.deref fin f.purpose.1
        f.purpose.2.1 f.own.2.2.1 gl er2.names.1 (by simpa using er2.names.2.2.1) as ⟨b1, eb1⟩
      cases b1
      · exact (spec_ok _).2 (by rw [if_neg fun h => by simpa using eb1.2 h]; rfl)
      have sl := eb1.1 rfl
      rw [if_pos sl]
      obtain ⟨h1, -, h3, -⟩ := f.empty
      have me : (toDisk d).me = j.val := congrArg UScalar.val f.own.2.1
      refine (spec_ok _).2 ⟨e3 ▸ f.purpose, ⟨f.own.1.trans f.own.2.1.symm, f.own.2.2.2⟩, ⟨rfl, g⟩, f.served,
        by simp only [h1, h3]; trivial, er2, ⟨by simp [hl], ?_⟩, ?_⟩
      · intro z hz
        obtain rfl : toLast l = z := by simpa [hl] using hz
        exact ⟨fit, sl.1⟩
      · intro z hz
        obtain rfl : toLast l = z := by simpa [hl] using hz
        exact ⟨by simp [hc], me ▸ sl.2.2.1⟩

omit w hu hs
variable {E : Setting} {x : keygen.Party} {p : Party}
omit law in
theorem published_spec (h : Holds E x p) : keygen.Party.published x ⦃ r =>
    r.map toPublished = p.published ∧ ∀ y ∈ r, GoodVector y.t ∧ (toSigs y.finals).Fits ⦄ := by
  have hf := h.final
  have hl : p.disk.last = x.disk.last.map toLast := by rw [← h.disk.1]; rfl
  unfold keygen.Party.published Party.published
  cases e1 : x.done <;> cases e2 : p.final <;> rw [e1, e2] at hf <;> try exact hf.elim
  · simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  rename_i dn f
  cases e3 : x.disk.last with
  | none => have := h.last.1; simp [e2, hl, e3] at this
  | some l =>
    have gl := h.disk.2.last l e3
    simp only [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step with published_of_spec dn.kd l.replies.deref l.finals (by rw [deref_val]; exact (h.last.2 (toLast l) (by simp [hl, e3])).1)
      (fun v hv => (gl.1.2 v (by simpa using hv)).1) as ⟨y, e4, e5, e6⟩
    refine ⟨?_, fun z hz => by cases hz; exact ⟨e5, e6 ▸ gl.2.1⟩⟩
    simp only [Option.map_some, e4, hl, e3, Option.bind_some, deref_val, hf.names.1]
    rfl
end
theorem name_coordinator_spec [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party} (h : Holds E x p)
    (key : Slice U8) (hk : key.val.length < 2 ^ 48) : keygen.Party.name_coordinator x key ⦃ r x' =>
      let y := E.nameCoordinator p (bytes key.val)
      Gives r y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄ := by
  have big := usize_big
  have named : p.disk.named = strings x.disk.named.val := by rw [← h.disk.1]; rfl
  have hn := h.disk.2.named
  unfold keygen.Party.name_coordinator Setting.nameCoordinator
  step with law.nameOf key (by simp only [Brief]; omega) as ⟨n, en⟩
  rw [id_pk_len, named_eq, ← en, named, bytes_length, strings_length]
  by_cases c1 : key.val.length ≠ 1952
  · rw [if_pos c1, if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg c1, if_neg (show ¬ (key.len != 1952#usize) = true by scalar_tac), contains_mem, bind_tc_ok]
  simp only [mem_strings, deref_val, decide_eq_true_eq]
  by_cases c2 : n ∈ x.disk.named.val
  · simp only [if_pos c2]
    exact (spec_ok _).2 ⟨trivial, h⟩
  simp only [if_neg c2]
  by_cases c3 : 64 ≤ x.disk.named.val.length
  · rw [if_pos c3, if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg c3, if_neg (by scalar_tac)]
  step as ⟨v, ev⟩
  have g := h.disk.2
  refine ⟨trivial, h.purpose, h.own, ⟨?_, g.me, by simp only [ev]; scalar_tac, g.mark, g.commits, g.last⟩, h.served,
    h.view.imp fun _ _ y => y.frame rfl rfl rfl, h.final.imp fun _ _ y => y.frame rfl rfl rfl, h.last, h.signed⟩
  rw [← h.disk.1]
  simp [toDisk, ev, strings]

end Refine.StatelessKeygen
