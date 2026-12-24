import Gyre.Party.Proof.Owns
import Refine.Gyre.Proof.Border
import Refine.Gyre.Proof.Early
import Refine.Gyre.Proof.EarlyAll
import Refine.Gyre.Proof.Newcomer
import Refine.Gyre.Proof.Finish
/-! # How a member begins: by joining, or as a replay -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre Classical
variable [X : Ext] {O : Party.Oracles}

/-- A member before anything has happened. -/
abbrev blankOf (t : task.Task) (nm : Array U8 64#usize) (l : links.Links) (s3 s4 s5 s6 : field.Shares) : member.Member :=
  { task := t, task_name := nm, stage := member.Stage.Hello, seen := 0#u32,
    batch_seed := Array.repeat 64#usize 0#u8, hedge_seed := Array.repeat 64#usize 0#u8, calls := 0#u64,
    hedge := Array.repeat 64#usize 0#u8, seed := Array.repeat 32#usize 0#u8,
    spare_seed := Array.repeat 64#usize 0#u8, link := Array.repeat 64#usize 0#u8, hello := (alloc.vec.Vec.new U8),
    shape := ⟨Array.repeat 64#usize 0#u8, .new U32, .new U8, .new U32, t.committee.f, 0#usize⟩,
    dealing := none, received := (alloc.vec.Vec.new (Array U8 32#usize)), missing := (alloc.vec.Vec.new U32),
    waiting := (alloc.vec.Vec.new U8), links := l, view := Array.repeat 64#usize 0#u8, stated := none,
    earlier := none, folds := 0#usize, fresh := s3, work := none, check := none, «local» := s4,
    ready := (alloc.vec.Vec.new circuit.Ready), key := s5, key_hat := s6, approved := none, first := 0#usize,
    mu := Array.repeat 64#usize 0#u8, challenges := (alloc.vec.Vec.new finish.Challenge),
    doubts := (alloc.vec.Vec.new finish.Doubt), rho := Array.repeat 32#usize 0#u8, stored := none,
    certificate := (alloc.vec.Vec.new U8), last := true, failed := false }
theorem links_none (s : Array U8 64#usize) (i : U32) (e : Slice U32) (he : e.val = []) (a b : Slice (Array U8 32#usize)) :
    links.Links.new s i e a b ⦃ l => l.me = i ⦄ := by
  unfold links.Links.new links.Links.new_loop0
  refine spec_bind (index_loop _ (fun _ _ => True) (fun _ => True) _ _ _ (by simp) trivial ?_ ?_) fun ⟨_, _, _⟩ _ => ?_
  · intro k _ _ _ hk; simp [he] at hk
  · rintro it it' ⟨p, s, c⟩ e -
    simp only [links.Links.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · step*
theorem blank_spec (hA : Answers O) (t : task.Task) (m : Party.Task) (ht : TaskIs t m) (hv : m.Valid O) (i : U32) :
    member.Member.blank t i ⦃ x => ∃ nm l s3 s4 s5 s6, x = blankOf t nm l s3 s4 s5 s6 ∧ bytes nm.val = m.name O ∧ l.me = i ∧ s5.val = [] ⦄ := by
  unfold member.Member.blank
  refine spec_bind (task_name_spec t m ht (Keyed.of_valid (ht.who ▸ hv.1))
    (fun c hc => Keyed.of_valid (hv.2.2.1 _ (by rw [ht.target]; exact Option.mem_map_of_mem _ hc)).1) hA) fun nm en => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (links_none _ i _ rfl _ _) fun l el => ?_
  step as ⟨s3, _⟩; step as ⟨s4, _⟩; step as ⟨s5, e5⟩; step as ⟨s6, _⟩
  exact ⟨nm, l, s3, s4, s5, s6, rfl, en, el, by simpa using e5⟩
theorem replay_step : ReplaySpec O := by
  intro _ hA t m i s B seed d D received ht hv hs hB hi h1 h2 h3 h4 h5
  obtain ⟨b, hb⟩ := hB
  have hL := batchOf_listed hv hb
  unfold member.Member.replay
  refine spec_bind (blank_spec hA t m ht hv i) ?_
  rintro _ ⟨nm, l, s3, s4, s5, s6, rfl, en, rfl, e5⟩
  exact (spec_ok _).2 ⟨⟨ht, hv, en, ⟨rfl, hL.within _ hi⟩, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, .none, rfl, nofun⟩, rfl,
    ⟨hs, hL.sane, hi, hL.f, hL.within, hL.count, hL.len⟩, ⟨rfl, rfl⟩, ⟨d, rfl, h1, h2, h3, h5⟩, rfl, by simpa using h4, rfl, rfl,
    rfl, rfl, rfl, fun _ => e5, fun c => absurd rfl c⟩
omit X in
theorem ite_spec {α : Type} {c : Prop} [Decidable c] {a b : Result α} {p : α → Prop} (h1 : c → a ⦃ x => p x ⦄)
    (h2 : ¬ c → b ⦃ x => p x ⦄) : (if c then a else b) ⦃ x => p x ⦄ := by
  split
  exacts [h1 ‹_›, h2 ‹_›]
theorem join_spec : JoinSpec O := by
  intro hw hA me t m i link share held fresh ht hs
  have hmax := links_max hw
  have no (c : ¬ (m.Valid O ∧ i.val ∈ m.who.all ∧ m.who.keys.getD (i.val - 1) [] = bytes me.public.val ∧
      O.kemKey (O.linkKemSeed (bytes link.val)) = m.who.linkKey i.val ∧ match m.sharing with
        | none => held = none
        | some s => ∃ h ∈ held, h.sharing = s ∧ h.committee = m.who.name O ∧ h.party = i.val ∧ h.wide = m.wide)) :
      (ok none : Result (Option (member.Member × alloc.vec.Vec U8))) ⦃ r => Option.Rel (fun a b => Inv O true a.1 b.1 ∧ bytes a.2.val = b.2) r
        (Party.joinOwn O (identity me []) m i.val (bytes link.val) held (bytes fresh.val)) ⦄ := by
    have : Party.join O (identity me []) m i.val (bytes link.val) held (bytes fresh.val) = none := by rw [Party.join, if_neg (by exact c)]
    rw [spec_ok, Party.joinOwn, this, ite_self]; exact .none
  have all : ∀ j, j ∈ m.who.all ↔ 1 ≤ j ∧ j ≤ t.committee.keys.val.length := fun j => by
    rw [ht.who]; simp [Party.Committee.all, Party.upTo, committee, strings]; omega
  rw [join_heldAs]
  unfold member.Member.enter
  refine spec_bind (task_valid_spec t m ht hA) fun c ec => ?_
  refine ite_spec (fun c0 => ?_) fun c0 => ?_
  swap
  · exact no fun a => c0 (ec.2 a.1)
  have hv := ec.1 c0
  have hk : Keyed t.committee := Keyed.of_valid (ht.who ▸ hv.1)
  refine ite_spec (fun c1 => ?_) fun c1 => ?_
  · exact no fun a => by have := ((all _).1 a.2.1).1; rw [c1] at this; cases this
  step as ⟨j, ej⟩
  have ej' : j.val = i.val := by rw [ej]; simp
  refine ite_spec (fun c2 => ?_) fun c2 => ?_
  · exact no fun a => by have := ((all _).1 a.2.1).2; scalar_tac
  have hi : Entry t.committee i.val := ⟨Nat.pos_of_ne_zero fun e => c1 (UScalar.eq_of_val_eq e), by scalar_tac⟩
  have hi' := (all _).2 hi
  refine spec_bind (hA.linkKemSeed link) fun z hz => ?_
  step as ⟨a, ea⟩
  refine spec_bind (hA.kemKey a) fun ek ⟨hek, _⟩ => ?_
  rw [vec_full, bind_tc_ok]
  refine spec_bind (committee_link_key_spec _ i hi hk hA) fun lk ⟨hlk, _⟩ => ?_
  rw [slice_full, bind_tc_ok, slice_eq, bind_tc_ok]
  have e1 : ek.slice.val = lk.val ↔ O.kemKey (O.linkKemSeed (bytes link.val)) = m.who.linkKey i.val := by
    rw [ht.who, ← hlk, ← hz, ← ea, ← hek, bytes_inj]; rfl
  have h1 := hi.1; have h2 := hi.2
  step as ⟨j2, ej2⟩
  have ej2' : j2.val = i.val := by rw [ej2]; simp
  step as ⟨j3, ej3⟩; step as ⟨vk, evk⟩
  have e2 : m.who.keys.getD (i.val - 1) [] = bytes vk.val := by
    rw [ht.who, evk, show i.val - 1 = j3.val by omega]; exact strings_getD _ (by omega)
  rw [vec_ne, bind_tc_ok]
  refine ite_spec (fun c3 => ?_) fun c3 => ?_
  · exact no fun a => of_decide_eq_true c3 (bytes_inj.1 (e2.symm.trans a.2.2.1))
  have e3 : m.who.keys.getD (i.val - 1) [] = bytes me.public.val := by rw [e2, not_not.1 (mt decide_eq_true c3)]
  refine ite_spec (fun c4 => ?_) fun c4 => ?_
  swap
  · exact no fun a => c4 (decide_eq_true (e1.2 a.2.2.2.1))
  have e4 := e1.1 (of_decide_eq_true c4)
  have hsh := ht.sharing
  refine spec_bind (work_kind_eq _ _) fun c ec => ?_
  refine ite_spec (fun hc => ?yes) fun hc => ?no
  case' yes =>
    have hn : m.sharing = none := by
      have := hv.2.2.2.1; rw [ht.kind, ec.1 hc] at this
      exact Option.not_isSome_iff_eq_none.1 fun e => this.1 e rfl
    have hn' : t.sharing = none := by rw [hn] at hsh; generalize t.sharing = o at hsh; cases hsh; rfl
    refine ite_spec (fun c5 => ?_) fun c5 => ?_
    · exact no fun a => by
        have := a.2.2.2.2; rw [hn] at this; subst this; cases hs; cases c5
    have hh : held = none := by cases hs with | none => rfl | some _ => exact absurd rfl c5
    refine spec_bind (blank_spec hA t m ht hv i) ?_
    rintro _ ⟨nm, l, s3, s4, key, hat, rfl, en, rfl, e5⟩
    simp only [hn']
    rw [Party.joinOwn_eq (by rw [hh]; nofun), Party.join, if_pos (by exact ⟨hv, hi', e3, e4, by rw [hn]; exact hh⟩)]
    have hkey : true = true → ∀ s ∈ t.sharing, Holds key.val (List.ofFn ((m.sharing.bind fun _ => held).elim 0 (·.s1))) ∧
      finish.transformed s.key key.deref = .ok hat := by rw [hn']; nofun
    have hbl : t.kind = .Keygen → key.val = [] := fun _ => e5
    have harm : ¬ (t.kind = .Reshare ∧ key.val = []) := fun c => by have := ec.1 hc; rw [c.1] at this; cases this
  case' no =>
    obtain ⟨s, hn⟩ := Option.isSome_iff_exists.1 (hv.2.2.2.1.2 fun e => hc (ec.2 (by
      rw [ht.kind] at e; cases e' : t.kind <;> rw [e'] at e <;> first | rfl | cases e)))
    obtain ⟨s', hn', hr⟩ : ∃ s', t.sharing = some s' ∧ SharingIs s' s := by
      rw [hn] at hsh; generalize t.sharing = o at hsh; cases hsh with | some h => exact ⟨_, rfl, h⟩
    rw [hn] at no
    refine spec_bind (blank_spec hA t m ht hv i) ?_
    rintro _ ⟨nm, l, s3, s4, s5, s6, rfl, en, rfl, e5⟩
    simp only [hn']
    obtain ⟨sh, h, rfl, rfl, hs'⟩ | ⟨rfl, rfl⟩ : (∃ sh h, share = some sh ∧ held = some h ∧ ShareIs sh h) ∨ share = none ∧ held = none := by
      cases hs with | none => exact .inr ⟨rfl, rfl⟩ | some h => exact .inl ⟨_, _, rfl, rfl, h⟩
    swap
    · simp only [branch_none, bind_tc_ok, from_residual_eq]; exact no fun a => by obtain ⟨_, h, _⟩ := a.2.2.2.2; cases h
    replace hs := hs'
    replace no := fun c : ¬ (h.sharing = s ∧ h.committee = m.who.name O ∧ h.party = l.me.val ∧ h.wide = m.wide) =>
      no fun a => by obtain ⟨_, e, a⟩ := a.2.2.2.2; cases e; exact c a
    simp only [branch_some, bind_tc_ok, array_eq, array_ne]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ h.sharing.name = s.name ∧ h.committee = m.who.name O) ?_ fun b eb => ?_
    · refine ite_spec (fun c5 => ?_) fun c5 => ?_
      · refine spec_bind (committee_name_spec _ hk hA) fun a ea => (spec_ok _).2 ?_
        rw [← hs.sharing.2, ← hr.2, of_decide_eq_true c5, ht.who, ← ea, ← hs.committee]
        exact ⟨fun e => ⟨rfl, by rw [of_decide_eq_true e]⟩, fun e => decide_eq_true (array_bytes.1 e.2)⟩
      · exact (spec_ok _).2 ⟨nofun, fun a => absurd (decide_eq_true (array_bytes.1 (hs.sharing.2.trans (a.1.trans hr.2.symm)))) c5⟩
    refine ite_spec (fun c5 => ?_) fun c5 => ?_
    swap
    · exact no fun a => c5 (eb.2 ⟨by rw [a.1], a.2.1⟩)
    refine ite_spec (fun c6 => ?_) fun c6 => ?_
    · exact no fun a => by simp [UScalar.eq_equiv, hs.party, a.2.2.1] at c6
    have e6 : h.party = l.me.val := by rw [← hs.party]; simpa [UScalar.eq_equiv] using c6
    obtain ⟨fe, efe, hfe⟩ := spec_imp_exists (form_eq sh.form t.form)
    have e7 : h.wide = m.wide ↔ sh.form = t.form := by
      have a := hs.wide; have b := ht.wide
      revert a b
      cases sh.form <;> cases t.form <;> cases h.wide <;> cases m.wide <;> simp
    rw [ne_of_eq _ efe, bind_tc_ok]
    refine ite_spec (fun c7 => ?_) fun c7 => ?_
    · exact no fun a => by simp [hfe.2 (e7.1 a.2.2.2)] at c7
    have e7' := e7.2 (hfe.1 (by simpa using c7))
    refine spec_bind (vec_ne32 _ _) fun b8 e8 => ?_
    refine ite_spec (fun c8 => ?_) fun c8 => ?_
    · exact no fun a => e8.1 c8 (hs.sharing.1.vector.trans (by rw [a.1]; exact hr.1.vector.symm))
    have et : h.sharing.t = s.t := List.ofFn_injective (Holds.unique hs.sharing.1.vector (by
      unfold Holds; rw [not_not.1 (mt e8.2 c8)]; exact hr.1.vector))
    refine ite_spec (fun c9 => ?_) fun c9 => ?_
    · exact no fun a => of_decide_eq_true c9 (array_bytes.1 (hs.sharing.1.seed.trans (by rw [a.1]; exact hr.1.seed.symm)))
    have er : h.sharing.rho = s.rho := List.ofFn_injective (hs.sharing.1.seed.symm.trans (by
      rw [not_not.1 (mt decide_eq_true c9)]; exact hr.1.seed))
    have es : h.sharing = s := by
      have := (eb.1 c5).1
      cases e : h.sharing; cases s; simp_all
    step as ⟨lv, elv⟩
    refine spec_bind (wire_same_spec _ _) fun sm esm => ?_
    refine ite_spec (fun c10 => ?_) fun c10 => ?_
    swap
    · rw [spec_ok, Party.joinOwn, if_neg fun a => c10 (by
        rw [esm, elv]; exact decide_eq_true (array_bytes.1 (hs.link.trans (a h rfl))))]
      exact .none
    have own : ∀ s ∈ some h, s.link = bytes link.val := by
      rintro _ ⟨⟩
      have e : lv = link := of_decide_eq_true (esm ▸ c10)
      rw [← hs.link, ← e, elv]
    step as ⟨key, ekey⟩
    obtain ⟨hat, ehat, -⟩ := spec_imp_exists (transformed_spec hr.1 (share := sh.s1.deref) (s1 := h.s1)
      (by rw [deref_val]; exact (holds_ofFn.1 hs.s1).reads))
    rw [ehat, bind_tc_ok, Party.joinOwn_eq own, Party.join, if_pos (by
      exact ⟨hv, hi', e3, e4, by rw [hn]; exact ⟨h, rfl, es, (eb.1 c5).2, e6, e7'⟩⟩)]
    have hkey : true = true → ∀ s ∈ t.sharing, Holds key.val (List.ofFn ((m.sharing.bind fun _ => some h).elim 0 (·.s1))) ∧
      finish.transformed s.key key.deref = .ok hat := by
      rw [hn', hn, ekey]; rintro - _ ⟨⟩; exact ⟨hs.s1, ehat⟩
    have hbl : t.kind = .Keygen → key.val = [] := fun e => absurd (ec.2 e) hc
    have harm : ¬ (t.kind = .Reshare ∧ key.val = []) := fun c => by
      have := hs.s1.length; rw [← ekey, c.2, List.length_ofFn] at this; exact absurd this (by decide)
  all_goals
    refine spec_bind (hA.hedgeSeed ..) fun a1 h1 => spec_bind (hA.batchSeed ..) fun a2 h2 => spec_bind (hA.spareSeed ..) fun a3 h3 =>
      spec_bind (hA.nonce ..) fun a4 h4 => ?_
    step as ⟨n0, en0⟩; step as ⟨n1, en1⟩
    refine spec_bind (hA.kemKey a3) fun k ⟨ek', lk'⟩ => ?_
    have l1 : n1.val.length = 64 := by simp [en1, en0]
    refine spec_bind (Rust.extend_spec n1 k.deref (by rw [deref_val]; omega)) fun hd ehd => ?_
    refine spec_bind (hA.hedge ..) fun hg ehg => ?_
    have l2 : hd.val.length = 1632 := by simp [ehd, l1, lk']
    refine spec_bind (hello_statement_spec hA nm _ hd.deref (by rw [deref_val]; omega)) fun st est => ?_
    refine spec_bind (identity_sign_spec me _ st hg hA) fun sg esg => ?_
    have l3 : sg.val.length = 4627 := by rw [← bytes_length, esg, sign_length hA]
    refine spec_bind (Rust.extend_spec hd sg.deref (by rw [deref_val]; omega)) fun hello ehello => ?_
    simp only [ct.open_slice, bind_tc_ok, vec_clone, spec_ok]
    rw [en] at h1 h2 h3 h4 est
    have e5 : bytes hd.val = O.nonce (bytes link.val) (bytes fresh.val) (m.name O) ++
        O.kemKey (O.spareSeed (bytes link.val) (bytes fresh.val) (m.name O)) := by
      rw [ehd, bytes_append, en1, en0, deref_val, ek', h3, ← h4]; simp
    have e6 := congrArg bytes ehello
    rw [bytes_append, deref_val, esg, est, deref_val, e5, ehg, h1, hello_bytes] at e6
    refine .some ⟨⟨⟨ht, hv, en, ⟨rfl, hi'⟩, fun _ => rfl, h1, rfl, rfl, rfl, rfl, rfl, .none, rfl, fun k => ⟨fun c => ?_, fun _ => hkey k⟩⟩, rfl,
      h2, h3, e6, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hbl, fun _ => harm⟩, e6⟩
    · have := congrArg List.length (ehello.symm.trans c); simp [l2] at this
    exact le_of_le_of_eq (b := hello.val.length) (by simp [ehello, l2, Party.helloHead]) ((bytes_length _).symm.trans (congrArg _ e6))
end Refine.Gyre
