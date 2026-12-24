import Refine.Gyre.Proof.UseGive
/-! # The lock, requests and echoes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run}
  {me : Option Party.Identity} {req : Party.Request}

/-- With no message, the program asks for one, or it has ended. -/
theorem Left.waits {P} (h : Left x y none P) : (x.first.val < x.ready.val.length ∧ ∃ s ∈ y.task.sharing, ∃ k : Bytes → Plan Fq,
    P = .ask (fun m => .echo (k m)) ∧ ∀ m, Left x y (some m) (k m)) ∨ (x.ready.val.length ≤ x.first.val ∧ P = .stop) := by
  obtain ⟨s, hs, ms, n, h1, h2, h3, h4, rfl⟩ := h
  have := h3.length_eq
  rw [List.length_drop] at this
  by_cases e : ms = []
  · subst e; exact .inr ⟨by simp at this; omega, spend_nil ..⟩
  have hl := List.length_pos_iff.2 e
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h4; omega⟩
  exact .inl ⟨by omega, s, hs, _, spend_ask _ _ _ _ _ _ e, fun m => ⟨s, hs, ms, n, h1, h2, h3, by simpa using h4, rfl⟩⟩
theorem locks (hA : Answers O) (hb : Base O keyed x y) (hj : Joined x y) (hm : y.task.who.T ≤ r.members.length) (hv : r.vote = .none)
    {p} (hl : LinksIs O x.links y r p) (hw : bytes x.view.val = r.view) (h0 : r.shown = 0) {K} (hK : Next x y K) :
    member.Member.lock x ⦃ o x' => Says O keyed x (y.enter O E Ends me req r (.lock K)) o x' ⦄ := by
  unfold member.Member.lock
  refine spec_bind (wipe_bytes _) fun a _ => spec_bind (wipe_bytes _) fun a1 _ => spec_bind (links_forget_pads_spec hl) fun l ⟨hl', _⟩ => ?_
  have em : l.me.val = y.me := hl'.me
  step as ⟨z, _⟩
  have live (st fr) : Live O keyed { x with stage := st, seed := a, spare_seed := a1, links := l, fresh := fr, check := none, «local» := z }
      y { r with locked := true } := ⟨{ hb with me := ⟨em, hb.me.2⟩ }, { hj with }, hm, hv, rfl, { hl' with }, hw⟩
  have done (st fr P) (hu : Used keyed { x with stage := st, seed := a, spare_seed := a1, links := l, fresh := fr, check := none, «local» := z }
      y { r with locked := true, plan := P }) := Live.inv (y := y.at' { r with locked := true, plan := P }) (r := { r with locked := true, plan := P })
    ⟨{ (live st fr).base with }, { hj with }, hm, hv, rfl, { hl' with }, hw⟩ rfl (hu.congr rfl rfl)
  rw [Party.Member.enter]
  unfold Next at hK
  rcases hk : x.task.kind with _ | _ | _ <;> rw [hk] at hK <;> simp only [kind_eq, kindIdx, bind_tc_ok] <;> norm_num
  · rcases hK with ⟨h1, rfl⟩ | ⟨k, h1, rfl⟩
    · have : alloc.vec.Vec.is_empty Global x.key = ok true := by simp [alloc.vec.Vec.is_empty, h1]
      simp only [this, bind_tc_ok, if_true, lift, Party.Member.enter]
      exact (spec_ok _).2 ⟨rfl, rfl, by rw [one_byte]; unfold message.DONE; rfl, done _ _ _ rfl⟩
    · have : alloc.vec.Vec.is_empty Global x.key = ok false := by
        have := h1.length.trans (key_parts k).1
        simp [alloc.vec.Vec.is_empty]; rintro e; simp [e] at this
      simp only [this, bind_tc_ok, Bool.false_eq_true, if_false]
      exact says_echo hA (live _ _) fun _ _ => .inl ⟨by rw [hk]; nofun, h0, by unfold Next; rw [hk]; exact .inr ⟨k, h1, rfl⟩, nofun⟩
  · step as ⟨z', _⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ?_
    rcases hK.waits with ⟨-, -, -, k, e, -⟩ | ⟨-, e⟩ <;> rw [e] at hK ⊢ <;> simp only [Party.Member.enter, if_true] <;>
      exact ⟨rfl, rfl, by rw [one_byte]; unfold message.DONE; rfl, done _ _ _ ⟨hk, hK⟩⟩
  · obtain ⟨c, hc, τ, n, h1, h2, rfl⟩ := hK
    exact says_echo hA (live _ _) fun _ _ => .inl ⟨by rw [hk]; nofun, h0, by unfold Next; rw [hk]; exact ⟨c, hc, τ, n, h1, h2, rfl⟩, nofun⟩
theorem bind_spec (hA : Answers O) (h : Live O true x y r) (hk : x.task.kind = .Sign) {s} (hs : s ∈ y.task.sharing) (m : Slice U8) {P}
    (hl : Left x y (some (bytes m.val)) P) (hf : x.first.val < x.ready.val.length) : online.Member.bind x m ⦃ res x' => ∃ v, res = .Ok v ∧
      Says O true x (y.enter O E Ends me req { r with view := O.view r.view 7 (bytes m.val) } (.echo P)) v x' ⦄ := by
  obtain ⟨s', hx, hs'⟩ := h.base.sharing hs
  unfold online.Member.bind
  rw [hx]
  simp only [core.option.Option.as_ref, core.option.Option.ok_or, bind_tc_ok, tb_branch_ok]
  refine spec_bind (mu_of_spec hs'.1 m) fun mu hmu => spec_bind (view_spec hA _ _ _) fun vw hv => ?_
  have live : Live O true { x with stage := .EchoedUse, view := vw, mu := mu } y { r with view := O.view r.view 7 (bytes m.val) } :=
    ⟨{ h.base with }, { h.joined with }, h.many, h.vote, h.locked, { h.links with }, by rw [hv, h.view]; unfold message.SIGN; rfl⟩
  refine spec_bind (says_echo (me := me) (req := req) (k := P) hA live fun _ _ => .inr ⟨hk, rfl, s, hs, _, P, rfl, hl, hf, hmu⟩) ?_
  rintro ⟨v, x'⟩ hsays
  exact (spec_ok _).2 ⟨v, rfl, hsays⟩
theorem use_is_request (m : Slice U8) : online.is_request m ⦃ b => b = true ↔ Party.Member.IsRequest (bytes m.val) ⦄ := by
  have e (i) (hi : i < m.val.length) : ((bytes m.val).getD i 0).val = (m.val[i]).val := by simp [bytes, List.getD_eq_getElem?_getD, hi, byte]
  unfold online.is_request Party.Member.IsRequest
  rw [bytes_length]
  dsimp only
  split
  · have h2 : 2 ≤ m.val.length := by scalar_tac
    step as ⟨a, ea⟩
    have e0 := e 0 (by omega); have e1 := e 1 (by omega)
    split
    · step as ⟨i, ei⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩
      rw [Fin.ext_iff, e0, e1]
      simp only [decide_eq_true_eq]
      constructor
      · intro h; refine ⟨h2, ?_, ?_⟩ <;> scalar_tac
      · intro h; have := h.2.2; scalar_tac
    · refine (spec_ok _).2 ⟨nofun, fun h => ?_⟩
      have := congrArg Fin.val h.2.1
      scalar_tac
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; scalar_tac⟩
theorem bytes_from {b : Slice U8} {i : Usize} (h : i.val ≤ b.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨i⟩ ⦃ z => z.val = b.val.drop i.val ⦄ := by
  step as ⟨z, hz, _⟩
  exact hz
theorem approvals_spec (hW : Words64) (hA : Answers O) (hb : Base O keyed x y) {s} (hs : s ∈ y.task.sharing) (b : Slice U8)
    (hl : b.val.length < 2 ^ 32) : online.approved_by x.task b ⦃ o => o.map (·.val) = y.approvals O (bytes b.val) ∧
      ∀ i ∈ o, i.val ≤ b.val.length ⦄ := by
  obtain ⟨s', hx, hs'⟩ := hb.sharing hs
  have big := links_max hW
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  have kc : Keyed x.task.committee := .of_valid (hb.task.who ▸ hb.valid.1)
  unfold online.approved_by Party.Member.approvals
  rw [hx, show y.task.sharing = some s from hs, hb.task.who]
  simp only [core.option.Option.as_ref, bind_tc_ok, branch_some, Option.bind_eq_bind, Option.bind_some]
  refine spec_bind (committee_parties_spec _ kc.small) fun v hv => spec_bind (parties_at_spec b _ _) fun o ho => ?_
  rw [deref_val, hv, show (0#usize).val = 0 from rfl] at ho
  rw [← ho]
  rcases o with _ | l
  · simp
  obtain ⟨-, rise, mem⟩ := parties_some ho.symm
  have ent (j) (hj : j ∈ l.val) : Entry x.task.committee j.val := by
    have := (mem j.val (List.mem_map_of_mem hj)).2
    simp only [Party.Committee.all, Party.upTo, committee, strings, List.mem_range'_1, List.length_map] at this
    exact ⟨this.1, by omega⟩
  have few : l.val.length ≤ 128 := by
    have := (List.Nodup.subperm (rise.imp ne_of_lt) fun i hi => (mem i hi).2).length_le
    have := kc.few
    simp [Party.Committee.all, Party.upTo, committee, strings, nats] at *; omega
  have ln : (nats l.val).length = l.val.length := by simp [nats]
  simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some, ln, bytes_length]
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨e, ee⟩
  have ve : e.val = 1 + l.val.length * (1 + 4627) := by rw [ee, e2, e1, sb]; rfl
  have ve' : 1 + (nats l.val).length * (1 + Party.sigBytes) = e.val := by rw [ln, ve]
  have tv : (committee x.task.committee).T = x.task.committee.t.val := rfl
  split
  · exact (spec_ok _).2 ⟨(if_neg fun h => by have := h.1; scalar_tac).symm, nofun⟩
  split
  · exact (spec_ok _).2 ⟨(if_neg fun h => by have := h.2.1; rw [ve', bytes_length] at this; scalar_tac).symm, nofun⟩
  have h1 : l.val.length = (committee x.task.committee).T := by scalar_tac
  have h2 : e.val < b.val.length := by scalar_tac
  refine spec_bind (bytes_from h2.le) fun m em => spec_bind (use_is_request m) fun c hc => ?_
  rw [em, bytes_drop] at hc
  split
  swap
  · exact (spec_ok _).2 ⟨(if_neg fun h => absurd (hc.2 (ve' ▸ h.2.2.1)) (by assumption)).symm, nofun⟩
  have h3 := hc.1 (by assumption)
  refine spec_bind (committee_name_spec _ kc hA) fun nm hnm => spec_bind (bytes_from h2.le) fun m' em' => ?_
  have what : online.approval_statement nm s'.key m' ⦃ d => bytes d.val =
      O.digest 21 ((committee x.task.committee).name O ++ Party.keyName O s.rho s.t ++ (bytes b.val).drop e.val) ⦄ := by
    unfold online.approval_statement
    step as ⟨a0, ea0⟩; step as ⟨b0, e0⟩
    refine spec_bind (key_name_spec _ _ _ hs'.1 hA) fun a ha => ?_
    step as ⟨a1, ea⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [e0, ea0, ea]; omega)) fun b1 e1 => ?_
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [e1, e0, ea0, ea, em']; omega)) fun b2 e2 => spec_mono (digest_spec hA _ _) fun d hd => ?_
    rw [hd, deref_val, e2, e1, e0, ea0, ea, bytes_append, bytes_append, to_slice_val, to_slice_val, hnm, ha, em', bytes_drop, of_approval_val]
  refine spec_bind what fun d hd => ?_
  step as ⟨i6, e6⟩
  refine spec_bind (committee_all_signed_spec _ _ _ d b i6 (deref_val l ▸ ent) (by rw [deref_val]; scalar_tac) hA) fun c1 hc1 => ?_
  rw [deref_val, approval_bytes, hd, show i6.val = 1 + l.val.length by scalar_tac, ← ln] at hc1
  split
  · have h4 := hc1.1 (by assumption)
    refine (spec_ok _).2 ⟨?_, by rintro _ ⟨⟩; exact h2.le⟩
    rw [if_pos (by rw [ve', bytes_length]; exact ⟨ln.trans h1, h2, h3, h4⟩), ← ln, ve', Option.map_some]
  · exact (spec_ok _).2 ⟨(if_neg fun h => absurd (hc1.2 (by rw [ve'] at h; exact h.2.2.2)) (by assumption)).symm, nofun⟩
end Refine.Gyre
