import Refine.Handshake.Proof.Parts
/-! The four steps. -/
namespace Refine.Handshake
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels chain_handshake

theorem listener_label : bytes steps.LISTENER.val = listenerLabel ∧ steps.LISTENER.val.length = 17 := by
  unfold steps.LISTENER; exact ⟨by decide, rfl⟩
theorem dialer_label : bytes steps.DIALER.val = dialerLabel ∧ steps.DIALER.val.length = 15 := by
  unfold steps.DIALER; exact ⟨by decide, rfl⟩

variable [X : Ext] {P : Parts} {T : Type} {inst : steps.Identity T} {me : T} {I : Identity} {signs : Bytes → Bytes → Prop}

theorem dial_start_spec (R : Outside X P) (ns peer : Slice U8) (draw : steps.Draw) (h1 : ns.val.length ≤ cap)
    (h2 : peer.val.length ≤ cap) : steps.dial_start ns peer draw ⦃ r =>
      let seed := seedOf (blocks (.dial 0 (bytes ns.val) (bytes peer.val)) draw)
      IsDialer P r.1 (bytes ns.val) (bytes peer.val) seed ∧ bytes r.2.val = (Channels.composite P).pub seed ⦄ := by
  unfold steps.dial_start
  have short : (bytes ns.val).length ≤ cap := by simpa using h1
  unfold cap at h1 h2
  step as ⟨s, hs⟩
  have e0 : s.val = [] := by rw [hs]; rfl
  have l0 : s.val.length ≤ 2 ^ 16 := by simp [e0]
  step as ⟨x, hx⟩
  refine spec_bind (seed_hash _ _) fun seed hseed => ?_
  refine spec_bind (generate_spec R seed) fun r hr => ?_
  obtain ⟨sec, ek⟩ := r
  step*
  have e : 0 :: bytes (alloc.vec.Vec.deref x).val = input (.dial 0 (bytes ns.val) (bytes peer.val)) (aux draw) := by
    simp [input, hx, e0]
  rw [hseed, e] at hr
  exact ⟨⟨by rw [v_post], short, by rw [v1_post], hr.1, hr.2⟩, by rw [v2_post, s2_post, to_slice_val]; exact hr.2⟩

theorem listen_end_spec (R : Outside X P) (A : Answers inst me I signs) (s : steps.Listener) (ns peer body : Bytes)
    (k : Keys) (msg : Slice U8) (h : IsListener s ns peer body k) :
    steps.listen_end inst me s msg ⦃ r => Same (fun a b => key a = b) r (listenEnd I ns peer body k (bytes msg.val)) ⦄ := by
  unfold steps.listen_end ext.equal
  have hs := A.sigLen
  have hb := usize_big
  have ⟨d1, d2⟩ := dialer_label
  have hn' : s.namespace.val.length ≤ 2 ^ 16 := by rw [← bytes_length, h.ns_eq]; exact h.short
  have lb : s.body.val.length ≤ 4 * cap := by rw [← bytes_length, h.body_eq]; exact h.small
  unfold cap at hs
  refine spec_bind A.len fun n hn => ?_
  step as ⟨l, hl⟩
  split
  · rename_i c
    have : (bytes msg.val).length ≠ I.sigLen + 32 := by simp at c ⊢; scalar_tac
    simp only [spec_ok, listenEnd, if_pos this]; rfl
  rename_i c
  have len : msg.val.length = I.sigLen + 32 := by simp at c; scalar_tac
  step as ⟨cf, hcf⟩
  step as ⟨su, hsu⟩
  · simp; omega
  step as ⟨sg, hsg⟩
  refine spec_bind (A.verify _ _ _ _ (by simp only [deref_val, hsu, List.length_append, cap]; omega) (by simpa using lb))
    fun b hb => ?_
  have e1 : bytes sg.val = (bytes msg.val).take I.sigLen := by simp [hsg, hn, List.slice, bytes_take]
  have e2 : bytes cf.val = (bytes msg.val).drop I.sigLen := by
    rw [hcf, bytes_take, bytes_drop, hn]; exact List.take_of_length_le (by simp [len])
  simp only [deref_val, hsu, bytes_append, h.ns_eq, h.peer, h.body_eq, d1, e1] at hb
  have l0 : ¬ (bytes msg.val).length ≠ I.sigLen + 32 := by simp [len]
  have hk := h.keys
  subst hk
  split
  · rename_i v
    refine spec_bind (R.equal _ _) fun q hq => ?_
    have hq : q = true ↔ (bytes msg.val).drop I.sigLen = (keys s.keys).2.1.1 := by
      rw [hq, ← e2]; exact ⟨fun e => (congrArg bytes e).symm, fun e => (bytes_injective e).symm⟩
    split
    · rename_i w
      simp only [spec_ok, listenEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_neg (not_not.2 (hq.1 w))]; rfl
    · rename_i w
      simp only [spec_ok, listenEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_pos fun x => w (hq.2 x)]; rfl
  · rename_i v
    simp only [spec_ok, listenEnd, if_neg l0, if_pos fun x => v (hb.2 x)]; rfl

theorem listen_start_spec (R : Outside X P) (A : Answers inst me I signs) (ns peer syn : Slice U8) (draw : steps.Draw)
    (hn : ns.val.length ≤ cap) :
    let step := listenStart (Channels.composite P) derive I (bytes ns.val) (bytes peer.val) (bytes syn.val)
      (coinsOf (blocks (.listen 0 (bytes ns.val) (bytes peer.val) (bytes syn.val)) draw))
    (∀ b, step = .ok b → signs (bytes ns.val ++ listenerLabel) b.1) → steps.listen_start inst me ns peer syn draw ⦃ r =>
      Same (fun a b => IsListener a.1 (bytes ns.val) (bytes peer.val) b.1 b.2.1 ∧ bytes a.2.val = b.2.2) r step ⦄ := by
  intro step can
  simp only [step, blocks] at can ⊢
  have short : (bytes ns.val).length ≤ cap := by simpa using hn
  unfold steps.listen_start
  have hs := A.nameLen
  have hb := usize_big
  have ⟨d1, d2⟩ := listener_label
  have ekLen : (Channels.composite P).ekLen = 1701 := by simp [Channels.composite, R.ekLen]
  unfold cap at hs hn
  refine spec_bind A.own fun nm hnm => ?_
  have ln : nm.val.length = I.«name».length := by rw [← hnm, bytes_length]
  step as ⟨l, hl⟩
  split
  · rename_i c
    have : (bytes syn.val).length ≠ (Channels.composite P).ekLen ∨ (bytes peer.val).length ≠ I.«name».length :=
      .inl (by simp [ekLen] at c ⊢; scalar_tac)
    simp only [spec_ok, listenStart, if_pos this]; rfl
  rename_i c
  have len : syn.val.length = 1701 := by simp at c; scalar_tac
  split
  · rename_i c
    have : (bytes syn.val).length ≠ (Channels.composite P).ekLen ∨ (bytes peer.val).length ≠ I.«name».length :=
      .inr (by simp at c ⊢; scalar_tac)
    simp only [spec_ok, listenStart, if_pos this]; rfl
  rename_i c
  have lp : peer.val.length = I.«name».length := by simp at c; scalar_tac
  have l0 : ¬ ((bytes syn.val).length ≠ (Channels.composite P).ekLen ∨ (bytes peer.val).length ≠ I.«name».length) := by
    simp [len, lp, ekLen]
  step as ⟨ek, hek⟩
  have e1 : ek.val = syn.val := by rw [hek]; exact List.take_of_length_le len.le
  step as ⟨x, hx⟩
  refine spec_bind (coins_hash _ _) fun cs hcs => ?_
  have e2 : 1 :: bytes (alloc.vec.Vec.deref x).val =
      input (.listen 0 (bytes ns.val) (bytes peer.val) (bytes syn.val)) (aux draw) := by simp [input, hx]
  rw [e2] at hcs
  refine spec_bind (encapsulate_spec R _ _) fun o ho => ?_
  rw [e1, hcs] at ho
  step
  step
  cases o with
  | none => simp only [spec_ok, listenStart, if_neg l0, if_pos ho]; rfl
  | some x =>
    obtain ⟨ct, sh⟩ := x
    obtain ⟨v, ho⟩ := ho
    have lc : ct.val.length = 1701 := ct.property
    simp only
    step as ⟨body, hbody⟩
    · simpa [ln]
    have lb : body.val.length ≤ 2 ^ 18 := by simp only [hbody, List.length_append, deref_val, e1]; omega
    have eb : bytes body.val = I.«name» ++ bytes peer.val ++ bytes syn.val ++ bytes ct.val := by
      simp only [hbody, bytes_append, deref_val, hnm, e1]
    simp only [listenStart, if_neg l0, if_neg (not_not.2 v), ← ho, ← eb] at can
    refine spec_bind (keys_spec _ _ _ (by simp only [deref_val]; omega)) fun ks hks => ?_
    step
    step as ⟨u, hu⟩
    refine spec_bind (A.sign _ _ (by simp only [deref_val, hu, List.length_append, cap]; omega)
      (by simp only [deref_val, cap]; omega) (by simpa only [deref_val, hu, bytes_append, d1] using can _ rfl))
      fun sg ⟨hsg, ls⟩ => ?_
    unfold cap at ls
    have lk : ks.confirm_listener.val.length = 32 := ks.confirm_listener.property
    step as ⟨i5, h5⟩
    step as ⟨s5, s5_post⟩
    step as ⟨o1, syn_ack1_post⟩
    · simp only [s5_post, with_capacity_val, to_slice_val, List.length_nil]; omega
    step as ⟨o2, syn_ack2_post⟩
    · simp only [syn_ack1_post, s5_post, with_capacity_val, to_slice_val, List.nil_append, deref_val]; omega
    step as ⟨s7, s7_post⟩
    step as ⟨o3, syn_ack3_post⟩
    · simp only [syn_ack2_post, syn_ack1_post, s5_post, s7_post, with_capacity_val, to_slice_val, List.nil_append,
        deref_val, List.length_append]; omega
    step as ⟨v1, hv1⟩
    step as ⟨v2, hv2⟩
    simp only [deref_val, eb, hu, bytes_append, d1] at hks hsg
    simp only [listenStart, if_neg l0, if_neg (not_not.2 v), ← ho, ← hks, ← hsg]
    refine ⟨⟨by rw [hv1], short, by rw [hv2], eb, by rw [← eb, bytes_length, cap]; omega, rfl⟩, ?_⟩
    simp only [syn_ack3_post, syn_ack2_post, syn_ack1_post, with_capacity_val, List.nil_append, bytes_append, s5_post,
      s7_post, to_slice_val, deref_val]
    rfl

theorem dial_end_spec (R : Outside X P) (A : Answers inst me I signs) (s : steps.Dialer) (ns peer seed : Bytes)
    (msg : Slice U8) (h : IsDialer P s ns peer seed) :
    let step := dialEnd (Channels.composite P) derive I ns peer seed (bytes msg.val)
    (∀ b, step = .ok b →
      signs (ns ++ dialerLabel) (peer ++ I.«name» ++ (Channels.composite P).pub seed ++ (bytes msg.val).take 1701)) →
    steps.dial_end inst me s msg ⦃ r => Same (fun a b => bytes a.1.val = b.1 ∧ key a.2 = b.2) r step ⦄ := by
  intro step can
  simp only [step] at can ⊢
  unfold steps.dial_end ext.equal
  have hs := A.nameLen
  have hs' := A.sigLen
  have hb := usize_big
  have ⟨d1, d2⟩ := listener_label
  have ⟨d3, d4⟩ := dialer_label
  have ctLen : (Channels.composite P).ctLen = 1701 := by simp [Channels.composite, R.ctLen]
  have hn' : s.namespace.val.length ≤ 2 ^ 16 := by rw [← bytes_length, h.ns_eq]; exact h.short
  have lp' : s.listener.val.length = peer.length := by rw [← bytes_length, h.peer]
  unfold cap at hs hs'
  refine spec_bind A.own fun nm hnm => ?_
  have ln : nm.val.length = I.«name».length := by rw [← hnm, bytes_length]
  refine spec_bind A.len fun n hn => ?_
  step as ⟨l, hl⟩
  split
  · rename_i c
    have : (bytes msg.val).length ≠ (Channels.composite P).ctLen + I.sigLen + 32 ∨ peer.length ≠ I.«name».length :=
      .inl (by simp [ctLen] at c ⊢; scalar_tac)
    simp only [spec_ok, dialEnd, if_pos this]; rfl
  rename_i c
  have len : msg.val.length = 1701 + I.sigLen + 32 := by simp at c; scalar_tac
  split
  · rename_i c
    have : (bytes msg.val).length ≠ (Channels.composite P).ctLen + I.sigLen + 32 ∨ peer.length ≠ I.«name».length :=
      .inr (by simp at c ⊢; scalar_tac)
    simp only [spec_ok, dialEnd, if_pos this]; rfl
  rename_i c
  have lp : peer.length = I.«name».length := by simp at c; scalar_tac
  have l0 : ¬ ((bytes msg.val).length ≠ (Channels.composite P).ctLen + I.sigLen + 32 ∨ peer.length ≠ I.«name».length) := by
    simp [len, lp, ctLen]
  step as ⟨ct, hct⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨sg, hsg⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨cf, hcf⟩
  step as ⟨body, hbody⟩
  · simp only [deref_val]; omega
  · simp only [deref_val]; omega
  step as ⟨su, hsu⟩
  · simp only [deref_val]; omega
  have lc : ct.val.length = 1701 := ct.property
  have lk : s.ek.val.length = 1701 := s.ek.property
  have lb : body.val.length ≤ 2 ^ 18 := by simp only [hbody, List.length_append, deref_val]; omega
  refine spec_bind (A.verify _ _ _ _ (by simp only [deref_val, hsu, List.length_append, cap]; omega)
    (by simp only [deref_val, cap]; omega)) fun b hb => ?_
  have e0 : bytes ct.val = (bytes msg.val).take (Channels.composite P).ctLen := by rw [hct, ctLen, bytes_take]; rfl
  have e1 : bytes sg.val = ((bytes msg.val).drop (Channels.composite P).ctLen).take I.sigLen := by
    simp [hsg, h5, h4, h6, hn, ctLen, List.slice, bytes_take, bytes_drop]
  have e2 : bytes cf.val = (bytes msg.val).drop ((Channels.composite P).ctLen + I.sigLen) := by
    rw [hcf, bytes_take, bytes_drop, h8, h7, hn, ctLen]; exact List.take_of_length_le (by simp [len])
  have eb : bytes body.val = peer ++ I.«name» ++ (Channels.composite P).pub seed ++ (bytes msg.val).take (Channels.composite P).ctLen := by
    simp only [hbody, bytes_append, deref_val, hnm, h.peer, h.ek, e0]
  simp only [deref_val, hsu, bytes_append, h.ns_eq, h.peer, d1, e1, eb] at hb
  split
  swap
  · rename_i v
    simp only [spec_ok, dialEnd, if_neg l0, if_pos fun x => v (hb.2 x)]; rfl
  rename_i v
  refine spec_bind (decapsulate_spec R _ seed _ h.secret) fun o ho => ?_
  rw [e0] at ho
  obtain _ | sh := o
  · simp only [spec_ok, dialEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_pos ho]; rfl
  obtain ⟨op, hsh⟩ := ho
  simp only
  refine spec_bind (keys_spec _ _ _ (by simp only [deref_val]; omega)) fun ks hks => ?_
  simp only [deref_val, eb, h.ns_eq, hsh] at hks
  step
  refine spec_bind (R.equal _ _) fun q hq => ?_
  have hq : q = true ↔ (bytes msg.val).drop ((Channels.composite P).ctLen + I.sigLen) = (keys ks).1.1 := by
    rw [hq, ← e2]; exact ⟨fun e => (congrArg bytes e).symm, fun e => (bytes_injective e).symm⟩
  split
  swap
  · rename_i w
    simp only [spec_ok, dialEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_neg (not_not.2 op), ← hks, if_pos fun x => w (hq.2 x)]; rfl
  rename_i w
  step as ⟨u, hu⟩
  simp only [dialEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_neg (not_not.2 op), ← hks, if_neg (not_not.2 (hq.1 w))] at can
  refine spec_bind (A.sign _ _ (by simp only [deref_val, hu, List.length_append, cap]; omega)
    (by simp only [deref_val, cap]; omega)
    (by simpa only [deref_val, hu, bytes_append, h.ns_eq, d3, eb, ctLen] using can _ rfl)) fun own ⟨hown, ls⟩ => ?_
  unfold cap at ls
  have lk : ks.confirm_dialer.val.length = 32 := ks.confirm_dialer.property
  step as ⟨s12, h12⟩
  have l12 : own.deref.val.length + s12.val.length ≤ Usize.max := by simp only [h12, deref_val, to_slice_val]; omega
  step as ⟨out, hout⟩
  simp only [deref_val, hu, bytes_append, h.ns_eq, d3, eb] at hown
  simp only [dialEnd, if_neg l0, if_neg (not_not.2 (hb.1 v)), if_neg (not_not.2 op), ← hks, if_neg (not_not.2 (hq.1 w)), ← hown]
  refine ⟨?_, rfl⟩
  simp only [hout, h12, bytes_append, deref_val, to_slice_val]
  rfl

omit X
theorem refines_steps : Refines := fun _ _ _ _ _ _ _ R A =>
  ⟨dial_start_spec R, listen_start_spec R A, dial_end_spec R A, listen_end_spec R A, fun _ => (spec_ok _).2 rfl⟩
theorem refines_composite : CompositeRefines := fun _ _ R =>
  ⟨generate_spec R, encapsulate_spec R, decapsulate_spec R, encapsulate_refuses R, decapsulate_refuses R⟩

end Refine.Handshake
