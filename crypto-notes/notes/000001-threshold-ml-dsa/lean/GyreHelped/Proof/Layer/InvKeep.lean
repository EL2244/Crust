import GyreHelped.Proof.Layer.Steps
import GyreHelped.Proof.Layer.UntilBad
/-! # Every step of the middle host keeps its invariant

A step changes the records of one nonce. A hand-off adds a nonce with nothing sent. A message of an honest signer moves it
one round on, and the message that closes a round also draws the attempt, opens it, or keeps the closed round 3. A call of
`G` writes at most one new value, never at the seed of an open lock. So `MidInv` holds at the start and after every step, in
either mode. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators

section Lists
variable {α : Type}
theorem set_self_of_getElem? {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) : l.set n x = l := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · rename_i e; subst e
    rw [if_pos (List.getElem?_eq_some_iff.1 h).1, h]
  · rfl
theorem getElem?_set_at {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) (y : α) : (l.set n y)[n]? = some y :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
/-- Some member of a list has a property: the one at place `n`, or one at another place. -/
theorem exists_mem_at {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) (P : α → Prop) :
    (∃ y ∈ l, P y) ↔ P x ∨ ∃ i y, i ≠ n ∧ l[i]? = some y ∧ P y := by
  constructor
  · rintro ⟨y, hy, hP⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : i = n
    · subst e; left; rwa [← Option.some.inj (hi.symm.trans h)]
    · exact Or.inr ⟨i, y, e, hi, hP⟩
  · rintro (hP | ⟨i, y, -, hi, hP⟩)
    exacts [⟨x, List.mem_of_getElem? h, hP⟩, ⟨y, List.mem_of_getElem? hi, hP⟩]
theorem exists_mem_set {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x) (x' : α) (P : α → Prop) :
    (∃ y ∈ l.set n x', P y) ↔ P x' ∨ ∃ i y, i ≠ n ∧ l[i]? = some y ∧ P y := by
  rw [exists_mem_at (getElem?_set_at h x')]
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun y => and_congr_right fun e => ?_)
  rw [List.getElem?_set_ne (Ne.symm e)]
end Lists

section Facts
variable {H : Bytes → Out} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {held : Fin N → KeyShare L N}

/-! ## One nonce -/

namespace NonceInv
variable {n : ℕ} {r : SimNonce L N} {o : GNonce} {fins : List (Closed L N)} (h : NonceInv H L T a s C held n r o fins)
include h
theorem d_eq : o.d = r.d := h.1
theorem card : #r.S = T := h.2.1
theorem nonempty : (r.S \ C).Nonempty := h.2.2.1
theorem honest {j : Fin N} {msg : Bytes} (hm : r.msg1 j = some msg) : j ∈ r.S \ C := h.2.2.2.1 j (by simp [hm])
theorem e2_none {j : Fin N} (hm : r.msg1 j = none) : r.e2 j = none := by
  by_contra e; exact h.2.2.2.2.1 j e hm
theorem v3_none {j : Fin N} (he : r.e2 j = none) : r.v3 j = none := by
  by_contra e; exact h.2.2.2.2.2.1 j e he
theorem fin_iff : (∃ f ∈ fins, f.d3.1 = n) ↔ ∃ msg e psi psi', Closed3 H L a s C r msg e psi psi' := h.2.2.2.2.2.2.2.1
theorem fits : ∀ f ∈ fins, f.d3.1 = n → FinFits H L a s C held n r f := h.2.2.2.2.2.2.2.2
/-- With no online attempt, nothing of the attempt is drawn or shown, and round 1 has not closed. -/
theorem of_att_none (ho : o.att = none) : o.hid = none ∧ r.w1 = none ∧ r.opened = none ∧ ∀ msg, ¬ Closed1 L C r msg := by
  have := h.2.2.2.2.2.2.1
  rw [ho] at this; exact this
/-- An online attempt took the message on which round 1 closed, and shows the outcome of its kept draws. -/
theorem of_att_some {t : Online.AttemptRec} (ho : o.att = some t) : ∃ z, o.hid = some z ∧ Closed1 L C r t.msg ∧
    t.mu = muOf H (PK.of a (image a.2 s)) t.msg ∧ (t.shown, t.sig) = outcome H a s r.d t.mu z ∧ r.w1 = some t.shown.1.1 ∧
    (t.opened = none → r.opened = none ∧ ∀ e, ¬ Closed2 L C r t.msg e) ∧
    ∀ w, t.opened = some w →
      ∃ e, Closed2 L C r t.msg e ∧ w = highOfPacked r.d e ∧ r.opened = some (openAt H a s r.d t z e) := by
  have := h.2.2.2.2.2.2.1
  rw [ho] at this
  obtain ⟨z, h1, h2, h3, h4, h5, h6⟩ := this
  refine ⟨z, h1, h2, h3, h4, h5, fun e => ?_, fun w e => ?_⟩ <;> rw [e] at h6 <;> exact h6
/-- While an honest signer has not sent round 1, there is no online attempt. -/
theorem att_none {j : Fin N} (hj : j ∈ r.S \ C) (hm : r.msg1 j = none) : o.att = none := by
  rcases e : o.att with _ | t
  · rfl
  · obtain ⟨-, -, hc, -⟩ := h.of_att_some e
    simpa [hm] using hc j hj
/-- Once round 1 has closed on a message, the online attempt took that message. -/
theorem att_of_closed1 {msg : Bytes} (hc : Closed1 L C r msg) : ∃ t, o.att = some t ∧ t.msg = msg := by
  rcases e : o.att with _ | t
  · exact absurd hc ((h.of_att_none e).2.2.2 msg)
  · obtain ⟨-, -, hc', -⟩ := h.of_att_some e
    obtain ⟨j, hj⟩ := h.nonempty
    exact ⟨t, rfl, Option.some.inj ((hc' j hj).symm.trans (hc j hj))⟩
/-- While an honest signer has not sent round 2, the online attempt is not opened. -/
theorem opened_none {j : Fin N} (hj : j ∈ r.S \ C) (he : r.e2 j = none) {t : Online.AttemptRec} (ho : o.att = some t) :
    t.opened = none := by
  rcases e : t.opened with _ | w
  · rfl
  · obtain ⟨z, -, -, -, -, -, -, h7⟩ := h.of_att_some ho
    obtain ⟨e', hc, -⟩ := h7 w e
    simpa [he] using (hc j hj).2
/-- While an honest signer has not taken round 3, no closed round 3 is kept for the nonce. -/
theorem no_fin {j : Fin N} (hj : j ∈ r.S \ C) (hv : r.v3 j = none) : ∀ f ∈ fins, f.d3.1 ≠ n := fun f hf e => by
  obtain ⟨_, _, _, _, hc, -⟩ := h.fin_iff.1 ⟨f, hf, e⟩
  simpa [hv] using (hc j hj).2.2
/-- The invariant reads only the closed rounds of its own nonce. -/
theorem congr {fins' : List (Closed L N)} (e : ∀ f, f.d3.1 = n → (f ∈ fins' ↔ f ∈ fins)) :
    NonceInv H L T a s C held n r o fins' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, Iff.trans ?_ h8, fun f hf hn => h9 f ((e f hn).1 hf) hn⟩
  exact ⟨fun ⟨f, hf, hn⟩ => ⟨f, (e f hn).1 hf, hn⟩, fun ⟨f, hf, hn⟩ => ⟨f, (e f hn).2 hf, hn⟩⟩
end NonceInv

/-- The invariant of a nonce with no online attempt and no closed round 3. -/
theorem NonceInv.mk_none {n : ℕ} {r : SimNonce L N} {o : GNonce} {fins : List (Closed L N)} (hd : o.d = r.d)
    (hT : #r.S = T) (hP : (r.S \ C).Nonempty) (h1 : ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C)
    (h2 : ∀ j, r.e2 j ≠ none → r.msg1 j ≠ none) (h3 : ∀ j, r.v3 j ≠ none → r.e2 j ≠ none) (ho : o.att = none)
    (ha : o.hid = none ∧ r.w1 = none ∧ r.opened = none ∧ ∀ msg, ¬ Closed1 L C r msg) (hf : ∀ f ∈ fins, f.d3.1 ≠ n) :
    NonceInv H L T a s C held n r o fins := by
  refine ⟨hd, hT, hP, h1, h2, h3, by rw [ho]; exact ha, ⟨fun ⟨f, hm, e⟩ => absurd e (hf f hm), ?_⟩,
    fun f hm e => absurd e (hf f hm)⟩
  rintro ⟨msg, e, psi, psi', hc, -⟩
  exact absurd (fun i hi => (hc i hi).1) (ha.2.2.2 msg)

/-- The invariant of a nonce with an online attempt, some honest signer of which has not taken round 3. -/
theorem NonceInv.mk_some {n : ℕ} {r : SimNonce L N} {o : GNonce} {fins : List (Closed L N)} (hd : o.d = r.d)
    (hT : #r.S = T) (hP : (r.S \ C).Nonempty) (h1 : ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C)
    (h2 : ∀ j, r.e2 j ≠ none → r.msg1 j ≠ none) (h3 : ∀ j, r.v3 j ≠ none → r.e2 j ≠ none) {t : Online.AttemptRec}
    (ho : o.att = some t) {z : Hidden} (hz : o.hid = some z) (hc : Closed1 L C r t.msg)
    (hmu : t.mu = muOf H (PK.of a (image a.2 s)) t.msg) (hs : (t.shown, t.sig) = outcome H a s r.d t.mu z)
    (hw : r.w1 = some t.shown.1.1) (h0 : t.opened = none → r.opened = none ∧ ∀ e, ¬ Closed2 L C r t.msg e)
    (h0' : ∀ w, t.opened = some w →
      ∃ e, Closed2 L C r t.msg e ∧ w = highOfPacked r.d e ∧ r.opened = some (openAt H a s r.d t z e))
    {j : Fin N} (hj : j ∈ r.S \ C) (hv : r.v3 j = none) (hf : ∀ f ∈ fins, f.d3.1 ≠ n) :
    NonceInv H L T a s C held n r o fins := by
  refine ⟨hd, hT, hP, h1, h2, h3, ?_, ⟨fun ⟨f, hm, e⟩ => absurd e (hf f hm), ?_⟩, fun f hm e => absurd e (hf f hm)⟩
  · rw [ho]
    refine ⟨z, hz, hc, hmu, hs, hw, ?_⟩
    rcases e : t.opened with _ | w
    exacts [h0 e, h0' w e]
  · rintro ⟨msg, e, psi, psi', hc, -⟩
    simpa [hv] using (hc j hj).2.2

/-! ## The whole state -/

namespace MidInv
variable {u : MidSt L N} (h : MidInv H L T a s C held u)
include h
theorem len : u.1.2.nonces.length = u.1.1.nonces.length := h.1
theorem nodup : (u.2.map fun f => f.d3.1).Nodup := h.2.2.1
theorem bound : ∀ f ∈ u.2, f.d3.1 < u.1.1.nonces.length := h.2.2.2.1
theorem log : ∀ m, m ∈ u.1.2.log ↔ ∃ o ∈ u.1.2.nonces, ∃ t, o.att = some t ∧ t.msg = m := h.2.2.2.2.1
theorem finite : {k | u.1.1.table k ≠ none}.Finite := h.2.2.2.2.2.1
theorem opens : ∀ f ∈ u.2, f.shut = false → ∀ i ∈ f.honest, u.1.1.table (f.d3, i, f.v i) = some (f.G i) := h.2.2.2.2.2.2
/-- Each nonce has its online record, and the two keep the invariant of one nonce. -/
theorem nonce {n : ℕ} {r : SimNonce L N} (hr : u.1.1.nonces[n]? = some r) :
    ∃ o, u.1.2.nonces[n]? = some o ∧ NonceInv H L T a s C held n r o u.2 := by
  have hn : n < u.1.2.nonces.length := h.len ▸ (List.getElem?_eq_some_iff.1 hr).1
  refine ⟨u.1.2.nonces[n], List.getElem?_eq_getElem hn, ?_⟩
  simpa [List.getElem?_eq_getElem hn] using h.2.1 n r hr
/-- A nonce has at most one closed round 3. -/
theorem fin_unique {f f' : Closed L N} (hf : f ∈ u.2) (hf' : f' ∈ u.2) (e : f.d3.1 = f'.d3.1) : f = f' :=
  List.inj_on_of_nodup_map h.nodup hf hf' e
/-- **The log lists the signed messages**: those on which round 1 of some nonce has closed. -/
theorem mem_log_iff (m : Bytes) : m ∈ u.1.2.log ↔ ∃ r ∈ u.1.1.nonces, Closed1 L C r m := by
  rw [h.log]
  constructor
  · rintro ⟨o, ho, t, ht, rfl⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ho
    have hl : n < u.1.1.nonces.length := h.len ▸ (List.getElem?_eq_some_iff.1 hn).1
    obtain ⟨o', ho', hi⟩ := h.nonce (List.getElem?_eq_getElem hl)
    obtain rfl := Option.some.inj (hn.symm.trans ho')
    obtain ⟨-, -, hc, -⟩ := hi.of_att_some ht
    exact ⟨_, List.getElem_mem hl, hc⟩
  · rintro ⟨r, hr, hc⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨o, ho, hi⟩ := h.nonce hn
    exact ⟨o, List.mem_of_getElem? ho, hi.att_of_closed1 hc⟩

/-- A step that changes the records of nonce `n` alone. -/
theorem set {u' : MidSt L N} {n : ℕ} {r r' : SimNonce L N} {o' : GNonce} (hr : u.1.1.nonces[n]? = some r)
    (e1 : u'.1.1.nonces = u.1.1.nonces.set n r') (e2 : u'.1.2.nonces = u.1.2.nonces.set n o')
    (hn : NonceInv H L T a s C held n r' o' u'.2) (hf : ∀ f, f.d3.1 ≠ n → (f ∈ u'.2 ↔ f ∈ u.2))
    (nodup : (u'.2.map fun f => f.d3.1).Nodup) (bound : ∀ f ∈ u'.2, f.d3.1 < u.1.1.nonces.length)
    (log : ∀ m, m ∈ u'.1.2.log ↔ ∃ o ∈ u'.1.2.nonces, ∃ t, o.att = some t ∧ t.msg = m)
    (finite : {k | u'.1.1.table k ≠ none}.Finite)
    (opens : ∀ f ∈ u'.2, f.shut = false → ∀ i ∈ f.honest, u'.1.1.table (f.d3, i, f.v i) = some (f.G i)) :
    MidInv H L T a s C held u' := by
  obtain ⟨o, ho, -⟩ := h.nonce hr
  refine ⟨by rw [e1, e2, List.length_set, List.length_set, h.len], fun m r₁ hm => ?_, nodup,
    by rw [e1, List.length_set]; exact bound, log, finite, opens⟩
  rw [e1] at hm
  rw [e2]
  by_cases e : m = n
  · subst e
    rw [getElem?_set_at hr] at hm
    obtain rfl := Option.some.inj hm
    rw [getElem?_set_at ho]; exact hn
  · rw [List.getElem?_set_ne (Ne.symm e)] at hm ⊢
    exact (h.2.1 m r₁ hm).congr fun f hf' => hf f (hf' ▸ e)

/-- A step that changes the simulator's record of nonce `n` alone. -/
theorem setSim {n : ℕ} {r r' : SimNonce L N} {o : GNonce} (hr : u.1.1.nonces[n]? = some r)
    (ho : u.1.2.nonces[n]? = some o) (hn : NonceInv H L T a s C held n r' o u.2) :
    MidInv H L T a s C held (u.setSim n r') :=
  h.set hr rfl (set_self_of_getElem? ho).symm hn (fun _ _ => Iff.rfl) h.nodup h.bound h.log h.finite h.opens
end MidInv
end Facts

section Keep
variable {H : Bytes → Out} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {K : Fin N → Fin L.ℓ → L.F} {held : Fin N → KeyShare L N} {u : MidSt L N}

theorem midInv_empty : MidInv H L T a s C held (MidSt.empty L) :=
  ⟨rfl, fun _ _ h => by simp [MidSt.empty] at h, List.nodup_nil, fun _ h => by simp [MidSt.empty] at h,
    fun _ => by simp [MidSt.empty, GState.empty], by simp [MidSt.empty], fun _ h => by simp [MidSt.empty] at h⟩

/-! ## The hand-off -/

theorem MidInv.handoff (h : MidInv H L T a s C held u) (hC : #C < T) (d : Vec 6 Fq) {S : Finset (Fin N)} (hS : #S = T)
    (named : Fin N → Share L N) (coord : Share L N) : MidInv H L T a s C held (afterHandoff L u d S named coord) := by
  have hP : (S \ C).Nonempty := by
    rw [sdiff_nonempty]; intro e; have := card_le_card e; omega
  refine ⟨by simp [afterHandoff, h.len], fun n r hr => ?_, h.nodup,
    fun f hf => by simpa [afterHandoff] using (h.bound f hf).le, fun m => ?_, h.finite, h.opens⟩
  · simp only [afterHandoff] at hr ⊢
    by_cases hn : n < u.1.1.nonces.length
    · rw [List.getElem?_append_left hn] at hr
      rw [List.getElem?_append_left (h.len ▸ hn)]
      exact h.2.1 n r hr
    · have e : n = u.1.1.nonces.length := by
        have := (List.getElem?_eq_some_iff.1 hr).1
        simp at this; omega
      subst e
      rw [List.getElem?_concat_length] at hr
      obtain rfl := Option.some.inj hr
      rw [← h.len, List.getElem?_concat_length, h.len]
      refine NonceInv.mk_none rfl hS hP (fun _ e => absurd rfl e) (fun _ e => absurd rfl e) (fun _ e => absurd rfl e) rfl
        ⟨rfl, rfl, rfl, fun msg hc => ?_⟩ fun f hf => (h.bound f hf).ne
      obtain ⟨j, hj⟩ := hP
      exact absurd (hc j hj) (by simp [SimNonce.fresh])
  · simp only [afterHandoff, h.log, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨o, ho, e⟩ => ⟨o, Or.inl ho, e⟩, fun ⟨o, ho, t, ht, e⟩ => ho.elim (fun ho => ⟨o, ho, t, ht, e⟩)
      fun ho => by subst ho; simp at ht⟩

/-! ## Round 1 -/

section Round1
variable {n : ℕ} {r : SimNonce L N} {o : GNonce} {j : Fin N} {msg : Bytes}

theorem NonceInv.sent1_msg {fins : List (Closed L N)} (hi : NonceInv H L T a s C held n r o fins) (hj : j ∈ r.S \ C) :
    ∀ i, update r.msg1 j (some msg) i ≠ none → i ∈ r.S \ C := fun i e => by
  by_cases hij : i = j
  · exact hij ▸ hj
  · exact hi.2.2.2.1 i (by rwa [update_of_ne hij] at e)
theorem NonceInv.sent1_e2 {fins : List (Closed L N)} (hi : NonceInv H L T a s C held n r o fins) :
    ∀ i, r.e2 i ≠ none → update r.msg1 j (some msg) i ≠ none := fun i e => by
  by_cases hij : i = j
  · subst hij; simp
  · rw [update_of_ne hij]; exact hi.2.2.2.2.1 i e

theorem MidInv.open1 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r)
    (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) (out : Fin 308 → Fq) :
    MidInv H L T a s C held (u.setSim n (r.sent1At j msg out r.w1)) := by
  obtain ⟨o, ho, hi⟩ := h.nonce hr
  have hj : j ∈ r.S \ C := mem_sdiff.2 ⟨g.1, g.2.1⟩
  have ha := hi.att_none hj g.2.2
  obtain ⟨h1, h2, h3, -⟩ := hi.of_att_none ha
  refine h.setSim hr ho (NonceInv.mk_none hi.d_eq hi.card hi.nonempty (hi.sent1_msg hj) hi.sent1_e2 hi.2.2.2.2.2.1 ha
    ⟨h1, h2, h3, fun m hm => hc fun i hi' => ?_⟩ (hi.no_fin hj (hi.v3_none (hi.e2_none g.2.2))))
  have e1 : some msg = some m := by simpa [SimNonce.sent1At] using hm j hj
  have e2 := hm i (mem_of_mem_erase hi')
  rw [e1]
  simpa [SimNonce.sent1At, update_of_ne (ne_of_mem_erase hi')] using e2

/-- When the message of signer `j` closes round 1, the nonce has no online attempt yet. -/
theorem MidInv.online_of_round1 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r)
    (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) : u.1.2.nonces[n]? = some ⟨r.d, none, none⟩ := by
  obtain ⟨⟨d, t, z⟩, ho, hi⟩ := h.nonce hr
  have ha := hi.att_none (mem_sdiff.2 ⟨g.1, g.2.1⟩) g.2.2
  obtain rfl : d = r.d := hi.d_eq
  obtain rfl : t = none := ha
  obtain rfl : z = none := (hi.of_att_none rfl).1
  exact ho

theorem attemptRec_mu (count : ℕ) (d : Vec 6 Fq) (msg : Bytes) (z : Hidden) :
    (attemptRec H a s count d msg z).mu = muOf H (PK.of a (image a.2 s)) (attemptRec H a s count d msg z).msg := by
  simp only [attemptRec]
theorem attemptRec_outcome (count : ℕ) (d : Vec 6 Fq) (msg : Bytes) (z : Hidden) :
    ((attemptRec H a s count d msg z).shown, (attemptRec H a s count d msg z).sig) =
      outcome H a s d (attemptRec H a s count d msg z).mu z := by
  simp only [attemptRec]

theorem MidInv.close1 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r)
    (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg) (z : Hidden) :
    MidInv H L T a s C held (afterClose1 H L a s C u n r j msg z) := by
  have ho := h.online_of_round1 hr g
  obtain ⟨o, ho', hi⟩ := h.nonce hr
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  have hj : j ∈ r.S \ C := mem_sdiff.2 ⟨g.1, g.2.1⟩
  have he := hi.e2_none g.2.2
  refine h.set hr rfl rfl (NonceInv.mk_some rfl hi.card hi.nonempty (hi.sent1_msg hj) hi.sent1_e2 hi.2.2.2.2.2.1 rfl rfl
    (fun i hi' => ?_) (attemptRec_mu _ _ _ _) (attemptRec_outcome _ _ _ _) rfl
    (fun _ => ⟨(hi.of_att_none rfl).2.2.1, fun e hc' => ?_⟩) (fun w e => ?_) hj
    (hi.v3_none he) (hi.no_fin hj (hi.v3_none he))) (fun _ _ => Iff.rfl) h.nodup h.bound (fun m => ?_) h.finite h.opens
  · by_cases hij : i = j
    · subst hij; exact update_self ..
    · exact (update_of_ne hij _ _).trans (hc i (mem_erase.2 ⟨hij, hi'⟩))
  · have : r.e2 j = some e := (hc' j hj).2
    simp [he] at this
  · simp [attemptRec] at e
  · show m ∈ msg :: u.1.2.log ↔ ∃ o ∈ u.1.2.nonces.set n _, _
    rw [List.mem_cons, h.log, exists_mem_set ho, exists_mem_at ho]
    refine ⟨fun hm => hm.elim (fun e => Or.inl ⟨_, rfl, e.symm⟩) fun hm => hm.elim (fun ⟨t, ht, _⟩ => by simp at ht) Or.inr,
      fun hm => hm.elim (fun ⟨t, ht, e⟩ => Or.inl ?_) fun hm => Or.inr (Or.inr hm)⟩
    obtain rfl := Option.some.inj ht
    exact e.symm
end Round1

/-! ## Round 2 -/

section Round2
variable {n : ℕ} {r : SimNonce L N} {o : GNonce} {j : Fin N} {msg : Bytes} {e : Fin 308 → Fq}

theorem NonceInv.sent2_e2 {fins : List (Closed L N)} (hi : NonceInv H L T a s C held n r o fins)
    (hm : r.msg1 j = some msg) : ∀ i, update r.e2 j (some e) i ≠ none → r.msg1 i ≠ none := fun i e' => by
  by_cases hij : i = j
  · subst hij; simp [hm]
  · exact hi.2.2.2.2.1 i (by rwa [update_of_ne hij] at e')
theorem NonceInv.sent2_v3 {fins : List (Closed L N)} (hi : NonceInv H L T a s C held n r o fins) :
    ∀ i, r.v3 i ≠ none → update r.e2 j (some e) i ≠ none := fun i e' => by
  by_cases hij : i = j
  · subst hij; simp
  · rw [update_of_ne hij]; exact hi.2.2.2.2.2.1 i e'

theorem MidInv.open2 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg)
    (g : r.e2 j = none) (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e)
    (out : Vec 5 Fq × Vec 6 Fq) : MidInv H L T a s C held (u.setSim n (r.sent2At j e out r.opened)) := by
  obtain ⟨o, ho, hi⟩ := h.nonce hr
  have hj := hi.honest hm
  have hf := hi.no_fin hj (hi.v3_none g)
  refine h.setSim hr ho ?_
  rcases ha : o.att with _ | t
  · exact NonceInv.mk_none hi.d_eq hi.card hi.nonempty hi.2.2.2.1 (hi.sent2_e2 hm) hi.sent2_v3 ha (hi.of_att_none ha) hf
  · obtain ⟨z, h1, h2, h3, h4, h5, h6, -⟩ := hi.of_att_some ha
    have ht := hi.opened_none hj g ha
    refine NonceInv.mk_some hi.d_eq hi.card hi.nonempty hi.2.2.2.1 (hi.sent2_e2 hm) hi.sent2_v3 ha h1 h2 h3 h4 h5
      (fun _ => ⟨(h6 ht).1, fun e' hc' => hc fun i hi' => ?_⟩) (fun w e' => by simp [ht] at e') hj (hi.v3_none g) hf
    have e1 : some msg = some t.msg := hm.symm.trans (h2 j hj)
    have e2 : some e = some e' := by simpa [SimNonce.sent2At] using (hc' j hj).2
    have e3 := hc' i (mem_of_mem_erase hi')
    rw [e1, e2]
    simpa [SimNonce.sent2At, update_of_ne (ne_of_mem_erase hi')] using e3

/-- When the message of signer `j` closes round 2, the nonce has an online attempt on its message that is not opened. -/
theorem MidInv.online_of_close2 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r)
    (hm : r.msg1 j = some msg) (g : r.e2 j = none)
    (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e) :
    ∃ t z, u.1.2.nonces[n]? = some ⟨r.d, some t, some z⟩ ∧ t.opened = none ∧ t.msg = msg ∧
      t.mu = muOf H (PK.of a (image a.2 s)) msg ∧ (t.shown, t.sig) = outcome H a s r.d t.mu z ∧
      r.w1 = some t.shown.1.1 := by
  obtain ⟨⟨d, t, z⟩, ho, hi⟩ := h.nonce hr
  have hc1 : Closed1 L C r msg := fun i hi' => by
    by_cases hij : i = j
    · exact hij ▸ hm
    · exact (hc i (mem_erase.2 ⟨hij, hi'⟩)).1
  obtain ⟨t', ht, rfl⟩ := hi.att_of_closed1 hc1
  obtain ⟨z', h1, -, h3, h4, h5, -⟩ := hi.of_att_some ht
  obtain rfl : d = r.d := hi.d_eq
  obtain rfl : t = some t' := ht
  obtain rfl : z = some z' := h1
  exact ⟨t', z', ho, hi.opened_none (hi.honest hm) g rfl, rfl, h3, h4, h5⟩

theorem MidInv.close2 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg)
    (g : r.e2 j = none) (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e) {t : Online.AttemptRec}
    {z : Hidden} (ho : u.1.2.nonces[n]? = some ⟨r.d, some t, some z⟩) :
    MidInv H L T a s C held (afterClose2 H L a s C held u n r j msg e r.d t (some z)) := by
  obtain ⟨o, ho', hi⟩ := h.nonce hr
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  have hj := hi.honest hm
  obtain ⟨z', h1, h2, h3, h4, h5, -⟩ := hi.of_att_some rfl
  obtain rfl : z = z' := Option.some.inj h1
  have e1 : some msg = some t.msg := hm.symm.trans (h2 j hj)
  refine h.set hr rfl rfl (NonceInv.mk_some rfl hi.card hi.nonempty hi.2.2.2.1 (hi.sent2_e2 hm) hi.sent2_v3 rfl rfl
    h2 h3 h4 h5 (fun e' => by simp at e') (fun w hw => ⟨e, fun i hi' => ⟨h2 i hi', ?_⟩, (Option.some.inj hw).symm, ?_⟩) hj
    (hi.v3_none g) (hi.no_fin hj (hi.v3_none g))) (fun _ _ => Iff.rfl) h.nodup h.bound (fun m => ?_) h.finite h.opens
  · by_cases hij : i = j
    · subst hij; exact update_self ..
    · exact (update_of_ne hij _ _).trans (hc i (mem_erase.2 ⟨hij, hi'⟩)).2
  · exact congrArg some (revealOut_eq H a s h4 e)
  · show m ∈ u.1.2.log ↔ ∃ o ∈ u.1.2.nonces.set n _, _
    rw [h.log, exists_mem_set ho, exists_mem_at ho]
    refine or_congr ⟨fun ⟨t', ht, e'⟩ => ⟨_, rfl, ?_⟩, fun ⟨t', ht, e'⟩ => ⟨_, rfl, ?_⟩⟩ Iff.rfl
    · obtain rfl := Option.some.inj ht; exact e'
    · obtain rfl := Option.some.inj ht; exact e'
end Round2
end Keep

/-! ## Round 3 -/

section Round3
variable {H : Bytes → Out} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {K : Fin N → Fin L.ℓ → L.F} {held : Fin N → KeyShare L N} {u : MidSt L N}
  {n : ℕ} {r : SimNonce L N} {j : Fin N} {msg : Bytes} {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq}

/-- The record of a nonce after signer `j` takes round 3 on the replies `ψ*` and `ψ'*`, with what has been sent in it. -/
def SimNonce.took3 (r : SimNonce L N) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (sent : Fin N → Third L N) :
    SimNonce L N := { r with v3 := update r.v3 j (some (psi, psi')), sent3 := sent }

theorem NonceInv.took3 {o : GNonce} {fins fins' : List (Closed L N)} (hi : NonceInv H L T a s C held n r o fins)
    (he : r.e2 j = some e) (sent : Fin N → Third L N)
    (h1 : (∃ f ∈ fins', f.d3.1 = n) ↔ ∃ msg e p p', Closed3 H L a s C (r.took3 j psi psi' sent) msg e p p')
    (h2 : ∀ f ∈ fins', f.d3.1 = n → FinFits H L a s C held n (r.took3 j psi psi' sent) f) :
    NonceInv H L T a s C held n (r.took3 j psi psi' sent) o fins' := by
  refine ⟨hi.d_eq, hi.card, hi.nonempty, hi.2.2.2.1, hi.2.2.2.2.1, fun i e' => ?_, hi.2.2.2.2.2.2.1, h1, h2⟩
  by_cases hij : i = j
  · subst hij; show r.e2 i ≠ none; simp [he]
  · exact hi.2.2.2.2.2.1 i (by simpa [SimNonce.took3, update_of_ne hij] using e')

/-- A message of round 3 that does not close it. -/
theorem MidInv.open3 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg)
    (he : r.e2 j = some e) (hv : r.v3 j = none) (sent : Fin N → Third L N)
    (hc : ¬ Closed3 H L a s C (r.took3 j psi psi' sent) msg e psi psi') :
    MidInv H L T a s C held (u.setSim n (r.took3 j psi psi' sent)) := by
  obtain ⟨o, ho, hi⟩ := h.nonce hr
  have hj := hi.honest hm
  have hf := hi.no_fin hj hv
  refine h.setSim hr ho (hi.took3 he sent ⟨fun ⟨f, hm', e'⟩ => absurd e' (hf f hm'), ?_⟩
    fun f hm' e' => absurd e' (hf f hm'))
  rintro ⟨m, e', p, p', hc'⟩
  obtain ⟨h1, h2, h3⟩ := hc'.1 j hj
  obtain rfl : msg = m := Option.some.inj (hm.symm.trans h1)
  obtain rfl : e = e' := Option.some.inj (he.symm.trans h2)
  obtain ⟨rfl, rfl⟩ : psi = p ∧ psi' = p' := by simpa [SimNonce.took3] using h3
  exact absurd hc' hc

/-- The message that closes round 3, with its closed round `f` and the new table of `G`. -/
theorem MidInv.shut3 (h : MidInv H L T a s C held u) (hr : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg)
    (he : r.e2 j = some e) (hv : r.v3 j = none) (sent : Fin N → Third L N) {f : Closed L N}
    (hf : FinFits H L a s C held n (r.took3 j psi psi' sent) f) {tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
    (ht : ∀ k, k.1.1 ≠ n → tbl k = u.1.1.table k) (finite : {k | tbl k ≠ none}.Finite)
    (opens : f.shut = false → ∀ i ∈ f.honest, tbl (f.d3, i, f.v i) = some (f.G i)) :
    MidInv H L T a s C held ((⟨u.1.1.nonces.set n (r.took3 j psi psi' sent), tbl⟩, u.1.2), u.2 ++ [f]) := by
  obtain ⟨o, ho, hi⟩ := h.nonce hr
  have hno := hi.no_fin (hi.honest hm) hv
  have hn : f.d3.1 = n := by obtain ⟨_, _, _, _, e', -⟩ := hf; rw [e']
  have mem : ∀ f', f' ∈ u.2 ++ [f] ↔ f' ∈ u.2 ∨ f' = f := fun f' => by simp
  refine h.set hr rfl (set_self_of_getElem? ho).symm (hi.took3 he sent ⟨fun _ => ?_, fun _ => ⟨f, (mem f).2 (Or.inr rfl), hn⟩⟩
    fun f' hf' e' => ?_) (fun f' e' => ?_) ?_ (fun f' hf' => ?_) h.log finite fun f' hf' hs i hi' => ?_
  · obtain ⟨m, e', p, p', -, hc, -⟩ := hf
    exact ⟨m, e', p, p', hc⟩
  · rcases (mem f').1 hf' with h' | rfl
    exacts [absurd e' (hno f' h'), hf]
  · exact (mem f').trans ⟨fun h' => h'.elim id fun h' => absurd (h' ▸ hn) e', Or.inl⟩
  · show ((u.2 ++ [f]).map fun f => f.d3.1).Nodup
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨h.nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton.1 hy, hn]
    exact hno f' hf'
  · rcases (mem f').1 hf' with h' | rfl
    exacts [h.bound f' h', hn ▸ (List.getElem?_eq_some_iff.1 hr).1]
  · rcases (mem f').1 hf' with h' | rfl
    · exact (ht _ (hno f' h')).trans (h.opens f' h' hs i hi')
    · exact opens hs i hi'

theorem MidInv.finish3With (h : MidInv H L T a s C held u) (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq)
    (psi' : Vec 6 Fq) (z : Draws3 L N) : MidInv H L T a s C held (finish3With H L a s C K held gfun n j psi psi' u z).2 := by
  unfold Layer.finish3With
  split
  swap; · exact h
  rename_i r hr
  split
  swap; · exact h
  rename_i msg e hm he
  split
  swap; · exact h
  rename_i hv
  unfold step3
  dsimp only
  split
  swap
  · rename_i hp
    exact h.open3 hr hm he hv r.sent3 fun hc => hp hc.2
  rename_i hp
  unfold send3
  split
  swap
  · rename_i hc
    show MidInv H L T a s C held (_, u.2 ++ [])
    rw [List.append_nil]
    exact h.open3 hr hm he hv _ fun hc' => hc fun i hi => hc'.1 i (mem_of_mem_erase hi)
  rename_i hc
  have hc3 : ∀ sent, Closed3 H L a s C (r.took3 j psi psi' sent) msg e psi psi' := fun sent => ⟨fun i hi => by
    by_cases hij : i = j
    · subst hij; exact ⟨hm, he, update_self ..⟩
    · exact hc i (mem_erase.2 ⟨hij, hi⟩), hp⟩
  unfold close3
  dsimp only
  split
  · rename_i hV
    refine h.shut3 hr hm he hv _ ⟨msg, e, psi, psi', rfl, hc3 _, rfl, rfl, ?_, fun e' => by simp at e'⟩
      (fun k hk => if_neg fun e' => hk (by rw [e'.1])) ?_ fun _ i hi => if_pos ⟨rfl, hi, rfl⟩
    · exact ⟨fun e' => by simp at e', fun e' => absurd hV e'⟩
    · refine (h.finite.union (Set.finite_range fun i => ((n, msg, e, psi, psi'), i, z.1 i))).subset fun k hk => ?_
      by_cases e' : k.1 = (n, msg, e, psi, psi') ∧ k.2.1 ∈ r.S \ C ∧ k.2.2 = z.1 k.2.1
      · exact Or.inr ⟨k.2.1, Prod.ext e'.1.symm (Prod.ext rfl e'.2.2.symm)⟩
      · exact Or.inl fun e'' => hk ((if_neg e').trans e'')
  · rename_i hV
    exact h.shut3 hr hm he hv _ ⟨msg, e, psi, psi', rfl, hc3 _, rfl, rfl, ⟨fun _ => hV, fun _ => rfl⟩, fun _ => rfl⟩
      (fun _ _ => rfl) h.finite fun e' => by simp at e'
end Round3

/-! ## Calls of `G`, and every step -/

section Step
variable {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair}
  {C : Finset (Fin N)} {K : Fin N → Fin L.ℓ → L.F} {held : Fin N → KeyShare L N} {u : MidSt L N}

/-- A value of `G` written at a point that is not the seed of an open lock. -/
theorem MidInv.write (h : MidInv H L T a s C held u) {k : D3 × Fin N × L.F} (v : Fin 640 → Fq)
    (hk : ∀ f ∈ u.2, f.shut = false → ∀ i ∈ f.honest, (f.d3, i, f.v i) ≠ k) :
    MidInv H L T a s C held (({ u.1.1 with table := update u.1.1.table k (some v) }, u.1.2), u.2) := by
  refine ⟨h.1, h.2.1, h.nodup, h.bound, h.log, (h.finite.insert k).subset fun k' hk' => ?_, fun f hf hs i hi => ?_⟩
  · by_cases e : k' = k
    · exact Or.inl e
    · exact Or.inr (by simpa [update_of_ne e] using hk')
  · exact (update_of_ne (hk f hf hs i hi) _ _).trans (h.opens f hf hs i hi)

theorem MidInv.finishO (h : MidInv H L T a s C held u) (mode : Option (Fin N → Fin L.ℓ → L.F)) (d : D3) (j : Fin N)
    (g : L.F) (v : Fin 640 → Fq) : MidInv H L T a s C held (finishO L mode d j g u v).2 := by
  unfold Layer.finishO
  split
  · rename_i w hw
    refine h.write w fun f hf hs i _ e => ?_
    rcases mode with _ | K'
    · simp [hitAt] at hw
    simp only [hitAt, Option.map_eq_some_iff] at hw
    obtain ⟨f', hf', -⟩ := hw
    have hp := List.find?_some hf'
    simp only [decide_eq_true_eq] at hp
    obtain rfl := h.fin_unique hf (List.mem_of_find?_eq_some hf') (by rw [hp.2.1, ← (Prod.mk.inj e).1])
    simp [hp.1] at hs
  · split
    · exact h
    · rename_i hw
      refine h.write v fun f hf hs i hi e => ?_
      have := h.opens f hf hs i hi
      rw [e, hw] at this
      simp at this

/-- **Every step of the middle host keeps its invariant**, in either mode. -/
theorem midInv_step (hC : #C < T) (mode : Option (Fin N → Fin L.ℓ → L.F)) (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N)
    (h : MidInv H L T a s C held u) :
    ∀ r ∈ (law (midParties H expandA L T a s C K held mode x u)).support, MidInv H L T a s C held r.2 := by
  rcases x with y | x
  · exact y.elim
  have stay : ∀ {X : Type} {b : X} {u' : MidSt L N}, MidInv H L T a s C held u' →
      ∀ r ∈ (PMF.pure (b, u')).support, MidInv H L T a s C held r.2 := fun h' r hr => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hr; rwa [hr]
  have drawn : ∀ {X Z : Type} {p : PMF Z} {f : Z → X × MidSt L N}, (∀ z, MidInv H L T a s C held (f z).2) →
      ∀ r ∈ (p.map f).support, MidInv H L T a s C held r.2 := fun h' r hr => by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h' z
  cases x with
  | handoff d S named coord =>
    rw [midParties]
    by_cases hS : #S = T
    · rw [law_handoff H expandA L T a s C K held d S named coord u hS]; exact stay (h.handoff hC d hS named coord)
    · rw [law_handoff_refused H expandA L T a s C K held d S named coord u hS]; exact stay h
  | round1 n j msg =>
    rw [midParties]
    rcases hr : u.1.1.nonces[n]? with _ | r
    · rw [law_round1_none H expandA L T a s C K held n j msg u hr]; exact stay h
    by_cases g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none
    swap
    · rw [law_round1_refused H expandA L T a s C K held n j msg u hr g]; exact stay h
    by_cases hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg
    · rw [law_round1_close H expandA L T a s C K held n j msg u hr g hc (h.online_of_round1 hr g)]
      exact drawn fun z => h.close1 hr g hc z
    · rw [law_round1_open H expandA L T a s C K held n j msg u hr g hc]
      exact drawn fun out => h.open1 hr g hc out
  | round2 n j e =>
    rw [midParties]
    rcases hr : u.1.1.nonces[n]? with _ | r
    · rw [law_round2_none H expandA L T a s C K held n j e u hr]; exact stay h
    rcases hm : r.msg1 j with _ | msg
    · rw [law_round2_early H expandA L T a s C K held n j e u hr hm]; exact stay h
    by_cases g : r.e2 j = none
    swap
    · rw [law_round2_again H expandA L T a s C K held n j e u hr hm g]; exact stay h
    by_cases hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e
    · obtain ⟨t, z, ho, ht, -⟩ := h.online_of_close2 hr hm g hc
      rw [law_round2_close H expandA L T a s C K held n j e u hr hm g hc ho ht]
      exact stay (h.close2 hr hm g hc ho)
    · rw [law_round2_open H expandA L T a s C K held n j e u hr hm g hc]
      exact drawn fun out => h.open2 hr hm g hc out
  | round3 n j psi psi' =>
    rw [midParties, law_midRound3]
    exact drawn fun z => h.finish3With _ n j psi psi' z
  | oracle d j g =>
    rw [midParties, law_midOracle]
    exact drawn fun v => h.finishO mode d j g v

/-- **The invariant holds at the end of every run** of the middle host from a state that keeps it. -/
theorem midInv_run (hC : #C < T) (mode : Option (Fin N → Fin L.ℓ → L.F)) {α : Type}
    (p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) α) {u : MidSt L N}
    (h : MidInv H L T a s C held u) :
    ∀ r ∈ (lawWith (fun x u => law (midParties H expandA L T a s C K held mode x u)) p u).support,
      MidInv H L T a s C held r.2 :=
  lawWith_inv (fun x u hu => midInv_step hC mode x u hu) p h
end Step

end GyreHelped.Layer
