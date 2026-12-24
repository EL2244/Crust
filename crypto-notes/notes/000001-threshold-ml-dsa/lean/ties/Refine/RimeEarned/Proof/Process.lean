import Refine.RimeEarned.Proof.Process.Find
import Refine.RimeEarned.Proof.Process.Check
/-! # The calls of process.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
namespace Proc
open Basics
theorem three_parts {α : Type} (z : α) (a b c : List α) {n i j : ℕ} (hi : i = a.length) (hj : j = i + b.length) (hn : n = j + c.length) :
    (((List.replicate n z).setSlice! 0 a).setSlice! i b).setSlice! j c = a ++ b ++ c := by
  subst hi hj hn
  rw [two_parts z a b _ (by omega), setSlice_fit _ _ _ (by simp; omega), List.take_left' (by simp), List.drop_of_length_le (by simp; omega),
    List.append_nil]
theorem seat_at_spec (h : IsProcess y p) {gid k} (a : Usize) (ha : At y p gid a.val k) :
    process.Process.seat_at y a ⦃ r => bytes r.val = p.seat k ⦄ := by
  have := ha.lt'
  have eN : process.NAMES.val = 64 := by unfold process.NAMES; rfl
  unfold process.Process.seat_at
  simp only [lift, bind_tc_ok]
  step as ⟨s, back, e1, e2, e3⟩
  step as ⟨s2, e4⟩
  step as ⟨i, hi⟩
  step as ⟨s3, back1, e5, e6, e7⟩
  step as ⟨u, hu⟩
  step as ⟨s5, e8⟩
  step as ⟨i1, hi1⟩
  step as ⟨s6, back2, e9, e10, e11⟩
  step as ⟨u', hu'⟩
  step as ⟨s8, e12⟩
  rw [Process.seat, ← h.names, ← ha.held.date, ← ha.held.signer.party.1, ← u64_to_le, ← u16_to_le, ← bytes_append, ← bytes_append,
    e11, e7, e3, e12, e8, e4, hi1, eN, hu, hu']
  exact congrArg bytes (by simpa using three_parts 0#u8 _ _ _ (n := 74) (i := 64) (j := 72) (by simp) (by simp) (by simp))
theorem keep_spec {accounts credit u k} (h : IsHeld accounts credit u k) (set : U64) {z f} (e : k.a.form set.val = some f)
    (hz : IsFormed k.a.g.ρ z f) {m : U64} (hm : m.bv = checkOf set.bv (wordsOf u.s.g.gid z)) : process.Held.keep u set z m ⦃ (IsHeld accounts credit · k) ⦄ := by
  have := @usize_big
  have eK : process.KEPT.val = 64 := by unfold process.KEPT; rfl
  obtain ⟨r1, r2, r3, r4⟩ := h.rests
  simp only [alloc.vec.Vec.length] at r1 r2
  unfold process.Held.keep
  dsimp only
  split
  · next c =>
    have lt : u.sets.val.length < 64 := by scalar_tac
    step as ⟨a1, ha1⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    refine ⟨h.signer, h.date, h.credits, by simp [hv, hw, r1], by simp [hv]; scalar_tac, r3, fun j h1 h2 => ?_⟩
    have ea : a1.val = u.checks.val.set u.sets.val.length m := by simp [ha1]
    simp only [hv, hw, ea]
    by_cases d : j < u.sets.val.length
    · rw [List.getElem_append_left d, List.getElem_append_left (r1 ▸ d), Check.set_ne (by omega)]; exact r4 j d _
    · obtain rfl : j = u.sets.val.length := by simp [hv] at h1; omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_singleton, List.getElem_singleton,
        Check.set_self (by simpa using lt)]
      exact ⟨f, e, hz, hm⟩
  · next c =>
    have : u.sets.val.length = 64 := by scalar_tac
    step as ⟨a1, ha1⟩
    step as ⟨_, b1, _, hb1⟩
    step as ⟨_, b2, _, hb2⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine ⟨h.signer, h.date, h.credits, by simp [hb1, hb2, r1], by simp [hb1]; omega, by show i2.val < 64; rw [h2, eK]; omega, fun j h1 h2 => ?_⟩
    have ea : a1.val = u.checks.val.set u.next.val m := by simp [ha1]
    simp only [hb1, hb2, ea, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · next d => rw [← d, Check.set_self (by simpa using r3)]; exact ⟨f, e, hz, hm⟩
    · next d => rw [Check.set_ne d]; exact r4 j _ _
theorem set_spec (h : IsProcess y p) (gid account) {k} (hk : p.key (bytes gid.val) = some k) (hc : bytes account.val ∈ p.accounts)
    (c : U64) (hC : c.val ≤ k.a.g.ρ.C) :
    process.Process.set y gid account c ⦃ (IsProcess · (p.set (bytes gid.val) (bytes account.val) c.val)) ⦄ := by
  have := @usize_big
  have := h.accounts.2.2
  unfold process.Process.set
  refine spec_bind (key_some h gid hk) fun a ha => spec_bind (account_mem h account hc) fun b ⟨lb, eb⟩ => ?_
  have := ha.lt'
  obtain ⟨c1, c2, c3⟩ := ha.held.credits
  step as ⟨u, hu⟩
  have hh := ha.held
  rw [← hu] at c1 c3 hh
  simp only [alloc.vec.Vec.length] at c1
  refine spec_bind (Pₘ := fun v => ∃ w : alloc.vec.Vec U64, v.val = y.keys.val.set a.val { u with credits := w } ∧ b.val < w.val.length ∧
    w.val.length ≤ p.accounts.length ∧ ∀ i, (nats w.val).getD i 0 = (nats u.credits.val).getD i 0) ?_ ?_
  · split
    · next d =>
      have d : u.credits.val.length ≤ b.val := by scalar_tac
      step as ⟨u1, back, e1, e2⟩
      step as ⟨i1, h1⟩
      step as ⟨w, hw⟩
      rw [← hu] at e1; subst e1
      have hw : w.val = u1.credits.val ++ List.replicate (b.val + 1 - u1.credits.val.length) 0#u64 := by
        rw [hw, List.resize, if_pos (by omega), h1, List.take_of_length_le (by omega)]
      refine ⟨w, by simp [e2], by simp [hw]; omega, by simp [hw]; omega, fun i => ?_⟩
      by_cases t : i < u1.credits.val.length
      · rw [nats_getD _ _ t, nats_getD _ _ (by simp [hw]; omega)]; simp [hw, t]
      · rw [nats_past _ _ (by omega : u1.credits.val.length ≤ i)]
        by_cases t' : i < w.val.length
        · rw [nats_getD _ _ t']; simp only [hw]; rw [List.getElem_append_right (by omega)]; simp
        · exact nats_past _ _ (by omega)
    · next d => exact (spec_ok _).2 ⟨u.credits, by rw [hu]; exact (List.set_getElem_self _).symm, by scalar_tac, c1, fun _ => rfl⟩
  rintro v ⟨w, v1, v2, v3, v4⟩
  have lv : v.val.length = y.keys.val.length := by simp [v1]
  step as ⟨u1, back, e1, e2⟩
  have e1 : u1 = { u with credits := w } := by simp [e1, v1]
  subst e1
  step as ⟨_, back1, _, e3⟩
  refine replace h ha (u := { u with credits := w.set b c }) _ (by simp [e2, e3, v1]) _ (fun g n => by funext z; simp [n])
    ⟨hh.signer, hh.date, ⟨by simpa using v3, fun z m => ?_, fun i hi => ?_⟩, hh.rests⟩
  · exact (if_neg fun k : _ ∧ z = _ => m (k.2 ▸ hc)).trans (c2 z m)
  · show (if _ then _ else _) = (nats (w.set b c).val).getD i 0 ∧ (if _ then _ else _) ≤ _
    by_cases d : i = b.val
    · subst d
      rw [if_pos ⟨rfl, eb⟩, nats_getD _ _ (by simpa using v2)]
      exact ⟨by simp, hC⟩
    · rw [if_neg fun k : _ ∧ p.accounts[i] = _ => d ((List.Nodup.getElem_inj_iff h.accounts.2.1).1 (k.2.trans eb.symm))]
      refine ⟨?_, (c3 i hi).2⟩
      rw [(c3 i hi).1, ← v4]
      simp [nats, Ne.symm d]
theorem new_spec (machine label) : process.Process.new machine label ⦃ (IsProcess · (.new (bytes machine.val) (bytes label.val))) ⦄ := by
  unfold process.Process.new
  simp only [lift, bind_tc_ok]
  step as ⟨s, back, e1, e2, e3⟩
  step as ⟨s2, e4⟩
  step as ⟨s3, back1, e5, e6, e7⟩
  step as ⟨s5, e8⟩
  refine ⟨?_, rfl, ⟨rfl, List.nodup_nil, by simp [Process.new]⟩, ⟨.nil, List.nodup_nil, by simp [Process.new]⟩, fun _ _ _ => rfl⟩
  show bytes (back1 s5).val = _ ++ _
  rw [e7, e3, e8, e4, ← bytes_append]
  exact congrArg bytes (by simpa using two_parts 0#u8 machine.val label.val 64 (by simp))
theorem admit_spec (h : IsProcess y p) (account) (hl : p.accounts.length < 2 ^ 30) :
    process.Process.admit y account ⦃ (IsProcess · (p.admit (bytes account.val))) ⦄ := by
  have := @usize_big
  have l := accounts_length h
  unfold process.Process.admit Process.admit
  refine spec_bind (account_spec h account) fun b hb => ?_
  rcases hb with ⟨k, e⟩ | ⟨k, e⟩
  · rw [if_neg (by scalar_tac), if_pos (e ▸ List.getElem_mem k)]; exact (spec_ok _).2 h
  rw [if_pos (by scalar_tac), if_neg e]
  step as ⟨v, hv⟩
  refine ⟨h.names, h.made, ⟨by simp [hv, h.accounts.1], ?_, by simp; omega⟩, ⟨h.keys.1.imp fun u k t => ?_, h.keys.2⟩, h.none⟩
  · exact List.Nodup.append h.accounts.2.1 (by simp) (by simpa using e)
  obtain ⟨c1, c2, c3⟩ := t.credits
  refine ⟨t.signer, t.date, ⟨by simp at c1 ⊢; omega, fun c m => c2 c fun z => m (by simp [z]), fun i hi => ?_⟩, t.rests⟩
  by_cases d : i < p.accounts.length
  · simp only [List.getElem_append_left d]; exact c3 i d
  · simp only [List.getElem_append_right (Nat.le_of_not_lt d), List.getElem_singleton]
    rw [c2 _ e, nats_past _ _ (c1.trans (Nat.le_of_not_lt d))]
    exact ⟨rfl, Nat.zero_le _⟩
theorem take_up_spec (h : IsProcess y p) {u a} (hu : IsSigner u a) (date : U64) (hl : p.keys.length < 2 ^ 30) :
    process.Process.take_up y u date ⦃ b y' => b = (p.takeUp a date.val).1 ∧ IsProcess y' (p.takeUp a date.val).2 ⦄ := by
  have := @usize_big
  have l := keys_length h
  unfold process.Process.take_up Process.takeUp
  split
  · next c => rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 ⟨rfl, h⟩
  next c =>
  refine spec_bind (key_spec h u.g.gid) fun j hj => ?_
  rw [hu.group.names.2.1] at hj
  rcases hj with ⟨k, e⟩ | ⟨k, e⟩
  · have := e.lt'
    rw [if_pos (by scalar_tac), if_pos (.inr (by simp [e.key]))]; exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg (by scalar_tac), if_neg (by rw [e]; simp; scalar_tac)]
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨v, hv⟩
  refine ⟨h.names, h.made, h.accounts, ⟨?_, ?_, by simp; omega⟩, fun g z => h.none g ?_⟩
  · rw [hv]
    refine List.rel_append h.keys.1 (.cons ⟨hu, rfl, ⟨by simp, fun c _ => h.none _ e c, fun b _ => ?_⟩, by simp⟩ .nil)
    rw [h.none _ e]; exact ⟨rfl, Nat.zero_le _⟩
  · rw [List.map_append]
    refine List.Nodup.append h.keys.2.1 (by simp) ?_
    have := List.find?_eq_none.1 e
    simpa using this
  · have z : (p.keys ++ [Held.mk a date.val]).find? (·.a.g.gid = g) = none := z
    rw [List.find?_append, Option.or_eq_none_iff] at z
    exact z.1
theorem signer_spec (h : IsProcess y p) (gid) :
    process.Process.signer y gid ⦃ (Option.Rel IsSigner · ((p.key (bytes gid.val)).map (·.a))) ⦄ := by
  unfold process.Process.signer
  refine spec_bind (key_spec h gid) fun j hj => ?_
  rcases hj with ⟨k, e⟩ | ⟨k, e⟩
  · have := e.lt'
    rw [if_pos (by scalar_tac), e.key]
    step as ⟨u, hu⟩
    exact .some (hu ▸ e.held.signer)
  · rw [if_neg (by scalar_tac), e]; exact (spec_ok _).2 .none
theorem group_spec (h : IsProcess y p) (gid) :
    process.Process.group y gid ⦃ (Option.Rel IsGroup · ((p.key (bytes gid.val)).map (·.a.g))) ⦄ := by
  unfold process.Process.group
  refine spec_bind (signer_spec h gid) fun o ho => ?_
  cases e : p.key (bytes gid.val) <;> rw [e] at ho <;> cases ho
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]; exact .none
  · next t => simp only [branch_some, bind_tc_ok, signer.Signer.group, spec_ok]; exact .some t.group
end Proc
open Proc Basics

theorem process_claims : ProcessClaims IsProcess :=
  ⟨new_spec, fun _ _ c h l => admit_spec h c l, fun _ _ _ _ d h t l => take_up_spec h t d l,
    fun _ _ gid h => ⟨signer_spec h gid, group_spec h gid, credit_spec h gid⟩⟩
theorem IsProcess.signer (h : IsProcess y p) {gid k} (hk : p.key gid = some k) : k.a.g.gid = gid ∧ k.a.g.ρ ∈ rows ∧ k.a.i < 2 ^ 16 ∧
    (p.seat k).length = 74 ∧ num (p.seat k) 72 2 = k.a.i := by
  obtain ⟨j, hj, rfl, e⟩ := of_key hk
  have t := (held h hj (keys_length h ▸ hj)).signer
  have b : p.keys[j].a.i < 2 ^ 16 := by rw [← t.party.1]; scalar_tac
  have l : (p.names ++ le 8 p.keys[j].date).length = 72 := by simp [← h.names]
  refine ⟨e, t.group.row.1, b, by rw [Process.seat, List.length_append, l, le_length], ?_⟩
  rw [Process.seat, num, part, List.drop_left' l, List.take_of_length_le (by simp), number_le]
  exact Nat.mod_eq_of_lt b
theorem seat_spec (h : IsProcess y p) (gid) :
    process.Process.seat y gid ⦃ (Gives (bytes ·.val = ·) · (must .refused ((p.key (bytes gid.val)).map p.seat))) ⦄ := by
  unfold process.Process.seat
  refine spec_bind (key_spec h gid) fun j hj => ?_
  rcases hj with ⟨k, e⟩ | ⟨k, e⟩
  · have := e.lt'
    rw [if_pos (by scalar_tac), e.key]
    exact spec_bind (seat_at_spec h j e) fun r hr => (spec_ok _).2 hr
  · rw [if_neg (by scalar_tac), e]; exact (spec_ok _).2 rfl
theorem home_spec (h : IsProcess y p) (seat gid account) : process.Process.home y seat gid account ⦃ (Gives IsSigner · (do
    let k ← must .refused (p.key (bytes gid.val)); need (bytes seat.val = p.seat k ∧ bytes account.val ∈ p.accounts) .refused; pure k.a)) ⦄ := by
  have l := accounts_length h
  unfold process.Process.home
  refine spec_bind (seat_spec h gid) fun r hr => ?_
  cases ek : p.key (bytes gid.val) <;> rw [ek] at hr <;> rcases hr.cases with ⟨v, z, rfl, e, hv⟩ | ⟨w, rfl, e⟩
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Except.error.inj e).symm
  swap
  · cases e
  next k =>
  obtain rfl : p.seat k = z := Except.ok.inj e
  simp only [branch_ok, bind_tc_ok, array_eq, must_some, ok_bind]
  split
  swap
  · next c =>
    rw [need_neg fun t => c (decide_eq_true (array_val_inj.1 (bytes_injective (t.1.trans hv.symm))))]; exact (spec_ok _).2 rfl
  next c =>
  obtain rfl : seat = v := of_decide_eq_true c
  refine spec_bind (account_spec h account) fun b hb => ?_
  rcases hb with ⟨t, e⟩ | ⟨t, e⟩
  · rw [if_pos (by scalar_tac), need_pos ⟨hv, e ▸ List.getElem_mem t⟩]
    refine spec_bind (key_some h gid ek) fun a ha => ?_
    have := ha.lt'
    step as ⟨u, hu⟩
    have eg : u.s.g.gid = gid := hu ▸ Aeneas.Std.Array.ext _ _ (bytes_injective (ha.held.signer.group.names.2.1.trans ha.named))
    rw [core.hint.black_box, bind_tc_ok, eg, if_pos (decide_eq_true rfl)]
    exact (spec_ok _).2 (hu ▸ ha.held.signer)
  · rw [if_neg (by scalar_tac), need_neg fun t => e t.2]; exact (spec_ok _).2 rfl
theorem stamp_spec (h : IsProcess y p) (gid account) : process.Process.stamp y gid account ⦃ r y' =>
    match p.key (bytes gid.val) with
    | some k => if bytes account.val ∈ p.accounts then (∃ v, r = .Ok v ∧ bytes v.val = le 8 p.made ++ le 8 k.date ++ p.names ∧ v.length = 80) ∧
        IsProcess y' { p with made := (p.made + 1) % 2 ^ 64 } else r = .Err .Refused ∧ y' = y
    | none => r = .Err .Refused ∧ y' = y ⦄ := by
  have := @usize_big
  have l := accounts_length h
  unfold process.Process.stamp
  refine spec_bind (key_spec h gid) fun a ha => ?_
  rcases ha with ⟨k, ha⟩ | ⟨k, e⟩
  swap
  · rw [if_pos (by scalar_tac), e]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have := ha.lt'
  rw [if_neg (by scalar_tac), ha.key]
  refine spec_bind (account_spec h account) fun b hb => ?_
  rcases hb with ⟨t, e⟩ | ⟨t, e⟩
  swap
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ((if_neg e).mpr ⟨rfl, rfl⟩)
  rw [if_neg (by scalar_tac)]
  simp only [lift, bind_tc_ok, if_pos (e ▸ List.getElem_mem t : bytes account.val ∈ p.accounts)]
  step as ⟨o, ho⟩
  step as ⟨u, hu⟩
  refine spec_bind (extend_spec _ _ (by simp [ho]; omega)) fun o1 e1 => spec_bind (extend_spec _ _ (by simp [e1, ho]; omega)) fun o2 e2 => ?_
  refine (spec_ok _).2 ⟨⟨_, rfl, ?_, by simp [e2, e1, ho]⟩, h.names, ?_, h.accounts, h.keys, h.none⟩
  · simp only [e2, e1, ho, bytes_append, Array.val_to_slice, u64_to_le, hu, ha.held.date, h.made, h.names]
  · show (core.num.U64.wrapping_add y.made 1#u64).val = _
    rw [core.num.U64.wrapping_add_val_eq, h.made, Scalar.size_eq]; rfl
theorem formed_spec (h : IsProcess y p) (gid) {k} (hk : p.key (bytes gid.val) = some k) (set : U64) (hs : k.a.g.ρ.Quorum set.val)
    (hi : k.a.i ∈ k.a.g.ρ.members set.val) : process.Process.formed y gid set
      ⦃ r y' => Gives (IsFormed k.a.g.ρ) r (must .fault (k.a.form set.val)) ∧ IsProcess y' p ⦄ := by
  unfold process.Process.formed
  refine spec_bind (key_some h gid hk) fun a ha => ?_
  have := ha.lt'
  have hh := ha.held
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice process.Held) y.keys a = ok y.keys.val[a.val] by
    obtain ⟨u, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec y.keys a this); simpa using e]
  simp only [bind_tc_ok]
  have eg : y.keys.val[a.val].s.g.gid = gid := Aeneas.Std.Array.ext _ _ (bytes_injective (hh.signer.group.names.2.1.trans ha.named))
  refine spec_bind (place_of_spec _ set) fun t ht => ?_
  simp only [deref_val] at ht
  rcases ht with ⟨t1, t2⟩ | t1
  · have l : t.val < y.keys.val[a.val].rests.val.length := t1.trans_eq hh.rests.1
    obtain ⟨f, f1, f2, f3⟩ := hh.rests.2.2.2 t.val t1 l
    rw [t2] at f1 f3
    rw [eg] at f3
    have l2 : t.val < 64 := t1.trans_le hh.rests.2.1
    rw [if_pos (by scalar_tac), show k.a.form set.val = some f from f1]
    refine spec_bind (Check.kept_spec _ t set gid l l2) fun r hr => (spec_ok _).2 ⟨?_, h⟩
    rw [hr, if_pos (by rw [← f3, getElem!_pos])]
    exact f2
  rw [if_neg (by scalar_tac)]
  refine spec_bind (hh.signer.form set hs hi) fun r hr => ?_
  cases r <;> cases e : k.a.form set.val <;> rw [e] at hr
  · exact hr.elim
  · dsimp only
    rw [core.hint.black_box, bind_tc_ok, eg, show core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 gid gid = ok false by
      simp [core.array.equality.PartialEqArray.ne, array_eq], bind_tc_ok, if_neg Bool.false_ne_true]
    step as ⟨u, back, e1, e2⟩
    refine spec_bind (show signer.Formed.copy _ ⦃ (· = _) ⦄ by rw [Check.copy_eq]; exact (spec_ok _).2 rfl) fun w hw => spec_bind (Check.check_spec set gid _) fun m hm =>
      spec_bind (keep_spec (e1 ▸ hh) set e (hw ▸ hr) (by rw [hw, e1, eg]; exact hm)) fun u' hu' => (spec_ok _).2 ⟨hr, ?_⟩
    exact replace h ha (u := u') _ (by simp [e2]) p.credit (fun _ _ => rfl) hu'
  · exact (spec_ok _).2 ⟨rfl, h⟩
  · exact hr.elim
theorem raise_spec (h : IsProcess y p) (gid account) {k} (hk : p.key (bytes gid.val) = some k) (ha : bytes account.val ∈ p.accounts) :
    process.Process.raise y gid account ⦃ (IsProcess · (p.set (bytes gid.val) (bytes account.val)
      (min k.a.g.ρ.C (p.credit (bytes gid.val) (bytes account.val) + k.a.g.ρ.K)))) ⦄ := by
  unfold process.Process.raise
  refine spec_bind (key_some h gid hk) fun a ht => ?_
  have := ht.lt'
  step as ⟨u, hu⟩
  have row := (hu ▸ ht.held : IsHeld _ _ u k).signer.group.row
  have b := credit_le h ht (bytes account.val)
  have := row.sizes.credit
  have := row.sizes.K
  have eK := row.k
  have eC := row.ceiling
  refine spec_bind (credit_spec h gid account) fun c hc => ?_
  have e := usize_cast_u64 u.s.g.row.k
  simp only [lift, bind_tc_ok]
  step as ⟨up, hup⟩
  split
  · rw [show min _ _ = up.val by scalar_tac]; exact set_spec h gid account hk ha up (by scalar_tac)
  · rw [show min _ _ = u.s.g.row.ceiling.val by scalar_tac]; exact set_spec h gid account hk ha _ eC.le
theorem covers_spec (h : IsProcess y p) (gid account) (n : Usize) :
    process.Process.covers y gid account n ⦃ b => b = true ↔ p.Covers (bytes gid.val) (bytes account.val) n.val ⦄ := by
  unfold process.Process.covers Process.Covers
  refine spec_bind (key_spec h gid) fun a ha => ?_
  rcases ha with ⟨k, ht⟩ | ⟨k, e⟩
  swap
  · rw [if_pos (by scalar_tac), e]; simp
  have := ht.lt'
  rw [if_neg (by scalar_tac), ht.key]
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  have row := (hu ▸ ht.held : IsHeld _ _ u k).signer.group.row
  have := row.sizes.credit
  have e1 : (UScalar.cast .U128 n).val = n.val := by have := @usize_small; scalar_tac
  have e2 : (core.convert.num.FromU128U64.from u.s.g.row.price).val = k.a.g.ρ.D := by simp [row.price]
  have : n.val * k.a.g.ρ.D ≤ 2 ^ 64 * 196 := Nat.mul_le_mul (by have := @usize_small; scalar_tac) (by omega)
  step as ⟨i, hi⟩
  refine spec_bind (credit_spec h gid account) fun c hc => (spec_ok _).2 ?_
  rw [e1, e2] at hi
  simp [hi, hc]
theorem charge_spec (h : IsProcess y p) (gid account) {k} (hk : p.key (bytes gid.val) = some k) (ha : bytes account.val ∈ p.accounts)
    (n : Usize) (hn : p.Covers (bytes gid.val) (bytes account.val) n.val) : process.Process.charge y gid account n
      ⦃ (IsProcess · (p.set (bytes gid.val) (bytes account.val) (p.credit (bytes gid.val) (bytes account.val) - n.val * k.a.g.ρ.D))) ⦄ := by
  unfold process.Process.charge
  refine spec_bind (key_some h gid hk) fun a ht => ?_
  have := ht.lt'
  step as ⟨u, hu⟩
  have row := (hu ▸ ht.held : IsHeld _ _ u k).signer.group.row
  have b := credit_le h ht (bytes account.val)
  have := row.sizes.credit
  have hn := hn k hk
  refine spec_bind (credit_spec h gid account) fun c hc => ?_
  have e : (UScalar.cast .U64 n).val * u.s.g.row.price.val = n.val * k.a.g.ρ.D := by rw [usize_cast_u64, row.price]
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [show _ - _ = j.val by omega]
  exact set_spec h gid account hk ha j (by omega)
end Refine.RimeEarned
