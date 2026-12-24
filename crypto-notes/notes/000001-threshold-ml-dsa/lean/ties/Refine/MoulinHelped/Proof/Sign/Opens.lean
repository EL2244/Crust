import Refine.MoulinHelped.Proof.Open.Spec
import Refine.MoulinHelped.Proof.Sign.Lists
import Refine.MoulinHelped.Proof.Sign.Phase
open Common MoulinMajority MoulinHelped
/-! # What the rounds of a phase open, and the end of each round -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {H0 H : Here G} {keep : OutputShares} {p : ReadyBatch} {ts : List ℕ} {r : ℕ} {b : sign.Batch}
  {x : Cut G} {common : Bytes} {d : wire.Landed} {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)}

theorem unpack_cut' : ∀ (f : Form) (d : Bytes), MoulinHelped.unpack f d = cut f.span (MoulinHelped.unpack f d)
  | [], _ => by funext k; simp [MoulinHelped.unpack, cut, Form.span]; rfl
  | y :: l, d => by
    funext k
    have e := congrFun (unpack_cut' l (d.drop (Form.size [y])))
    rw [Byte.span_cons]
    simp only [cut, MoulinHelped.unpack, cat, Prod.fst_add, Prod.snd_add] at e ⊢
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with h1 h2 <;> first | rfl | omega | skip
    · rw [e]; dsimp only; rw [if_neg (by omega)]
    · rw [e]; dsimp only; rw [if_neg (by omega)]
/-- An opening follows the model's test of fit. -/
theorem opened_cases {s : Finset (Party G)} {f n cnt w out e} (hw : ∀ j ∈ s, w j = cut (span (h, n)) (w j)) (o : Opened L s f n w cnt out e) :
    (fit G.point s f w = none ∧ e = .Err .Inconsistent) ∨ ∃ a v, fit G.point s f w = some a ∧ e = .Ok v ∧ HoldsIn L h v.val cnt (out a) := by
  have i : (fit G.point s f w).isSome ↔ FitsIn h s f n w := by
    rw [fit_iff_halves hw]; cases h
    exacts [and_iff_left fitsIn_zero, and_iff_right fitsIn_zero]
  cases e with
  | Ok v => obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (i.2 o.1); exact .inr ⟨a, v, ea, rfl, o.2 a (onCurve_of_fit ea h n)⟩
  | Err a => exact .inl ⟨fit_none_iff.2 fun u => o.2 (i.1 u), by rw [o.1]⟩
theorem span_one (y : Bool × ℕ) : Form.span [y] = span y := by simp [Form.span]
/-- The values that a reply lists under one echo. -/
theorem echo_rows [Fact (modulus h).Prime] (S : Side L h) (hd : LandedIs role H.l d x common) (hs : H.spread = false) {w n}
    (hf : H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList [(h, n)]]) : RowsAre L d 0#usize 0#usize H.l.task H.l.task.partyList n (H.landingAt X x common).lst ∧
      ∀ j ∈ H.l.task.parties, (H.landingAt X x common).lst j = cut (span (h, n)) ((H.landingAt X x common).lst j) := by
  have e : (H.landingAt X x common).lst = ((H.linkAt X x common).common x { pk := fun _ => [] } (H.auditAt X x) common).list := by
    simp only [Here.landingAt, hs]; rfl
  rw [e]
  refine ⟨fun q hq => spec_mono (hd.rows_spec S (n := 0#usize) (v := 0#usize) (f := .echo w H.l.task.partyList H.l.task.partyList [(h, n)]) (ls := H.l.task.partyList)
    (by rw [hf]; rfl) rfl (fun _ u => u)
    (show H.l.task.partyList.length ≤ 256 from hd.ok.sound.olds_le.trans (by omega)) hq (fun j _ => by rw [echo_entry]; rfl) (l' := H.linkAt X x common) rfl
      { pk := fun _ => [] } (H.auditAt X x) common) fun r u => ?_, fun j hj => ?_⟩
  · refine ⟨u.1, u.2.trans (congrArg _ (funext fun j => funext fun k => ?_))⟩
    simp [Form.span, skip]
  · obtain ⟨q, hc, -⟩ := hd.cut
    rw [list_eq hd.ok hc (l' := H.linkAt X x common) rfl _ _ _ (hf ▸ List.mem_singleton_self _) rfl (mem_olds.2 hj), echo_entry, ← span_one]
    exact unpack_cut' ..
theorem symbols_cut (t : MoulinHelped.Task G) (n : ℕ) (v : Vals) (z : ℕ) :
    codeword t.f (cut (0, n) v) z = cut (0, t.groups n) (codeword t.f (cut (0, n) v) z) := by
  have := (groups_bounds t n).2
  funext g
  refine Prod.ext ?_ ?_
  · simp [codeword, curve_at, cut, Prod.fst_sum]
  · simp only [cut]; split
    · rfl
    · simp only [codeword, curve_at, Prod.snd_sum, Prod.snd_mul, cut]
      exact Finset.sum_eq_zero fun e _ => by rw [if_neg (by nlinarith), mul_zero]
/-- The symbols that a party holds after a spread. -/
theorem spread_cut (hd : LandedIs role H.l d x common) (hk : H.l.task.slots = 0) {w n} (hf : H.l.fields = [.batched w (true, n)])
    (ho : H.l.last.entry H.l.party = cut (0, H.l.task.groups n) (H.l.last.entry H.l.party)) (hm : H.l.party ∈ H.l.task.parties) :
    ∀ j ∈ H.l.task.parties, H.l.received x false j = cut (span (true, H.l.task.groups n)) (H.l.received x false j) := by
  intro j hj
  by_cases c : j = H.l.party
  · rw [c, handed_own hk]; exact ho
  · obtain ⟨q, hc, -⟩ := hd.cut
    rw [handed_spread hd.ok hc rfl rfl (hf ▸ List.mem_singleton_self _) (List.mem_filter.2 ⟨mem_olds.2 hj, by
      simpa [Field.targets, List.mem_erase_of_ne (Ne.symm c)] using mem_olds.2 hm⟩), ← span_one]
    exact unpack_cut' ..
theorem cut_byAttempt_one (l : List ℕ) (f : ℕ → ℕ → Moulin.Fp) : ofP (byAttempt l 1 f) = cut (l.length, 0) (ofP (byAttempt l 1 f)) := by
  funext k
  by_cases h : k < l.length
  · simp [cut, ofP, h]
  · simp [cut, ofP, h, byAttempt]
theorem rising_eq {l : List ℕ} (hr : l.Pairwise (· < ·)) {P : ℕ → Bool} (hm : ∀ τ, τ ∈ l ↔ τ < 32 ∧ P τ) : l = (List.range 32).filter P :=
  ((List.perm_ext_iff_of_nodup (hr.imp ne_of_lt) (List.nodup_range.filter _)).2 fun τ => by simp [hm]).eq_of_sortedLE
    (hr.imp le_of_lt).sortedLE ((List.pairwise_lt_range.filter _).imp le_of_lt).sortedLE
theorem flatMap_filter {α β : Type} (P : α → Bool) (g : α → List β) (l : List α) (h : ∀ a ∈ l, ¬ P a → g a = []) :
    (l.filter P).flatMap g = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih fun b u => h b (by simp [u])]
    split
    · rfl
    · rw [h a (by simp) ‹_›]; rfl
theorem rel_mem {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (i : ∀ a, ∀ b ∈ l', R a b → R' a b) : List.Forall₂ R' l l' := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (i _ _ (by simp) e) (ih fun a b u => i a b (by simp [u]))

/-- The end of each round, once its message stands. -/
def finish (X : Tables) (s : sign.Signing) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) :
    Result (core.result.Result (moulin_majority.Step Unit) Abort × sign.Signing) := do
  let b1 ← alloc.vec.Vec.is_empty Global s.live
  if b1 then ok (.Ok (.Done () (alloc.vec.Vec.new U8)), s) else
    let (bytes, c1) ← channel.Channel.send (X := X.ext) s.ch m
    if c1.round < 6#usize then ok (.Ok (.Send bytes), { s with ch := c1 }) else
      let b2 ← channel.Channel.is_party c1
      if b2 then
        let c2 ← channel.Channel.close c1
        let s1 ← sign.Signing.keep { s with ch := c2 } (Array.to_slice (Std.Array.empty Bool))
        ok (.Ok (.Done () bytes), s1)
      else ok (.Ok (.Done () bytes), { s with ch := c1 })
variable {s : sign.Signing} {m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)}
theorem finish_empty (h : s.live.val = []) : finish X s m ⦃ e => (∃ v, e.1 = .Ok (.Done () v) ∧ v.val = []) ∧ e.2 = s ⦄ := by
  unfold finish
  step as ⟨c, ec⟩
  rw [ec, h, if_pos List.isEmpty_nil]
  exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, rfl⟩
theorem finish_sent (h : s.live.val ≠ []) (hc : ChannelIs role false 0 s.ch H) (ph : InPhase H0 ts r H) (fl : Flies role H)
    (hz : ∀ f ∈ H.l.fields, ¬ (f matches .nonces | .ciphertexts .. | .octets _)) (hm : MessageIs X role H H.l.last m) :
    finish X s m ⦃ e => ∃ v, bytes v.val = sentAt X role H H.l.last ∧ let s' := { s with ch := { s.ch with fields := m.1, listed := m.2 } }
      if r < 5 then e = (.Ok (.Send v), s') else e.1 = .Ok (.Done () v) ∧ if role = .follower then e.2 = s' else
        Closed e.2.ch ∧ e.2.ch.session = s.ch.session ∧ e.2.ch.me = s.ch.me ⦄ := by
  have hr := ph.round hc
  unfold finish
  step as ⟨c, ec⟩
  rw [ec, if_neg (by simpa using h)]
  refine spec_bind (hc.send_spec fl (fun _ => sized_of_values hz) hm) ?_
  rintro ⟨v, _⟩ ⟨ev, rfl⟩
  simp only [uncurry_apply_pair]
  split <;> rename_i u
  · exact (spec_ok _).2 ⟨v, ev, by rw [if_pos (by scalar_tac)]⟩
  · refine spec_bind (hc.fields m.1 m.2).is_party fun y ey => ?_
    rw [ey]
    by_cases f : role = .follower
    · rw [if_neg (by simp [f])]
      exact (spec_ok _).2 ⟨v, ev, by rw [if_neg (by scalar_tac), if_pos f]; exact ⟨rfl, rfl⟩⟩
    · rw [if_pos (by simp [f])]
      simp only [close_eq, bind_tc_ok]
      refine spec_bind (keep_spec _ _ (by simp [Std.Array.empty]) (by simp [Std.Array.empty])) fun s1 e1 => ?_
      exact (spec_ok _).2 ⟨v, ev, by rw [if_neg (by scalar_tac), if_neg f]; dsimp only; rw [e1.1]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
theorem belongs_eq (h : Belongs role H0 s) (hb : Loaded role b H0 keep p) : sign.Signing.belongs s b = ok true := by
  have e1 : b.ch.session = s.ch.session := Aeneas.Std.Array.ext _ _ (bytes_inj.1 ((hb.ch.session (by have := hb.past; show H0.l.n ≠ 0; omega)).trans h.1.symm))
  have e2 : b.ch.me = s.ch.me := UScalar.eq_of_val_eq (hb.ch.me.trans h.2.symm)
  simp [sign.Signing.belongs, Rust.array_eq, e1, e2]
end Refine.Helped.Sign
