import Refine.Rime87.Proof.SessionAnswer
/-! # session.rs: the bits and responses of all attempts, and the seeds of a Sign request -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess

section
variable {r : session.Revealed} {hd : Dig} {v : Masked.Values ρ} {c : Masked.Session ρ (φ.world87 κ)}
  {picks : Slice (Option rime.steer.Pick)} {W : Fin ρ.K → Vec 8 Fq} {p : Fin ρ.K → Option Pick}
theorem all_bits_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed g a r hd (v, c)) (hp : ArePicks g picks.val c.mu W p)
    (lb : Array U8 64#usize) (rest : arith.Pair) (hs : IsPair 512 rest (shareOf a.E a.i c.S)) :
    session.Signer.all_bits x rest r lb picks ⦃ b => b.val.length = ρ.K ∧
      ∀ k : Fin ρ.K, (b.val[k.val]!).val = (answersBy O a c.S (dig lb) v p k).isSome.toNat ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold session.Signer.all_bits session.Signer.all_bits_loop
  refine index_loop _ (fun m (b : alloc.vec.Vec U8) => b.val.length = m ∧
    ∀ k : Fin ρ.K, k.val < m → (b.val[k.val]!).val = (answersBy O a c.S (dig lb) v p k).isSome.toNat) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' b hm e ⟨h1, h2⟩
    have hm' : m.val < ρ.K := by simpa [hp.1] using hm
    unfold session.Signer.all_bits_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [hp.1]; exact hm')) fun o ho => ?_
    have q := hp.2 ⟨m.val, hm'⟩
    rw [← ho] at q
    refine spec_bind (Pₘ := fun u => u.val = (answersBy O a c.S (dig lb) v p ⟨m.val, hm'⟩).isSome.toNat) ?_ fun u hu => ?_
    · unfold answersBy
      generalize p ⟨m.val, hm'⟩ = z at q ⊢
      cases q with
      | none => exact (spec_ok _).2 rfl
      | some q =>
        obtain ⟨y, y1, y2⟩ := hr.c.nonces.2 ⟨m.val, hm'⟩
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 y1
        unfold session.Signer.bit
        step as ⟨w, hw⟩
        subst hw
        refine spec_mono (accept_at hX h rest hs _ lb m hm' _ (chal_of q) _ y2) fun u hu => ?_
        rw [hu, Option.bind_some, shareAt, hr.c.token, q.c.1]
        split <;> simp only [*] <;> rfl
    step as ⟨b', hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    rw [hb, List.getElem!_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with d | d
    · rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h2 k d
    · obtain rfl : k = ⟨m.val, hm'⟩ := Fin.ext d
      rw [← hu]; simp [h1]
  · rintro it it' b e ⟨h1, h2⟩
    unfold session.Signer.all_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hp.1] using h1, fun k => h2 k (by simp [hp.1])⟩
omit X in
theorem told_le (z : Option (Vec 7 Fq)) : (told z).length ≤ 5152 := by
  cases z
  · rw [told_none]; simp
  · rw [told_some, responseBytes_length]
theorem answers_spec (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (s : U16) (hS : IsSet s S.1) {mu}
    (hp : ArePicks g picks.val mu W p) (lb : Array U8 64#usize) (sh : arith.Pair) (hs : IsPair 512 sh (shareOf a.E a.i S))
    (want : Fin ρ.K → Bool) (b : Slice U8)
    (hb : b.val.length = ρ.K ∧ ∀ k : Fin ρ.K, (b.val[k.val]!).val = (cut want (answersBy O a S (dig lb) v p) k).isSome.toNat)
    (ns : Slice arith.Pair) (hn : AreNonces ns.val v.nonce) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 32) :
    session.Signer.answers x sh s lb b picks ns out ⦃ o => o.val.length ≤ 32 + 5152 * ρ.K ∧
      bytes o.val = bytes out.val ++ responsesBytes (cut want (answersBy O a S (dig lb) v p)) ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold session.Signer.answers session.Signer.answers_loop
  refine index_loop _ (fun m (o : alloc.vec.Vec U8) => o.val.length ≤ 32 + 5152 * m ∧
    bytes o.val = bytes out.val ++ ((List.finRange ρ.K).take m).flatMap fun k => told (cut want (answersBy O a S (dig lb) v p) k))
    _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro m it it' o hm e ⟨h1, h2⟩
    have hm' : m.val < ρ.K := by simpa [hp.1] using hm
    unfold session.Signer.answers_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm'), List.flatMap_append, ← List.append_assoc, ← h2,
      show (List.finRange ρ.K)[m.val]'(by simpa using hm') = ⟨m.val, hm'⟩ by simp]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have bit := hb.2 ⟨m.val, hm'⟩
    refine spec_bind (slice_index b m (by rw [hb.1]; exact hm')) fun u hu => spec_ite (fun d => ?_) fun d => ?_
    swap
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [← hu] at bit
      generalize cut want (answersBy O a S (dig lb) v p) ⟨m.val, hm'⟩ = z at bit
      cases z
      · rw [told_none, List.append_nil]
      · exact absurd (UScalar.eq_of_val_eq bit) d
    refine spec_bind (slice_index picks m (by rw [hp.1]; exact hm')) fun o1 ho1 => ?_
    obtain ⟨y, y1, y2⟩ := hn.2 ⟨m.val, hm'⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 y1
    step as ⟨w, hw⟩
    subst hw
    have q := hp.2 ⟨m.val, hm'⟩
    rw [← ho1] at q
    rw [← hu, d] at bit
    unfold cut at bit ⊢
    split_ifs at bit ⊢ with wt
    swap; · cases bit
    unfold answersBy at bit ⊢
    generalize p ⟨m.val, hm'⟩ = z at q bit ⊢
    cases q with
    | none => cases bit
    | some q =>
      rw [Option.bind_some, shareAt] at bit ⊢
      split_ifs at bit with acc
      swap; · cases bit
      rw [if_pos acc, told_some]
      unfold session.Signer.answer
      refine spec_bind (respond_at hX h sh hs s hS lb m hm' _ (chal_of q) _ y2 o (by omega)) fun o' e' =>
        (spec_ok _).2 ⟨_, rfl, ?_, by rw [e', q.c.1]⟩
      have := of_bytes e'
      simp at this; omega
  · rintro it it' o e ⟨h1, h2⟩
    unfold session.Signer.answers_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hp.1] using h1, by
      rw [h2, List.take_of_length_le (by simp [hp.1])]; rfl⟩
omit X in
theorem flags_spec (b : Slice U8) {K : ℕ} (hK : K ≤ 256) (f : Fin K → Bool) (hb : b.val.length = K ∧ ∀ k : Fin K, (b.val[k.val]!).val = (f k).toNat) :
    pack.put_codes b 1#usize ⦃ o => bytes o.val = flagBytes f ⦄ := by
  have := big
  refine spec_mono (pack_put_codes_spec b 1#usize (.inl rfl) (fun u hu => ?_) (by simp [hb.1]; omega)) fun o e => ?_
  · obtain ⟨k, hk, rfl⟩ := mem_get hu
    rw [hb.2 ⟨k, hb.1 ▸ hk⟩]; exact Bool.toNat_lt _
  · rw [e, flagBytes_le, joined, Slice.length, hb.1, show (1#usize).val = 1 from rfl, one_mul, Nat.Iio_eq_range]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [flagAt, dif_pos (Finset.mem_range.1 hk), ← hb.2 ⟨k, Finset.mem_range.1 hk⟩]
end

/-! ## The seeds -/
variable (O g) in
/-- The first party of the list whose seed does not open its commitment. -/
def unopened (l : List (Fin ρ.n)) (sd : Fin ρ.n → Seed) (d : Fin ρ.n → Dig) : Option (Fin ρ.n) :=
  l.find? fun j => decide ((hs O (.commit g.gid j (sd j))).1 ≠ d j)
theorem open_seeds_spec (hX : Computes φ O) {y : group.Group} (h : Keyed O y g) (ms : Slice U16) {l : List (Fin ρ.n)}
    (hm : AreParties ms.val l) (hl : l.length ≤ 16) (sds cms : Slice U8) {sd : Fin ρ.n → Seed} {d : Fin ρ.n → Dig}
    (h1 : bytes sds.val = l.flatMap fun j => (sd j).bytes) (h2 : bytes cms.val = l.flatMap fun j => (d j).bytes) :
    session.open_seeds y ms sds cms ⦃ z => ArePads g O z.1.val l sd ∧ z.2.val = (unopened O g l sd d).elim 0 (·.val + 1) ⦄ := by
  have := big; have l0 : ms.val.length = l.length := by simpa using congrArg List.length hm
  have l1 := of_bytes h1; have l2 := of_bytes h2
  rw [row_length] at l1 l2
  unfold session.open_seeds session.open_seeds_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec (alloc.vec.Vec U8) × U16) => ArePads g O s.1.val (l.take m) sd ∧
    s.2.val = (unopened O g (l.take m) sd d).elim 0 (·.val + 1)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro m it it' ⟨pads, bad⟩ hm' e ⟨i1, i2⟩
    have lt : m.val < l.length := by simpa [l0] using hm'
    dsimp only at i1 i2
    have lp : pads.val.length = m.val := by simpa [owned, lt.le] using congrArg List.length i1
    have get : l[m.val]? = some l[m.val] := List.getElem?_eq_getElem lt
    have par : IsParty ms.val[m.val]! l[m.val] := by
      have := congrArg (·[m.val]?) hm
      simp only [nats, List.getElem?_map, get, List.getElem?_eq_getElem (l0 ▸ lt), Option.map_some] at this
      rw [IsParty, getElem!_pos _ _ (l0 ▸ lt)]; exact Option.some.inj this
    unfold session.open_seeds_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index ms m (by omega)) fun j hj => ?_
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (opened_spec hX h (hj ▸ par) s (s := sd l[m.val]) (by
      rw [hs, List.slice, bytes_take, bytes_drop, h1, e1, show a3.val - 48 * m.val = 48 by omega, row_slot _ _ get])) fun st est => ?_
    have ls := of_bytes est
    rw [first_length] at ls
    step as ⟨s1, hs1, _⟩
    step as ⟨b1, f1⟩
    step as ⟨b2, f2⟩
    step as ⟨b3, f3⟩
    step as ⟨s2, hs2, _⟩
    refine spec_bind (same_spec _ _) fun op hop => ?_
    have hop' : op = true ↔ (Tie.hs O (.commit g.gid l[m.val] (sd l[m.val]))).1 = d l[m.val] := by
      rw [hop, decide_eq_true_eq, ← Rust.bytes_inj, hs2, List.slice, bytes_take, bytes_drop, h2, f1, show b3.val - 64 * m.val = 64 by omega,
        row_slot _ _ get, ← inj_B, hs1, List.slice, bytes_take, bytes_drop, est, first, List.drop_zero, Nat.sub_zero, cut_take _ (by omega)]
      rfl
    refine spec_bind (Pₘ := fun u : U16 => u.val = (unopened O g (l.take (m.val + 1)) sd d).elim 0 (·.val + 1)) ?_ fun u hu => ?_
    · rw [List.take_add_one, get, unopened, List.find?_append, ← unopened]
      refine spec_ite (fun c => spec_mono (slice_index ms m (by omega)) fun u hu => ?_) fun c => (spec_ok _).2 ?_ <;>
        simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, i2, hop'] at c <;>
        generalize unopened O g (l.take m.val) sd d = w at c i2 ⊢ <;> cases w
      · rw [hu, par]; simp [c.2]
      · simp at c
      · simp at c; simp [i2, c]
      · exact i2
    step as ⟨pads', hp⟩
    refine ⟨_, rfl, ?_, hu⟩
    rw [ArePads, hp, List.take_add_one, get, owned, List.map_append, List.map_append, ← i1]
    simp [owned, est]
  · rintro it it' ⟨pads, bad⟩ e hI
    unfold session.open_seeds_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l0] using hI⟩
theorem untagged_nil (i : U16) (others : Slice U16) (h : others.val = []) (listed : Slice U8) (ssid : Array U8 64#usize) :
    session.Signer.untagged x i others listed ssid ⦃ r => r = 0#u16 ⦄ := by
  unfold session.Signer.untagged session.Signer.untagged_loop
  refine index_loop _ (fun _ (b : U16) => b = 0#u16) _ _ _ _ (by simp) rfl (fun m _ _ _ hm => by simp [h] at hm) ?_
  intro it it' b e hb
  unfold session.Signer.untagged_loop.body
  simp only [e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, hb⟩
end Sess
end Rime.Mldsa87.MaskedForm.Tie
