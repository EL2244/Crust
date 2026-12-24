import Refine.Nunatak.Proof.Keygen.StartModel
/-! # The start of a party and round 0, for key generation and for an import -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)

open Mldsa (read)

variable {H : Hashes} {own : Bytes} {x : nunatak.keygen.Keygen} {st : State H}
/-- An entry put into a table of two rows. -/
theorem put_bang {T : Type} [Inhabited T] {h : Std.Array (Std.Array T 3#usize) 2#usize} {n k : Usize} {a a3 a4 : Std.Array T 3#usize}
    {v v2 : T} {back back2 : Std.Array T 3#usize → Std.Array (Std.Array T 3#usize) 2#usize} {back1 : T → Std.Array T 3#usize}
    {l1 l2 l3} (ha : a = h.val[n.val]'l1) (hback : back = h.set n) (hv2 : v2 = a.val[k.val]'l2) (hback1 : back1 = a.set k)
    (ha3 : a3 = (back (back1 v2)).val[n.val]'l3) (hback2 : back2 = (back (back1 v2)).set n) (ha4 : a4 = a3.set k v)
    (hn : n.val < 2) (hk : k.val < 3) {r j : ℕ} (hr : r < 2) (hj : j < 3) :
    ((back2 a4).val[r]!).val[j]! = if r = n.val ∧ j = k.val then v else (h.val[r]!).val[j]! := by
  subst ha hback hback1 hback2 ha4 ha3 hv2
  simp only [Array.set_val_eq, List.set_set, List.getElem_set_self]
  rw [set_bang (by simpa using hn)]
  by_cases e : r = n.val
  · subst e
    simp only [if_true, true_and, Array.set_val_eq, List.set_set]
    rw [set_bang (by simpa using hk), bang _ rfl]
  · simp [e]
variable [nunatak.Ext] (R : Runs H)
include R
theorem kem_seed_spec (e : bytes x.own.val = own) (j : Usize) {p : Party} (hj : j.val = p) :
    nunatak.keygen.Keygen.kem_seed x j ⦃ s => bytes s.val = .ofFn (coinsOf H own p).1 ⦄ := by
  unfold nunatak.keygen.Keygen.kem_seed
  step as ⟨l, hl⟩
  step as ⟨n, hn⟩
  have o := own_spec R x.own l n (purpose := "kem") (by rw [hl]; decide)
  step with o as ⟨s, hs⟩
  step as ⟨t, back, ht, hback⟩
  step with Mldsa.squeeze_spec as ⟨s', y, ly, hy, _⟩
  have lt : t.val.length = 64 := by simp [ht]
  have eb : (back y).val = y.val := by rw [hback]; exact Array.from_slice_val _ _ (ly.trans lt)
  rw [eb, hy, lt, e, show n.val = p.val by have := p.isLt; scalar_tac]
  exact (ofFn_fix _ _ List.length_ofFn).symm
theorem coins_spec (e : bytes x.own.val = own) (j : Usize) {p : Party} (hj : j.val = p) (ek : Slice U8) :
    nunatak.keygen.Keygen.coins x j ek ⦃ c => bytes c.val = H.coins (.ofFn (coinsOf H own p).2) (bytes ek.val) ⦄ := by
  unfold nunatak.keygen.Keygen.coins
  step as ⟨l, hl⟩
  step as ⟨n, hn⟩
  have o := own_spec R x.own l n (purpose := "coins") (by rw [hl]; decide)
  step with o as ⟨s, hs⟩
  step as ⟨t, back, ht, hback⟩
  step with Mldsa.squeeze_spec as ⟨s', y, ly, hy, _⟩
  have lt : t.val.length = 32 := by simp [ht]
  have coins := R.coins
  step with coins as ⟨c, hc⟩
  step
  have eb : (back y).val = y.val := by rw [hback]; exact Array.from_slice_val _ _ (ly.trans lt)
  rw [hc, eb, hy, lt, e, show n.val = p.val by have := p.isLt; scalar_tac]
  exact congrArg (H.coins · _) (ofFn_fix _ _ List.length_ofFn).symm
theorem blank_spec (party : Usize) (job : Job) (mine : Std.Array U8 32#usize) (clock : U64) :
    nunatak.keygen.Keygen.blank party job mine clock ⦃ y => y.job = job ∧ y.party = party ∧ y.step.val = 0 ∧
      bytes y.own.val = bytes mine.val ∧ bytes y.nonce.val = str32 (freshOf H (bytes mine.val) clock.val) ∧
      (∀ p < 3, bytes (y.keys.val[p]!).val = List.replicate 32 0) ∧ ∀ p : ℕ, (y.pieces.val[p]!).val = [] ⦄ := by
  unfold nunatak.keygen.Keygen.blank
  step as ⟨l, hl⟩
  have o := own_spec R mine l 0#u32 (purpose := "hedge") (by rw [hl]; decide)
  step with o as ⟨s, hs⟩
  step as ⟨t, back, ht, hback⟩
  step with Mldsa.squeeze_spec as ⟨s', y, ly, hy, _⟩
  have lt : t.val.length = 32 := by simp [ht]
  have hedge := R.hedge
  step with hedge as ⟨n, hn⟩
  step
  step as ⟨s4, _⟩
  step
  simp only [nunatak.field.Fq11.Insts.NunatakFieldFieldU32.zero, bind_tc_ok]
  step as ⟨a2, _⟩
  step as ⟨a3, _⟩
  step as ⟨a4, _⟩
  refine ⟨rfl, ?_, fun p hp => ?_, fun p => ?_⟩
  · have eb : (back y).val = y.val := by rw [hback]; exact Array.from_slice_val _ _ (ly.trans lt)
    rw [eb, hy, lt] at hn
    exact (str32_read32' (by simp)).symm.trans (congrArg (str32 <| read32 ·) hn)
  · interval_cases p <;> rfl
  · match p with
    | 0 | 1 | 2 | _ + 3 => rfl
omit [nunatak.Ext] R in
theorem roles_new (r : nunatak.Roles) : nunatak.Roles.new r.dealer r.first r.second ⦃ o => (o.isNone ↔ ¬ ∃ ρ, IsRoles r ρ) ⦄ := by
  have key : (∃ ρ, IsRoles r ρ) ↔ r.dealer.val < 3 ∧ r.first.val < 3 ∧ r.second.val < 3 ∧ r.dealer.val ≠ r.first.val ∧
      r.dealer.val ≠ r.second.val ∧ r.first.val ≠ r.second.val := by
    refine ⟨fun ⟨ρ, a, b, c⟩ => ?_, fun ⟨a, b, c, d, e, f⟩ => ?_⟩
    · simp only [a, b, c, ne_eq, Fin.val_inj, ρ.injective.eq_iff, Fin.is_lt, true_and]; decide
    · refine ⟨Equiv.ofBijective ![⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩] (Finite.injective_iff_bijective.1 fun i j => ?_), rfl, rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff] <;> omega
  rw [key]
  simp only [nunatak.Roles.new, nunatak.Roles.valid]
  split_ifs <;> simp_all [usize_ext] <;> (try split) <;> simp_all <;> scalar_tac
omit [nunatak.Ext] R in
theorem Early.holds (E : Early H own x st) (job : ∃ roles, x.job = .Generate roles ∧ IsRoles roles st.roles)
    (step : x.step.val = st.stage) (two : st.stage ≤ 2) (kept : st.kept = none) : Holds H own x st where
  job := job
  place := ⟨E.party, step, by omega, kept⟩
  seeds := ⟨E.seed, E.nonce⟩
  hello := E.hello
  cts := E.cts
  secrets := E.secrets
  unused := E.unused
  keys a := by omega
  held _ _ a := by split_ifs at a <;> omega
  pieces _ _ a := by split_ifs at a <;> omega
  dealer _ a := by omega
  first _ a := by omega
  finals _ _ a := by split_ifs at a <;> omega
  earlyRho _ a := by omega
  earlyT _ a := by omega
  rho a := by split_ifs at a <;> omega
omit [nunatak.Ext] R in
theorem Early.init {p ρ fresh} (party : x.party.val = p.val) (seed : bytes x.own.val = own) (nonce : bytes x.nonce.val = str32 fresh)
    (keys : ∀ p < 3, bytes (x.keys.val[p]!).val = List.replicate 32 0) : Early H own x (.init p ρ fresh) :=
  ⟨party, seed, nonce, fun _ a => by simp [PState.init] at a, fun a => by simp [PState.init] at a,
    fun a => by simp [PState.init] at a, keys _ p.isLt⟩
theorem calls_new (party roles mine clock) : nunatak.keygen.Keygen.new party roles mine clock ⦃ r =>
    match r with
    | none => ¬ (party.val < 3 ∧ ∃ ρ, IsRoles roles ρ)
    | some x => ∃ (p : Party) (ρ : Roles), party.val = p ∧ IsRoles roles ρ ∧
        Holds H (bytes mine.val) x (.init p ρ (freshOf H (bytes mine.val) clock.val)) ⦄ := by
  unfold nunatak.keygen.Keygen.new
  step with roles_new as ⟨o, ho⟩
  split
  · exact (spec_ok _).2 fun a => by scalar_tac
  have : party.val < 3 := by scalar_tac
  change (if o.isNone = true then _ else _) ⦃ _ ⦄
  split
  · exact (spec_ok _).2 fun a => ho.1 ‹_› a.2
  obtain ⟨ρ, hρ⟩ := not_not.1 (mt ho.2 ‹_›)
  have b := blank_spec R party (.Generate roles) mine clock
  step with b as ⟨y, job, p, s, a, n, k, _⟩
  exact ⟨⟨_, this⟩, ρ, rfl, hρ, (Early.init (by rw [p]) a n k).holds ⟨_, job, hρ⟩ s (Nat.zero_le _) rfl⟩

/-! ## Round 0 -/

theorem hello_spec (E : Early H own x st) : nunatak.keygen.Keygen.hello x ⦃ out y => y = { x with heard := y.heard } ∧
    bytes ((y.heard.val[0]!).val[st.me.val]!).val = helloBytes H (st.fresh, eksOf H own st.me) ∧
    ∀ j : Party, bytes (out.val[j.val]!).val = if j = st.me then helloBytes H (st.fresh, eksOf H own st.me) else [] ⦄ := by
  have big := usize_big
  have me := E.party
  have := st.me.isLt
  unfold nunatak.keygen.Keygen.hello
  step as ⟨o, ho⟩
  step as ⟨v, back, hv, hback⟩
  step as ⟨s, hs⟩
  rw [bang _ rfl] at hv
  have : v.val.length + s.val.length ≤ Usize.max := by simp only [hv, ho, hs]; simp; omega
  step as ⟨v1, hv1⟩
  step as ⟨i, hi⟩
  obtain ⟨ek, dek⟩ : ∃ ek : Party → Bytes, ek = fun j => .ofFn ((kem H).keygen (coinsOf H own j)).1 := ⟨_, rfl⟩
  have lek (j) : (ek j).length = 1568 := by rw [dek]; exact List.length_ofFn
  have lp : nunatak.keygen.Keygen.hello_loop ⟨i, 3#usize⟩ x.job x.party x.step x.own x.nonce x.heard x.held x.keys x.sid x.pieces
      x.work x.rho x.t x.pk x.t0 (back v1) ⦃ out => ∀ j : Party, bytes (out.val[j.val]!).val =
        if j = st.me then helloBytes H (st.fresh, eksOf H own st.me) else [] ⦄ := by
    unfold nunatak.keygen.Keygen.hello_loop
    refine index_loop _ (fun k (out : Std.Array (alloc.vec.Vec U8) 3#usize) => st.me.val < k ∧ ∀ j : Party, bytes (out.val[j.val]!).val =
      if j = st.me then str32 st.fresh ++ ((List.finRange 3).filter fun j => st.me < j ∧ j.val < k).flatMap ek else []) _ _ _ _
      (by scalar_tac) ?_ ?_ ?_
    · refine ⟨by omega, fun j => ?_⟩
      rw [hback, Array.set_val_eq, set_bang (by simpa using by omega), me, hi, me]
      simp only [Fin.val_inj]
      split
      · rw [hv1, hv, ho, hs, List.filter_eq_nil_iff.2 fun a _ => by simp only [Fin.lt_def, decide_eq_true_eq]; omega]
        simpa using E.nonce
      · rw [ho]; rfl
    · intro k it it' out hk en ⟨lt, hout⟩
      obtain ⟨j, hj⟩ : ∃ j : Party, k.val = j := ⟨⟨_, hk⟩, rfl⟩
      simp only [nunatak.keygen.Keygen.hello_loop.body, en, bind_tc_ok]
      have sd := kem_seed_spec R E.seed k hj
      step with sd as ⟨seed, hseed⟩
      step as ⟨v3, back, hv3, hback⟩
      have pk := R.publicKey
      step with pk as ⟨v4, hv4, l4⟩
      have here := hout st.me
      rw [bang _ me] at hv3
      rw [if_pos rfl, ← hv3] at here
      have : v3.val.length + v4.deref.val.length ≤ Usize.max := by
        have := List.length_filter_le (fun j => st.me < j ∧ j.val < k.val) (List.finRange 3)
        rw [← bytes_length, here, List.length_append, flatMap_length _ _ 1568 lek]
        simp at this ⊢; omega
      step as ⟨v5, hv5⟩
      step
      refine ⟨_, rfl, by omega, fun i => ?_⟩
      rw [hback, Array.set_val_eq, set_bang (by simpa using by omega), me]
      simp only [Fin.val_inj]
      split
      · have e : bytes v4.val = ek j := by
          rw [hv4, hseed, dek]; exact (ofFn_fix _ _ (by rw [← hseed, ← hv4, bytes_length, l4])).symm
        rw [hv5, bytes_append, here, deref_val, e, hj, List.append_assoc]
        congr 1
        have : st.me < j := by rw [Fin.lt_def]; omega
        generalize st.me = m at this
        fin_cases j <;> fin_cases m <;> simp_all [List.finRange_succ]
      · rw [hout i, if_neg ‹_›]
    · intro it it' out en ⟨_, hout⟩
      simp only [nunatak.keygen.Keygen.hello_loop.body, en, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, fun j => (hout j).trans (if_congr Iff.rfl ?_ rfl)⟩
      rw [helloBytes, eksOf, dek]
      exact congrArg (_ ++ ·) ((congrArg _ (List.filter_congr fun a _ => by simp)).trans (List.flatMap_map ..).symm)
  step with lp as ⟨out, hout⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨a0, _⟩
  step
  step as ⟨a, back, ha, hback⟩
  step as ⟨v4, back1, hv4, hback1⟩
  step as ⟨a3, back2, ha3, hback2⟩
  step as ⟨a4, ha4⟩
  refine ⟨?_, hout⟩
  rw [put_bang ha hback hv4 hback1 ha3 hback2 ha4 (by simp) (by omega) (by omega) st.me.isLt, if_pos ⟨rfl, me.symm⟩, hv3, deref_val,
    hv2, bang _ me, hout, if_pos rfl]
omit R in
theorem encapsulate_heard (parts : Std.Array (alloc.vec.Vec U8) 3#usize) : nunatak.keygen.Keygen.encapsulate_loop0 ⟨0#usize, 3#usize⟩ x parts ⦃ y =>
    y = { x with heard := y.heard } ∧ ∀ r < 2, ∀ j < 3, ((y.heard.val[r]!).val[j]!).val =
      if r = 0 ∧ j ≠ x.party.val then (parts.val[j]!).val else ((x.heard.val[r]!).val[j]!).val ⦄ := by
  unfold nunatak.keygen.Keygen.encapsulate_loop0
  refine index_loop (fun y : Span × nunatak.keygen.Keygen => nunatak.keygen.Keygen.encapsulate_loop0.body parts y.1 y.2)
    (fun k y => y = { x with heard := y.heard } ∧ ∀ r < 2, ∀ j < 3, ((y.heard.val[r]!).val[j]!).val =
      if r = 0 ∧ j ≠ x.party.val ∧ j < k then (parts.val[j]!).val else ((x.heard.val[r]!).val[j]!).val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' y hk en ⟨e, hy⟩
    have hk : k.val < 3 := hk
    have p : y.party = x.party := by rw [e]
    simp only [nunatak.keygen.Keygen.encapsulate_loop0.body, en, bind_tc_ok]
    change (if (k != y.party) = true then _ else _) ⦃ _ ⦄
    rw [p]
    split
    · rename_i ne
      have ne : k.val ≠ x.party.val := by simpa [usize_ext] using ne
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      step as ⟨a0, ha0⟩
      step
      step as ⟨a, back, ha, hback⟩
      step as ⟨v2, back1, hv2, hback1⟩
      step as ⟨a3, back2, ha3, hback2⟩
      step as ⟨a4, ha4⟩
      refine ⟨_, rfl, by rw [e], fun r hr j hj => ?_⟩
      have := hy r hr j hj
      rw [put_bang ha hback hv2 hback1 ha3 hback2 ha4 (by simp) hk hr hj]
      rw [bang _ rfl] at hv
      by_cases c : r = 0 ∧ j = k.val
      · rw [if_pos (show r = (0#usize).val ∧ j = k.val from c), if_pos (by omega), hv1, deref_val, hv, c.2]
      · rw [if_neg (show ¬ (r = (0#usize).val ∧ j = k.val) from c)]
        exact this.trans (if_congr (by omega) rfl rfl)
    · rename_i eq
      have eq : k.val = x.party.val := by simpa [usize_ext] using eq
      exact (spec_ok _).2 ⟨_, rfl, e, fun r hr j hj => (hy r hr j hj).trans (if_congr (by omega) rfl rfl)⟩
  · intro it it' y en ⟨e, hy⟩
    simp only [nunatak.keygen.Keygen.encapsulate_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, e, fun r hr j hj => (hy r hr j hj).trans (if_congr (by simp [hj]) rfl rfl)⟩
omit R in
theorem decapsulate_heard (parts : Std.Array (alloc.vec.Vec U8) 3#usize) : nunatak.keygen.Keygen.decapsulate_loop0 ⟨0#usize, 3#usize⟩ x parts ⦃ y =>
    y = { x with heard := y.heard } ∧ ∀ r < 2, ∀ j < 3, ((y.heard.val[r]!).val[j]!).val =
      if r = 1 ∧ j ≠ x.party.val then (parts.val[j]!).val else ((x.heard.val[r]!).val[j]!).val ⦄ := by
  unfold nunatak.keygen.Keygen.decapsulate_loop0
  refine index_loop (fun y : Span × nunatak.keygen.Keygen => nunatak.keygen.Keygen.decapsulate_loop0.body parts y.1 y.2)
    (fun k y => y = { x with heard := y.heard } ∧ ∀ r < 2, ∀ j < 3, ((y.heard.val[r]!).val[j]!).val =
      if r = 1 ∧ j ≠ x.party.val ∧ j < k then (parts.val[j]!).val else ((x.heard.val[r]!).val[j]!).val) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' y hk en ⟨e, hy⟩
    have hk : k.val < 3 := hk
    have p : y.party = x.party := by rw [e]
    simp only [nunatak.keygen.Keygen.decapsulate_loop0.body, en, bind_tc_ok]
    change (if (k != y.party) = true then _ else _) ⦃ _ ⦄
    rw [p]
    split
    · rename_i ne
      have ne : k.val ≠ x.party.val := by simpa [usize_ext] using ne
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      step as ⟨a0, ha0⟩
      step
      step as ⟨a, back, ha, hback⟩
      step as ⟨v2, back1, hv2, hback1⟩
      step as ⟨a3, back2, ha3, hback2⟩
      step as ⟨a4, ha4⟩
      refine ⟨_, rfl, by rw [e], fun r hr j hj => ?_⟩
      have := hy r hr j hj
      rw [put_bang ha hback hv2 hback1 ha3 hback2 ha4 (by simp) hk hr hj]
      rw [bang _ rfl] at hv
      by_cases c : r = 1 ∧ j = k.val
      · rw [if_pos (show r = (1#usize).val ∧ j = k.val from c), if_pos (by omega), hv1, deref_val, hv, c.2]
      · rw [if_neg (show ¬ (r = (1#usize).val ∧ j = k.val) from c)]
        exact this.trans (if_congr (by omega) rfl rfl)
    · rename_i eq
      have eq : k.val = x.party.val := by simpa [usize_ext] using eq
      exact (spec_ok _).2 ⟨_, rfl, e, fun r hr j hj => (hy r hr j hj).trans (if_congr (by omega) rfl rfl)⟩
  · intro it it' y en ⟨e, hy⟩
    simp only [nunatak.keygen.Keygen.decapsulate_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, e, fun r hr j hj => (hy r hr j hj).trans (if_congr (by simp [hj]) rfl rfl)⟩


end Refine.Nunatak.Keygen
