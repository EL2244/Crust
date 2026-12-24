import Refine.RimeOpen.Proof.Reveal
/-! # open.rs: the tests of Sign on seeds and signatures -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
section
omit X
/-- The number of the first listed party that fails, or 0. -/
def firstNo {n : ℕ} (l : List (Fin n)) (p : Fin n → Bool) : ℕ := (l.find? p).elim 0 (·.val + 1)
theorem first_spec {n : ℕ} {l : List (Fin n)} {p : Fin n → Bool} {m : ℕ} (hm : m < l.length) (f b : U16) (passes : Bool)
    (hf : f.val = firstNo (l.take m) p) (hb : IsParty b l[m]) (hp : passes = true ↔ ¬ p l[m] = true) :
    sets.first f b passes ⦃ r => r.val = firstNo (l.take (m + 1)) p ⦄ := by
  rw [firstNo, List.take_add_one, List.getElem?_eq_getElem hm, List.find?_append]
  unfold firstNo at hf
  unfold sets.first
  generalize (l.take m).find? _ = w at hf ⊢
  cases w with
  | some j =>
    rw [if_neg fun e => by rw [e] at hf; simp at hf]
    exact (spec_ok _).2 hf
  | none =>
    rw [if_pos (UScalar.eq_of_val_eq hf)]
    refine spec_ite (fun c => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_
    · simp [hp.1 c, hf]
    · simp [not_not.1 (mt hp.2 c), show b.val = _ from hb]
theorem party_at {n : ℕ} {ms : List U16} {l : List (Fin n)} (hm : AreParties ms l) {m : ℕ} (lt : m < l.length) : IsParty ms[m]! l[m] := by
  have l0 : ms.length = l.length := by simpa using congrArg List.length hm
  have := congrArg (·[m]?) hm
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l0 ▸ lt), Option.map_some] at this
  rw [IsParty, getElem!_pos _ _ (l0 ▸ lt)]; exact Option.some.inj this
end
variable {r : open.OpenRevealed} {k : Token ℓ (φ.world κ)} {c : Content ℓ}
theorem pads_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed O g a r k c) (sds : Slice U8) {sd : Fin ℓ.n → Seed}
    (h1 : bytes sds.val = (listOf k.S.1).flatMap fun j => (sd j).bytes) : open.Signer.open_pads x r sds ⦃ z =>
      ((listOf k.S.1).find? fun j => decide ((hs O (.cm g.gid j k.S (sd j))).1 ≠ c.cms j)).elim
        (∃ p, z = .Ok p ∧ AreLivePads O g.gid k.S c.pick p.val (listOf k.S.1) sd)
        fun _ => Refuses z .coordinator ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem
  have h2 := hr.cms
  rw [members_eq] at h2
  have lS : (listOf k.S.1).length = ℓ.t := by rw [listOf_length, k.S.2]
  have l1 := of_bytes h1; have l2 := of_bytes h2
  rw [row_length] at l1 l2
  unfold open.Signer.open_pads
  refine spec_bind (members_model (n := ℓ.n) (by omega) hr.c'.set) fun ms hm => ?_
  generalize listOf k.S.1 = l at *
  have l0 : ms.val.length = l.length := by simpa using congrArg List.length hm
  let p (j : Fin ℓ.n) : Bool := decide ((hs O (.cm g.gid j k.S (sd j))).1 ≠ c.cms j)
  let I (m : ℕ) (s : alloc.vec.Vec (alloc.vec.Vec U8) × U16) : Prop := AreLivePads O g.gid k.S c.pick s.1.val (l.take m) sd ∧
    s.2.val = firstNo (l.take m) p
  unfold open.Signer.open_pads_loop
  refine spec_bind (index_loop _ I (I l.length) _ _ _ (by simp) ⟨.nil, rfl⟩ ?_ ?_) ?_
  · rintro m it it' ⟨pads, bad⟩ hm' e ⟨i1, i2⟩
    have lt : m.val < l.length := by simpa [l0] using hm'
    dsimp only at i1 i2
    have lp : pads.val.length = m.val := by simpa [lt.le] using i1.length_eq
    have get : l[m.val]? = some l[m.val] := List.getElem?_eq_getElem lt
    have par := party_at hm lt
    unfold open.Signer.open_pads_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index ms m (by omega)) fun j hj => ?_
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨s, hs', _⟩
    refine spec_bind (commitment_spec hX h.keyed (hj ▸ par) hr.c'.set s (x := sd l[m.val]) (by
      rw [hs', List.slice, bytes_take, bytes_drop, h1, e1, show a3.val - 48 * m.val = 48 by omega, row_slot _ _ get])) fun st est => ?_
    have ls := of_bytes est
    rw [cm_length] at ls
    refine spec_bind (vec_index ms m (by omega)) fun j' hj' => ?_
    step as ⟨s1, hs1, _⟩
    step as ⟨b1, f1⟩
    step as ⟨b2, f2⟩
    step as ⟨b3, f3⟩
    step as ⟨s2, hs2, _⟩
    rw [slice_eq, bind_tc_ok]
    refine spec_bind (first_spec lt bad j' _ i2 (hj' ▸ par) ?_) fun u hu => ?_
    · rw [decide_eq_true_eq, ← Rust.bytes_inj, hs2, List.slice, bytes_take, bytes_drop, h2, f1, show b3.val - 64 * m.val = 64 by omega,
        row_slot _ _ get, hs1, List.slice, bytes_take, bytes_drop, est, List.drop_zero, Nat.sub_zero]
      erw [cm_take]
      rw [inj_B, decide_eq_true_eq, not_not]
    refine spec_bind (live_pad_spec h.keyed _ (by rw [deref_val]; exact est) _ (by rw [deref_val]; exact hr.live)) fun w hw => ?_
    step as ⟨pads', hp⟩
    refine ⟨_, rfl, ?_, hu⟩
    dsimp only
    rw [hp, List.take_add_one, get]
    exact List.rel_append i1 (.cons hw .nil)
  · rintro it it' ⟨pads, bad⟩ e hI
    unfold open.Signer.open_pads_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l0] using hI⟩
  rintro ⟨pads, bad⟩ ⟨p1, p2⟩
  dsimp only at p1 p2 ⊢
  rw [List.take_length] at p1 p2
  unfold firstNo at p2
  show (if bad = 0#u16 then ok (.Ok pads) else ok (.Err .Coordinator) : Result (Res _)) ⦃ _ ⦄
  simp only [p] at p2
  generalize l.find? _ = z at p2 ⊢
  cases z with
  | none => rw [if_pos (show bad = 0#u16 from UScalar.eq_of_val_eq p2)]; exact (spec_ok _).2 ⟨_, rfl, p1⟩
  | some j =>
    have p2' : bad.val = j.val + 1 := p2
    rw [if_neg fun e => by rw [e] at p2'; simp at p2']
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem cosigned_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed O g a r k c) (sigs : Slice U8) {sig : Fin ℓ.n → B 4627}
    (h1 : bytes sigs.val = (listOf (k.S.1.erase a.i)).flatMap fun j => (sig j).bytes) : open.Signer.cosigned x r sigs ⦃ z =>
      ((listOf (k.S.1.erase a.i)).find? fun j => decide (¬ ∃ v ∈ g.vs j,
        φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true)).elim (z = .Ok ())
        fun _ => Refuses z .coordinator ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem
  have l1 := of_bytes h1
  rw [row_length] at l1
  have lS : (listOf (k.S.1.erase a.i)).length ≤ 5 := by
    rw [listOf_length]; exact (Finset.card_erase_le.trans k.S.2.le).trans (show ℓ.t ≤ 5 by omega)
  have o := others_in_model (n := ℓ.n) (by omega) hr.c'.set h.party
  unfold sets.others_in at o
  unfold open.Signer.cosigned
  simp only [← LawfulMonad.bind_assoc] at o ⊢
  refine spec_bind (spec_bind o fun ms hm => ?_) (Pₘ := fun f : U16 => f.val = firstNo (listOf (k.S.1.erase a.i)) fun j => decide (¬ ∃ v ∈ g.vs j,
    φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true)) fun f hf => ?_
  · generalize listOf (k.S.1.erase a.i) = l at *
    have l0 : ms.val.length = l.length := by simpa using congrArg List.length hm
    have sg : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
    unfold open.Signer.cosigned_loop
    refine index_loop _ (fun m (f : U16) => f.val = firstNo (l.take m) fun j => decide (¬ ∃ v ∈ g.vs j,
      φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro m it it' bad hm' e i2
      have lt : m.val < l.length := by simpa [l0] using hm'
      have get : l[m.val]? = some l[m.val] := List.getElem?_eq_getElem lt
      have par := party_at hm lt
      unfold open.Signer.cosigned_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨a1, e1⟩
      step as ⟨a2, e2⟩
      step as ⟨a3, e3⟩
      rw [sg] at e1 e3
      step as ⟨s, hs', _⟩
      refine spec_bind (vec_index ms m (by omega)) fun j hj => spec_bind (vec_index ms m (by omega)) fun j' hj' => ?_
      refine spec_bind (signed_session_spec hX h.keyed (hj' ▸ par) r.ssid s (x := sig l[m.val]) (by
        rw [hs', List.slice, bytes_take, bytes_drop, h1, e1, show a3.val - 4627 * m.val = 4627 by omega, row_slot _ _ get])) fun u hu => ?_
      rw [hr.ssid] at hu
      exact spec_bind (first_spec lt bad j u i2 (hj ▸ par) (hu.trans (by rw [decide_eq_true_eq, not_not]; rfl))) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
    · intro it it' bad e hI
      unfold open.Signer.cosigned_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l0] using hI⟩
  unfold firstNo at hf
  generalize List.find? _ (listOf (k.S.1.erase a.i)) = z at hf ⊢
  cases z with
  | none => rw [if_pos (show f = 0#u16 from UScalar.eq_of_val_eq hf)]; exact (spec_ok _).2 rfl
  | some j =>
    have p2' : f.val = j.val + 1 := hf
    rw [if_neg fun e => by rw [e] at p2'; simp at p2']
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Tie.OpenTie
