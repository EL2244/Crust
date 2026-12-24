import Refine.RimeOpen.Proof.Opens
import Refine.RimeOpen.Proof.Release
import Refine.RimeOpen.Proof.ModelSign
/-! # open.rs: Sign -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample floorOn short Rime.le outcome sumTest steerAt
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
variable {r : open.OpenRevealed} {k : Token ℓ (φ.world κ)} {c : Content ℓ}
/-- Reading a Sign request. -/
theorem sign_parts (h : Ready O x g a) (r : open.OpenRevealed) (b : Slice U8) {P : Res (alloc.vec.Vec U8) → Prop}
    (bad : b.length ≠ 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) → P (.Err .Malformed))
    (good : ∀ (hd : Array U8 64#usize) (sds sigs : alloc.vec.Vec U8), bytes b.val = bytes hd.val ++ bytes sds.val ++ bytes sigs.val →
      sds.val.length = 48 * ℓ.t → sigs.val.length = 4627 * (ℓ.t - 1) → (¬ (dig hd = dig r.c.hd ∧ owns r.c.owner g a) → P (.Err .Refused)) ∧
        (dig hd = dig r.c.hd → owns r.c.owner g a → ∃ k c sd sig, IsRevealed O g a r k c ∧ Computes φ O ∧
          bytes sds.val = (listOf k.S.1).flatMap (fun j => B.bytes (n := 48) (sd j)) ∧
          bytes sigs.val = (listOf (k.S.1.erase a.i)).flatMap (fun j => B.bytes (n := 4627) (sig j)) ∧ ∀ z, Matches z
            (step O g a () (.sign k.u sd sig) (ofToken k (some c))).1 (signBlame O g a k.S c sd sig)
            (fun z rep => bytes z.val = signBytes rep ∧ z.val.length ≤ 2 ^ 20) → P z)) :
    open.Signer.open_sign x r b ⦃ P ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have ht := h.keyed.row.t
  have sg : params.SIGNATURE.val = 4627 := by unfold params.SIGNATURE; rfl
  unfold open.Signer.open_sign
  refine spec_bind (start_at b) fun r0 h0 => spec_bind (array_at h0 _) ?_
  rintro ⟨_, r1⟩ (⟨hd, rfl, h1⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad (by simp at c ⊢; omega)))
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = 48 * ℓ.t := by scalar_tac
  refine spec_bind (take_at h1 n) ?_
  rintro ⟨_, r2⟩ (⟨sds, rfl, h2, l2⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (wiped_spec _ _) fun sds' e' => ?_)
  rw [e']
  step as ⟨t1, ht1⟩
  have f1 : (core.convert.num.FromUsizeU16.from t1).val = ℓ.t - 1 := by scalar_tac
  step as ⟨m, hm⟩
  rw [sg, f1] at hm
  refine spec_bind (take_at h2 m) ?_
  rintro ⟨_, r3⟩ (⟨sigs, rfl, h3, l3⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad (by simp at c ⊢; omega)))
  refine try_ok _ _ (spec_bind (done_at h3) ?_)
  rintro _ (⟨rfl, e⟩ | ⟨rfl, c⟩)
  swap; · exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (bad (by simp at c ⊢; omega)))
  obtain ⟨g1, g2⟩ := good hd sds sigs (by simpa using e) (by omega) (by omega)
  refine try_ok _ _ ?_
  simp only [array_ne, bind_tc_ok]
  refine spec_ite (fun d => (spec_ok _).2 (g1 fun w => of_decide_eq_true d (Array.eq_iff _ _ |>.2 (dig_inj.2 w.1)))) fun d => ?_
  refine spec_bind (owns_spec h _) fun u hu => spec_ite (fun w => ?_) fun w => (spec_ok _).2 (g1 fun z => w (hu.2 z.2))
  obtain ⟨k, c, sd, sig, hr, hX, e1, e2, hP⟩ := g2 (congrArg dig (by simpa using d)) (hu.1 w)
  rw [step_sign, signBlame, runAs_eq, at_picks] at hP
  refine spec_bind (pads_spec hX h hr _ (by rw [deref_val]; exact e1)) fun z hz => ?_
  have o1 : Opens O g k.S c sd ↔ ((listOf k.S.1).find? fun j => decide ((hs O (.cm g.gid j k.S (sd j))).1 ≠ c.cms j)) = none := by
    simp only [Opens, List.find?_eq_none, mem_listOf, decide_eq_true_eq, ne_eq, not_not]
  have o2 : Cosigned g a k.S c sig ↔ ((listOf (k.S.1.erase a.i)).find? fun j => decide (¬ ∃ v ∈ g.vs j,
      φ.verify v (ascii "rime/open-65/session") (signed g.gid (j.val + 1) c.ct) (sig j) = true)) = none := by
    simp only [Cosigned, List.find?_eq_none, mem_listOf, decide_eq_true_eq, not_not]
  simp only [o1, o2] at hP
  generalize (listOf k.S.1).find? _ = u1 at hz hP
  rcases u1 with _ | j
  swap
  · obtain ⟨e, rfl, he⟩ := hz
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (hP _ (by rw [if_neg (by simp)]; exact ⟨e, rfl, he⟩)))
  obtain ⟨pads, rfl, hp⟩ := hz
  refine try_ok _ _ (spec_bind (cosigned_spec hX h hr _ (by rw [deref_val]; exact e2)) fun z hz => ?_)
  generalize (listOf (k.S.1.erase a.i)).find? _ = u2 at hz hP
  rcases u2 with _ | j
  swap
  · obtain ⟨e, rfl, he⟩ := hz
    exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 (hP _ (by rw [if_neg (by simp)]; exact ⟨e, rfl, he⟩)))
  obtain rfl : z = .Ok () := hz
  refine try_ok _ _ (spec_bind (steer_all_open hX h.keyed r.mu _ (by rw [deref_val]; exact hr.sum) _ (by rw [deref_val]; exact hp)) fun pk hk => ?_)
  rw [hr.mu] at hk
  replace hk : ArePicks g pk.deref.val c.mu (sumAt O g k.S c sd) (pickAt O g k.S c sd) := by rw [deref_val]; exact hk
  generalize pickAt O g k.S c sd = p at hk hP
  refine spec_bind (some_open hk) fun s hs' => spec_ite (fun e => ?_) fun e => (spec_ok _).2 (hP _ ?_)
  swap
  · rw [if_neg fun w => e (hs'.2 w.2.2.1), if_pos fun m => Option.not_isSome_iff_eq_none.1 fun w => e (hs'.2 ⟨m, w⟩)]; exact ⟨_, rfl, rfl⟩
  refine spec_bind (at_open h.keyed.row k.S.2 hr.c'.set h.party hr.c'.mem) fun pl hpl => spec_bind (h.scaled k.S _ hr.c'.set hr.c'.mem) fun sh hsh => ?_
  refine spec_bind (share_image_spec h.keyed h.party hr.c'.set hr.c'.mem) fun im him => spec_bind (z_open h.keyed.row hpl) fun z hz => ?_
  have sane := places_sane ℓ h.keyed.row.mem _ (List.mem_of_getElem? hpl)
  have zz : 2 ^ 30 ≤ z.val ∧ z.val < 2 ^ 60 := by rw [hz, Place.Z]; have := sane.1; have := sane.2.1; omega
  refine spec_bind (exps_spec z zz.1 zz.2) fun tb htb => spec_bind (nonces_spec h.keyed) fun nn hnn => ?_
  refine spec_bind (coins_spec hX _ _ nn (by omega)) fun co hco => ?_
  rw [hnn, h.root, hr.c'.tk] at hco
  refine spec_bind (outcomes_spec hX h hr _ ⟨hpl, hsh, him, hz ▸ htb, hco⟩ _ hk) fun o ⟨n1, n2⟩ => ?_
  refine spec_bind (place_at h.keyed.row hpl) fun q ⟨q1, q2⟩ => ?_
  refine spec_bind (sums_holds n2 ((List.length_filterMap_le ..).trans (by simp; omega)) h.keyed.row.level q2 _ q1.v) fun b3 e3 => ?_
  refine spec_bind (ct.open_spec _ _) fun b4 e4 => spec_ite (fun f => ?_) fun f => (spec_ok _).2 (hP _ ?_)
  · refine spec_bind (release_spec h hr o n1) fun out ho => (spec_ok _).2 (hP _ ?_)
    rw [if_pos ⟨rfl, rfl, hs'.1 e, e3 ▸ e4 ▸ f⟩]; exact ⟨_, rfl, ho⟩
  · obtain ⟨m, hm⟩ := hs'.1 e
    rw [if_neg fun w => f (by rw [e4, e3]; exact w.2.2.2), if_neg fun w => by rw [w m] at hm; cases hm]; exact ⟨_, rfl, rfl⟩
theorem sign_foreign (h : Ready O x g a) (hr : ¬ owns r.c.owner g a) (b : Slice U8) : open.Signer.open_sign x r b ⦃ Stops ⦄ :=
  sign_parts h r b (fun _ => .inl ⟨_, rfl, rfl⟩) fun _ _ _ _ _ _ => ⟨fun _ => .inr ⟨_, rfl, rfl⟩, fun _ w => absurd w hr⟩
theorem sign_short (h : Ready O x g a) (r : open.OpenRevealed) (b : Slice U8) (hb : b.length ≠ 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1)) :
    open.Signer.open_sign x r b ⦃ z => z = .Err .Malformed ⦄ :=
  sign_parts h r b (fun _ => rfl) fun _ _ _ e _ _ => absurd (by have := of_bytes e; simp at this ⊢; omega) hb
theorem sign_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed O g a r k c) (b : Slice U8) {u sd sig}
    (hb : bytes b.val = signRequestBytes u k.S a.i sd sig) : open.Signer.open_sign x r b ⦃ z => if u ≠ k.u then Refuses z .refused else
      Matches z (step O g a () (.sign u sd sig) (ofToken k (some c))).1 (signBlame O g a k.S c sd sig)
        fun z rep => bytes z.val = signBytes rep ∧ z.val.length ≤ 2 ^ 20 ⦄ := by
  have l1 : (listOf k.S.1).length = ℓ.t := by rw [listOf_length, k.S.2]
  have l2 : (listOf (k.S.1.erase a.i)).length = ℓ.t - 1 := by rw [listOf_length, Finset.card_erase_of_mem hr.c'.mem, k.S.2]
  refine sign_parts h r b (fun n => absurd ?_ n) fun hd sds sigs e s1 s2 => ?_
  · have := of_bytes hb
    rwa [signRequestBytes, List.length_append, List.length_append, row_length, row_length, l1, l2, length_B] at this
  rw [hb, signRequestBytes] at e
  obtain ⟨e, e3⟩ := List.append_inj e (by rw [List.length_append, row_length, l1]; simp [s1])
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  obtain rfl := dig_of e1.symm
  refine ⟨fun w => ?_, fun w _ => ⟨k, c, sd, sig, hr, hX, e2.symm, e3.symm, fun z hz => ?_⟩⟩
  · rw [if_pos fun e => w ⟨e.trans hr.c'.hd.symm, hr.c'.owner⟩]; exact ⟨_, rfl, rfl⟩
  · rw [w.trans hr.c'.hd, if_neg (not_not.2 rfl)]; exact hz
end Rime.Tie.OpenTie
