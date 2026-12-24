import Refine.Graupel.Proof.Signer
import Refine.Graupel.Proof.Calls
/-! # The replies that the coordinator reads -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable {n : ℕ}
@[simp] theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = .ok (.Continue x) := rfl
@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = .ok (.Break (.Err e)) := rfl
@[simp] theorem residual_err (T : Type) (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort)
      (.Err e) = .ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-! ## Constants -/
@[step] theorem len_k_spec : fips.LEN_K ⦃ x => x.val = 1536 ⦄ := by unfold fips.LEN_K; step*
@[step] theorem len_l_spec : fips.LEN_L ⦃ x => x.val = 1280 ⦄ := by unfold fips.LEN_L; step*
@[step] theorem rounded_spec : pick.ROUNDED ⦃ x => x.val = 2 ^ 14 ⦄ := by unfold pick.ROUNDED; step*
@[step] theorem modulus_spec : lock.MODULUS ⦃ x => x.val = 2 ^ 11 ⦄ := by unfold lock.MODULUS; step*
@[step] theorem q_spec : fips.Q ⦃ x => x.val = q ⦄ := by unfold fips.Q mldsa.ring.Q; simp [q]
@[step] theorem p4_spec : gate.P4 ⦃ x => x.val = P4 ⦄ := by unfold gate.P4 gate.P; step*
@[step] theorem v_share_spec : session.V_SHARE ⦃ x => x.val = 2 ^ 8 * P4 ⦄ := by
  unfold session.V_SHARE session.GUARD; step*
@[step] theorem z_share_spec : session.Z_SHARE ⦃ x => x.val = 2 ^ 8 * q ⦄ := by
  unfold session.Z_SHARE session.GUARD; step*
@[step] theorem w_bytes_spec : session.W_BYTES ⦃ x => x.val = 2688 ⦄ := by
  unfold session.W_BYTES; step*; simp only [*]; decide +kernel
@[step] theorem v_bytes_spec : session.V_BYTES ⦃ x => x.val = 5 ⦄ := by
  unfold session.V_BYTES; step*; simp only [*]; decide +kernel
@[step] theorem v_share_bytes_spec : session.V_SHARE_BYTES ⦃ x => x.val = 6 ⦄ := by
  unfold session.V_SHARE_BYTES; step*; simp only [*]; decide +kernel
@[step] theorem z_bytes_spec : session.Z_BYTES ⦃ x => x.val = 4960 ⦄ := by
  unfold session.Z_BYTES; step*; simp only [*]; decide +kernel

/-! ## Places -/
theorem take_succ {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) : S.sort.take (place S j + 1) = S.sort.take (place S j) ++ [j] := by
  rw [List.take_add_one, sort_place h]; rfl
theorem take_all (S : Finset (Fin n)) : S.sort.take #S = S.sort := List.take_of_length_le (by simp)
theorem filter_succ {S : Finset (Fin n)} {j : Fin n} (h : j ∈ S) :
    {i ∈ S | place S i < place S j + 1} = insert j {i ∈ S | place S i < place S j} := by
  ext i
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hi, h'⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
    · exact .inr ⟨hi, h'⟩
    · exact .inl (Option.some.inj ((sort_place hi).symm.trans (h' ▸ sort_place h)))
  · rintro (rfl | ⟨hi, h'⟩)
    exacts [⟨h, by omega⟩, ⟨hi, by omega⟩]
theorem filter_all (S : Finset (Fin n)) : {i ∈ S | place S i < #S} = S := filter_true_of_mem fun _ => place_lt
theorem place_inj {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (h : place S i = place S j) : i = j :=
  Option.some.inj ((sort_place hi).symm.trans (h ▸ sort_place hj))

/-! ## Replies -/
/-- The reply of party j. -/
def msg (x : Replies) (S : Finset Party) (j : Party) : Bytes := bytes (x.val[place S j]!).val
theorem msg_eq {x : Replies} {S : Finset Party} {j : Party} {k : ℕ} (hk : place S j = k) (h : k < x.val.length) :
    bytes x.val[k].val = msg x S j := by subst hk; rw [msg, getElem!_pos x.val _ h]
theorem sent_iff {x : Replies} {S : Finset Party} {f : Party → Option Bytes} :
    Sent x S f ↔ x.length = #S ∧ ∀ j ∈ S, f j = some (msg x S j) := by
  constructor
  · intro h
    have hl : x.val.length = #S := by simpa using congrArg List.length h
    refine ⟨hl, fun j hj => ?_⟩
    have e := congrArg (·[place S j]?) h
    have := place_lt hj
    simp only [List.getElem?_map, sort_place hj, Option.map_some, List.getElem?_eq_getElem (hl ▸ this)] at e
    rw [← Option.some.inj e, msg_eq rfl]
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simpa using hl) fun k h1 h2 => ?_
    obtain ⟨j, hj, rfl⟩ := exists_place (S := S) (k := k) (by simpa using h2)
    have := sort_place hj
    rw [List.getElem?_eq_some_iff] at this
    simp only [List.getElem_map, this.2, h j hj]
    rw [msg_eq rfl]
theorem sized_iff {x : Replies} {S : Finset Party} {c : ℕ} :
    Sized x S c ↔ x.length = #S ∧ ∀ j ∈ S, (msg x S j).length = c := by
  refine and_congr_right fun hl => ⟨fun h j hj => ?_, fun h y hy => ?_⟩
  · have := place_lt hj
    rw [← msg_eq rfl (show place S j < x.val.length by scalar_tac), bytes_length]
    exact h _ (List.getElem_mem _)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨j, hj, rfl⟩ := exists_place (S := S) (k := k) (hl ▸ hk)
    have := h j hj
    rwa [← msg_eq rfl hk, bytes_length] at this

@[step] theorem replies_of_spec (x : Replies) (signers length : Usize) (S : Finset Party) (h : signers.val = #S) :
    coordinator.replies_of x signers length ⦃ out => out = if Sized x S length.val then .Ok () else .Err .Malformed ⦄ := by
  unfold coordinator.replies_of
  by_cases hl : x.length = #S
  swap
  · rw [if_pos (by scalar_tac), if_neg fun h => hl h.1]; simp
  · rw [if_neg (by scalar_tac)]
    unfold coordinator.replies_of_loop
    refine spec_bind (all_loop _ (fun i => (x.val[i]!).length = length.val) _ _ _ (by simp) ?_ ?_) ?_
    · intro i it it' good _ hi e
      simp only [coordinator.replies_of_loop.body, e, bind_tc_ok]
      have : i.val < x.val.length := by scalar_tac
      step*
      all_goals exact ⟨_, rfl, by simp [*, List.getElem?_eq_getElem this, UScalar.eq_equiv]⟩
    · intro it it' good e
      simp [coordinator.replies_of_loop.body, e]
    · intro fit hf
      have : Sized x S length.val ↔ fit = true := by
        rw [hf]; refine ⟨fun h => ⟨rfl, fun j _ hj => ?_⟩, fun h => ⟨hl, fun y hy => ?_⟩⟩
        · have : j < x.val.length := by scalar_tac
          rw [getElem!_pos x.val _ this]; exact h.2 _ (List.getElem_mem _)
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
          have := h.2 k (by simp) (by scalar_tac)
          rwa [getElem!_pos x.val _ hk] at this
      cases fit <;> simp [this]

@[step] theorem joined_spec (x : Replies) (S : Finset Party) (c : ℕ) (h : Sized x S c) (hc : c ≤ 2 ^ 20) :
    coordinator.joined x ⦃ out => bytes out.val = S.sort.flatMap (msg x S) ⦄ := by
  obtain ⟨hl, hm⟩ := sized_iff.1 h
  have := card_le S; have := usize_big
  unfold coordinator.joined coordinator.joined_loop
  refine index_loop _ (fun k out => bytes out.val = (S.sort.take k).flatMap (msg x S) ∧ out.val.length = c * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hi hn ⟨e, el⟩
    have h1 : k.val < x.val.length := by scalar_tac
    obtain ⟨j, hj, hk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have h2 := h.2 _ (List.getElem_mem h1)
    have : c * (k.val + 1) ≤ 2 ^ 20 * 128 := Nat.mul_le_mul hc (by scalar_tac)
    rw [Nat.mul_succ] at this
    simp only [coordinator.joined_loop.body, hn, bind_tc_ok]
    step as ⟨v, hv⟩
    have : out.val.length + v.deref.val.length ≤ Usize.max := by rw [deref_val, hv, el]; scalar_tac
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ho, bytes_append, e, ← hk, take_succ hj, deref_val, hv, msg_eq hk]; simp
    · rw [ho, List.length_append, el, deref_val, hv, Nat.mul_succ]; congr 1
  · rintro it it' out hn ⟨e, -⟩
    simp only [coordinator.joined_loop.body, hn, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [e, show x.len.val = #S by scalar_tac, take_all]

/-- The bytes of a string from a place on. -/
abbrev part (y : Bytes) (a length : ℕ) : Bytes := (y.drop a).take length
theorem vals_zero (n m k : ℕ) (h : k ≤ n) : (vals (0 : Fin n → ZMod m)).take k = List.replicate k 0 :=
  List.ext_getElem (by simp [vals, h]) fun i _ _ => by simp [vals]
theorem exists_vals_take {m : ℕ} [NeZero m] (l : List ℕ) (hl : l.length ≤ n) (h : ∀ y ∈ l, y < m) :
    ∃ v : Fin n → ZMod m, (vals v).take l.length = l := by
  obtain ⟨v, hv⟩ := exists_vals (n := n) (m := m) (l ++ List.replicate (n - l.length) 0) (by simp; omega) fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    exacts [h y hy, by rw [List.eq_of_mem_replicate hy]; exact Nat.pos_of_neZero m]
  exact ⟨v, by rw [hv]; simp⟩

theorem sum_spec (x : Replies) (a count : Usize) (modulus : U64) (S : Finset Party) (n m c : ℕ) [NeZero m]
    (hm : modulus.val = m) (hf : Fit m) (h2 : 2 ≤ m) (hn : count.val ≤ n) (hc : count.val ≤ 2 ^ 24) (hs : Sized x S c)
    (ha : a.val + (count.val * (m - 1).size + 7) / 8 ≤ c) : coordinator.sum x a count modulus ⦃ out =>
      let Good (j : Party) (v : Fin n → ZMod m) :=
        pack m ((vals v).take count.val) = part (msg x S j) a.val ((count.val * (m - 1).size + 7) / 8)
      (∀ w : Party → Fin n → ZMod m, (∀ j ∈ S, Good j (w j)) →
        ∃ t, out = .Ok t ∧ nats t.val = (vals (∑ j ∈ S, w j)).take count.val) ∧
      ((¬ ∀ j ∈ S, ∃ v, Good j v) → out = .Err .Malformed) ⦄ := by
  subst hm
  obtain ⟨hl, -⟩ := sized_iff.1 hs
  have hb : 2 ≤ modulus.val ∧ modulus.val ≤ 2 ^ 62 := ⟨h2, hf.2.1.le⟩
  unfold coordinator.sum
  step as ⟨length, hlen⟩
  step as ⟨total, ht, ht'⟩
  rw [← hlen] at ha ⊢
  set Good := fun (j : Party) (v : Fin n → ZMod modulus.val) =>
    pack modulus.val ((vals v).take count.val) = part (msg x S j) a.val length.val with hG
  unfold coordinator.sum_loop
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => s.1.length = count.val ∧
      (∀ y ∈ s.1.val, y.val < modulus.val) ∧ (s.2 ↔ ∀ j ∈ S, place S j < k → ∃ v, Good j v) ∧
      ∀ w : Party → Fin n → ZMod modulus.val, (∀ j ∈ S, Good j (w j)) →
        nats s.1.val = (vals (∑ j ∈ S with place S j < k, w j)).take count.val)
    (fun s => (s.2 ↔ ∀ j ∈ S, ∃ v, Good j v) ∧ ∀ w : Party → Fin n → ZMod modulus.val, (∀ j ∈ S, Good j (w j)) →
        nats s.1.val = (vals (∑ j ∈ S, w j)).take count.val) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨by simpa using ht', fun y hy => ?_, by simp, fun w _ => ?_⟩
    · rw [ht] at hy; rw [List.eq_of_mem_replicate hy]; exact hf.1
    · simp only [ht]; rw [show (0#usize).val = 0 from rfl]; simp [vals_zero _ _ _ hn, nats]
  · rintro k it it' ⟨total, read⟩ hi hnx ⟨e1, e2, e3, e4⟩
    have h1 : k.val < x.val.length := by scalar_tac
    obtain ⟨j, hj, hk⟩ := exists_place (S := S) (k := k.val) (by scalar_tac)
    have h2 := hs.2 _ (List.getElem_mem h1)
    simp only [coordinator.sum_loop.body, hnx, bind_tc_ok]
    step as ⟨v, hv⟩
    have : v.val.length ≤ Usize.max := v.property
    step as ⟨i1, hi1⟩
    step as ⟨s, hs1, hs2⟩
    have es : bytes s.val = part (msg x S j) a.val length.val := by
      rw [← msg_eq hk h1, ← hv, hs1, List.slice, bytes_take, bytes_drop]; congr 1; omega
    step as ⟨values, hval⟩
    have step3 (b : Bool) (hb : b ↔ ∃ v, Good j v) : ((read && b) ↔ ∀ i ∈ S, place S i < k.val + 1 → ∃ v, Good i v) := by
      rw [Bool.and_eq_true, e3, hb]
      refine ⟨fun ⟨p, q⟩ i hi h => ?_, fun h => ⟨fun i hi h' => h i hi (by omega), h j hj (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      exacts [p i hi h, place_inj hi hj (h.trans hk.symm) ▸ q]
    cases values with
    | Err e =>
      have bad : ¬ ∃ v, Good j v := fun ⟨v, hv⟩ => hval.2 _ (by simp [vals_length, hn])
        (fun y hy => vals_lt v y (List.mem_of_mem_take hy)) (hv.trans es.symm)
      have := step3 false (by simpa using bad)
      cases read <;> simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Bool.false_eq_true, if_false] <;>
        exact ⟨_, rfl, e1, e2, by simpa using this, fun w hw => absurd ⟨_, hw j hj⟩ bad⟩
    | Ok vs =>
      obtain ⟨l1, l2, l3⟩ := hval
      have l4 : ∀ y ∈ nats vs.val.val, y < modulus.val := by simpa [nats] using l2
      obtain ⟨u, hu⟩ := exists_vals_take (n := n) (nats vs.val.val) (by simpa [l1] using hn) l4
      rw [Rust.nats_length, show vs.val.val.length = count.val from l1] at hu
      have := step3 true (by simpa using ⟨u, by rw [hG]; simp only; rw [hu, l3, es]⟩)
      refine spec_bind (Pₘ := fun b => b = (read && true)) (by cases read <;> simp [core.result.Result.is_ok]) ?_
      rintro _ rfl
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (add_all_spec _ _ _ hf (e1.trans (l1.symm.trans (congrArg List.length (deref_val _)).symm)) e2
        (by rw [deref_val]; exact l2)) fun r hr => ?_
      have hr : nats r.val = List.zipWith (fun x y => (x + y) % modulus.val) (nats total.val) (nats vs.val.val) := by
        rw [deref_val] at hr; exact hr
      refine (spec_ok _).2 ⟨_, rfl, ?_, fun y hy => ?_, this, fun w hw => ?_⟩
      · have := congrArg List.length hr
        simp only [Rust.nats_length, List.length_zipWith] at this
        exact this.trans (by rw [show total.val.length = _ from e1, show vs.val.val.length = _ from l1, min_self])
      · have : y.val ∈ nats r.val := List.mem_map_of_mem hy
        rw [hr] at this
        obtain ⟨i, _, e⟩ := List.getElem_of_mem this
        rw [← e, List.getElem_zipWith]; exact Nat.mod_lt _ hf.1
      · have e5 : nats vs.val.val = (vals (w j)).take count.val :=
          pack_inj (by simp [vals_length, hn]; exact l1) l4 (fun y hy => vals_lt _ y (List.mem_of_mem_take hy))
            (l3.trans (es.trans (hw j hj).symm))
        refine hr.trans ?_
        rw [show nats total.val = _ from e4 w hw, e5, zipWith_add_vals, ← hk, filter_succ hj, sum_insert (by simp), add_comm]
  · rintro it it' ⟨total, read⟩ hnx ⟨-, -, e3, e4⟩
    simp only [coordinator.sum_loop.body, hnx, bind_tc_ok]
    have : x.len.val = #S := by scalar_tac
    rw [this] at e3 e4
    refine ⟨_, rfl, e3.trans ⟨fun h j hj => h j hj (place_lt hj), fun h j hj _ => h j hj⟩, fun w hw => ?_⟩
    rw [e4 w hw, filter_all]
  · rintro ⟨total, read⟩ ⟨e3, e4⟩
    cases read
    · simp only [Bool.false_eq_true, false_iff] at e3
      refine (spec_ok _).2 ?_
      exact ⟨fun w hw => absurd (fun j hj => ⟨_, hw j hj⟩) e3, fun _ => rfl⟩
    · simp only [true_iff] at e3
      refine (spec_ok _).2 ?_
      exact ⟨fun w hw => ⟨_, rfl, e4 w hw⟩, fun h => absurd e3 h⟩
end Refine.Graupel.Coord
