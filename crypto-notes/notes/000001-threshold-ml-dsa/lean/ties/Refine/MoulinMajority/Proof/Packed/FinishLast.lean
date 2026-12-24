import Refine.MoulinMajority.Proof.Packed.FinishFold
open Common MoulinMajority MoulinMajority.Check MoulinMajority.Packed
/-! # The last list of a packed batch -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Moulin.Fold (Tab tab_vec tab_slice)
open Refine.Moulin.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}

theorem fps_quads {a b : K} {u v : Kp} (ha : KIs a u) (hb : KIs b v) (w : Kp) : Fps (a.val ++ b.val) 16 (flatten (nth ![u, v, w])) :=
  Fps.append (n := 8) (m := 8) ((kis_fps ha).congr fun c hc => (Check.quads_at (nth ![u, v, w]) 0 hc).symm.trans (by rw [Nat.mul_zero, Nat.zero_add]))
    ((kis_fps hb).congr fun c hc => (Check.quads_at (nth ![u, v, w]) 1 hc).symm)
/-- The two values of a part after the second fold. -/
theorem left_spec {P : Plan} (hP : Eng.Sized P) {v : alloc.vec.Vec Both} (j : Usize) {y : Both} (hy : v.val[j.val]? = some y) {M : MClaim}
    (h : FoldedIs y P.k2 M) {r : K} {ρ : Kp} (hr : KIs r ρ) {β : Type} {k : secret.Secret (alloc.vec.Vec U64) → Result β} {post : β → Prop}
    (hk : ∀ z : alloc.vec.Vec U64, (∀ μ τ w, Fps z.val 16 (flatten (nth ![(P.fourth.folded M μ τ ρ).x 0, (P.fourth.folded M μ τ ρ).y 0, w]))) →
      k z ⦃ post ⦄) : (do
      let a1 ← v.index_usize j
      let s2 ← Array.index_usize a1 0#usize
      let e ← fold.second_fold r (alloc.vec.Vec.deref s2)
      let v2 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone (Array.to_slice e)
      let a2 ← v.index_usize j
      let s5 ← Array.index_usize a2 1#usize
      let e1 ← fold.second_fold r (alloc.vec.Vec.deref s5)
      let left1 ← secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes v2 (Array.to_slice e1)
      k left1) ⦃ post ⦄ := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have := Rust.usize_big
  simp only [vec_at' v j hj, bind_tc_ok]
  step as ⟨s, hs⟩
  refine spec_bind (Eng.second_fold_spec P hP hr (by rw [deref_val, hs]; exact h.1)) fun a ha => spec_bind (fp_to_vec _) fun u hu => ?_
  step as ⟨s1, hs1⟩
  refine spec_bind (Eng.second_fold_spec P hP hr (by rw [deref_val, hs1]; exact h.2)) fun b hb =>
    spec_bind (secret_extend _ (fun _ => rfl) u _ (by rw [hu]; simp; omega)) fun z hz => hk z fun μ τ w => ?_
  rw [hz, hu, to_slice_val, to_slice_val]; exact fps_quads ha hb w
theorem pack_cat (m : ℕ) (F : Form) (u w : Vals) : MoulinMajority.pack ((false, m) :: F) (cat (m, 0) u w) = MoulinMajority.pack [(false, m)] u ++ MoulinMajority.pack F w := by
  rw [show (false, m) :: F = [(false, m)] ++ F from rfl, pack_app, show Form.span [(false, m)] = (m, 0) by simp [Form.span, span], skip_cat]
  refine congrArg (· ++ MoulinMajority.pack F w) ?_
  exact Byte.pack_congr [(false, m)] _ _ (fun k hk => if_pos (by simpa [Form.span, span] using hk)) fun k hk => by simp [Form.span, span] at hk
theorem pack_gate (a b : Kp) (f w : Vals) (F : Form) : MoulinMajority.pack ([(false, 16), (false, 8)] ++ F) (cat (24, 0) (ofP (flatten (nth ![a, b, quad f 0]))) w) =
    MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![a, b, quad f 0]))) ++ MoulinMajority.pack [(false, 8)] f ++ MoulinMajority.pack F w := by
  rw [pack_app, show Form.span [(false, 16), (false, 8)] = (24, 0) from rfl, skip_cat,
    show ([(false, 16), (false, 8)] : Form) = [(false, 16)] ++ [(false, 8)] from rfl, pack_app]
  refine congrArg (· ++ MoulinMajority.pack F w) (congrArg₂ (· ++ ·) ?_ ?_)
  · exact Byte.pack_congr [(false, 16)] _ _ (fun k hk => if_pos (show k < 24 by change k < 16 at hk; omega)) fun k hk => absurd hk (Nat.not_lt_zero _)
  · refine Byte.pack_congr [(false, 8)] _ _ (fun k hk => ?_) fun k hk => absurd hk (Nat.not_lt_zero _)
    change k < 8 at hk
    exact (if_pos (show 16 + k < 24 by omega)).trans ((Check.quads_at _ 2 hk).trans
      ((Check.nth_quadAt (fun k => (f k).1) 0 hk).trans (by rw [Nat.zero_add])))
theorem last_loop_spec {P : Plan} (hP : Eng.Sized P) {v : alloc.vec.Vec Both} {zs : Array K 1#usize} {h : alloc.vec.Vec K}
    {fits : Array (secret.Secret (alloc.vec.Vec U8)) 2#usize} {r : K} {ρ : Kp} (hr : KIs r ρ) {M M' : MClaim} {μ τ} {f0 f1 : Vals} (h2 : v.val.length ≤ 2)
    (h0 : 0 < v.val.length → (∃ y, v.val[0]? = some y ∧ FoldedIs y P.k2 M) ∧ bytes (fits.val[0]'(by simp)).val = MoulinMajority.pack [(false, 8)] f0)
    (h1' : 1 < v.val.length → ((∃ y, v.val[1]? = some y ∧ FoldedIs y P.k2 M') ∧ KIs (zs.val[0]'(by simp)) M'.z) ∧
      KsAre h.val (2 * P.k2) (fun e => nth τ e + μ e) ∧ bytes (fits.val[1]'(by simp)).val = MoulinMajority.pack [(false, 8), (true, 16)] f1) {A B : Bytes}
    (hA : A = MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![(P.fourth.folded M 0 0 ρ).x 0, (P.fourth.folded M 0 0 ρ).y 0, quad f0 0]))) ++ MoulinMajority.pack [(false, 8)] f0)
    (hB : B = MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![(P.fourth.folded M' μ τ ρ).x 0, (P.fourth.folded M' μ τ ρ).y 0, (P.fourth.folded M' μ τ ρ).z]))) ++
      MoulinMajority.pack [(false, 8), (true, 16)] f1) : packed.finish.Packed.last_loop ⟨0#usize, v.len⟩ v zs h fits r (alloc.vec.Vec.new U8) ⦃ z =>
      bytes (alloc.vec.Vec.val z) = ([A, B].take v.val.length).flatten ⦄ := by
  have := Rust.usize_big
  unfold packed.finish.Packed.last_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => bytes z.val = ([A, B].take k).flatten) _ 0#usize v.len _ (by simp) rfl ?_ ?_
  · intro k it it' z hk u h1
    have hk : k.val < v.val.length := by simpa using hk
    have fin (left : alloc.vec.Vec U64) {m : ℕ} {w : Vals} (hl : Fps left.val m fun k => (w k).1) (hm : m ≤ 24) {F : Form} {g : Vals}
        (hk2 : k.val < 2) (hF : bytes (fits.val[k.val]'(by simpa using hk2)).val = MoulinMajority.pack F g) (sz : F.size ≤ 100) (lz : z.val.length ≤ 1000)
        (eq : ([A, B].take (k.val + 1)).flatten = ([A, B].take k.val).flatten ++ (MoulinMajority.pack [(false, m)] w ++ MoulinMajority.pack F g)) : (do
          let s9 ← channel.entry field.Fp.Insts.Moulin_coreFieldScalar left.deref
          let points1 ← secret.SecretVec.extend_from_slice moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes z (alloc.vec.Vec.deref s9)
          let s11 ← Array.index_usize fits k
          let points2 ← secret.SecretVec.extend_from_slice moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes points1 (alloc.vec.Vec.deref s11)
          .ok (ControlFlow.cont (it', points2)) : Result (ControlFlow (Span × secret.Secret (alloc.vec.Vec U8)) (secret.Secret (alloc.vec.Vec U8)))) ⦃ r =>
          ∃ z' : alloc.vec.Vec U8, r = .cont (it', z') ∧ bytes z'.val = ([A, B].take (k.val + 1)).flatten ⦄ := by
      refine spec_bind (entry_p (by rwa [deref_val]) (by omega)) fun (s : alloc.vec.Vec U8) (hs : bytes s.val = _) => ?_
      have ls : s.val.length ≤ 200 := by rw [Check.packed_le hs]; simp [Form.size, MoulinMajority.width]; omega
      refine spec_bind (join_bytes z _ (by rw [deref_val]; omega)) fun (z1 : alloc.vec.Vec U8) (hz1 : bytes z1.val = _) => ?_
      step as ⟨s1, hs1⟩
      subst hs1
      have l1 : z1.val.length ≤ 1200 := by rw [← bytes_length, hz1, deref_val]; simp; omega
      refine spec_bind (join_bytes z1 _ (by rw [deref_val, Check.packed_le hF]; omega)) fun z2 hz2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hz2, hz1, deref_val, deref_val, h1, hs, hF, eq, List.append_assoc]
    simp only [packed.finish.Packed.last_loop.body, u, secret_deref, secret_new, Std.lift, bind_tc_ok, uncurry_apply_pair,
      alloc.vec.Vec.index_slice_index]
    by_cases k0 : k.val = 0
    · obtain ⟨⟨a, ea, ha⟩, hf⟩ := h0 (by omega)
      refine left_spec hP k (k0 ▸ ea) ha hr fun left hl => ?_
      rw [if_neg (fun u => by rw [u] at k0; cases k0), bind_tc_ok]
      refine fin left (w := ofP (flatten (nth ![(P.fourth.folded M 0 0 ρ).x 0, (P.fourth.folded M 0 0 ρ).y 0, quad f0 0]))) (hl 0 0 _) (by omega) (by omega)
        (by simp only [k0]; exact hf) (by decide) ?_ (by rw [k0, ← hA]; exact List.append_nil _)
      rw [← bytes_length, h1, k0]; simp
    · have k1 : k.val = 1 := by omega
      obtain ⟨⟨⟨a, ea, ha⟩, hz⟩, hh, hf⟩ := h1' (by omega)
      refine left_spec hP k (k1 ▸ ea) ha hr fun left hl => ?_
      rw [if_pos (UScalar.eq_of_val_eq k1)]
      have ll := (hl 0 0 0).1
      simp only [LawfulMonad.bind_assoc]
      step as ⟨z0, hz0⟩
      refine spec_bind (Eng.second_value_spec _ hP hr (hz0 ▸ hz) (by rw [deref_val]; exact hh)) fun z1 hz1 =>
        spec_bind (secret_extend _ (fun _ => rfl) left _ (by simp; omega)) fun l2 hl2 => ?_
      refine fin l2 (m := 24) (w := ofP (flatten (nth ![(P.fourth.folded M' μ τ ρ).x 0, (P.fourth.folded M' μ τ ρ).y 0, (P.fourth.folded M' μ τ ρ).z]))) ?_ le_rfl (by omega)
        (by simp only [k1]; exact hf) (by decide) ?_ (by rw [k1, ← hB]; simp)
      · rw [hl2, to_slice_val]
        exact Fps.append (n := 16) (m := 8) (hl _ _ _) ((kis_fps hz1).congr fun k hk => (Check.quads_at (nth ![(P.fourth.folded M' μ τ ρ).x 0, (P.fourth.folded M' μ τ ρ).y 0, (P.fourth.folded M' μ τ ρ).z]) 2 hk).symm)
      · rw [← bytes_length, h1, k1]; simp only [List.take, List.flatten_cons, List.flatten_nil, List.append_nil, hA, List.length_append, Byte.pack_length _ _]; decide
  · intro it it' z u h1
    simp only [packed.finish.Packed.last_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
theorem last_round (R : Round X role 15 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 15 p) :
    packed.finish.Packed.last p e d ⦃ Passes X role 17 H' γ o ⦄ := by
  have L := S.all.layout; have pl := plan_le L.ok; have hP := plan_sized L.ok; have C := R.early.ch; have d8 := d_val; have d16 := dq_val
  obtain ⟨-, q2⟩ := pieces_at L
  have mx := L.max
  set y := course H'.l.task γ
  set v := vals H'.l.task H'.l.party o
  let c := c₅ H'.l.task y v (G.point H'.l.party); let c' := c₅' H'.l.task y v
  let f0 := fitOf H'.l.task H'.l.party y.r₀ false o; let f1 := fitOf H'.l.task H'.l.party y.r₀ true o
  let A := MoulinMajority.pack [(false, 16)] (ofP (flatten (nth ![c.x 0, c.y 0, quad f0 0]))) ++ MoulinMajority.pack [(false, 8)] f0
  let B := MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![c'.x 0, c'.y 0, c'.z]))) ++ MoulinMajority.pack [(false, 8), (true, 16)] f1
  unfold packed.finish.Packed.last
  refine spec_bind (R.coin (by rw [rounds_eq L.ok.packed]; rfl)) fun r hr => ?_
  unfold Passes
  rw [show Test H'.l.task γ (17 - 1) = ((fit G.point H'.l.task.dealers.toFinset H'.l.task.f (γ 16).list).isSome ∧
    ∀ k ∈ Icc 1 (plan H'.l.task).k2, y.r₂ ≠ (k : Kp)) by simp [Test, y]]
  split at hr
  swap
  · subst hr
    simp only [err_branch, err_back, bind_tc_ok, spec_ok, if_neg fun u : _ ∧ _ => ‹¬ _› u.1]
  rename_i fits
  obtain ⟨ρ, rfl, hρ⟩ := hr
  have hρ : KIs ρ y.r₂ := hρ
  simp only [ok_branch, none_ok, bind_tc_ok]
  step as ⟨k2, h2⟩
  have h2 : k2.val = (plan H'.l.task).k2 := h2 ▸ q2
  refine spec_bind (Eng.misses_spec hρ k2 (by omega)) fun b hb => ?_
  simp only [h2, map_natCast] at hb
  rw [require_eq, bind_tc_ok]
  cases b
  · simp only [Bool.false_eq_true, if_false, err_branch, err_back, bind_tc_ok, spec_ok, if_neg fun u : _ ∧ _ => Bool.false_ne_true (hb.2 u.2)]
    rw [R.why_list (by rw [rounds_eq L.ok.packed]; rfl), if_pos fits]; rfl
  simp only [if_true, ok_branch, bind_tc_ok, if_pos (And.intro fits (hb.1 rfl))]
  have len : p.folded.val.length = if role = .follower then 0 else if H'.l.party ∈ H'.l.task.signers then 2 else 1 := by
    split
    · rw [(S.idle ‹_›).folded]; rfl
    · exact ((S.plain ‹_›).folded (by omega) le_rfl).1
  refine spec_bind (last_loop_spec hP hρ (A := A) (B := B) (by split_ifs at len <;> omega) (fun u => ?_) (fun u => ?_) rfl rfl) fun pts hpts => ?_
  · have r : role ≠ .follower := fun r => by rw [if_pos r] at len; omega
    exact ⟨((S.plain r).folded (by omega) le_rfl).2, (S.plain r).fit (by omega) le_rfl⟩
  · have P := S.held (fun r => by rw [if_pos r] at len; omega) (by_contra fun k => by split_ifs at len <;> omega)
    exact ⟨P.folded (by omega) le_rfl, P.second rfl, P.fit (by omega) le_rfl⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j2, hj2⟩
  step as ⟨u0, hu0⟩
  step as ⟨u1, hu1⟩
  refine spec_bind (echo_spec (l := (H'.sent' (Packed.sentAt H'.l.task γ H'.l.party 17)).l) (w := "gate") (F := [(false, 16), (false, 8)]) C.group
    (by rw [to_slice_val]; exact (show _ = text "gate" by decide).trans (List.append_nil _).symm) (.cons (by rw [show 16 = j2.val by omega]; exact hu0) (.cons (d8 ▸ hu1) .nil))) fun f hf => ?_
  step as ⟨j3, hj3⟩
  step as ⟨u2, hu2⟩
  step as ⟨u3, hu3⟩
  step as ⟨u4, hu4⟩
  refine spec_bind (and_spec (l := (H'.sent' (Packed.sentAt H'.l.task γ H'.l.party 17)).l) (more := [(false, 24), (false, 8), (true, 16)]) R.sound hf (by simp)
    (by rw [deref_val]; exact C.group.holders.trans (congrArg _ (if_neg L.ok.packed).symm))
    (.cons (by rw [show 24 = j3.val by omega]; exact hu2) (.cons (d8 ▸ hu3) (.cons (d16 ▸ hu4) .nil))) (by simp)) fun f' hf' =>
    spec_bind (single_spec f' pts) fun m hm => (spec_ok _).2 ⟨m, rfl, fun _ u => ?_,
      S.all.late (by omega) (by omega) rfl rfl rfl (S.all.sigma (by omega)) (by omega), S.idle,
      fun _ => .late (by omega) (by omega) (by omega) (by omega) (by omega), fun r k => .late (by omega) ((S.held r k).kept (by omega))
        ((S.held r k).keptQ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega), S.helper⟩
  subst u
  rw [R.next (by omega), rounds_eq L.ok.packed]
  refine part_one hf' (fun r _ => ?_) hm
  rw [hpts, len, if_neg r]
  show _ = MoulinMajority.pack ([(false, 16), (false, 8)] ++ if H'.l.party ∈ (if H'.l.task.slots = 0 then _ else holders H'.l.task true) then _ else [])
    (if H'.l.party ∈ H'.l.task.parties then gate H'.l.task y H'.l.party H'.own else 0)
  rw [if_pos (R.indexed L).2, if_neg (show ¬ H'.l.task.slots = 0 from L.ok.packed), gate, pack_gate]
  by_cases k : H'.l.party ∈ H'.l.task.signers
  · rw [if_pos k, if_pos (mem_kept.2 k), if_pos k, pack_cat]
    rw [List.take_succ_cons, List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_singleton]
  · rw [if_neg k, if_neg (mem_kept.not.2 k), List.take_succ_cons, List.take_zero, List.flatten_singleton]
    exact (List.append_nil A).symm
end Refine.Moulin.Packed
