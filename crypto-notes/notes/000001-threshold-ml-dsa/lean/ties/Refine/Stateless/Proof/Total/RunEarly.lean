import Refine.Stateless.Proof.Total.RunHear
/-! # The rounds up to the proofs' verdicts return -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

def Small (a : Std.Array Buf 3#usize) : Prop := ∀ m ∈ a.val, m.val.length < 2 ^ 29
theorem small_new : Small (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8]) := by
  simp [Small]
theorem Small.set {a b : Std.Array Buf 3#usize} (h : Small a) {i : ℕ} {v : Buf} (e : b.val = a.val.set i v)
    (hv : v.val.length < 2 ^ 29) : Small b := fun m hm => (List.mem_or_eq_of_mem_set (e ▸ hm)).elim (h m) (· ▸ hv)
theorem mut_out (a : Std.Array Buf 3#usize) (h : Small a) (i : Usize) (hi : i.val < 3) : Array.index_mut_usize a i ⦃ x back =>
    x ∈ a.val ∧ ∀ v, v.val.length < 2 ^ 29 → Small (back v) ⦄ := by
  have : a.val.length = 3 := a.property
  step as ⟨x, back, ex, eb⟩
  exact ⟨ex ▸ List.getElem_mem _, fun v hv => h.set (by rw [eb]; exact Array.set_val_eq ..) hv⟩
/-- A message takes its place among the three. -/
theorem put_out {β : Type} {P : β → Prop} (a : Std.Array Buf 3#usize) (h : Small a) (i : Usize) (hi : i.val < 3) (v : Buf)
    (hv : v.val.length < 2 ^ 29) {f : Std.Array Buf 3#usize → Result β} (hf : ∀ b, Small b → f b ⦃ P ⦄) : (do
      massert (i < 3#usize)
      let (x, back) ← Array.index_mut_usize a i
      let b ← Array.update (back x) i v
      f b) ⦃ P ⦄ := by
  step
  step with mut_out a h i hi as ⟨x, back, hx, hb⟩
  step as ⟨b, eb⟩
  exact hf b ((hb x (h x hx)).set (by rw [eb]; exact Array.set_val_eq ..) hv)

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys} {w : ℕ}
  {g : Index → Vec 5 (ZMod 8)} {r : party.Run}
omit [nunatak_stateless.Ext] in
theorem next_of {r' : party.Run} {a b} (s : Static r r') (h : r'.round = r.round) (p : Phase O K e w g (r.round.val + 1) r')
    (m : Small a) : Next O K e w g r (.Ok (a, b)) r' := by
  rintro _ ⟨⟩; exact ⟨s, h, p, m⟩
omit [nunatak_stateless.Ext] in
theorem next_err (a : Abort) (r' : party.Run) : Next O K e w g r (.Err a) r' := fun _ h => by cases h

theorem dealer_round_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (d : r.done = false) (hr : r.role = .Dealer)
    (b : r.round.val ≤ r.exchanges.val + 1) (q : Quiet r) (h : Geared w r (dealerAt r.exchanges.val r.round.val))
    (p : Std.Array Buf 3#usize) : party.Run.dealer_round r k p ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  have wh := which_lt
  unfold party.Run.dealer_round
  refine spec_bind (Pₘ := fun a => Geared w { r with adder := a }
    (if r.round.val ≤ r.exchanges.val then .heard r.round.val else .last)) ?_ fun a G => ?_
  · unfold dealerAt at h
    split
    · split
      · rw [if_neg (by scalar_tac), if_pos (by scalar_tac)] at h
        simp only [lift, bind_tc_ok]
        step with hear_total C.W r.round h.1 as ⟨c, a, s, hc, ha⟩
        rw [if_pos (hc (h.2.1.trans hr))] at ha
        rw [if_pos (by scalar_tac)]
        exact h.put ha s
      · rw [if_neg (by scalar_tac), if_neg (by scalar_tac)] at h
        exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; exact h)
    · have z : r.round.val = 0 := by scalar_tac
      rw [if_pos z] at h
      exact (spec_ok _).2 (by rw [if_pos (by omega), z]; exact h)
  split
  · rw [if_pos (by scalar_tac)] at G
    step as ⟨i, ei⟩
    step with open_total (Runs.keyed C.R) i (by omega) (by rw [← f.ex]; scalar_tac) (by rw [ei]; exact G.1) as ⟨_, a1, _, h1, s1⟩
    step as ⟨j, ej⟩
    step with deal_products_total C.W j (by rw [ej, ← ei]; exact h1) as ⟨a2, h2, s2⟩
    step with dealt_total h2 as ⟨u, a3, lu, h3, s3⟩
    step with plane_bytes_ret u 0#usize (by omega) (by simp) as ⟨y, ly⟩
    refine put_out _ small_new 2#usize (by simp) y (by omega) fun b hb => ?_
    step as ⟨due⟩
    refine next_of (by constructor <;> rfl) rfl (.dealer d hr (by dsimp only; scalar_tac) q ?_) hb
    rw [dealerAt, if_neg (by omega), if_pos (by dsimp only; scalar_tac), ← ej]
    exact G.put h3 ((s1.trans s2).trans s3)
  split
  · rename_i c
    rw [if_pos (by scalar_tac), c] at G
    step with dealer_proof_ret C (r := { r with adder := a }) (f.move (by constructor <;> rfl)) hr G as ⟨y, r1, a1, e1, G1, h1⟩
    subst e1
    refine tried (fun ⟨m1, m2⟩ ey => ?_) fun b _ => by simp [passes, Next]
    obtain ⟨l1, l2⟩ := h1 _ ey
    refine put_out _ small_new _ (by simp) _ (by dsimp only at l1; omega) fun b1 s1 =>
      put_out _ s1 _ (by simp) _ (by dsimp only at l2; omega) fun b2 s2 => (spec_ok _).2 ?_
    refine next_of (by constructor <;> rfl) rfl (.dealer d hr (by dsimp only; scalar_tac) q ?_) s2
    rw [dealerAt, if_neg (by omega), if_neg (by dsimp only; scalar_tac)]
    exact G1
  step as ⟨i, ei⟩
  rw [if_pos (by scalar_tac)]
  rw [if_neg (by scalar_tac)] at G
  have f' : Firm O K e w g { r with adder := a } := f.move (by constructor <;> rfl)
  step with party_at f as ⟨e1, h1⟩
  step with party_at f as ⟨e2, h2⟩
  refine spec_bind (at_ret p 1#usize (by simp)) fun v1 _ => ?_
  step with dealer_verdict_ret C f' G _ _ _ _ wh.2.1 h1 h2 as ⟨y1, hy1⟩
  refine tried (fun m1 ey1 => ?_) fun b _ => by simp [passes, Next]
  refine spec_bind (at_ret p 2#usize (by simp)) fun v2 _ => ?_
  step with dealer_verdict_ret C f' G _ _ _ _ wh.2.2 h2 h1 as ⟨y2, hy2⟩
  refine tried (fun m2 ey2 => ?_) fun b _ => by simp [passes, Next]
  have := hy1 _ ey1
  have := hy2 _ ey2
  refine put_out _ small_new _ (by simp) _ (by omega) fun b1 s1 => ?_
  rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
  refine put_out _ s1 _ (by simp) _ (by omega) fun b2 s2 => (spec_ok _).2 ?_
  exact next_of (by constructor <;> rfl) rfl
    (.ended [] rfl (.inl hr) (by dsimp only; scalar_tac) (q.1 ▸ .nil) (by simp) (by simp [q.2])) s2

/-- The opening of the next exchange goes to the other evaluator. -/
theorem opens_next (C : Ctx O T K e k) (f : Firm O K e w g r) (d : r.done = false) (hr : r.role ≠ .Dealer) (q : Quiet r)
    (c : Coins r) (a : adder.Adder) (i o : Usize) (o3 : o.val < 3) (hi : i.val = r.round.val + 1) (hE : i.val ≤ r.exchanges.val)
    (G : Geared w { r with adder := a } (.heard r.round.val)) (due : Std.Array Bool 3#usize) : (do
      let (v, r1) ← party.Run.open_bytes { r with adder := a } i
      massert (o < 3#usize)
      let (x, back) ← Array.index_mut_usize
        (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8]) o
      let out1 ← Array.update (back x) o v
      let due1 ← Array.update due o true
      ok (.Ok (out1, due1), r1) : Result (Res _ × party.Run)) ⦃ y r' => Next O K e w g r y r' ⦄ := by
  step with open_bytes_ret C (r := { r with adder := a }) (f.move (by constructor <;> rfl)) i (by omega) hE
    (by rw [hi]; exact G) as ⟨v, r1, lv, a1, e1, G1⟩
  subst e1
  refine put_out _ small_new o o3 v (by omega) fun b s => ?_
  step as ⟨due1⟩
  refine next_of (by constructor <;> rfl) rfl (.early d hr (by dsimp only; omega) q c ?_ (by dsimp only; omega)) s
  rw [evalAt, if_neg (by omega), if_pos (by dsimp only; omega), ← hi]
  exact G1
/-- After the last exchange, the proof goes out. -/
theorem proves_next (C : Ctx O T K e k) (f : Firm O K e w g r) (d : r.done = false) (hr : r.role ≠ .Dealer) (q : Quiet r)
    (c : Coins r) (a : adder.Adder) (o : Usize) (o3 : o.val < 3) (hE : r.round.val = r.exchanges.val)
    (G : Geared w { r with adder := a } (.heard r.round.val)) : (do
      let (y, r1) ← party.Run.proof_round { r with adder := a } k
      let cf ← core.result.Result.Insts.CoreOpsTry.branch y
      match cf with
      | .Continue val1 =>
        let (to_other, to_dealer) := val1
        massert (o < 3#usize)
        let (x, back) ← Array.index_mut_usize
          (Array.make 3#usize [alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8]) o
        let out1 ← Array.update (back x) o to_other
        massert (0#usize < 3#usize)
        let (x2, back1) ← Array.index_mut_usize out1 0#usize
        let out3 ← Array.update (back1 x2) 0#usize to_dealer
        let due1 ← Array.update (Array.make 3#usize [true, false, false] : Std.Array Bool 3#usize) o true
        ok (.Ok (out3, due1), r1)
      | .Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Array Buf 3#usize × Std.Array Bool 3#usize) (core.convert.FromSame Abort) residual
        ok (r2, r1) : Result (Res _ × party.Run)) ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have sz := f.size
  step with proof_round_ret C (r := { r with adder := a }) (f.move (by constructor <;> rfl)) hr (by rw [hE] at G; exact G)
    as ⟨y, r1, a1, e1, G1, h1⟩
  subst e1
  refine tried (fun ⟨m1, m2⟩ ey => ?_) fun b _ => by simp [passes, Next]
  obtain ⟨l1, l2⟩ := h1 _ ey
  refine put_out _ small_new o o3 _ (by dsimp only at l1; omega) fun b1 s1 =>
    put_out _ s1 _ (by simp) _ (by dsimp only at l2; omega) fun b2 s2 => ?_
  step as ⟨due1⟩
  refine next_of (by constructor <;> rfl) rfl (.early d hr (by dsimp only; omega) q c ?_ (by dsimp only; omega)) s2
  rw [evalAt, if_neg (by omega), if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
  exact G1

variable (C : Ctx O T K e k) (f : Firm O K e w g r) (d : r.done = false) (hr : r.role ≠ .Dealer) (q : Quiet r) (c : Coins r)
  (p : Std.Array Buf 3#usize) (v : Std.Array U8 64#usize)
include C f d hr q c
theorem round_zero (b : r.round.val = 0) (h : Geared w r .fresh) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_pos (by scalar_tac)]
  split
  · step with deal_round_total C.W (Runs.keyed C.R) h.1 as ⟨a, ha, s⟩
    split
    · exact (spec_ok _).2 (next_err _ _)
    exact opens_next C f d hr q c a 1#usize o o3 (by simp [b]) (by simp; omega) (b ▸ h.put ha s) _
  refine spec_bind (at_ret p 0#usize (by simp)) fun u _ => ?_
  step with receive_dealt_ret h as ⟨y, r1, a1, e1, G1⟩
  subst e1
  refine tried (fun _ _ => ?_) fun b _ => by simp [passes, Next]
  step with deal_round_total C.W (Runs.keyed C.R) G1.1 as ⟨a, ha, s⟩
  split
  · exact (spec_ok _).2 (next_err _ _)
  simp only [adder.Adder.all_taken, bind_tc_ok]
  split
  · exact opens_next C f d hr q c a 1#usize o o3 (by simp [b]) (by simp; omega) (b ▸ G1.put ha s) _
  · exact (spec_ok _).2 (next_err _ _)
theorem round_exchange (b : 1 ≤ r.round.val) (b' : r.round.val ≤ r.exchanges.val) (h : Geared w r (.opened r.round.val)) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
  split
  · step with deal_products_total C.W r.round h.1 as ⟨a, ha, s⟩
    refine spec_bind (at_ret p o o3) fun u _ => ?_
    step with words_of_ret as ⟨y, _⟩
    refine tried (fun x _ => ?_) fun b _ => by simp [passes, Next]
    step with hear_total C.W r.round ha as ⟨t, a1, s1, _, h1⟩
    split
    swap
    · exact (spec_ok _).2 (next_err _ _)
    rename_i ct
    rw [if_pos ct] at h1
    have G := h.put h1 (s.trans s1)
    split
    · exact (spec_ok _).2 (next_err _ _)
    split
    · step as ⟨i, ei⟩
      exact opens_next C f d hr q c a1 i o o3 ei (by scalar_tac) G _
    · exact proves_next C f d hr q c a1 o o3 (by scalar_tac) G
  refine spec_bind (at_ret p 0#usize (by simp)) fun u _ => ?_
  step with receive_dealt_ret h as ⟨y, r1, a0, e1, G0⟩
  subst e1
  refine tried (fun _ _ => ?_) fun b _ => by simp [passes, Next]
  step with deal_products_total C.W r.round G0.1 as ⟨a, ha, s⟩
  refine spec_bind (at_ret p o o3) fun u' _ => ?_
  step with words_of_ret as ⟨y', _⟩
  refine tried (fun x _ => ?_) fun b _ => by simp [passes, Next]
  step with hear_total C.W r.round ha as ⟨t, a1, s1, _, h1⟩
  split
  swap
  · exact (spec_ok _).2 (next_err _ _)
  rename_i ct
  rw [if_pos ct] at h1
  have G : Geared w { r with adder := a1 } (.heard r.round.val) := G0.put h1 (s.trans s1)
  split
  · exact (spec_ok _).2 (next_err _ _)
  simp only [adder.Adder.all_taken, bind_tc_ok]
  split
  swap
  · exact (spec_ok _).2 (next_err _ _)
  split
  · step as ⟨i, ei⟩
    exact opens_next C f d hr q c a1 i o o3 ei (by scalar_tac) G _
  · exact proves_next C f d hr q c a1 o o3 (by scalar_tac) G
omit c in
theorem round_hear (b : r.round.val = r.exchanges.val + 1) (h : Geared w r .topped) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨i1, e1⟩
  rw [if_pos (by scalar_tac)]
  step with hear_proofs_ret C f hr h as ⟨y, r1, h1⟩
  refine tried (fun m ey => ?_) fun b _ => by simp [passes, Next]
  obtain ⟨E, ed, c1, G1, t1, lm⟩ := h1 m ey
  refine put_out _ small_new o o3 m (by omega) fun b s => ?_
  step as ⟨due1⟩
  have st : Static r r1 := by rw [E]; constructor <;> rfl
  refine next_of st (by rw [E]) (.early (ed.trans d) (st.role ▸ hr) (by rw [st.exchanges]; omega)
    (by rw [E]; exact q) c1 ?_ fun _ => t1) s
  rw [st.exchanges, evalAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact G1
theorem round_verdicts (b : r.round.val = r.exchanges.val + 2) (h : Geared w r .last) (t : Tagged O K e g r) :
    party.Run.evaluator_round r k p v ⦃ y r' => Next O K e w g r y r' ⦄ := by
  have := usize_big
  have sz := f.size
  unfold party.Run.evaluator_round
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  rw [role_eq, kind_eq, bind_tc_ok, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨i1, e1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i2, e2⟩
  rw [if_pos (by scalar_tac)]
  step with verdicts_ret C f c as ⟨y, r1, e1'⟩
  subst e1'
  refine tried (fun _ _ => ?_) fun b _ => by simp [passes, Next]
  step with eta_halves_total h.1 (h.2.1 ▸ hr) as ⟨u, lu⟩
  step with plane_bytes_ret u link.MAC_BYTES (by omega) (by simp [link.MAC_BYTES]) as ⟨x, lx⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp at *; omega)) fun m em => ?_
  refine put_out _ small_new o o3 m (by simp [em] at *; omega) fun b s => ?_
  step as ⟨due1⟩
  refine next_of (.refl _) rfl (.early d hr (by omega) q c ?_ fun _ => t) s
  rw [evalAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact h

end Refine.Stateless.Total
