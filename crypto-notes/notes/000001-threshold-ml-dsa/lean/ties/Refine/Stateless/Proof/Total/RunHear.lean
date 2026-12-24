import Refine.Stateless.Proof.Total.RunProofs
/-! # The dealer's tags and proof, and the values that a rounding gives -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (H IsTag RustTag vec_read vec_write zeros clone64)

theorem blocks {α β : Type} [BEq α] [LawfulBEq α] (c : ℕ) (d : β) : ∀ (l : List α) (x : List β), l.Nodup → x.length = c * l.length →
    (l.flatMap fun i => List.ofFn fun p : Fin c => x.getD (c * l.idxOf i + p) d) = x
  | [], x, _, h => by simpa using h
  | a :: l, x, n, h => by
    rw [List.nodup_cons] at n
    have ih := blocks c d l (x.drop c) n.2 (by rw [List.length_drop, h, List.length_cons, Nat.mul_succ]; omega)
    have hc : c ≤ x.length := by rw [h, List.length_cons, Nat.mul_succ]; omega
    rw [List.flatMap_cons]
    conv_rhs => rw [← List.take_append_drop c x]
    congr 1
    · refine List.ext_getElem (by simp [hc]) fun j h1 h2 => ?_
      have : j < c := by simpa using h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < x.length by omega)]
    · refine Eq.trans (List.flatMap_congr fun i hi => congrArg List.ofFn (funext fun p => ?_)) ih
      have : a ≠ i := fun e => n.1 (e ▸ hi)
      rw [List.idxOf_cons_ne _ this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      rw [Nat.succ_eq_add_one, Nat.mul_succ]; omega
/-- Words below m, c for each item, are the values of a function on items. -/
theorem values_of {m c : ℕ} [NeZero m] (l : List Item) (n : l.Nodup) (h : List U32) (hl : h.length = c * l.length)
    (hb : ∀ y ∈ h, y.val < m) : ∃ f : Item → Fin c → ZMod m, nats h = l.flatMap fun i => .ofFn fun j => (f i j).val := by
  refine ⟨fun i j => ((nats h).getD (c * l.idxOf i + j) 0 : ℕ), ?_⟩
  conv_lhs => rw [← blocks c 0 l (nats h) n (by simpa using hl)]
  refine List.flatMap_congr fun i _ => congrArg List.ofFn (funext fun j => (ZMod.val_cast_of_lt ?_).symm)
  rw [List.getD_eq_getElem?_getD]
  cases e : (nats h)[c * l.idxOf i + j]? with
  | none => exact Nat.pos_of_ne_zero (NeZero.ne m)
  | some y =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    exact hb z hz
theorem dealt_of (L : Setting) (n : L.items.Nodup) (l : List RustTag) (hl : l.length = 6 * L.items.length + 5 * L.nonces.length)
    (h : ∀ t ∈ l, ∃ τ, IsTag t τ) : ∃ dealt, IsDealt { L with dealt := dealt } l := by
  obtain ⟨τ, hτ⟩ : ∃ τ : List Tag, List.Forall₂ IsTag l τ := by
    clear hl
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons t l ih =>
      obtain ⟨x, hx⟩ := h t (by simp)
      obtain ⟨y, hy⟩ := ih fun u hu => h u (by simp [hu])
      exact ⟨x :: y, .cons hx hy⟩
  have lτ := hτ.length_eq
  refine ⟨fun i p => match p with
    | .inr p => (τ.take (6 * L.items.length)).getD (6 * L.items.idxOf i + p) 0
    | .inl p => (τ.drop (6 * L.items.length)).getD (5 * L.nonces.idxOf i.1 + p) 0, ?_, fun i p => by cases p <;> rfl⟩
  have a := blocks 6 0 L.items (τ.take (6 * L.items.length)) n (by simp; omega)
  have b := blocks 5 0 L.nonces (τ.drop (6 * L.items.length)) (List.nodup_dedup _) (by simp; omega)
  simp only [List.ofFn_eq_map] at a b
  simp only [lows, highs, List.map_map, Function.comp_def]
  show List.Forall₂ IsTag l ((L.items.flatMap _) ++ L.nonces.flatMap _)
  rwa [a, b, List.take_append_drop]

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Party} {k : keys.Keys} {w : ℕ}
  {g : Index → Vec 5 (ZMod 8)} {r : party.Run}
omit [nunatak_stateless.Ext] in
theorem Firm.nonces (f : Firm O K e w g r) : r.nonces.val.length = (setOf O K e g r 0 0).nonces.length ∧
    r.nonces.val.length ≤ 64 := by
  have a := f.hold.nonces.length_eq
  have b : (setOf O K e g r 0 0).nonces.length ≤ (listing r.session).listed.length := Setting.nonces_length _
  have := f.items.1
  omega
theorem hear_proofs_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role ≠ .Dealer) (h : Geared w r .topped)
    (p : Std.Array Buf 3#usize) : party.Run.hear_proofs r k p ⦃ y r' => ∀ o, y = .Ok o → Early r r' ∧ r'.done = r.done ∧
      Coins r' ∧ Geared w r' .last ∧ Tagged O K e g r' ∧ o.val.length ≤ 128 ⦄ := by
  have := usize_big
  obtain ⟨l64, li, -⟩ := f.items
  obtain ⟨ln, n64⟩ := f.nonces
  unfold party.Run.hear_proofs
  step with other_ret f as ⟨x0, o, _, eo⟩
  have o3 : o.val < 3 := by rw [eo]; split <;> simp
  step as ⟨v⟩
  step with hear_other_ret C f hr h as ⟨y, r1, h1⟩
  refine tried (fun _ ey => ?_) fun b _ => by simp [passes]
  obtain ⟨a, q, c, ov, rfl, G, lc⟩ := h1 ey
  step as ⟨v1⟩
  step with hear_dealer_ret C (f.move (by constructor <;> rfl)) G as ⟨y2, r2, p2, h2⟩
  refine tried (fun _ ey => ?_) fun b _ => by simp [passes]
  obtain ⟨q', c', rfl, lc'⟩ := h2 ey
  step as ⟨v2⟩
  step with read_key_ret as ⟨y3, p3⟩
  refine tried (fun mc _ => ?_) fun b _ => by simp [passes]
  have fin (r' : party.Run) (P : Prop) (hP : P) (hc : r'.dealer_coins = c') : (do
      let a ← check.pair_bytes r'.dealer_pair
      let s4 ← lift a.to_slice
      let out ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.with_capacity U8 party.COINS_ROOM) s4
      let a1 ← party.coins_used k.kd r'.dealer_coins.deref
      let s6 ← lift a1.to_slice
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
      ok (core.result.Result.Ok out1, r') : Result (Res Buf × party.Run)) ⦃ y r'' =>
        ∀ o, y = .Ok o → r'' = r' ∧ o.val.length ≤ 128 ⦄ := by
    step with pair_bytes_total as ⟨a⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o eo => ?_
    refine spec_bind (coins_used_ret C.R _ _ (by simp [hc]; omega)) fun a' _ => ?_
    refine spec_bind (extend_spec _ _ (by simp [eo]; omega)) fun o' eo' => ?_
    refine (spec_ok _).2 ?_
    rintro _ ⟨⟩
    simp [eo', eo]
  dsimp only
  rw [kind_eq, bind_tc_ok]
  split <;> rename_i ck
  · step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    step as ⟨n, en⟩
    step as ⟨v3⟩
    step with read_tags_ret _ p3 n (by simp only [vec_len_val] at e1 e3; omega) as ⟨y4, p4, h4⟩
    refine tried (fun ts et => ?_) fun b _ => by simp [passes]
    obtain ⟨lt, ht⟩ := h4 ts et
    step as ⟨v4⟩
    split
    · simp
    refine spec_mono (fin { r with
      adder := a, other_pair := q, other_coins := c, other_view := ov, dealer_pair := q',
      dealer_coins := c', eta_mac := mc, dealer_tags := ts } True trivial rfl) ?_
    rintro ⟨y, r'⟩ hy o eo
    obtain ⟨rfl, lo⟩ := hy o eo
    exact ⟨rfl, rfl, ⟨lc, lc'⟩, G, fun _ => dealt_of (setOf O K e g r 0 0) f.valid.listed_nodup _
      (by
        show ts.val.length = 6 * (listing r.session).listed.length + 5 * (setOf O K e g r 0 0).nonces.length
        simp only [vec_len_val] at e1 e3; omega) ht, lo⟩
  · refine spec_bind (at_ret p 0#usize (by simp)) fun v3 _ => ?_
    split
    · simp
    refine spec_mono (fin { r with
      adder := a, other_pair := q, other_coins := c, other_view := ov, dealer_pair := q',
      dealer_coins := c', eta_mac := mc } True trivial rfl) ?_
    rintro ⟨y, r'⟩ hy o eo
    obtain ⟨rfl, lo⟩ := hy o eo
    refine ⟨rfl, rfl, ⟨lc, lc'⟩, G, fun a => absurd a ?_, lo⟩
    have : r.session.kind ≠ .Attempts := by simpa using ck
    unfold listing; cases hc : r.session.kind <;> simp_all
theorem dealer_tags_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role = .Dealer)
    (ha : (listing r.session).attempts = true) (P W : Usize)
    (h : P.val = (listing r.session).E₁ ∧ W.val = (listing r.session).E₂ ∨
      P.val = (listing r.session).E₂ ∧ W.val = (listing r.session).E₁) :
    party.Run.dealer_tags_for r k P W ⦃ y => y.val.length ≤ 19008 ⦄ := by
  obtain ⟨v0, v1, v2, v3, v4, -⟩ := f.valid
  have hD : (listing r.session).D = e := by
    rcases f.hold.role with ⟨_, c⟩ | ⟨c, _⟩ | ⟨c, _⟩
    exacts [c, by simp [hr] at c, by simp [hr] at c]
  have ne : (Fin.ofNat 4 W.val : Party) ≠ e := fun c => by
    have : W.val % 4 = e.val := congrArg Fin.val c
    omega
  have eW : (Fin.ofNat 4 W.val : Party).val = W.val := Nat.mod_eq_of_lt (by omega)
  refine spec_mono (deals C.R C.hk r _ P W g 0 f.valid ha rfl hD h f.hold.session.2.2.2.2
    (f.hold.nonces.imp fun _ _ x => ⟨x.1, by have := (x.2.2 _ ne).2; rwa [eW] at this⟩)
    ((f.xi2 ha).imp fun _ _ x => by have := x _ ne; rwa [eW] at this)) fun y ey => ?_
  have := f.items.1
  have b : (setting O K (listing r.session) (Fin.ofNat 4 W.val) g 0 0).nonces.length ≤ (listing r.session).listed.length :=
    Setting.nonces_length _
  rw [length_of ey, tags_length, List.length_append, flat_length _ 6 (fun _ => by simp [lows]),
    flat_length _ 5 (fun _ => by simp [highs])]
  show 27 * (_ * (listing r.session).listed.length + _) ≤ _
  omega
theorem dealer_proof_ret (C : Ctx O T K e k) (f : Firm O K e w g r) (hr : r.role = .Dealer)
    (h : Geared w r (.heard r.exchanges.val)) : party.Run.dealer_proof r k ⦃ y r' => ∃ a,
      r' = { r with adder := a, top_view := r.view } ∧ Geared w r' .last ∧
      ∀ o, y = .Ok o → o.1.val.length < 2 ^ 21 ∧ o.2.val.length < 2 ^ 21 ⦄ := by
  have := usize_big
  have wh := which_lt
  have roles := f.hold.session.2.2.1
  unfold party.Run.dealer_proof
  step with top_total (Runs.keyed C.R) (f.ex ▸ h.1) as ⟨v, a, lv, ha, s⟩
  have G := h.put ha.last s
  have rd : a.role = .Dealer := G.2.1.trans hr
  step with at_bang as ⟨e1, h1⟩
  step with at_bang as ⟨e2, h2⟩
  have b1 : e1.val < 4 := h1 ▸ f.party 1 (by omega)
  have b2 : e2.val < 4 := h2 ▸ f.party 2 (by omega)
  step with dealer_view_ret C.R as ⟨pv⟩
  refine rel_at G _ wh.1 0#usize (by simp) fun y hy => rel_at G _ wh.1 1#usize (by simp) fun y' hy' => ?_
  step as ⟨k1⟩
  step as ⟨k2⟩
  step with prove_total C.D y y' f.items.2.2 hy hy' as ⟨p, hp⟩
  refine tried (fun u eu => ?_) fun b _ => by
    simp only [passes, bind_tc_ok]; exact (spec_ok _).2 ⟨a, rfl, G, by simp⟩
  obtain ⟨l1, l2⟩ := hp u eu
  have li := f.items
  have ln : r.nonces.val.length ≤ 64 := by
    rw [f.hold.nonces.length_eq]
    exact (List.dedup_sublist _).length_le.trans (by simpa [setting] using li.1)
  have mb : link.MAC_BYTES.val = 32 := by simp [link.MAC_BYTES]
  step as ⟨n1, c1⟩; step as ⟨n2, c2⟩; step as ⟨n3, c3⟩
  refine spec_bind (Pₘ := fun n => n.val = 27) (by unfold nunatak.tags.TAG_BYTES nunatak.params.TAG_ROWS; step; scalar_tac)
    fun n4 c4 => ?_
  refine spec_bind (Pₘ := fun n => n.val ≤ 27 * 704) (by step; scalar_tac) fun n5 c5 => ?_
  step as ⟨n6, c6⟩; step as ⟨n7, c7⟩; step as ⟨n8, c8⟩
  simp only [alloc.vec.Vec.with_capacity, Round.wipe_vec]
  refine spec_bind (extend_spec _ _ (by simp)) fun o1 e1' => ?_
  refine spec_bind (extend_spec _ _ (by simp)) fun o2 e2' => ?_
  step with eta_of_total G.1 rd as ⟨t1, lt1⟩
  step with plane_bytes_ret t1 0#usize (by omega) (by simp) as ⟨b1', lb1⟩
  step with eta_of_total G.1 rd as ⟨t2, lt2⟩
  step with plane_bytes_ret t2 0#usize (by omega) (by simp) as ⟨b2', lb2⟩
  step as ⟨k3⟩
  refine spec_bind (C.L.eta _ _ _ (by simp at *; omega)) fun m1 _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp [e1']; omega)) fun o3 e3 => ?_
  step as ⟨k4⟩
  refine spec_bind (C.L.eta _ _ _ (by simp at *; omega)) fun m2 _ => ?_
  refine spec_bind (extend_spec _ _ (by simp [e2']; omega)) fun o4 e4 => ?_
  have l3 : o3.val.length ≤ 2 ^ 10 + 32 := by simp [e3, e1']; omega
  have l4 : o4.val.length ≤ 2 ^ 20 + 32 := by simp [e4, e2']; omega
  rw [kind_eq, bind_tc_ok]
  split <;> rename_i ck
  · have ha : (listing r.session).attempts = true := by simp [listing, of_decide_eq_true ck]
    have f' : Firm O K e w g { r with adder := a, top_view := r.view } := f.move (by constructor <;> rfl)
    have g1 : e1.val = (listing r.session).E₁ := by rw [h1, roles]; rfl
    have g2 : e2.val = (listing r.session).E₂ := by rw [h2, roles]; rfl
    step with dealer_tags_ret C f' hr ha e1 e2 (.inl ⟨g1, g2⟩) as ⟨x1, lx1⟩
    step with dealer_tags_ret C f' hr ha e2 e1 (.inr ⟨g2, g1⟩) as ⟨x2, lx2⟩
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o5 e5 => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o6 e6 => ?_
    refine (spec_ok _).2 ⟨a, rfl, G, ?_⟩
    rintro _ ⟨⟩
    simp [e5, e6]
    omega
  · refine (spec_ok _).2 ⟨a, rfl, G, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

end Refine.Stateless.Total
