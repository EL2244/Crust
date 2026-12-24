import Refine.StatelessKeygen.Proof.Coord.ReadsDisk
/-! # The requests that the coordinator builds, and its reads -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

theorem ask_for_named {B : ℕ} (c : Coordinator) (j : Usize) (hj : j.val < 4) (h : Shape B c) (hB : B < 2 ^ 32) (w : Words64) :
    Coordinator.ask_for c j ⦃ a => ∀ x ∈ a, GoodAsk x ∧ c.named.val[j.val]! = false ⦄ := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (ask_for_spec c j hj h hB w)
  rw [e, spec_ok]
  refine fun x hx => ⟨hr x hx, ?_⟩
  by_contra n
  rw [getElem!_pos _ _ (by simpa using hj), Bool.not_eq_false] at n
  unfold Coordinator.ask_for at e
  simp only [array_at c.named j (by simpa using hj), n, bind_tc_ok, if_true, ok.injEq] at e
  subst e; cases hx
theorem shown_spec (named : Std.Array Bool 4#usize) (d : Dealt) (h : ∀ x ∈ d.hellos.val, ∀ y ∈ x, (toHello y).Fits) :
    Coordinator.build_loop0 ⟨0#usize, params.PARTIES⟩ (alloc.vec.Vec.new _) named d ⦃ v d' =>
      d' = d ∧ v.val.length ≤ 4 ∧ ∀ y ∈ v.val, (toHello y).Fits ⦄ := by
  unfold Coordinator.build_loop0
  have := usize_big
  refine turns _ (fun k v => v.val.length ≤ k ∧ ∀ y ∈ v.val, (toHello y).Fits) _ _ _ _ four_le (by simp) ?_ ?_
  · intro k it it' v hk e hv
    have hk := lt_four hk
    simp only [Coordinator.build_loop0.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have := h o (at_mem eo)
    cases o <;> step*
    simp_all; grind
  · intro it it' v e hv
    rw [parties] at hv
    simp only [Coordinator.build_loop0.body, e, bind_tc_ok]
    step*
theorem mem_array_set {T : Type} {N : Usize} {a : Std.Array T N} {j : Usize} {x y : T} (h : y ∈ (a.set j x).val) : y ∈ a.val ∨ y = x :=
  List.mem_or_eq_of_mem_set (by simpa using h)

variable {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} (hB : B < 2 ^ 32) (c : Coordinator) (h : Shape B c)
include law w hB h

/-- The requests that build gives, and what it leaves. -/
theorem build_spec (hc : c.stamps.count.val < 2 ^ 30) : Coordinator.build c ⦃ l c' => Shape (B + 1) c' ∧
    (∀ S, Once S c { c' with stamps := c.stamps }) ∧
    (∀ x ∈ l.val, x.1.val < 4 ∧ c'.named.val[x.1.val]! = false ∧ Short x.2.val ∧
      bytes (c'.sent.val[x.1.val]!).val = C.names (bytes c'.pi.val) x.1.val (bytes x.2.val) ∧
      ∀ r ∈ Request.read (bytes x.2.val), ∀ y ∈ r.certificates, y ∈ c'.chosen.certificate.map toCertificate) ∧
    (Row C (∃ r : Request, · = r.bytes) c.stamps (bytes c.pi.val) l.val c'.stamps ∧ c'.stamps.awaited = c.stamps.awaited ∧
      l.val.length ≤ 4) ∧
    (∀ j < 4, c'.asked.val[j]!.isSome ↔ j ∈ l.val.map (·.1.val)) ∧ ∀ r ∈ c'.replies.val, r = none ⦄ := by
  unfold Coordinator.build
  have big := big64 w
  step with shown_spec c.named c.dealt h.dealt.hellos as ⟨v, d, ed, hv, hv'⟩
  subst ed
  let P (k : ℕ) (y : Std.Array (Option Ask) 4#usize × Std.Array (Std.Array U8 64#usize) 4#usize × Std.Array Bool 4#usize ×
      Std.Array (Option keygen.wire.Reply) 4#usize × Stamps × alloc.vec.Vec (Usize × alloc.vec.Vec U8)) : Prop :=
    (∀ x ∈ y.1.val, ∀ a ∈ x, GoodAsk a) ∧ (∀ x ∈ y.2.2.2.1.val, x ∈ c.replies.val ∨ x = none) ∧
    (Row C (∃ r : Request, · = r.bytes) c.stamps (bytes c.pi.val) y.2.2.2.2.2.val y.2.2.2.2.1 ∧
      y.2.2.2.2.1.awaited = c.stamps.awaited ∧ y.2.2.2.2.2.val.length ≤ k) ∧
    (∀ x ∈ y.2.2.2.2.2.val, x.1.val < k ∧ c.named.val[x.1.val]! = false ∧ Short x.2.val ∧
      bytes (y.2.1.val[x.1.val]!).val = C.names (bytes c.pi.val) x.1.val (bytes x.2.val) ∧
      ∀ r ∈ Request.read (bytes x.2.val), ∀ z ∈ r.certificates, z ∈ c.chosen.certificate.map toCertificate) ∧
    (∀ j < k, y.1.val[j]!.isSome ↔ j ∈ y.2.2.2.2.2.val.map (·.1.val)) ∧ ∀ j < k, y.2.2.2.1.val[j]! = none
  have shape (a s t z) (r : Std.Array (Option keygen.wire.Reply) 4#usize) (ha : ∀ x ∈ a.val, ∀ y ∈ x, GoodAsk y)
      (hr : ∀ x ∈ r.val, x ∈ c.replies.val ∨ x = none) : Shape B
        { c with asked := a, sent := s, sent_whole := t, replies := r, shown := v, shown_version := c.dealt.version, stamps := z } :=
    { h with
      asked := ha, shown := ⟨hv, hv'⟩
      replies := fun x hx y hy => (hr x hx).elim (fun m => h.replies x m y hy) fun e => by subst e; cases hy }
  refine spec_bind (Pₘ := P 4) ?_ ?_
  · unfold Coordinator.build_loop1
    refine turns _ P _ _ _ _ four_le ⟨h.asked, fun x hx => .inl hx, ⟨.nil, rfl, by simp⟩, by simp, by simp, by simp⟩ ?_ ?_
    · rintro k it it' ⟨a, s, t, r, z, out⟩ hk e ⟨ha, hr, ⟨row, aw, hn⟩, ho, hs, hz⟩
      have hk := lt_four hk
      dsimp only at ha hr row aw hn ho hs hz
      simp only [Coordinator.build_loop1.body, e, bind_tc_ok]
      step as ⟨a1, ea⟩
      step
      step as ⟨o, back, eo, eb⟩
      step as ⟨r1, er⟩
      have ha1 : ∀ x ∈ a1.val, ∀ y ∈ x, GoodAsk y := fun x hx y hy =>
        (mem_array_set (ea ▸ hx)).elim (fun m => ha x m y hy) fun e => by subst e; cases hy
      have hr1 : ∀ x ∈ r1.val, x ∈ c.replies.val ∨ x = none := fun x hx =>
        (mem_array_set (er ▸ hx)).elim (fun m => (mem_array_set (eb ▸ m)).elim (hr x) fun e => hr x (e ▸ at_mem eo)) .inr
      have old (u : Std.Array (Option Ask) 4#usize) (z) (j : ℕ) (hj : j < k.val) : (u.set k z).val[j]! = u.val[j]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ j by omega)]
      have new (u : Std.Array (Option Ask) 4#usize) (z) : (u.set k z).val[k.val]! = z := by simp [hk]
      have hz1 : ∀ j < k.val + 1, r1.val[j]! = none := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [← hz j hj, er, eb]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ j by omega)]
        · rw [er]; simp [hk]
      have fresh : k.val ∉ out.val.map (·.1.val) := fun m => by
        obtain ⟨x, hx, e⟩ := List.mem_map.1 m
        exact (ho x hx).1.ne e
      have stay : P (k.val + 1) (a1, s, t, r1, z, out) :=
        ⟨ha1, hr1, ⟨row, aw, hn.trans (Nat.le_succ _)⟩, fun x hx => ⟨(ho x hx).1.trans (Nat.lt_succ_self _), (ho x hx).2⟩, fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · rw [ea, old _ _ _ hj]; exact hs j hj
          · rw [ea, new]; exact iff_of_false nofun fresh, hz1⟩
      have sh := shape a1 s t z r1 ha1 hr1
      step with ask_for_named _ k hk sh hB w as ⟨o2, h2⟩
      cases o2 with
      | none => exact (spec_ok _).2 ⟨rfl, stay⟩
      | some ask =>
        obtain ⟨ga, nn⟩ := h2 ask rfl
        step with request_spec hB _ sh law k ask hk ga as ⟨o3, h3⟩
        cases o3 with
        | none => exact (spec_ok _).2 ⟨rfl, stay⟩
        | some q =>
          obtain ⟨lq, nq, cq⟩ := h3 q rfl
          step with request_encode q lq (by omega) as ⟨b0, eb0⟩
          have l0 : b0.val.length + 33 < 2 ^ 48 := by rw [← bytes_length, eb0]; exact nq
          refine spec_bind (put_spec law w z c.pi b0.deref (by rw [deref_val]; omega) (by rw [row.2.1]; omega)) ?_
          rintro ⟨b, z1⟩ ⟨eb', f1, aw1, n1⟩
          rw [deref_val, eb0] at eb'
          have lb : b.val.length < 2 ^ 48 := by rw [← bytes_length, eb', stamped_length, stamp_length]; omega
          simp only [Std.uncurry_apply_pair]
          step as ⟨a2, ea2⟩
          refine spec_bind (Pₘ := fun _ => True) (by cases q <;> simp) fun b4 _ => ?_
          step as ⟨t1, et⟩
          step with answers_spec law w c.pi k hk b.deref (by simpa using lb) as ⟨d, ed⟩
          step as ⟨s1, es⟩
          step as ⟨out1, eo1⟩
          refine ⟨fun x hx y hy => (mem_array_set (ea2 ▸ hx)).elim (fun m => ha1 x m y hy) fun e => by subst e; cases hy; exact ga,
            hr1, ⟨eo1 ▸ row.push ⟨_, rfl⟩ k eb' f1 n1, aw1.trans aw, by simp [eo1]; omega⟩, fun x hx => ?_, fun j hj => ?_, hz1⟩
          swap
          · rw [eo1, ea2, List.map_append, List.mem_append]
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · rw [old _ _ _ hj, ea, old _ _ _ hj, hs j hj]; simp [hj.ne]
            · rw [new]; simp
          rw [eo1] at hx
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨x1, x2, x3, x5, x6⟩ := ho x hx
            refine ⟨by omega, x2, x3, ?_, x6⟩
            rw [← x5, es]
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ x.1.val by omega)]
          · obtain rfl : x = (k, b) := by simpa using hx
            refine ⟨by simp, nn, lb, ?_, by rw [eb', Request.read, Trip.unstamped_stamped _ _ (stamp_length ..)]; exact cq⟩
            rw [Calls.names, ← deref_val b, ← ed, es]
            simp [hk]
    · rintro it it' ⟨a, s, t, r, z, out⟩ e hp
      rw [parties] at hp
      simp only [Coordinator.build_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 hp
  · rintro ⟨a, s, t, r, u, out⟩ ⟨ha, hr, row, ho, hs, hz⟩
    refine (spec_ok _).2 ⟨(shape a s t u r ha hr).mono (Nat.le_succ _), fun S => ⟨⟨fun wi x ⟨L, y, z, m⟩ => ?_, .of_eq rfl⟩,
      id, fun _ hx => .inl hx⟩, ho, row.1, row.2.1, row.2.2, hs, fun y hy => ?_⟩
    · exact (hr _ m).elim (fun m => wi x ⟨L, y, z, m⟩) nofun
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos _ i hi]
      exact hz i (by simpa using hi)
theorem reads_spec : stored.Coordinator.disk c ⦃ x => Sealed C (bytes c.key.val) (bytes x.val) ⦄ ∧ Coordinator.published c ⦃ _ => True ⦄ ∧
    Coordinator.status c ⦃ _ => True ⦄ ∧ ∀ j, ending.Coordinator.repair_due c j ⦃ _ => True ⦄ ∧
      ending.Coordinator.owes_repair c j ⦃ _ => True ⦄ :=
  ⟨disk_spec w law hB c h, published_spec law c h.circuit, status_spec c, fun j => ⟨repair_due_spec c j, owes_repair_spec c j⟩⟩

end Refine.StatelessKeygen.Coord
