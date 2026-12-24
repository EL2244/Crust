import Refine.PingoHelped.Proof.Desk.BlocksBase
/-! # Strings and covers in the replies to Reveal -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
variable {σ τ ι γ : Type}

/-- One step for each item of a list. -/
def each : List ι → (ι → Q τ Unit) → Q τ Unit
  | [], _ => pure ()
  | a :: l, f => f a >>= fun _ => each l f
theorem each_eq (l : List ι) (f : ι → Q τ Unit) : each l f = forIn l PUnit.unit fun i _ => f i >>= fun _ => pure (.yield PUnit.unit) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [each, List.forIn_cons, bind_assoc, pure_bind, ih]
theorem each_filter (l : List ι) (p : ι → Prop) (f : ι → Q τ Unit) :
    each l (fun i => if p i then f i else pure ()) = each (l.filter (p ·)) f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases k : p a <;> simp [each, k, ih]
/-- A loop on the places of a list, whose turns may refuse and keep what they have changed. -/
theorem each_loop (l : List ι) (f : ι → Q τ Unit) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (S : ℕ → σ → τ → Prop)
    (post : γ → Except Abort Unit × τ → Prop) (n : Usize) (hn : n.val = l.length) (s : σ) (t : τ) (h0 : S 0 s t)
    (hs : ∀ (i : Usize) it it' s t (hi : i.val < l.length), nextOf it = ok (some i, it') → S i.val s t → body (it, s) ⦃ r =>
      (∃ s' t', out (f l[i.val]) t = (.ok (), t') ∧ r = .cont (it', s') ∧ S (i.val + 1) s' t') ∨
      ∃ y e t', out (f l[i.val]) t = (.error e, t') ∧ r = .done y ∧ post y (.error e, t') ⦄)
    (hd : ∀ it it' s t, nextOf it = ok (none, it') → S l.length s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y (.ok (), t) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ y => post y (out (each l f) t) ⦄ := by
  refine span_loop stepsSize body (fun k s => ∃ t', S k s t' ∧ out (each l f) t = out (each (l.drop k) f) t') _ _ _ _ ⟨t, h0, rfl⟩ ?_ ?_
  · rintro i it it' s - hi e ⟨t', h1, h2⟩
    have hi : i.val < l.length := hn ▸ hi
    rw [List.drop_eq_getElem_cons hi, each, out_bind] at h2
    refine spec_mono (hs i it it' s t' hi e h1) ?_
    rintro _ (⟨s', t'', e1, rfl, h⟩ | ⟨y, a, t'', e1, rfl, h⟩) <;> rw [e1] at h2
    · exact .inl ⟨s', rfl, t'', h, h2⟩
    · exact .inr ⟨y, rfl, h2 ▸ h⟩
  · rintro it it' s e ⟨t', h1, h2⟩
    rw [show max (0#usize).val n.val = l.length by simp [hn]] at h1 h2
    rw [h2, List.drop_length]
    exact hd it it' s t' e h1

variable {Γ : Family} {K : Signer Γ}
def sdStep (r : Bytes) : Q Asked Unit := do
  must (48 ≤ r.length) .Malformed
  modify fun s => { s with sds := s.sds ++ [r.take 48] }
  must (r.length = 48) .Malformed
def liftStep (K : Signer Γ) (i : ℕ) (r : Bytes) (a : ℕ) : Q Asked Unit := do
  must (32 * a + 32 ≤ r.length) .Malformed
  modify fun s => { s with sds := s.sds.modify a (covered s.ct i (K.parties s.block.b)[a]! ((r.drop (32 * a)).take 32)) }
def coverStep (K : Signer Γ) (i : ℕ) (r : Bytes) : Q Asked Unit := do
  each (range (Γ.row.f + 1)) (liftStep K i r)
  must (r.length = 32 * (Γ.row.f + 1)) .Malformed
theorem revealed_eq (m : List Bytes) (D : Desk) : K.revealed m D = (do
    let s ← get
    must (K.Owns D s.block) .Refused
    must (m.length = Γ.row.N) .Malformed
    set { s with sds := [] }
    each (K.parties s.block.b) fun i => sdStep m[i]!
    each (finRange _) fun i => if K.Waits s.block.b s.V i then coverStep K i.val m[i.val]! else pure ()
    pure (two s.block.b ++ (← get).sds.flatten)) := by
  simp only [each_filter]
  simp only [Signer.revealed, each_eq, sdStep, coverStep, liftStep, bind_assoc]

abbrev Sd := Std.Array U8 48#usize
abbrev Unit' := core.result.Result Unit Abort
/-- The session y with the strings v. -/
def at' (y : Asked) (v : List Sd) : Asked := { y with sds := v.map (bytes ·.val) }
/-- A call gave the refusal of x or none, and left the strings of the next state. -/
def Left' (y : Asked) (n : ℕ) (r : core.result.Result Unit Abort) (v : List Sd) (z : Except Abort Unit × Asked) : Prop :=
  Res (fun _ _ => True) r z.1 ∧ z.2 = at' y v ∧ (z.1 = .ok () → v.length = n)

theorem read_sd_spec (y : Asked) (x : Slice U8) (v : alloc.vec.Vec Sd) (hv : v.val.length < 2 ^ 16) : glaze_helped.coordinator.read_sd x v ⦃ r v' =>
    Left' y (v.val.length + 1) r v'.val (out (sdStep (bytes x.val)) (at' y v.val)) ⦄ := by
  have big := @usize_big
  unfold glaze_helped.coordinator.read_sd sdStep
  step with reader_new_spec as ⟨r, _, l0⟩
  step with array_spec l0 as ⟨a, r1, ha⟩
  obtain ⟨-, ⟨a, _, c, ⟨⟩, rfl, e, l⟩ | ⟨-, e, -⟩ | ⟨c, rfl, rfl⟩⟩ := ha.cases
  · simp only [branch_ok, bind_tc_ok]
    step as ⟨v1, hv1⟩
    step with done_spec l as ⟨d, hd⟩
    have c : 48 ≤ (bytes x.val).length := c
    rw [must_pos c, out_bind, out_modify]
    dsimp only
    rw [out_must]
    have k : (bytes x.val).drop 48 = [] ↔ (bytes x.val).length = 48 := by
      rw [List.drop_eq_nil_iff]; exact ⟨fun h => le_antisymm h c, fun h => h.le⟩
    refine ⟨?_, by simp [at', hv1, e], fun _ => by simp [hv1]⟩
    rw [hd]
    by_cases g : (bytes x.val).length = 48
    · rw [if_pos (k.2 g), if_pos g]; trivial
    · rw [if_neg fun a => g (k.1 a), if_neg g]; rfl
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [must_neg (by have : (bytes x.val).length < 48 := c; omega)]
    exact ⟨rfl, rfl, nofun⟩

theorem read_sds_spec (y : Asked) (p : Slice Usize) (x : Slice (alloc.vec.Vec U8)) (hp : ∀ i ∈ p.val, i.val < x.val.length) (lp : p.val.length < 2 ^ 15) :
    glaze_helped.coordinator.read_sds p x (alloc.vec.Vec.new Sd) ⦃ r v =>
      Left' y p.val.length r v.val (out (each (nats p.val) fun i => sdStep (owned x.val)[i]!) (at' y [])) ⦄ := by
  unfold glaze_helped.coordinator.read_sds glaze_helped.coordinator.read_sds_loop
  refine each_loop _ _ _ (fun k (v : alloc.vec.Vec Sd) t => t = at' y v.val ∧ v.val.length = k)
    (fun (r : Unit' × alloc.vec.Vec Sd) z => Left' y p.val.length r.1 r.2.val z) p.len (by simp) (alloc.vec.Vec.new Sd) (at' y []) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' v _ hi e ⟨rfl, lv⟩
    have hi' : i.val < p.val.length := by simpa using hi
    simp only [glaze_helped.coordinator.read_sds_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have lj := hp j (hj ▸ List.getElem_mem _)
    step as ⟨u, hu⟩
    have eu : (owned x.val)[(nats p.val)[i.val]]! = bytes (alloc.vec.Vec.deref u).val := by
      rw [show (nats p.val)[i.val] = j.val by simp [nats, hj], owned_get _ _ lj, hu, deref_val]
    rw [eu]
    step with read_sd_spec y _ v (by omega) as ⟨r, v1, h0⟩
    obtain ⟨h1, h2, h3⟩ := h0
    rcases g : out (sdStep (bytes (alloc.vec.Vec.deref u).val)) (at' y v.val) with ⟨a | a, t⟩ <;> rw [g] at h1 h2 h3 <;>
      rcases r with b | b <;> first | exact h1.elim | skip
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, _, _, rfl, rfl, h1, h2, nofun⟩
    · simp only [branch_ok, bind_tc_ok, spec_ok]
      exact .inl ⟨_, _, rfl, rfl, h2, lv ▸ h3 rfl⟩
  · rintro it it' v _ e ⟨rfl, lv⟩
    simp only [glaze_helped.coordinator.read_sds_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, trivial, rfl, fun _ => by simpa using lv⟩

variable (hw : Words64) (y : Asked) (ct : Digest) (hc : bytes ct.val = y.ct) (keepers : Slice Usize)
  (hk : nats keepers.val = (K.parties y.block.b).take (Γ.row.f + 1)) (hf : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ 17)
include hw hc hk hf
theorem lift_covers_spec (j : Usize) (x : Slice U8) (r : wire.Reader) (hr : Left r (bytes x.val)) (v : Slice Sd) (hv : v.val.length = Γ.row.active) :
    glaze_helped.coordinator.lift_covers ct j keepers r v ⦃ a r' v' =>
      let z := out (each (range (Γ.row.f + 1)) (liftStep K j.val (bytes x.val))) (at' y v.val)
      Left' y Γ.row.active a v'.val z ∧
        (z.1 = .ok () → Left r' ((bytes x.val).drop (32 * (Γ.row.f + 1))) ∧ 32 * (Γ.row.f + 1) ≤ (bytes x.val).length) ⦄ := by
  have lk : keepers.val.length = Γ.row.f + 1 := by rw [← nats_length, hk, List.length_take, parties_length]; omega
  unfold glaze_helped.coordinator.lift_covers glaze_helped.coordinator.lift_covers_loop
  refine each_loop _ _ _ (fun k (s : wire.Reader × Slice Sd) t => t = at' y s.2.val ∧ s.2.val.length = Γ.row.active ∧
      Left s.1 ((bytes x.val).drop (32 * k)) ∧ 32 * k ≤ (bytes x.val).length)
    (fun (r : Unit' × wire.Reader × Slice Sd) z => Left' y Γ.row.active r.1 r.2.2.val z ∧
      (z.1 = .ok () → Left r.2.1 ((bytes x.val).drop (32 * (Γ.row.f + 1))) ∧ 32 * (Γ.row.f + 1) ≤ (bytes x.val).length))
    keepers.len (by simp [lk]) (r, v) (at' y v.val) ⟨rfl, hv, by simpa using hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r1, w⟩ _ hi e ⟨rfl, lw, l1, le⟩
    dsimp only at lw l1
    have hi' : i.val < Γ.row.f + 1 := by simpa using hi
    simp only [glaze_helped.coordinator.lift_covers_loop.body, e, bind_tc_ok, List.getElem_range, liftStep]
    step as ⟨p, hp⟩
    have ep : p.val = (K.parties y.block.b)[i.val]! := by
      have := List.getElem_of_eq hk (i := i.val) (by simp [lk, hi'])
      rw [getElem!_pos _ _ (by rw [parties_length]; omega), hp]
      simpa [nats] using this
    step with take_spec l1 as ⟨a, r2, ha⟩
    obtain ⟨-, ⟨a, _, c, ⟨⟩, rfl, ea, l⟩ | ⟨-, ea, -⟩ | ⟨c, rfl, rfl⟩⟩ := ha.cases
    · have c : 32 * i.val + 32 ≤ (bytes x.val).length := by rw [List.length_drop] at c; have : (32#usize).val = 32 := rfl; omega
      have la : a.val.length = 32 := by rw [← bytes_length, ea]; simp at c ⊢; omega
      simp only [branch_ok, bind_tc_ok]
      step as ⟨s, back, hs, hback⟩
      step with cover_spec (laws hw) ct j p a s (by simp [Short, la]) as ⟨s', hs'⟩
      rw [must_pos c, out_modify]
      refine .inl ⟨_, _, rfl, rfl, ?_, by simp [hback, lw], by rwa [List.drop_drop] at l, c⟩
      simp only [at', hback, Slice.set_val_eq, List.map_set, hs', hc, ea, ep, hs]
      congr 1
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      rw [List.getElem_modify, List.getElem_set]
      split
      · subst n; simp
      · rfl
    · cases ea
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      rw [must_neg (by rw [List.length_drop] at c; have : (32#usize).val = 32 := rfl; omega)]
      exact .inr ⟨_, _, _, rfl, rfl, ⟨rfl, rfl, nofun⟩, nofun⟩
  · rintro it it' ⟨r1, w⟩ _ e ⟨rfl, lw, l1, le⟩
    simp only [glaze_helped.coordinator.lift_covers_loop.body, e, bind_tc_ok]
    rw [List.length_range] at l1 le
    exact ⟨_, rfl, ⟨trivial, rfl, fun _ => lw⟩, fun _ => ⟨l1, le⟩⟩

theorem uncover_spec (j : Usize) (x : Slice U8) (v : Slice Sd) (hv : v.val.length = Γ.row.active) :
    glaze_helped.coordinator.uncover ct j keepers x v ⦃ a v' => Left' y Γ.row.active a v'.val (out (coverStep K j.val (bytes x.val)) (at' y v.val)) ⦄ := by
  unfold glaze_helped.coordinator.uncover coverStep
  step with reader_new_spec as ⟨r, _, l0⟩
  step with lift_covers_spec hw y ct hc keepers hk hf j x r l0 v hv as ⟨a, r', v', h0, h4⟩
  obtain ⟨h1, h2, h3⟩ := h0
  rw [out_bind]
  rcases g : out (each (range (Γ.row.f + 1)) (liftStep K j.val (bytes x.val))) (at' y v.val) with ⟨b | b, t⟩ <;> rw [g] at h1 h2 h3 h4 <;>
    rcases a with a | a <;> first | exact h1.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨h1, h2, nofun⟩
  · obtain ⟨l, le⟩ := h4 rfl
    simp only [branch_ok, bind_tc_ok]
    step with done_spec l as ⟨d, hd⟩
    rw [out_must, hd]
    refine ⟨?_, h2, fun _ => h3 rfl⟩
    by_cases k : (bytes x.val).length = 32 * (Γ.row.f + 1)
    · rw [if_pos (List.drop_eq_nil_iff.2 k.le), if_pos k]; trivial
    · rw [if_neg fun a => k (le_antisymm (List.drop_eq_nil_iff.1 a) le), if_neg k]; rfl

theorem uncover_all_spec (w : U64) (W : Party Γ → Prop) (hW : ∀ i, w.val.testBit i.val ↔ W i) (x : Slice (alloc.vec.Vec U8))
    (hx : x.val.length = Γ.row.N) (hN : Γ.row.N ≤ 25) (v : Slice Sd) (hv : v.val.length = Γ.row.active) :
    glaze_helped.coordinator.uncover_all ct w keepers x v ⦃ a v' => Left' y Γ.row.active a v'.val
      (out (each (finRange _) fun i => if W i then coverStep K i.val (owned x.val)[i.val]! else pure ()) (at' y v.val)) ⦄ := by
  unfold glaze_helped.coordinator.uncover_all glaze_helped.coordinator.uncover_all_loop
  refine each_loop _ _ _ (fun _ (s : Slice Sd) t => t = at' y s.val ∧ s.val.length = Γ.row.active)
    (fun (r : Unit' × Slice Sd) z => Left' y Γ.row.active r.1 r.2.val z) x.len (by simp [hx]) v (at' y v.val) ⟨rfl, hv⟩ ?_ ?_
  · rintro i it it' s _ hi e ⟨rfl, ls⟩
    have hi' : i.val < Γ.row.N := by simpa using hi
    have hb := hW ⟨i.val, hi'⟩
    simp only [glaze_helped.coordinator.uncover_all_loop.body, e, bind_tc_ok, lift, List.getElem_finRange, Fin.cast_mk]
    step as ⟨b, eb⟩
    have bit : (b &&& 1#u64) = 1#u64 ↔ W ⟨i.val, hi'⟩ := by
      rw [← hb, UScalar.eq_equiv, UScalar.val_and, eb, Nat.testBit, Nat.and_comm]; simp [Nat.one_and_eq_mod_two]
    split
    · rename_i k
      rw [if_pos (bit.1 k)]
      step as ⟨u, hu⟩
      rw [owned_get _ _ (by omega), ← hu, ← deref_val u]
      step with uncover_spec hw y ct hc keepers hk hf i _ s ls as ⟨r, v1, h0⟩
      obtain ⟨h1, h2, h3⟩ := h0
      rcases g : out (coverStep K i.val (bytes (alloc.vec.Vec.deref u).val)) (at' y s.val) with ⟨a | a, t⟩ <;> rw [g] at h1 h2 h3 <;>
        rcases r with c | c <;> first | exact h1.elim | skip
      · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
        exact .inr ⟨_, _, _, rfl, rfl, h1, h2, nofun⟩
      · simp only [branch_ok, bind_tc_ok, spec_ok]
        exact .inl ⟨_, _, rfl, rfl, h2, h3 rfl⟩
    · rename_i k
      rw [if_neg fun a => k (bit.2 a)]
      exact (spec_ok _).2 (.inl ⟨_, _, rfl, rfl, rfl, ls⟩)
  · rintro it it' s _ e ⟨rfl, ls⟩
    simp only [glaze_helped.coordinator.uncover_all_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, trivial, rfl, fun _ => ls⟩

end Bk

end Refine.PingoHelped
