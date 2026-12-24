import Refine.MoulinMajorityFull.Proof.AuditLink
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourBase
import Refine.MoulinMajorityFull.Proof.BatchEarlyPure
import Refine.MoulinMajorityFull.Proof.BatchNewSpec
import Refine.MoulinMajorityFull.Proof.CircuitStart
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
open Moulin MoulinMajority.Packed
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open Refine.MoulinMajorityFull.Audit (Tab IsQ DrawnIs)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self : Type} {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem round4_spec {t : MoulinMajority.Task G} {I : prep.Running Self} {cls : params.Params} {tries : Usize} (ht : tries.val = t.attempts) (hk0 : t.slots = 0)
    (hK : t.attempts % 4 = 0 ∧ 0 < t.attempts ∧ t.attempts ≤ 32) {key : Option fips.PublicKey} (hk : ∀ k ∈ key, ∃ rho A T, PublicKeyIs k rho A T)
    {a2 : Std.Array U8 64#usize} {ld : link.received.Received} {r : Broadcast G} {dr : Slice U8} (hdr : link.received.Received.common ld 3#usize = ok dr)
    (served : Audit.Served (X.gOf "audit" [bytes a2.val, bytes dr.val]) t.audits t.candidates 0)
    (ha : r.audited = (audited (X.gOf "audit" [bytes a2.val, bytes dr.val]) t.audits (List.range t.candidates) 0).1)
    (hr : r.rows = rowsOf (X.gOf "audit" [bytes a2.val, bytes dr.val]) t)
    {hd dyv} {dyLen : ℕ} (hlen : key.isSome → dyLen = 5632 * t.attempts) (held : link.received.Received.impl.held ld 2#usize = ok hd)
    (hdy : batch.early_loop0 ⟨0#usize, Slice.len hd⟩ hd (.new _) ⦃ dy => Tab IsQ dy.val dyLen dyv ⦄)
    (hc : Is c m) (f : m.Fine pts) (root : m.Rooted) (idle : m.waiting = 0) (hs : 62716 * t.attempts ≤ m.signs) (pre : m.PreTake false (3136 * t.attempts))
    (fit : m.Fits (2816 * t.attempts + newRoom t.attempts)) (spare : m.Spare (3136 * t.attempts))
    {cx : program.Wires} (hx : Circ.Holds m cx (5632 * t.attempts) fun _ => pts true) {points : dealt.Points} {x : Self}
    (he : ∀ d, DrawnIs d t r.audited r.rows → ∃ o2 d7, I.link x = ok o2 ∧ batch.entries_of o2 d cls points = ok d7 ∧ d7.val.length = 2) :
    round4 I cls tries key a2 cx points ld x c ⦃ z => let (drawn, dy, lw, circ, c7, more, data) := z
      DrawnIs drawn t r.audited r.rows ∧ Tab IsQ dy.val dyLen dyv ∧
      (∃ m7 made p, Went pts c m c7 m7 (2816 * t.attempts + newRoom t.attempts) ∧ m7.waiting = 3136 * t.attempts ∧
        CircuitAt m7 circ t.attempts (m.sign pts) made p ∧ IsW c7 lw (wv lw) ∧ ¬ m7.Waits (wv lw) ∧
        m7.Has (wv lw) (2816 * t.attempts) (fun _ g => pts true (2816 * candidateOf t r (g / 2816) + g % 2816)) ∧
        (∀ ys (row : Row) (kept : ℕ → Fp) (lv : ℕ → ℕ), Steps pts ys m m7 [batchingC row kept (m.sign pts) t.attempts lv]
          [stage5 row kept (m.sign pts) t.attempts lv (made · ys) (p · ys)]) ∧
        ∀ j < 2816 * t.attempts, (wv lw).get m7.lists j = (wv cx).get m.lists (2816 * candidateOf t r (j / 2816) + j % 2816)) ∧
      List.Forall₂ (FieldIs t 3 false) more.val
        [.octets (t.rounders.sort (· ≤ ·)), .toCoordinator t.partyList [(false, 40), (true, 40)], .image (1536 * t.attempts)] ∧ ThinFields more ∧
      ∃ o2 d7 images v9, I.link x = ok o2 ∧ batch.entries_of o2 drawn cls points = ok d7 ∧ d7.val.length = 2 ∧
        imagesCode key dy drawn = ok images ∧ wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar images.deref = ok v9 ∧
        data.val = d7.val ++ [v9] ⦄ := by
  obtain ⟨k4, k0, k32⟩ := hK
  have big := Code.usize_big
  unfold round4
  rw [hdr, bind_tc_ok]
  refine spec_bind (Audit.new_spec hk0 a2 dr tries ht k32 served) fun d hd' => ?_
  have dn : DrawnIs d t r.audited r.rows := by rw [ha, hr]; exact hd'
  have c2 : t.attempts + t.audits = 2 * t.attempts := cands_two hk0
  rw [held, bind_tc_ok]
  refine spec_bind hdy fun dy hy => ?_
  have lv : nats d.live.val = (List.range (2 * t.attempts)).filter (· ∉ r.audited) := c2 ▸ dn.live
  have lt : ∀ y ∈ nats d.live.val, y < 2 * t.attempts := fun y u => List.mem_range.1 (List.mem_filter.1 (lv ▸ u)).1
  have ll : (nats d.live.val).length = t.attempts := by
    have a := List.length_eq_length_filter_add (l := List.range (2 * t.attempts)) (· ∉ r.audited)
    have b : ((List.range (2 * t.attempts)).filter fun y => !decide (y ∉ r.audited)).length = r.audited.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact congrArg _ (Finset.ext fun y => by simpa using fun u => Finset.mem_range.1 (c2 ▸ dn.within u))
    rw [lv]; rw [b, dn.card, audits_two hk0, List.length_range] at a; omega
  simp only [core.mem.drop, bind_tc_ok]
  refine spec_bind (live_wires hc hx d.live (fun y u => lt _ (List.mem_map_of_mem u)) k32) fun l1 h1 => ?_
  have has := concat_slices hx.has _ lt
  dsimp only at has
  rw [ll] at has
  generalize hL : ((nats d.live.val).map fun y => (wv cx).slice (2816 * y) (2816 * (y + 1))) = L at h1 has
  have flat : (L.flatMap (·.all m.lists)).length = 2816 * t.attempts := has.len
  have ad : Adds pts m (m.concat L).2 (2816 * t.attempts) := flat ▸ list_adds f _
  have inb : ∀ v ∈ L, ∃ y < 2 * t.attempts, v = (wv cx).slice (2816 * y) (2816 * (y + 1)) := fun v u => by
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 (hL ▸ u); exact ⟨y, lt y a, rfl⟩
  refine spec_bind (concat_spec hc _ L (by rw [Audit.deref_val]; exact h1) (fun v u => by
    obtain ⟨y, a, rfl⟩ := inb v u; exact (hx.has.slice (by omega) (by omega)).made) (by
    have := fit.2; unfold PreList; omega)) ?_
  rintro ⟨lw, c6⟩ ⟨i6, w6, x6⟩
  dsimp only at i6 w6 x6
  simp only [uncurry_apply_pair]
  have rd := concat_ready (m := m) (l := L) fun v u => by
    obtain ⟨y, a, rfl⟩ := inb v u; exact ready_slice hx.ready (by rw [hx.has.len]; omega)
  refine spec_bind (new_spec i6 ad.fine (root.grows ad.grows) tries (by omega) (by omega) (ht ▸ hs)
    (by show m.taken false + _ ≤ m.dealt false; unfold PreTake at pre; omega) (ht ▸ fit.after ad.grows)
    (by obtain ⟨a, b⟩ := spare; exact ⟨by show m.count + _ < _; omega, by show m.products + _ < _; omega⟩)) ?_
  rintro ⟨circ, c7⟩ ⟨m7, made, p, w7, ca, st⟩
  dsimp only at w7 ca
  rw [ht] at w7 ca st
  obtain ⟨fs, ef, fi⟩ := spec_imp_exists (Audit.fields_spec dn)
  have th := fields_thin dn.toDrawnOf
  rw [ef, spec_ok] at th
  simp only [ef, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun y : Usize => y.val = 1536) (by unfold fips.LEN_K fips.K fips.N; step*) fun i7 e7 => ?_
  have : i7.val * tries.val = 1536 * t.attempts := by rw [e7, ht]
  step as ⟨i8, e8⟩
  refine spec_bind (vector_values_q_spec i8) fun v8 hv => ?_
  unfold wire.Field.new
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_bind (field_of_spec _ _) fun f4 ⟨g1, _, _, g4, g5, g6, g7, _⟩ => ?_
  have el : l.val = [v8] := by simpa [alloc.vec.Vec.with_capacity, Array.make] using hl
  refine spec_bind (alloc.vec.Vec.push_spec fs f4 (by omega)) fun more em => ?_
  obtain ⟨images, ei, gi⟩ : ∃ images, imagesCode key dy d = ok images ∧ ∃ n ≤ 1536 * 32, ∃ w, Tab IsQ images.val n w := by
    cases key with
    | none => exact ⟨_, rfl, 0, by omega, 0, Audit.Tab.nil _⟩
    | some k =>
      obtain ⟨rho, A, T, pk⟩ := hk k rfl
      obtain rfl := hlen rfl
      have dl : d.live.deref.val.length = t.attempts := by simpa using ll
      obtain ⟨y, ey, q⟩ := spec_imp_exists (images_of_spec pk (K := 2 * t.attempts) (dy := dy.deref) (live := d.live.deref)
        (by rw [show 2816 * (2 * t.attempts) = 5632 * t.attempts by omega]; exact hy.deref)
        (fun j hj => lt _ (List.mem_map_of_mem (by simpa using List.getElem_mem hj))) (by omega))
      exact ⟨y, ey, _, by omega, _, q⟩
  obtain ⟨o2, d7, e1, e2, l7⟩ := he d dn
  obtain ⟨n, hn, w, gi⟩ := gi
  obtain ⟨v9, e9, -⟩ := spec_imp_exists (Bits.write_values_spec fqLaws (b := 23#u32) (by show ok _ = _; unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS; rfl) (by decide) images.deref
    (fun a u => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem u; exact (gi.deref.2 j hj).1) (by rw [gi.deref.1]; simp; omega))
  refine spec_bind (Pₘ := (· = images)) (by rw [ei]; simp) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := (· = o2)) (by rw [e1]; simp) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := (· = d7)) (by rw [e2]; simp) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := (· = v9)) (by rw [e9]; simp) ?_
  rintro _ rfl
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun data ed => (spec_ok _).2
    ⟨dn, hy, ⟨m7, made, p, (Added.went ⟨i6, x6, ad⟩).trans w7, ?_, ca, ?_, ?_, ?_, st, ?_⟩, ?_, ?_, _, _, _, _, e1, e2, l7, ei, e9, ed⟩
  · have cnt := Boards.count (st (fun _ => 0) t.row 0 0).2.1
    have vs : m7.values = m.values := w7.grows.same.2.2.2.2
    have := f.shown
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, first_count _ _ _ k4 k0] at cnt
    have c6 : (m.concat L).2.count = m.count := rfl
    unfold Prog.waiting at idle ⊢; rw [vs]; omega
  · exact w6.1 ▸ w6.ext w7.ext
  · rw [← w6.1]; exact has.ready w7.grows rd
  · rw [← w6.1]; exact (has.grows w7.grows).congr fun _ g _ => by rw [lv, ← cands_two hk0]; rfl
  · intro j hj
    have hcat := concat_slices_get (m := m) hx.plain (nats d.live.val)
    simp only at hcat
    rw [hL, ll] at hcat
    rw [← w6.1]
    have pre : (m.concat L).2.lists <+: m7.lists := w7.grows.lists.1
    simp only [Prog.concat, Prog.list, Wv.get, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false] at pre ⊢
    obtain ⟨tl, htl⟩ := pre
    rw [← htl, List.getD_append _ _ _ _ (by simp [List.length_append, hcat.1]; omega), List.getD_append_right _ _ _ _ (by omega),
      show m.lists.length + j - m.lists.length = j by omega, hcat.2 j hj]
    congr 2
    simp only [candidateOf, cands_two hk0, ← lv]
  · rw [em]
    have sk : holders t true = t.partyList := by simp only [holders, if_true, signers_of_zero hk0]; rfl
    rw [sk] at fi
    refine List.rel_append fi (.cons ⟨by rw [g6]; rfl, fun _ => by rw [g6, g7]; exact ⟨nofun, nofun⟩, g1, ?_, g6⟩ .nil)
    rw [VecsAre, g4, el]; exact .cons (by rwa [e8, this] at hv) .nil
  · intro z u
    rcases List.mem_append.1 (em ▸ u) with u | u
    · exact th.1 z u
    · rw [List.mem_singleton.1 u, g5, el]; simp
end Refine.MoulinMajorityFull.Batch
