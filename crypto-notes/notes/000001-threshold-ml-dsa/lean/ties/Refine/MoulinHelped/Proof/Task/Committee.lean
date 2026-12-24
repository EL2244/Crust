import Refine.MoulinHelped.Core.Proof.Params.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Proof.Labels
import Refine.MoulinHelped.Proof.Reads
import Refine.MoulinHelped.Statement.Values
import Rust.MoulinMajority.Funs.Committee
open Common MoulinHelped
/-! # Committees -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result

/-- Key number p, from 0, in the bytes of a committee. -/
def committeeAt (y : Bytes) (p : ℕ) : Bytes := (y.drop (4 + 1568 * p)).take 1568
/-- The committee c has threshold t, bound f, size n and the bytes y. -/
structure PartiesAre (c : committee.Committee) (t n f : ℕ) (y : Bytes) : Prop where
  (eq : bytes c.bytes.val = y) (formed : Formed t n f y) (form : OwnForm c.form f) (low : 1 ≤ f ∧ f < t) (mid : max t (2 * f + 1) ≤ n)
  (high : n ≤ 128)
theorem Laid.card_le (hG : Laid G) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  rcases Nat.eq_zero_or_pos #(G.members ρ) with h | h
  · omega
  · have : #(G.members ρ) ∈ (G.members ρ).image G.point := by rw [hG.dense]; exact mem_Icc.2 ⟨h, le_rfl⟩
    obtain ⟨j, -, e⟩ := mem_image.1 this
    exact e ▸ (hG.ok.1 j).2
theorem Laid.committee (hG : Laid G) {ρ : ℕ} (h : (G.members ρ).Nonempty) : (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ G.minBatch ρ ≤ #(G.members ρ) ∧ G.params ρ = .c32 :=
  (hG.ok.2 ρ).2.2.resolve_left h.ne_empty
theorem Laid.point_le (hG : Laid G) {ρ : ℕ} {j : Party G} (h : j ∈ G.members ρ) : 1 ≤ G.point j ∧ G.point j ≤ #(G.members ρ) :=
  mem_Icc.1 (hG.dense ρ ▸ mem_image_of_mem _ h)
theorem CommitteeIs.indexed (hG : Laid G) {c ρ y} (h : CommitteeIs (G := G) c ρ y) : PartiesAre c (G.threshold ρ) #(G.members ρ) (G.f ρ) y :=
  ⟨h.1, h.2.1, h.2.2.2.1, (hG.committee h.2.2.1).1, (hG.committee h.2.2.1).2.1, hG.card_le ρ⟩

theorem slices_ne (a b : Slice U8) : core.cmp.impls.PartialEqShared.ne (moulin_majority.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
    ok (decide (bytes a.val ≠ bytes b.val)) := by
  unfold core.cmp.impls.PartialEqShared.ne
  simp [core.cmp.PartialEq.ne.default, Rust.slice_eq]
theorem vec_eq (a : alloc.vec.Vec U8) (b : Slice U8) :
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 a b = ok (decide (bytes a.val = bytes b.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq])]; simp
  · rename_i hl
    have : a.val ≠ b.val := fun e => hl (by rw [e])
    simp [this]

/-- The key with index i, for any committee whose keys start at byte 4. -/
theorem key_raw (c : committee.Committee) (hh : c.form.header.val = 4) (i : U8) (h1 : 1 ≤ i.val)
    (hl : 4 + 1568 * i.val ≤ c.bytes.val.length) : c.key i ⦃ r => bytes r.val = committeeAt (bytes c.bytes.val) (i.val - 1) ⦄ := by
  have := usize_big; have : i.val < 256 := by scalar_tac
  unfold committee.Committee.key committee.KEM_KEY
  step as ⟨a, ha⟩
  have ha : a.val = i.val := by rw [ha]; scalar_tac
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rw [hr, committeeAt, List.slice, bytes_take, bytes_drop]
  rw [show e.val - s.val = 1568 by omega, show s.val = 4 + 1568 * (i.val - 1) by omega]
theorem t_raw (c : committee.Committee) (h : 0 < c.bytes.val.length) : c.t ⦃ r => r.val = ((bytes c.bytes.val).getD 0 0).val ⦄ := by
  unfold committee.Committee.t
  step as ⟨a, ha⟩
  rw [bytes_getD h, ← ha]; scalar_tac
theorem n_raw (c : committee.Committee) (h : 1 < c.bytes.val.length) : c.n ⦃ r => r.val = ((bytes c.bytes.val).getD 1 0).val ⦄ := by
  unfold committee.Committee.n
  step as ⟨a, ha⟩
  rw [bytes_getD h, ← ha]; scalar_tac
theorem least_raw (c : committee.Committee) (h : 0 < c.bytes.val.length) {t f : ℕ} (ht : ((bytes c.bytes.val).getD 0 0).val = t)
    (hf : c.form.f.val = f) (hf' : f < 256) : c.least ⦃ r => r.val = max t (2 * f + 1) ⦄ := by
  have := usize_big; have : t < 256 := ht ▸ Fin.isLt _
  unfold committee.Committee.least committee.Committee.f
  step with t_raw c h as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · exact spec_mono (t_raw c h) fun r e => by rw [e, ht]; scalar_tac
  · step as ⟨d, hd⟩
    step as ⟨e, he⟩
    rw [he, hd, hf]; rw [← ht] at *; scalar_tac

theorem Formed.head {t n f y} (h : Formed t n f y) (ht : t < 256) (hn : n < 256) (hf : f < 256) :
    (y.getD 0 0).val = t ∧ (y.getD 1 0).val = n ∧ (y.getD 2 0).val = 72 ∧ (y.getD 3 0).val = f := by
  obtain ⟨h, -⟩ := h
  match y, h with
  | a :: b :: c :: d :: _, h =>
    simp only [List.take, List.map, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hf]
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp at h
namespace PartiesAre
variable {c : committee.Committee} {t n f : ℕ} {y : Bytes} (h : PartiesAre c t n f y)
include h
theorem length : c.bytes.val.length = 4 + 1568 * n + 96 := by rw [← h.formed.2.1, ← h.eq, bytes_length]
theorem head : (y.getD 0 0).val = t ∧ (y.getD 1 0).val = n ∧ (y.getD 2 0).val = 72 ∧ (y.getD 3 0).val = f := by
  have := h.mid; have := h.high; have := h.low
  exact h.formed.head (by omega) (by omega) (by omega)
theorem t_spec : c.t ⦃ r => r.val = t ⦄ := spec_mono (t_raw c (by rw [h.length]; omega)) fun _ e => by rw [e, h.eq, h.head.1]
theorem n_spec : c.n ⦃ r => r.val = n ⦄ := spec_mono (n_raw c (by rw [h.length]; omega)) fun _ e => by rw [e, h.eq, h.head.2.1]
theorem least_spec : c.least ⦃ r => r.val = max t (2 * f + 1) ⦄ :=
  least_raw c (by rw [h.length]; omega) (by rw [h.eq, h.head.1]) h.form.2.2.1 (by have := h.low; have := h.mid; have := h.high; omega)
theorem key_spec (i : U8) (h1 : 1 ≤ i.val) (h2 : i.val ≤ n) : c.key i ⦃ r => bytes r.val = committeeAt y (i.val - 1) ⦄ :=
  h.eq ▸ key_raw c h.form.1 i h1 (by rw [h.length]; omega)
theorem hash_spec : committee.Committee.hash (X := X.ext) c ⦃ r => r = arr 64#usize (X.hashOf "cohort" [y]) ⦄ := by
  unfold committee.Committee.hash
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (X.hash_spec label_committee _) fun r e => ?_
  rw [e]; simp [parts, h.eq]
theorem key_inj {i j : ℕ} (hi : i < n) (hj : j < n) (e : committeeAt y i = committeeAt y j) : i = j :=
  (List.nodup_map_iff_inj_on List.nodup_range).1 h.formed.2.2 i (List.mem_range.2 hi) j (List.mem_range.2 hj) e
/-- The indices rise from 1 on, stay within the committee, and are T at least. -/
theorem admits_spec (s : Slice U8) : c.admits s ⦃ r => r = true ↔
    (0 :: nats s.val).Pairwise (· < ·) ∧ t ≤ s.val.length ∧ ∀ x ∈ nats s.val, x ≤ n ⦄ := by
  unfold committee.Committee.admits committee.Committee.admits_loop
  have hlow := h.low; have hmid := h.mid
  refine spec_bind (Pₘ := fun r : U8 × Bool => r.1.val = (0 :: nats s.val).getLast (by simp) ∧ (r.2 = true ↔ (0 :: nats s.val).Pairwise (· < ·)))
    (index_loop _ (fun k (r : U8 × Bool) => r.1.val = (0 :: nats (s.val.take k)).getLast (by simp) ∧
      (r.2 = true ↔ (0 :: nats (s.val.take k)).Pairwise (· < ·))) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_) ?_
  · rintro i it it' ⟨last, rises⟩ hi e ⟨h1, h2⟩
    have hi : i.val < s.val.length := by simpa using hi
    have ht : nats (s.val.take (i.val + 1)) = nats (s.val.take i.val) ++ [s.val[i.val].val] := by
      rw [List.take_succ_eq_append_getElem hi, nats_append]; rfl
    have hp : (0 :: nats (s.val.take (i.val + 1))).Pairwise (· < ·) ↔
        (0 :: nats (s.val.take i.val)).Pairwise (· < ·) ∧ last.val < s.val[i.val].val := by
      rw [ht, ← List.cons_append, ← List.isChain_iff_pairwise, ← List.isChain_iff_pairwise, List.isChain_append]
      simp [List.getLast?_eq_some_getLast (l := 0 :: nats (s.val.take i.val)) (by simp), ← h1]
    simp only [committee.Committee.admits_loop.body, e, bind_tc_ok]
    cases rises
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      step as ⟨x, hx⟩
      refine ⟨_, rfl, by simp [ht, hx], ?_⟩
      rw [hp, ← h2]; simp
    · simp only [if_true, LawfulMonad.bind_assoc]
      step as ⟨x, hx⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, by simp [ht, hz], ?_⟩
      rw [hp, ← h2, hx]; simp
  · rintro it it' r e hr
    simp only [committee.Committee.admits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
  · rintro ⟨last, rises⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [uncurry_apply_pair]
    split
    · refine spec_bind h.t_spec fun a ha => ?_
      have hp := h2.1 ‹_›
      split
      · step as ⟨b, hb⟩
        refine spec_bind h.n_spec fun m hm => (spec_ok _).2 ?_
        have hb : b.val = last.val := by rw [hb]; scalar_tac
        have hlen : t ≤ s.val.length := by scalar_tac
        simp only [decide_eq_true_eq, hp, hlen, true_and]
        have hle : (b ≤ m) ↔ last.val ≤ n := by rw [← hb, ← hm]; scalar_tac
        rw [hle]
        constructor
        · intro hl x hx
          have := (hp.imp le_of_lt).rel_getLast (a := x) (List.mem_cons_of_mem _ hx)
          omega
        · intro hx
          have := List.getLast_mem (l := 0 :: nats s.val) (by simp)
          rcases List.mem_cons.1 this with e | e
          · omega
          · exact h1 ▸ hx _ e
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨-, a, -⟩; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun a => ‹¬ _› (h2.2 a.1)
end PartiesAre

theorem nodup_keys (y : Bytes) (n : ℕ) : ((List.range n).map fun p => (y.drop (4 + 1568 * p)).take 1568).Nodup ↔
    ∀ i, 1 ≤ i → i < n → ∀ j, 0 ≤ j → j < i → committeeAt y i ≠ committeeAt y j := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  simp only [List.mem_range]
  constructor
  · intro h i _ hi j _ hj e; have := h i hi j (by omega) e; omega
  · intro h i hi j hj e
    rcases lt_trichotomy i j with a | a | a
    · exact absurd e.symm (h j (by omega) hj i (by omega) a)
    · exact a
    · exact absurd e (h i (by omega) hi j (by omega) a)
theorem with_spec (b : Slice U8) (c : committee.Form) {t f : ℕ} (hf : OwnForm c f) (h3 : 4 ≤ b.val.length) (ht : ((bytes b.val).getD 0 0).val = t)
    (hft : f < t) : committee.Committee.with b c ⦃ r => let n := ((bytes b.val).getD 1 0).val
      if max t (2 * f + 1) ≤ n ∧ n ≤ 128 ∧ b.val.length = 4 + 1568 * n + 96 ∧ ((List.range n).map fun p => ((bytes b.val).drop (4 + 1568 * p)).take 1568).Nodup
      then r = some ⟨⟨b⟩, c⟩ else r = none ⦄ := by
  have := usize_big
  unfold committee.Committee.with committee.KEM_KEY
  dsimp only
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : ((bytes b.val).getD 1 0).val = n.val := by rw [bytes_getD (by omega), hn, ← hi]; scalar_tac
  simp only [hn, to_vec_eq, bind_tc_ok]
  have tb : t < 256 := ht ▸ Fin.isLt _
  step with least_raw ⟨⟨b⟩, c⟩ (by simp; omega) ht hf.2.2.1 (by omega) as ⟨l, hl⟩
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have h1 := hf.1; have h2 := hf.2.1
  have hn128 : n.val ≤ 128 := by scalar_tac
  have htn : max t (2 * f + 1) ≤ n.val := by scalar_tac
  step as ⟨i3, h3'⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  split
  · rw [spec_ok, if_neg (by scalar_tac)]
  have hlen : b.val.length = 4 + 1568 * n.val + 96 := by scalar_tac
  unfold committee.Committee.with_loop0
  refine spec_bind (all_loop _ (fun i => ∀ j, 0 ≤ j → j < i → committeeAt (bytes b.val) i ≠ committeeAt (bytes b.val) j) _ _ _ (by scalar_tac) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [committee.Committee.with_loop0.body, e, bind_tc_ok, committee.Committee.with_loop0_loop0]
    refine spec_bind (all_loop _ (fun j => committeeAt (bytes b.val) i ≠ committeeAt (bytes b.val) j) _ _ _ (by scalar_tac) ?_ ?_) ?_
    · intro j it it' x _ hj e
      simp only [committee.Committee.with_loop0_loop0.body, e, bind_tc_ok]
      split
      · step as ⟨a, ha⟩
        have ha : a.val = i.val := by rw [ha]; scalar_tac
        step as ⟨a1, ha1⟩
        step with key_raw ⟨⟨b⟩, ⟨_, _, _, _, _, _⟩⟩ h1 a1 (by omega) (by simp; omega) as ⟨s, hs⟩
        step as ⟨c, hc⟩
        have hc : c.val = j.val := by rw [hc]; scalar_tac
        step as ⟨c1, hc1⟩
        step with key_raw ⟨⟨b⟩, ⟨_, _, _, _, _, _⟩⟩ h1 c1 (by omega) (by simp; omega) as ⟨s1, hs1⟩
        simp only [slices_ne, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, ?_⟩
        rw [decide_eq_true_iff, hs, hs1, show a1.val - 1 = i.val by omega, show c1.val - 1 = j.val by omega]; simp only [vec_mk_val, *, true_and]
      · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · intro it it' x e
      simp [committee.Committee.with_loop0_loop0.body, e]
    · intro r hr
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
  · intro it it' x e
    simp [committee.Committee.with_loop0.body, e]
  · intro r hr
    split
    · rw [spec_ok, if_pos ⟨htn, hn128, hlen, (nodup_keys _ _).2 (hr.1 ‹_›).2⟩]
    · rw [spec_ok, if_neg fun a => ‹¬ _› (hr.2 ⟨rfl, (nodup_keys _ _).1 a.2.2.2⟩)]
theorem committee_clone (c : committee.Committee) : committee.Committee.Insts.CoreCloneClone.clone c = .ok c := by
  obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize c.form.held fun _ _ => rfl)
  obtain ⟨a, e', rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 2#usize core.clone.CloneUsize) c.form.key_extra
    fun x _ => by obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize x fun _ _ => rfl); exact e)
  simp [committee.Committee.Insts.CoreCloneClone.clone, committee.Form.Insts.CoreCloneClone.clone, vec_clone, e, e', Std.lift]
end Refine.Helped
