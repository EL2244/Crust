import Refine.Yedoma.Proof.Batch.Loops
import Refine.Yedoma.Proof.Batch.Times
/-! # The local arithmetic on residues modulo q -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points
open Common (q)

theorem plus_facts {a c b l} (h : plus a c b = some l) : Residues q a.length l := by
  obtain ⟨⟨h, -⟩, rfl⟩ := given_eq.1 h
  refine ⟨by simp; omega, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simpa using Nat.mod_lt _ q_pos
theorem plus_range {a b : List U32} {c l} (h : plus (nats a) c (nats b) = some l) :
    a.length ≤ b.length ∧ Under q (nats a) ∧ Under q (nats b) ∧ c < q ∧
      l = (List.range a.length).map fun i => ((nats a)[i]! + (nats b)[i]! * c) % q := by
  obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := given_eq.1 h
  simp only [nats_length] at h1
  refine ⟨h1, h2, h3, h4, List.ext_getElem (by simp; omega) fun i hi hi' => ?_⟩
  simp at hi'
  simp [hi', show i < b.length by omega]
theorem merge_spec {l} (own known : Slice U32) (h : plus (nats own.val) 1 (nats known.val) = some l) :
    batch.merge own known ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, h2, h3, -, rfl⟩ := plus_range h
  unfold batch.merge batch.merge_loop
  refine set_loop (·.val) _ _ _ own ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.merge_loop.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.merge_loop.body, e, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with ring_add a b (by rw [ha, hy]; exact under_nats h2 _ hi) (by rw [hb]; exact under_nats h3 _ _) as ⟨c, hc⟩
  step as ⟨s, hs⟩
  exact ⟨_, rfl, c, by simp [hs], by rw [hc, ha, hb, hy, nats_get _ _ hi, nats_get _ _ (by omega), Nat.mul_one]⟩
theorem sum_spec {l} (a b : Slice U32) (h : plus (nats a.val) 1 (nats b.val) = some l) : batch.sum a b ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, h2, h3, -, rfl⟩ := plus_range h
  unfold batch.sum batch.sum_loop
  step as ⟨out, ho⟩
  have ho : out.val = a.val := by rw [ho]; rfl
  rw [← ho] at h1 h2 ⊢
  refine set_loop (·.val) _ _ _ out ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.sum_loop.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.sum_loop.body, e, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step with ring_add u v (by rw [hu, hy]; exact under_nats h2 _ hi) (by rw [hv]; exact under_nats h3 _ _) as ⟨c, hc⟩
  step as ⟨w, back, _, hback⟩
  exact ⟨_, rfl, c, by simp [hback], by rw [hc, hu, hv, hy, nats_get _ _ hi, nats_get _ _ (by omega), Nat.mul_one]⟩
theorem add_scaled_spec {l} (a b : Slice U32) (c : U32) (h : plus (nats a.val) c.val (nats b.val) = some l) :
    batch.add_scaled a b c ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := plus_range h
  unfold batch.add_scaled batch.add_scaled_loop
  refine set_loop (·.val) _ _ _ a ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.add_scaled_loop.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.add_scaled_loop.body, e, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step with ring_mul v c (by rw [hv]; exact under_nats h3 _ _) h4 as ⟨m, hm⟩
  step with ring_add u m (by rw [hu, hy]; exact under_nats h2 _ hi) (hm ▸ Nat.mod_lt _ q_pos) as ⟨d, hd⟩
  step as ⟨s, hs⟩
  exact ⟨_, rfl, d, by simp [hs], by rw [hd, hm, hu, hv, hy, nats_get _ _ hi, nats_get _ _ (by omega), Nat.add_mod_mod]⟩
theorem terms_spec {l} (mu own : Slice U32) (w leads : U32) (lead : Bool) (hl : leads.val = if lead then 2 ^ 32 - 1 else 0)
    (hm : Under q (nats mu.val)) (hw : w.val < q) (h : plus ((nats mu.val).map (· * w.val % q)) lead.toNat (nats own.val) = some l) :
    batch.terms mu own w leads ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨⟨h1, -, h3, -⟩, rfl⟩ := given_eq.1 h
  simp only [List.length_map, nats_length] at h1
  unfold batch.terms batch.terms_loop
  refine spec_mono (push_loop _ (fun i => ((nats mu.val)[i]! * w.val % q + (nats own.val)[i]! * lead.toNat) % q) _ _
    (n := mu.val.length) (by simp) ?_ fun it it' y e => by simp [batch.terms_loop.body, e]) fun r hr => ?_
  · intro i it it' y hi e hy
    have := mu.property
    simp only [batch.terms_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with ring_mul u w (by rw [hu]; exact under_nats hm _ _) hw as ⟨m, hm'⟩
    step as ⟨v, hv⟩
    have hvq : v.val < q := by rw [hv]; exact under_nats h3 _ _
    have ha : (v &&& leads).val = v.val * lead.toNat := by
      rw [UScalar.val_and, hl]
      cases lead
      · simp
      · simp only [if_true, Nat.and_two_pow_sub_one_eq_mod, Bool.toNat_true, Nat.mul_one]; rw [q_eq] at hvq; omega
    simp only [lift, bind_tc_ok]
    step with ring_add m (v &&& leads) (hm' ▸ Nat.mod_lt _ q_pos) (by rw [ha]; cases lead <;> simp [hvq]) as ⟨d, hd⟩
    step as ⟨o, ho⟩
    · simp at hy; omega
    exact ⟨_, rfl, d, ho, by rw [hd, hm', ha, hu, hv, nats_get _ _ hi, nats_get _ _ (by omega)]⟩
  · rw [hr]
    refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
    simp at hi
    simp [hi, show i < own.val.length by omega]
theorem gathered_range {a b s c l} (h : gathered a b s c = some l) : s.length = b.length ∧ Under q a ∧ Under q s ∧ c ≤ 1 ∧
    l.length = b.length ∧ ∀ i < b.length, if b[i]! = noLane then l[i]! = 0 else b[i]! < a.length ∧ l[i]! = (a[b[i]!]! + s[i]! * c) % q := by
  simp only [gathered, Option.bind_eq_bind, Option.bind_eq_some_iff, given_eq] at h
  obtain ⟨_, ⟨⟨h1, h2, h3, h4⟩, -⟩, h⟩ := h
  obtain ⟨h5, h6⟩ := mapM_some h
  refine ⟨h1, h2, h3, h4, by simpa [h1] using h5, fun i hi => ?_⟩
  have := h6 i (by simp; omega)
  rw [show (b.zip s)[i]! = (b[i]!, s[i]!) by simp [hi, h1]] at this
  dsimp only at this
  split
  · next c => rw [if_pos c] at this; exact (Option.some.inj this).symm
  · next c =>
    rw [if_neg c, Option.map_eq_some_iff] at this
    obtain ⟨v, hv, e⟩ := this
    obtain ⟨hv, ev⟩ := List.getElem?_eq_some_iff.1 hv
    exact ⟨hv, by rw [← e, getElem!_pos a _ hv, ev]⟩
theorem gathered_facts {a b s c l} (h : gathered a b s c = some l) : Residues q b.length l := by
  obtain ⟨-, -, -, -, h1, h2⟩ := gathered_range h
  refine ⟨h1, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h2 i (by omega)
  rw [getElem!_pos l i hi] at this
  split at this
  · rw [this]; exact q_pos
  · rw [this.2]; exact Nat.mod_lt _ q_pos
theorem none_ne (x : U32) : (x != seed_engine.program.NONE) = true ↔ x.val ≠ noLane := by
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]; unfold seed_engine.program.NONE; rfl
theorem zeros_spec (n : Usize) : alloc.vec.from_elem core.clone.CloneU32 0#u32 n ⦃ r => r.val = .replicate n.val 0#u32 ⦄ := by
  step as ⟨r, hr⟩
  simpa using hr
theorem gather_spec {l s} (source lines : Slice U32) (h : gathered (nats source.val) (nats lines.val) s 0 = some l) :
    batch.gather source lines ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨-, h2, -, -, h4, h5⟩ := gathered_range h
  simp only [nats_length] at h4 h5
  unfold batch.gather batch.gather_loop
  step with zeros_spec as ⟨out, ho⟩
  have len : out.val.length = lines.val.length := by simp [ho]
  refine spec_mono (set_loop (·.val) _ (l[·]!) _ out (by simp [len]) ?_ fun it it' y e => by simp [batch.gather_loop.body, e])
    fun r hr => by rw [hr, len, ← h4, ← as_range]
  intro i it it' y hi hi' e hy
  have := h5 i.val (by omega)
  rw [nats_get _ _ (by omega)] at this
  simp only [batch.gather_loop.body, e, bind_tc_ok]
  step as ⟨n, hn⟩
  rw [← hn] at this
  split
  · next c =>
    obtain ⟨h6, h7⟩ := (if_neg ((none_ne n).1 c)).mp this
    step as ⟨n', hn'⟩
    step as ⟨k, hk⟩
    have hk : k.val = n.val := by rw [hk, hn', hn]; simp
    step as ⟨v, hv⟩
    step as ⟨w, back, _, hback⟩
    refine ⟨_, rfl, v, by simp [hback], ?_⟩
    rw [h7, nats_get _ _ h6, hv, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (under_nats h2 _ _)]
    simp [hk]
  · next c =>
    rw [if_pos (by by_contra d; exact c ((none_ne n).2 d))] at this
    exact (spec_ok _).2 ⟨_, rfl, y.val[i.val], by simp, by rw [this, hy]; simp [ho]⟩
theorem gather_shifted_spec {l} (source lines shifts : Slice U32) (c : U32)
    (h : gathered (nats source.val) (nats lines.val) (nats shifts.val) c.val = some l) :
    batch.gather_shifted source lines shifts c ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, h2, h3, hc, h4, h5⟩ := gathered_range h
  simp only [nats_length] at h1 h4 h5
  unfold batch.gather_shifted batch.gather_shifted_loop
  step with zeros_spec as ⟨out, ho⟩
  have len : out.val.length = lines.val.length := by simp [ho]
  refine spec_mono (set_loop (·.val) _ (l[·]!) _ out (by simp [len]) ?_ fun it it' y e => by simp [batch.gather_shifted_loop.body, e])
    fun r hr => by rw [hr, len, ← h4, ← as_range]
  intro i it it' y hi hi' e hy
  have := h5 i.val (by omega)
  rw [nats_get _ _ (by omega)] at this
  simp only [batch.gather_shifted_loop.body, e, bind_tc_ok]
  step as ⟨n, hn⟩
  rw [← hn] at this
  split
  · next b =>
    obtain ⟨h6, h7⟩ := (if_neg ((none_ne n).1 b)).mp this
    step as ⟨n', hn'⟩
    step as ⟨k, hk⟩
    have hk : k.val = n.val := by rw [hk, hn', hn]; simp
    step as ⟨v, hv⟩
    step as ⟨s, hs⟩
    have hsq : s.val * c.val < q := (Nat.mul_le_mul_left _ hc).trans_lt (by rw [hs, Nat.mul_one]; exact under_nats h3 _ _)
    have : s.val * c.val < 8380417 := hsq
    step as ⟨t, ht⟩
    step with ring_add v t (by rw [hv]; exact under_nats h2 _ _) (ht ▸ hsq) as ⟨d, hd⟩
    step as ⟨w, back, _, hback⟩
    refine ⟨_, rfl, d, by simp [hback], ?_⟩
    rw [h7, nats_get _ _ h6, nats_get _ _ (by omega), hd, ht, hv, hs]
    simp [hk]
  · next b =>
    rw [if_pos (by by_contra d; exact b ((none_ne n).2 d))] at this
    exact (spec_ok _).2 ⟨_, rfl, y.val[i.val], by simp, by rw [this, hy]; simp [ho]⟩
/-- Writes of numbers under m keep a list of such numbers. -/
theorem sets_keep {m : ℕ} (place : ℕ → ℕ) (g : List ℕ → ℕ → ℕ) (is : List ℕ) (hg : ∀ out, ∀ i ∈ is, g out i < m) (a : List ℕ)
    (ha : Under m a) : Residues m a.length (is.foldl (fun out i => out.set (place i) (g out i)) a) := by
  induction is generalizing a with
  | nil => exact ⟨rfl, ha⟩
  | cons i is ih =>
    have := ih (fun out j hj => hg out j (by simp [hj])) (a.set (place i) (g a i)) fun x hx =>
      (List.mem_or_eq_of_mem_set hx).elim (ha x) (· ▸ hg a i (by simp))
    simpa using this
theorem spread_facts {x f l} (h : spread x f = some l) (hx : Under (2 ^ 32) x) : Residues (2 ^ 32) x.length l := by
  obtain ⟨-, rfl⟩ := given_eq.1 h
  simpa using sets_keep f (fun _ i => x[i]!) (List.range x.length)
    (fun _ i hi => by have := List.mem_range.1 hi; simpa [this] using hx _ (List.getElem_mem this)) (.replicate x.length noLane)
    fun y hy => by rw [List.eq_of_mem_replicate hy]; decide
theorem subtract_facts {x f a l} (h : subtract x f a = some l) : Residues q a.length l := by
  obtain ⟨⟨-, h', -⟩, rfl⟩ := given_eq.1 h
  exact sets_keep f (fun out n => (x[n]! + q / 2 + q - out[f n]!) % q) _ (fun _ _ _ => Nat.mod_lt _ q_pos) a h'
theorem map_range {l : List U32} (g : ℕ → ℕ) : (nats l).map g = (List.range l.length).map fun i => g (nats l)[i]! := by
  conv_lhs => rw [as_range (nats l)]
  simp
theorem last_words_spec {k l} (code : profile.Code) (own : Slice U32) (hc : IsCode code k) (hk : k.Known) (C : OnCodes)
    (h : lastWords k (nats own.val) = some l) : batch.last_words code own ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨h1, rfl⟩ := given_eq.1 h
  obtain ⟨-, -, -, -, -, rounding, -, -, last⟩ := C.2.2 code k hc hk
  have hq := Mldsa.Q_val
  have hr : k.roundingConstant < q := Nat.mod_lt _ q_pos
  unfold batch.last_words batch.last_words_loop
  step as ⟨half, hh⟩
  step with rounding as ⟨c, hc'⟩
  step with ring_sub half c (by rw [q_eq]; omega) (hc' ▸ hr) as ⟨rest, hrest⟩
  rw [map_range]
  refine set_loop (·.val) _ _ _ own ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.last_words_loop.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.last_words_loop.body, e, bind_tc_ok]
  step as ⟨u, hu⟩
  step with ring_add u rest (by rw [hu, hy]; exact under_nats h1 _ hi) (hrest ▸ Nat.mod_lt _ q_pos) as ⟨d, hd⟩
  step with last d (hd ▸ Nat.mod_lt _ q_pos) as ⟨w, hw⟩
  step as ⟨s, hs⟩
  refine ⟨_, rfl, w, by simp [hs], ?_⟩
  rw [hw, hd, hrest, hc', hu, hy, nats_get _ _ hi, hh, hq]
  congr 1
  rw [q_eq] at hr ⊢; omega
theorem less_spec {l} (x : Slice U32) (c : U32) (h : less (nats x.val) c.val = some l) : batch.less x c ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨⟨h1, h2⟩, rfl⟩ := given_eq.1 h
  unfold batch.less batch.less_loop
  rw [map_range]
  refine set_loop (·.val) _ _ _ x ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.less_loop.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.less_loop.body, e, bind_tc_ok]
  step as ⟨u, hu⟩
  step with ring_sub u c (by rw [hu, hy]; exact under_nats h1 _ hi) h2 as ⟨d, hd⟩
  step as ⟨s, hs⟩
  exact ⟨_, rfl, d, by simp [hs], by rw [hd, hu, hy, nats_get _ _ hi]⟩
theorem entries_spec {l} (table : Slice U32) (theta lane count size : Usize) (out : alloc.vec.Vec U32)
    (h : entries (nats table.val) theta.val lane.val count.val size.val = some l) (room : out.val.length + size.val < 2 ^ 31) :
    batch.entries table theta (lane, count) size out ⦃ r => nats r.val = nats out.val ++ l ⦄ := by
  obtain ⟨h1, h2⟩ := mapM_some h
  simp only [List.length_range] at h1 h2
  have big := usize_big
  have := table.property
  unfold batch.entries batch.entries_loop
  refine spec_mono (push_loop _ (l[·]!) _ _ rfl ?_ fun it it' y e => by simp [batch.entries_loop.body, e])
    fun r hr => by rw [hr, ← h1, ← as_range]
  intro k it it' y hk e hy
  have := h2 k.val hk
  rw [show (List.range size.val)[k.val]! = k.val by simp [hk]] at this
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.1 this
  simp only [nats_length] at hlt
  simp only [batch.entries_loop.body, e, lift, bind_tc_ok]
  have hx : (k ^^^ theta).val = k.val ^^^ theta.val := UScalar.val_xor _ _
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨v, hv'⟩
  step as ⟨o, ho⟩
  refine ⟨_, rfl, v, ho, ?_⟩
  rw [← hv, hv']
  simp [nats, hb, ha, hx]

end Refine.Yedoma.Proof.Batch
