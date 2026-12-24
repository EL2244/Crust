import Sylvanite.Gen.Tokens.Table
import Sylvanite.Proof.Impl.Tokens.Sha256
import Sylvanite.Proof.Math.Tokens.Table
/-! table.rs: `find` returns the last index of the item, whatever the hash key. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

abbrev A32 := Array U8 32#usize

/-- The items of a table. -/
def itemsV (t : table.Table) : List Bytes := t.items.val.map fun a => bytesV a.val

theorem hash_total (key x : A32) : ∃ h, table.hash key x = .ok h := by
  have : table.hash key x ⦃ _ => True ⦄ := by
    unfold table.hash
    have d : ∀ v : alloc.vec.Vec U8, v.deref.length = v.val.length := fun v => by simp [alloc.vec.Vec.deref]
    step as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    have : s.length = 32 ∧ s1.length = 32 := by simp [hs, hs1]
    step as ⟨v, hv⟩
    have : v.deref.length = 64 := by rw [d, hv]; simp; scalar_tac
    step*
  exact (WP.spec_imp_exists this).imp fun _ h => h.1

noncomputable def hashOf (key x : A32) : U32 := (hash_total key x).choose

@[step] theorem hash_spec (key x : A32) : table.hash key x ⦃ h => h = hashOf key x ⦄ := by
  rw [(hash_total key x).choose_spec]; simp [hashOf]

/-- The bucket of item `i`. -/
abbrev bucket (hs : List U32) (n : ℕ) (i : ℕ) : ℕ := (hs[i]!).val % n

structure Chains (hs heads next : List U32) (k : ℕ) : Prop where
  len : next.length = k
  next : ∀ i < k, (next[i]!).val = link (bucket hs heads.length) (bucket hs heads.length i) i
  heads : ∀ b < heads.length, (heads[b]!).val = link (bucket hs heads.length) b k

structure TableWF (t : table.Table) : Prop where
  hashes : t.hashes.val = t.items.val.map (hashOf t.key)
  size : t.items.val.length ≤ 2 ^ 30
  pos : 0 < t.heads.val.length
  chains : Chains t.hashes.val t.heads.val t.next.val t.items.val.length

theorem Chains.step {hs hs' heads next : List U32} {k : ℕ} (c : Chains hs heads next k)
    (e : ∀ i < k, hs'[i]! = hs[i]!) (hp : 0 < heads.length) {b : ℕ} (hb : b = bucket hs' heads.length k)
    {x y : U32} (hx : x = heads[b]!) (hy : y.val = k + 1) :
    Chains hs' (heads.set b y) (next ++ [x]) (k + 1) := by
  have lc : ∀ b, ∀ n ≤ k, link (bucket hs' heads.length) b n = link (bucket hs heads.length) b n :=
    fun b n hn => link_congr b fun i hi => by simp only [bucket, e i (by omega)]
  have hlt : b < heads.length := hb ▸ Nat.mod_lt _ hp
  have hl := c.len
  refine ⟨by simp [hl], fun i hi => ?_, fun d hd => ?_⟩ <;> rw [List.length_set] at *
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
    · rw [lc _ _ g.le, bucket, e i g, ← c.next i g]; simp_lists
    · rw [← hb, lc _ _ le_rfl, ← c.heads b hlt, ← hx]; simp_lists
  · rw [link, ← hb]
    split
    · rename_i g; subst g; rw [← hy]; simp_lists
    · rw [lc _ _ le_rfl, ← c.heads d hd]; simp_lists

@[step] theorem table_new_spec (key : A32) :
    table.new key ⦃ t => TableWF t ∧ itemsV t = [] ∧ t.key = key ⦄ := by
  unfold table.new
  step as ⟨v, hv, hl⟩
  refine ⟨⟨by simp, by simp, by simp [hv], by simp, by simp, fun b hb => ?_⟩, by simp [itemsV]⟩
  simp only [hv, List.length_replicate] at hb ⊢
  rw [getElem!_pos _ b (by simpa using hb), List.getElem_replicate]; rfl

theorem cast_up32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by scalar_tac

@[step] theorem chains_spec (hs : Slice U32) (n : Usize) (hn : 0 < n.val) (hl : hs.length ≤ 2 ^ 30) :
    table.chains hs n ⦃ heads next => heads.val.length = n.val ∧ Chains hs.val heads.val next.val hs.length ⦄ := by
  unfold table.chains
  step as ⟨v, hv, _⟩
  unfold table.chains_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) => hs.length - p.2.2.val)
    (fun p => p.2.2.val ≤ hs.length ∧ p.1.val.length = n.val ∧ Chains hs.val p.1.val p.2.1.val p.2.2.val)
  · rintro ⟨h, x, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have := h3.len
    unfold table.chains_loop.body
    dsimp only
    split
    · step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨b, hb⟩
      have hb' : b.val < h.val.length := by rw [hb, h2]; exact Nat.mod_lt _ hn
      step as ⟨y, hy⟩
      step as ⟨x1, hx1⟩
      step as ⟨j, hj⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨z, hz⟩
      refine ⟨by scalar_tac, by simp [hback, h2], ?_, by scalar_tac⟩
      rw [hback, alloc.vec.Vec.set_val_eq, hx1, hj]
      refine h3.step (fun _ _ => rfl) (by omega) ?_ ?_ (by scalar_tac)
      · rw [hb, ha', cast_up32, ha, h2, bucket, getElem!_pos hs.val]
      · rw [hy, getElem!_pos h.val]
    · simp only [WP.spec_ok]
      exact ⟨h2, by rwa [show i.val = hs.length by scalar_tac] at h3⟩
  · refine ⟨by simp, by simp [hv], by simp, by simp, fun b hb => ?_⟩
    simp only [hv, List.length_replicate] at hb ⊢
    rw [getElem!_pos _ b (by simpa using hb), List.getElem_replicate]; rfl

@[step] theorem push_spec (t : table.Table) (x : A32) (h : TableWF t) :
    table.push t x ⦃ ok t' => TableWF t' ∧ t'.key = t.key ∧ ok = decide ((itemsV t).length < 2 ^ 30) ∧
      itemsV t' = if ok then itemsV t ++ [bytesV x.val] else itemsV t ⦄ := by
  unfold table.push
  have hm : table.MAX_ITEMS.val = 2 ^ 30 := by unfold table.MAX_ITEMS; rfl
  have hi : (itemsV t).length = t.items.val.length := by simp [itemsV]
  have hh : t.hashes.val.length = t.items.val.length := by simp [h.hashes]
  dsimp only
  split
  · simp only [WP.spec_ok]
    exact ⟨h, rfl, by simp; scalar_tac, rfl⟩
  · have hp := h.pos
    have : (if t.items.len ≥ t.heads.len then do
          let i2 ← 2#usize * t.items.len
          let (heads, next) ← table.chains t.hashes.deref i2
          Result.ok (next, heads)
        else Result.ok (t.next, t.heads)) ⦃ nx hd => 0 < hd.val.length ∧
          Chains t.hashes.val hd.val nx.val t.items.val.length ⦄ := by
      split
      · have d : t.hashes.deref.val = t.hashes.val := by simp [alloc.vec.Vec.deref]
        have d' : t.hashes.deref.length = t.items.val.length := by rw [Slice.length, d, hh]
        step as ⟨m, hm⟩
        step as ⟨hd, nx, g1, g2⟩
        rw [d, d'] at g2
        exact ⟨by scalar_tac, g2⟩
      · exact ⟨hp, h.chains⟩
    step with this as ⟨nx, hd, g1, g2⟩
    have := g2.len
    step as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    step as ⟨b, hb⟩
    have hb' : b.val < hd.val.length := by rw [hb]; exact Nat.mod_lt _ g1
    step as ⟨v2, e2⟩
    step as ⟨v3, e3⟩
    step as ⟨y, hy⟩
    step as ⟨v4, e4⟩
    step as ⟨j, hj⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨z, hz⟩
    refine ⟨⟨by simp [e2, e3, hu, h.hashes], by simp [e2]; scalar_tac, by simp [hback, g1], ?_⟩,
      by simp; scalar_tac, by simp [itemsV, e2]⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, e2, e3, e4, List.length_append, List.length_singleton]
    refine g2.step (fun i hi => by simp_lists) g1 ?_ ?_ (by scalar_tac)
    · rw [hb, hu', cast_up32, bucket]; congr 2; simp_lists
    · rw [hy, getElem!_pos hd.val]

@[step] theorem find_spec (t : table.Table) (x : A32) (h : TableWF t) :
    table.find t x ⦃ r => IsLast (itemsV t) (bytesV x.val) (r.map (·.val)) ⦄ := by
  unfold table.find
  have hp := h.pos
  step as ⟨u, hu⟩
  step as ⟨u', hu'⟩
  step as ⟨b, hb⟩
  have hb' : b.val < t.heads.val.length := by rw [hb]; exact Nat.mod_lt _ hp
  step as ⟨y, hy⟩
  step as ⟨l, hl⟩
  set f := bucket t.hashes.val t.heads.val.length with hf
  set n := t.items.val.length with hn
  have at_ : ∀ j, (itemsV t)[j]? = some (bytesV x.val) → j < n ∧ f j = b.val := by
    intro j e
    simp only [itemsV, List.getElem?_map, Option.map_eq_some_iff, bytesV_inj] at e
    obtain ⟨a, e1, e2⟩ := e
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e1
    refine ⟨hj, ?_⟩
    have : t.items.val[j] = x := Aeneas.Std.Array.ext _ _ e2
    rw [hf, bucket, h.hashes, hb, hu', cast_up32, hu, ← this]
    simp [hj]
  have skip : ∀ k ≤ n, (∀ j ≥ k, (itemsV t)[j]? ≠ some (bytesV x.val)) →
      ∀ j ≥ link f b.val k, (itemsV t)[j]? ≠ some (bytesV x.val) := by
    intro k _ g j hj e
    by_cases c : j < k
    · exact link_skip hj c (at_ j e).2
    · exact g j (by omega) e
  have : table.find_loop t.items t.next x l false ⦃ l found => l.val ≤ n ∧
      (∀ j ≥ l.val, (itemsV t)[j]? ≠ some (bytesV x.val)) ∧
      if found then l.val ≠ 0 ∧ (itemsV t)[l.val - 1]? = some (bytesV x.val) else l.val = 0 ⦄ := by
    unfold table.find_loop
    apply loop.spec_decr_nat (fun (p : Usize × Bool) => p.1.val + if p.2 then 0 else 1)
      (fun p => p.1.val ≤ n ∧ (∀ j ≥ p.1.val, (itemsV t)[j]? ≠ some (bytesV x.val)) ∧
        (p.1.val ≠ 0 → f (p.1.val - 1) = b.val) ∧
        (p.2 = true → p.1.val ≠ 0 ∧ (itemsV t)[p.1.val - 1]? = some (bytesV x.val)))
    · rintro ⟨l, fd⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      unfold table.find_loop.body
      split
      · rename_i g; simp only [WP.spec_ok]; exact ⟨h1, h2, h4 g⟩
      · rename_i g
        split
        · have l0 : l.val ≠ 0 := by scalar_tac
          have hl := h.chains.len
          step as ⟨i, hi⟩
          step as ⟨a, ha⟩
          step as ⟨s, hs⟩
          step as ⟨s1, hs1⟩
          step as ⟨c, hc⟩
          have ea : (itemsV t)[l.val - 1]? = some (bytesV a.val) := by
            rw [← hi, ha]; simp [itemsV, show i.val < t.items.val.length by scalar_tac]
          simp only [hs, hs1, Array.val_to_slice] at hc
          split
          · simp only [WP.spec_ok]
            refine ⟨h1, h2, h3, fun _ => ⟨l0, ?_⟩, by simp⟩
            rw [ea]; simp_all
          · step as ⟨z, hz⟩
            step as ⟨z', hz'⟩
            have ez : z'.val = link f b.val (l.val - 1) := by
              rw [hz', cast_up32, hz, ← h3 l0, ← hi, ← h.chains.next _ (by scalar_tac), getElem!_pos t.next.val]
            have := link_le f b.val (l.val - 1)
            refine ⟨by omega, ez ▸ skip _ (by omega) fun j hj => ?_, ez ▸ link_bucket, by simp, by simp; omega⟩
            rcases Nat.eq_or_lt_of_le hj with rfl | q
            · rw [ea]; simp_all
            · exact h2 j (by omega)
        · simp only [WP.spec_ok]; exact ⟨h1, h2, by simp; scalar_tac⟩
    · have el : l.val = link f b.val n := by
        rw [hl, cast_up32, hy, ← h.chains.heads _ hb', getElem!_pos t.heads.val]
      exact ⟨el ▸ link_le .., el ▸ skip n le_rfl fun j hj e => by have := (at_ j e).1; omega,
        el ▸ link_bucket, by simp⟩
  step with this as ⟨l1, fd, g1, g2, g3⟩
  split
  · rename_i g
    rw [if_pos g] at g3
    step as ⟨i, hi⟩
    simp only [Option.map_some, IsLast, hi]
    exact ⟨g3.2, fun j hj => g2 j (by omega)⟩
  · rename_i g
    rw [if_neg g] at g3
    simp only [WP.spec_ok]
    intro m
    obtain ⟨j, e⟩ := List.getElem?_of_mem m
    exact g2 j (by omega) e

end Sylvanite.Impl.Tok
