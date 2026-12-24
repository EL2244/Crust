import Rust.NunatakStatelessKeygen.Funs.KeygenDisk
import Refine.StatelessKeygen.Proof.ReadWire
import Refine.StatelessKeygen.Proof.SeedsMake3
/-! # Calls that read into a state, flags and contributions -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

/-! ## Calls that read into a state -/

variable {α β γ δ σ τ : Type} {r : bytes.Reader}
/-- The state after a call that succeeds, or its refusal. -/
def packed (z : Res Unit × σ × bytes.Reader) : Res σ := match z.1 with | .Ok _ => .Ok z.2.1 | .Err e => .Err e
abbrev Into (r : bytes.Reader) (p : Reads β) (rel : σ → β → Prop) (z : Res Unit × σ × bytes.Reader) : Prop :=
  Took r p rel (packed z) z.2.2
theorem Into.cases {p : Reads β} {rel : σ → β → Prop} {y s r₁} (g : Into r p rel (y, s, r₁)) : r₁.bytes = r.bytes ∧ Inside r₁ ∧
    ((∃ w, y = .Ok () ∧ p (rest r) = some (w, rest r₁) ∧ rel s w) ∨ y = .Err .Malformed ∧ p (rest r) = none) := by
  obtain ⟨h1, h2, ⟨v, w, e, h3, h4⟩ | ⟨e, h3⟩⟩ := g <;> cases y <;> cases e
  exacts [⟨h1, h2, .inl ⟨w, rfl, h3, h4⟩⟩, ⟨h1, h2, .inr ⟨rfl, h3⟩⟩]
theorem into_ok {rel : σ → β → Prop} {s w} (h : rel s w) (i : Inside r) :
    (ok (.Ok (), s, r) : Result (Res Unit × σ × bytes.Reader)) ⦃ Into r (pure w) rel ⦄ := (spec_ok _).2 (Took.done h i)
theorem into_err {rel : σ → β → Prop} {s} (i : Inside r) :
    (ok (.Err .Malformed, s, r) : Result (Res Unit × σ × bytes.Reader)) ⦃ Into r refuse rel ⦄ := (spec_ok _).2 (Took.fail i)
theorem into_try {f : Result (Res α × bytes.Reader)} {p : Reads β} {rel : α → β → Prop}
    (hf : f ⦃ y r₁ => Took r p rel y r₁ ⦄) {K : Res α × bytes.Reader → Result (Res Unit × σ × bytes.Reader)}
    {k : β → Reads δ} {rel' : σ → δ → Prop} (hk : ∀ v w r₁, rel v w → Inside r₁ → K (.Ok v, r₁) ⦃ Into r₁ (k w) rel' ⦄)
    (he : ∀ r₁, ∃ s, K (.Err .Malformed, r₁) = ok (.Err .Malformed, s, r₁) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]; exact ⟨_, rfl⟩) :
    (f >>= K) ⦃ Into r (p >>= k) rel' ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨y, r₁⟩ ⟨h1, h2, ⟨v, w, rfl, e, h⟩ | ⟨rfl, e⟩⟩
  · exact spec_mono (hk v w r₁ h h2) fun _ g => Took.next e h1 g
  · obtain ⟨s, he⟩ := he r₁
    rw [he]; exact (spec_ok _).2 (Took.stop e h1 h2)
theorem filter_mapM (l : List ℕ) (P : ℕ → Bool) (g : ℕ → Reads β) : (l.filter P).mapM g =
    (l.mapM fun j => if P j then some <$> g j else pure none) >>= fun x => pure (x.filterMap id) := by
  induction l with
  | nil => simp
  | cons a l ih => cases c : P a <;> simp [c, ih]
theorem lookup_snoc (l : List (ℕ × β)) (i : ℕ) (b : β) (h : ∀ x ∈ l, x.1 < i) (j : ℕ) :
    (l ++ [(i, b)]).lookup j = if j = i then some b else l.lookup j := by
  rw [List.lookup_append]
  split_ifs with c
  · rw [List.lookup_eq_none_iff.2 fun x hx => by have := h x hx; simp; omega]; simp [c]
  · have : (j == i) = false := by simpa using c
    simp [List.lookup, this]
/-- A loop over the parties other than me that reads into a state. -/
theorem others_loop (me : Usize)
    (body : Span × σ × bytes.Reader → Result (ControlFlow (Span × σ × bytes.Reader) (Res Unit × σ × bytes.Reader)))
    (f : σ → Usize → bytes.Reader → Result (Res Unit × σ × bytes.Reader)) (p : ℕ → Reads β)
    (J : σ → List (ℕ × β) → Prop) (s : σ) (i0 : Inside r) (h0 : J s [])
    (hf : ∀ s (j : Usize) r l, j.val < 4 → j.val ≠ me.val → Inside r → J s l → (∀ x ∈ l, x.1 < j.val) →
      f s j r ⦃ Into r (p j.val) fun s' w => J s' (l ++ [(j.val, w)]) ⦄)
    (hs : ∀ i it it' s r l, J s l → nextOf it = ok (some i, it') → body (it, s, r) = if i != me then (do
      let z ← f s i r
      match z.1 with
      | .Ok _ => ok (cont (it', z.2))
      | .Err e => ok (done (core.result.Result.Err e, z.2))) else ok (cont (it', s, r)))
    (hd : ∀ it it' s r, nextOf it = ok (none, it') → body (it, s, r) = ok (done (.Ok (), s, r))) :
    loop body (⟨0#usize, 4#usize⟩, s, r) ⦃ Into r ((others me.val me.val).mapM fun j => (j, ·) <$> p j) J ⦄ := by
  rw [others, filter_mapM]
  refine spec_mono (read_loop body (·.2) _ (fun t l => J t.1 (l.filterMap id) ∧ ∀ x ∈ l.filterMap id, x.1 < l.length)
    (fun z => (packed z, z.2.2)) (fun s l => J s (l.filterMap id)) 4#usize (s, r) i0 ⟨h0, by simp⟩ ?_ ?_)
    fun _ g => Took.map g fun _ _ h => h
  · rintro j it it' ⟨s, r⟩ l hj en i₁ hl ⟨h1, h2⟩
    rw [hs _ _ _ _ _ _ h1 en]
    split <;> rename_i c
    · have c : j.val ≠ me.val := by simpa using c
      rw [if_pos (by simpa using c)]
      refine spec_bind (hf s j r _ hj c i₁ h1 (hl ▸ h2)) ?_
      rintro ⟨y, s', r'⟩ g
      obtain ⟨g1, g2, ⟨w, rfl, e, h⟩ | ⟨rfl, e⟩⟩ := g.cases
      · refine (spec_ok _).2 (.inl ⟨(s', r'), some (j.val, w), rfl, g1, g2, ?_, by simpa using h, ?_⟩)
        · rw [reads_map, reads_map, reads_assoc, bind_some e]; rfl
        · rw [List.filterMap_append, List.forall_mem_append, List.length_append]
          exact ⟨fun x hx => (h2 x hx).trans_le (by simp), by simp [hl]⟩
      · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, g1, g2, by rw [reads_map, reads_map, reads_assoc, bind_none e]⟩)
    · have c : j.val = me.val := by simpa using c
      rw [if_neg (by simp [c])]
      refine (spec_ok _).2 (.inl ⟨(s, r), none, rfl, rfl, i₁, rfl, by simpa using h1, ?_⟩)
      rw [List.filterMap_append, List.length_append]
      exact fun x hx => (h2 x (by simpa using hx)).trans_le (by simp)
  · rintro it it' ⟨s, r⟩ l en _ ⟨h1, _⟩
    rw [hd _ _ _ _ en]
    exact (spec_ok _).2 ⟨_, s, rfl, rfl, h1⟩

/-! ## Flags and contributions -/

variable (r) (i : Inside r)
include i
theorem read_flag_took : keygen.disk.read_flag r ⦃ y r' => Took r flag (· = ·) y r' ⦄ := by
  unfold keygen.disk.read_flag
  rw [← bind_pure flag]
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_ <;> simp only [uncurry_apply_pair, branch_ok, bind_tc_ok] <;> exact took_ok rfl i₁
omit i in
theorem putAll_succ (h : Held) (keys : List (ℕ × ℕ)) (x : Bytes) (k : ℕ) (hk : k < keys.length) :
    h.putAll (keys.take (k + 1)) x = (h.putAll (keys.take k) x).put keys[k] (block x k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Held.putAll, List.zipIdx_append, List.foldl_append]
  simp [Held.putAll, hk.le]
omit i in
theorem putAll_take (h : Held) (keys : List (ℕ × ℕ)) (x : Bytes) : h.putAll keys (x.take (32 * keys.length)) = h.putAll keys x := by
  refine List.foldl_ext _ _ _ fun a y hy => ?_
  have := List.snd_lt_of_mem_zipIdx hy
  rw [block, block, List.drop_take, List.take_take, min_eq_left (by omega)]
theorem read_bytes_took [Outside] (L : alloc.vec.Vec keygen.seeds.Header) (me : Usize) (hL : (toList L).Fits) :
    keygen.disk.read_bytes L me r ⦃ y r' => Took r (take (32 * (needed (toList L) me.val).length))
      (fun b x => toHeld b = Held.putAll (fun _ _ => none) (needed (toList L) me.val) x ∧ GoodHeld b) y r' ⦄ := by
  unfold keygen.disk.read_bytes keygen.disk.read_bytes_loop
  have := hL.1
  rw [toList, List.length_map] at this
  refine spec_bind (needed_spec L me this) fun need ⟨en, _⟩ => spec_bind bytes_default_spec fun b ⟨eb, gb⟩ => ?_
  have lt := needed_lt (j := me.val) hL
  rw [← en] at lt ⊢
  have len : (toPairs need.val).length = need.val.length := by simp [toPairs]
  refine span_loop stepsSize _ (fun k t => t.1.bytes = r.bytes ∧ Inside t.1 ∧ 32 * k ≤ (rest r).length ∧
    rest t.1 = (rest r).drop (32 * k) ∧ toHeld t.2 = Held.putAll (fun _ _ => none) ((toPairs need.val).take k) (rest r) ∧
    GoodHeld t.2) _ _ _ _ ⟨rfl, i, by simp, rfl, eb, gb⟩ ?_ ?_
  · rintro k it it' ⟨r₁, b⟩ - hk en ⟨h1, h2, h3, h4, h5, h6⟩
    have hk : k.val < need.val.length := by simpa using hk
    dsimp only at *
    simp only [keygen.disk.read_bytes_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (key_took r₁ h2) ?_
    have l1 : (rest r₁).length = (rest r).length - 32 * k.val := by rw [h4]; simp
    rintro ⟨y, r₂⟩ ⟨g1, g2, ⟨v, w, rfl, e, rfl⟩ | ⟨rfl, e⟩⟩
    · have c : 32 ≤ (rest r₁).length := by
        by_contra c
        rw [take_none (by omega)] at e; cases e
      rw [take_some c] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) need k = ok need.val[k.val] :=
        eq_ok_of_spec (by step*)
      rcases ex : need.val[k.val] with ⟨x, y⟩
      have at' : (toPairs need.val)[k.val] = (x.val, y.val) := by simp [toPairs, ex]
      obtain ⟨hx, hy⟩ := lt _ (at' ▸ List.getElem_mem (len ▸ hk))
      simp only [uncurry_apply_pair, bind_tc_ok, ix, ex]
      refine spec_bind (bytes_put_spec b x y v hx hy) fun b' ⟨e1, e2⟩ => ?_
      step
      refine .inl ⟨_, rfl, g1.trans h1, g2, by omega, by rw [← e.2, h4, List.drop_drop]; rfl, ?_, e2 h6⟩
      rw [putAll_succ _ _ _ _ (len ▸ hk), e1, h5, at', block, ← h4, e.1]
    · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok, spec_ok]
      refine .inr ⟨_, rfl, g1.trans h1, g2, .inr ⟨rfl, take_none ?_⟩⟩
      by_contra c
      rw [take_some (by omega)] at e; cases e
  · rintro it it' ⟨r₁, b⟩ en ⟨h1, h2, h3, h4, h5, h6⟩
    have m : max (0#usize).val need.len.val = (toPairs need.val).length := by simp [len]
    rw [m] at h3 h4 h5
    simp only [keygen.disk.read_bytes_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, .inl ⟨b, _, rfl, by rw [take_some h3, h4], ?_, h6⟩⟩
    rw [putAll_take, h5, List.take_length]

end Refine.StatelessKeygen
