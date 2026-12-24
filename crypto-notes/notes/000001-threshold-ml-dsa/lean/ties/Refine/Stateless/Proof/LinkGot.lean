import Refine.Stateless.Proof.LinkFact
/-! # Readers in sequence -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

variable {α β γ δ : Type} {x : Slice U8} {a a₁ a₂ : Usize}
theorem Got.next {rd : Reader β} {k : β → Reader δ} {rel : γ → δ → Prop} {w r}
    (e : rd.run (rest x a) = some (w, rest x a₁)) (h : a.val ≤ a₁.val) (g : Got x a₁ (k w) rel r a₂) :
    Got x a (rd >>= k) rel r a₂ := by
  have : (rd >>= k).run (rest x a) = (k w).run (rest x a₁) := by simp [StateT.run_bind, e]
  rcases g with ⟨v, u, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  exacts [.inl ⟨v, u, h1, this ▸ h2, h3, by omega, h5⟩, .inr ⟨h1, this ▸ h2⟩]
theorem Got.stop {rd : Reader β} {k : β → Reader δ} {rel : γ → δ → Prop} (e : rd.run (rest x a) = none) :
    Got x a (rd >>= k) rel (.Err .Malformed) a₂ := .inr ⟨rfl, by simp [StateT.run_bind, e]⟩
theorem Got.done {rel : α → β → Prop} {v w} (h : rel v w) (ha : a.val ≤ x.val.length) : Got x a (pure w) rel (.Ok v) a :=
  .inl ⟨v, w, rfl, rfl, h, le_rfl, ha⟩
theorem Got.fail {rel : α → β → Prop} : Got x a failure rel (.Err .Malformed) a₂ := .inr ⟨rfl, rfl⟩
theorem Got.imp {rd : Reader β} {rel rel' : α → β → Prop} {r} (g : Got x a rd rel r a₁) (h : ∀ v w, rel v w → rel' v w) :
    Got x a rd rel' r a₁ := g.imp_left fun ⟨v, w, h1, h2, h3, h4⟩ => ⟨v, w, h1, h2, h _ _ h3, h4⟩
/-- One call under the question mark, and the rest K, which passes a refusal on. -/
theorem got_try {f : Result (core.result.Result α Abort × Usize)} {rd : Reader β} {rel : α → β → Prop}
    (hf : f ⦃ r a₁ => Got x a rd rel r a₁ ⦄)
    {K : core.result.Result α Abort × Usize → Result (core.result.Result γ Abort × Usize)} {k : β → Reader δ}
    {rel' : γ → δ → Prop}
    (hk : ∀ v w a₁, rel v w → a₁.val ≤ x.val.length → K (.Ok v, a₁) ⦃ r a₂ => Got x a₁ (k w) rel' r a₂ ⦄)
    (he : ∀ a₁, K (.Err .Malformed, a₁) = ok (.Err .Malformed, a₁) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]) :
    (f >>= K) ⦃ r a₂ => Got x a (rd >>= k) rel' r a₂ ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨r, a₁⟩ (⟨v, w, rfl, e, h, h1, h2⟩ | ⟨rfl, e⟩)
  · exact spec_mono (hk v w a₁ h h2) fun ⟨_, _⟩ g => Got.next e h1 g
  · rw [he]; exact (spec_ok _).2 (Got.stop e)
theorem cut_rest (n : ℕ) (h : a.val + n ≤ x.val.length) (e : a₁.val = a.val + n) :
    (take n).run (rest x a) = some ((rest x a).take n, rest x a₁) := by
  show cut n _ = _
  rw [cut, if_pos (by simp; omega), rest, rest, List.drop_drop, e]
theorem cut_short (n : ℕ) (ha : a.val ≤ x.val.length) (h : ¬ a.val + n ≤ x.val.length) : (take n).run (rest x a) = none := by
  show cut n _ = _
  rw [cut, if_neg (by simp; omega)]
theorem got_take (x : Slice U8) (a n : Usize) (ha : a.val ≤ x.val.length) :
    link.read x a n ⦃ r a' => Got x a (take n.val) (fun s y => bytes s.val = y ∧ s.val.length = n.val) r a' ⦄ := by
  refine spec_mono (read_spec x a n) ?_
  rintro ⟨r, a'⟩ h
  simp only [uncurry'] at h ⊢
  split_ifs at h with c
  · obtain ⟨s, rfl, hs, e⟩ := h
    exact .inl ⟨s, _, rfl, cut_rest _ c e, ⟨by rw [hs, bytes_take, bytes_drop], by rw [hs]; simp; omega⟩, by omega, by omega⟩
  · exact .inr ⟨h.1, cut_short _ ha c⟩
theorem map_run {f : β → δ} {rd : Reader β} {y : Bytes} : (f <$> rd).run y = (rd.run y).map fun p => (f p.1, p.2) := by
  rw [StateT.run_map]; rfl
theorem got_byte (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    link.read_byte x a ⦃ r a' => Got x a byte (fun v n => v.val = n) r a' ⦄ := by
  refine spec_mono (read_byte_spec x a) ?_
  rintro ⟨r, a'⟩ h
  simp only [uncurry'] at h ⊢
  split_ifs at h with c
  · refine .inl ⟨_, _, h.1, by rw [byte, map_run, cut_rest 1 c h.2]; rfl, ?_, by omega, by omega⟩
    rw [rest, ← bytes_drop, List.drop_eq_getElem_cons c, bytes_cons]; simp [number]
  · exact .inr ⟨h.1, by rw [byte, map_run, cut_short 1 ha (by omega)]; rfl⟩
theorem got_word (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    link.read_u32 x a ⦃ r a' => Got x a word (fun v n => v.val = n) r a' ⦄ := by
  refine spec_mono (read_u32_spec x a) ?_
  rintro ⟨r, a'⟩ h
  simp only [uncurry'] at h ⊢
  split_ifs at h with c
  · obtain ⟨v, rfl, hv, e⟩ := h
    exact .inl ⟨_, _, rfl, by rw [word, map_run, cut_rest 4 c e]; rfl, hv, by omega, by omega⟩
  · exact .inr ⟨h.1, by rw [word, map_run, cut_short 4 ha c]; rfl⟩
theorem cast_size (v : U32) : (UScalar.cast .Usize v).val = v.val := by simp
theorem got_string (x : Slice U8) (a cap : Usize) (ha : a.val ≤ x.val.length) : link.read_string x a cap ⦃ r a' =>
    Got x a (string cap.val) (fun s y => bytes s.val = y ∧ s.val.length ≤ cap.val) r a' ⦄ := by
  unfold link.read_string string
  refine got_try (got_word x a ha) fun v n a₁ h h₁ => ?_
  subst h
  have := cast_size v
  simp only [uncurry_apply_pair, branch_ok, lift, bind_tc_ok]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Got.fail
  · rw [if_neg (by scalar_tac), ← this]
    exact spec_mono (got_take x a₁ _ h₁) fun ⟨_, _⟩ g => Got.imp g fun _ _ h => ⟨h.1, by scalar_tac⟩
theorem got_key (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    link.read_key x a ⦃ r a' => Got x a (take 32) (fun k y => bytes k.val = y) r a' ⦄ := by
  unfold link.read_key
  step as ⟨s, back, hs, hback⟩
  rw [← bind_pure (take 32)]
  refine got_try (got_take x a 32#usize ha) fun v y a₁ h h₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have := h.2
  step as ⟨t, ht⟩
  exact Got.done (by rw [hback, Array.from_slice_val _ _ (by rw [ht]; simpa using h.2), ht, h.1]) h₁
theorem got_view (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    link.read_view x a ⦃ r a' => Got x a (take 64) (fun k y => bytes k.val = y) r a' ⦄ := by
  unfold link.read_view
  step as ⟨s, back, hs, hback⟩
  rw [← bind_pure (take 64)]
  refine got_try (got_take x a 64#usize ha) fun v y a₁ h h₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have := h.2
  step as ⟨t, ht⟩
  exact Got.done (by rw [hback, Array.from_slice_val _ _ (by rw [ht]; simpa using h.2), ht, h.1]) h₁
/-- A loop that reads one value in each turn, and stops reading at the first refusal. -/
theorem many_loop {σ : Type} (body : Span × Usize × σ × Bool × Abort →
      Result (ControlFlow (Span × Usize × σ × Bool × Abort) (Usize × σ × Bool × Abort)))
    (f : Usize → Usize → σ → Result (core.result.Result Unit Abort × Usize × σ)) (rd : Reader β) (J : σ → List β → Prop)
    (n : Usize) (s : σ) (ha : a.val ≤ x.val.length) (h0 : J s [])
    (hs : ∀ it it' i a s b e, nextOf it = ok (some i, it') → body (it, a, s, b, e) = if b then (do
      let (y, a₁, s₁) ← f i a s
      match y with
      | .Ok _ => ok (cont (it', a₁, s₁, true, e))
      | .Err e' => ok (cont (it', a₁, s₁, false, e'))) else ok (cont (it', a, s, false, e)))
    (hd : ∀ it it' z, nextOf it = ok (none, it') → body (it, z) = ok (done z))
    (hf : ∀ (i a : Usize) s l, i.val < n.val → l.length = i.val → a.val ≤ x.val.length → J s l →
      f i a s ⦃ y a₁ s₁ => Got x a rd (fun _ w => J s₁ (l ++ [w])) y a₁ ⦄) :
    loop body (⟨0#usize, n⟩, a, s, true, .Malformed) ⦃ a' s' b e => Got x a ((List.range n.val).mapM fun _ => rd)
      (fun o l => J o l ∧ l.length = n.val) (if b then .Ok s' else .Err e) a' ⦄ := by
  refine index_loop body (fun i z => Got x a ((List.range i).mapM fun _ => rd) (fun o l => J o l ∧ l.length = i)
    (if z.2.2.1 then .Ok z.2.1 else .Err z.2.2.2) z.1) _ _ _ _ (by simp) (Got.done ⟨h0, rfl⟩ ha) ?_ ?_
  · rintro i it it' ⟨a₁, s₁, b, e⟩ hi en g
    rw [hs _ _ _ _ _ _ _ en]
    have unf : ((List.range (i.val + 1)).mapM fun _ => rd) =
        ((List.range i.val).mapM fun _ => rd) >>= fun l => rd >>= fun w => pure (l ++ [w]) := by
      simp [List.range_succ, List.mapM_append]
    cases b
    · rcases g with ⟨_, _, h, _⟩ | ⟨h, g⟩
      · cases h
      · exact (spec_ok _).2 ⟨_, rfl, unf ▸ (by cases h; exact Got.stop g)⟩
    · rcases g with ⟨_, l, h, g, ⟨hJ, hl⟩, h1, h2⟩ | ⟨h, _⟩
      swap; · cases h
      cases h
      refine spec_bind (hf i a₁ s₁ l hi hl h2 hJ) ?_
      rintro ⟨y, a₂, s₂⟩ (⟨v, w, rfl, e', h, h3, h4⟩ | ⟨rfl, e'⟩)
      · exact (spec_ok _).2 ⟨_, rfl, unf ▸ Got.next g h1 (Got.next e' h3 (Got.done ⟨h, by simp [hl]⟩ h4))⟩
      · exact (spec_ok _).2 ⟨_, rfl, unf ▸ Got.next g h1 (Got.stop e')⟩
  · rintro it it' ⟨a₁, s₁, b, e⟩ en g
    rw [hd _ _ _ en]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.Stateless
