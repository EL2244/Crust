import Refine.OwnKeysHash.Proof.Digests
noncomputable section
namespace Refine.OwnKeysHash
open Aeneas Aeneas.Std Result Rust Fips204.Keccak own_keys_hash
open Common (Bytes)
open Refine.Mldsa
open Refine.OwnKeys (Value Holds pack Short)

theorem kept_succ (f : ℕ → Fin 256) (i m : ℕ) : kept f i (m + 1) = kept f i m ++
    [(f (i + 3 * m)).val + 256 * ((f (i + 3 * m + 1)).val % 16), (f (i + 3 * m + 1)).val / 16 + 16 * (f (i + 3 * m + 2)).val].filter
      (· < 3329) := by
  simp only [kept, List.range_succ, List.flatMap_append, List.filter_append, List.flatMap_singleton]
theorem kept_mono (f : ℕ → Fin 256) (i : ℕ) {m n : ℕ} (h : m ≤ n) : (kept f i m).length ≤ (kept f i n).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [kept_succ, List.length_append]; omega
theorem take_set (v : Array U16 21#usize) (i : Usize) (x : U16) (h : i.val < 21) :
    nats ((v.set i x).val.take (i.val + 1)) = nats (v.val.take i.val) ++ [x.val] := by
  have l : v.val.length = 21 := v.property
  rw [List.take_add_one]
  simp [nats, List.take_set_of_le, List.getElem?_set_self (show i.val < v.val.length by omega)]

/-- A loop that ends within a number of turns that its state does not show. -/
theorem ghost_loop {α β : Type} (body : α → Result (ControlFlow α β)) (I : ℕ → α → Prop) (post : β → Prop)
    (hs : ∀ n x, I n x → body x ⦃ r => match r with | .done y => post y | .cont x' => ∃ n' < n, I n' x' ⦄) :
    ∀ n x, I n x → loop body x ⦃ post ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x h
    rw [loop.eq_def]
    refine WP.spec_bind (hs n x h) fun r hr => ?_
    cases r with
    | done y => exact (WP.spec_ok _).2 hr
    | cont x' => obtain ⟨n', h1, h2⟩ := hr; exact ih n' h1 x' h2

theorem value_spec {f i i'} (σ : Value) (s : mldsa.keccak.Stream) (h : Gives s f i) (hd : Draws f i σ i') :
    hash.value s ⦃ a t => Holds a σ ∧ Gives t f i' ⦄ := by
  obtain ⟨m, h1, h2, rfl⟩ := hd
  have hl : 21 ≤ (kept f i (m + 1)).length := by have := congrArg List.length h2; simp at this; omega
  have hP : field.P.val = 3329 := by simp [field.P]
  have hW : field.W.val = 21 := by simp [field.W]
  unfold hash.value hash.value_loop
  refine ghost_loop _ (fun r x => ∃ n, r + n = m + 1 ∧ Gives x.1 f (i + 3 * n) ∧ x.2.2.val ≤ 21 ∧
    nats (x.2.1.val.take x.2.2.val) = (kept f i n).take 21) _ ?_ (m + 1) _ ⟨0, rfl, h, by simp, by simp [nats, kept]⟩
  rintro r ⟨s, v, j⟩ ⟨n, hn, hg, hj, hk⟩
  dsimp only at hg hj hk
  have lv : v.val.length = 21 := v.property
  have hj' : j.val = min 21 (kept f i n).length := by
    have := congrArg List.length hk
    simp only [nats_length, List.length_take] at this hj; omega
  simp only [hash.value_loop.body]
  split
  · rename_i c
    simp only [nums] at c
    have hn' : n ≤ m := by
      by_contra e
      rw [show n = m + 1 by omega] at hj'; omega
    rw [List.take_of_length_le (l := kept f i n) (by omega)] at hk
    step as ⟨b1, s1, e1, g1⟩
    step as ⟨a, ha⟩
    step as ⟨b2, s2, e2, g2⟩
    step as ⟨b, hb⟩
    step as ⟨b3, s3, e3, g3⟩
    step as ⟨d, hd⟩
    have va : a.val = (f (i + 3 * n)).val := by rw [ha, ← e1]; simp
    have vb : b.val = (f (i + 3 * n + 1)).val := by rw [hb, ← e2]; simp
    have vd : d.val = (f (i + 3 * n + 2)).val := by rw [hd, ← show byte b3 = f (i + 3 * n + 2) from e3]; simp
    have la := (f (i + 3 * n)).2
    have lb := (f (i + 3 * n + 1)).2
    have ld := (f (i + 3 * n + 2)).2
    step as ⟨i4, h4⟩
    have v4 : i4.val = b.val % 16 := by rw [h4]; exact Scalar.and_low (k := 4) rfl
    step as ⟨i5, h5⟩
    have v5 : i5.val = b.val % 16 * 2 ^ 8 := by
      rw [h5, v4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits]; omega)
    step as ⟨x, hx⟩
    have vx : x.val = (f (i + 3 * n)).val + 256 * ((f (i + 3 * n + 1)).val % 16) := by
      rw [hx, Scalar.or_high (k := 8) (by omega) v5]; omega
    step as ⟨i6, h6⟩
    have v6 : i6.val = b.val / 16 := by rw [h6, Nat.shiftRight_eq_div_pow]
    step as ⟨i7, h7⟩
    have v7 : i7.val = d.val * 2 ^ 4 := by
      rw [h7, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits]; omega)
    step as ⟨y, hy⟩
    have vy : y.val = (f (i + 3 * n + 1)).val / 16 + 16 * (f (i + 3 * n + 2)).val := by
      rw [hy, Scalar.or_high (k := 4) (by omega) v7]; omega
    have next : kept f i (n + 1) = kept f i n ++ [x.val, y.val].filter (· < 3329) := by rw [kept_succ, vx, vy]
    have g : Gives s3 f (i + 3 * (n + 1)) := g3
    simp only [lift, bind_tc_ok, ct.open]
    have mid : (if decide (UScalar.cast .U32 x < field.P) = true then (do
        let a1 ← Array.update v j x
        let i10 ← j + 1#usize
        ok (a1, i10)) else ok (v, j)) ⦃ (v1 : Array U16 21#usize) (j1 : Usize) => j1.val ≤ 21 ∧
          nats (v1.val.take j1.val) = kept f i n ++ [x.val].filter (· < 3329) ⦄ := by
      by_cases cx : x.val < 3329
      · rw [if_pos (by simp [hP, cx])]
        step as ⟨a1, e⟩
        step as ⟨j1, e'⟩
        exact ⟨by omega, by rw [e, e', take_set v j x (by omega), hk]; simp [cx]⟩
      · rw [if_neg (by simp [hP, cx])]
        simp only [WP.spec_ok]
        exact ⟨by omega, by simp [cx, hk]⟩
    step with mid as ⟨v1, j1, l1, k1⟩
    have lv1 : v1.val.length = 21 := v1.property
    have lk : j1.val = (kept f i n ++ [x.val].filter (· < 3329)).length := by
      have := congrArg List.length k1
      simp only [nats_length, List.length_take] at this; omega
    have nx : kept f i (n + 1) = (kept f i n ++ [x.val].filter (· < 3329)) ++ [y.val].filter (· < 3329) := by
      rw [next, List.append_assoc, ← List.filter_append]; rfl
    split
    · rename_i c1
      simp only [nums] at c1
      by_cases cy : y.val < 3329
      · rw [if_pos (by simp [hP, cy])]
        step as ⟨a1, e⟩
        step as ⟨j2, e'⟩
        refine ⟨r - 1, by omega, n + 1, by omega, g, by omega, ?_⟩
        rw [e, e', take_set v1 j1 y (by omega), k1, nx, List.take_of_length_le (by simp [cy] at lk ⊢; omega)]
        simp [cy]
      · rw [if_neg (by simp [hP, cy])]
        simp only [WP.spec_ok]
        refine ⟨r - 1, by omega, n + 1, by omega, g, l1, ?_⟩
        rw [k1, nx, List.take_of_length_le (by simp [cy] at lk ⊢; omega)]
        simp [cy]
    · rename_i c1
      simp only [nums] at c1
      simp only [WP.spec_ok]
      refine ⟨r - 1, by omega, n + 1, by omega, g, l1, ?_⟩
      rw [k1, nx, List.take_left' (by omega)]
  · rename_i c
    simp only [nums] at c
    have : n = m + 1 := by
      by_contra e
      have := kept_mono f i (show n ≤ m by omega)
      omega
    subst this
    simp only [WP.spec_ok]
    rw [List.take_of_length_le (l := v.val) (by omega), h2] at hk
    exact ⟨hk, hg⟩

theorem drawsAll_snoc {f} : ∀ {i} {A : List Value} {i'} (n : ℕ) (h : n < A.length), DrawsAll f i A i' →
    ∀ {j}, DrawsAll f j (A.drop n) i' → ∃ j', Draws f j A[n] j' ∧ DrawsAll f j' (A.drop (n + 1)) i' := by
  intro i A i' n h _ j hj
  rwa [List.drop_eq_getElem_cons h] at hj

theorem values : Values := by
  unfold Values Input.stream
  dsimp only [Input.parts]
  refine ⟨fun d l M fresh σ i hl hd => ?_, fun d l w v j c κ y i hl => ?_, fun cx a σ n A i _ ha hA hd => ?_⟩
  · unfold hash.secret
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "secret" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with place_spec x d l hx hl as ⟨x, hx⟩
    step with feedA x M hx (by simp) as ⟨x, hx⟩
    step with feedA x fresh hx (by simp) as ⟨x, hx⟩
    step with close x hx as ⟨s, hs⟩
    step with value_spec σ s hs hd as ⟨a, t, h, _⟩
    exact h
  · intro hd
    unfold hash.wrap
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "wrap" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with place_spec x d l hx hl as ⟨x, hx⟩
    step with feedA x w hx (by simp) as ⟨x, hx⟩
    step with feedA x v hx (by simp) as ⟨x, hx⟩
    step with number_spec x j hx as ⟨x, hx⟩
    step with feedA x c hx (by simp) as ⟨x, hx⟩
    step with feedA x κ hx (by simp) as ⟨x, hx⟩
    step with close x hx as ⟨s, hs⟩
    step with word_spec s hs as ⟨g, s, hg, hs⟩
    step with value_spec y s hs hd as ⟨a, t, h, _⟩
    exact ⟨h, hg⟩
  · unfold hash.expand
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "expand" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feedA x cx hx (by simp) as ⟨x, hx⟩
    step with encode_spec a σ ha as ⟨b, hb⟩
    step with feedA x b hx (by simp) as ⟨x, hx⟩
    step with close x hx as ⟨s, hs⟩
    rw [hb] at hs
    replace hs : Gives s (stream "expand" [bytes cx.val, pack σ]) 0 := hs
    generalize stream "expand" [bytes cx.val, pack σ] = f at *
    have hmax : n.val ≤ Usize.max := by scalar_tac
    have l0 : hash.expand_loop0 { start := 0#usize, «end» := n } s (alloc.vec.Vec.with_capacity _ n) ⦃ t c =>
        Gives t f i ∧ List.Forall₂ Holds c.val A ⦄ := by
      unfold hash.expand_loop0
      refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec (Array U16 21#usize)) => ∃ j, Gives x.1 f j ∧
        DrawsAll f j (A.drop k) i ∧ List.Forall₂ Holds x.2.val (A.take k)) _ _ _ _ (by simp) ⟨0, hs, hd, by simp⟩ ?_ ?_
      · rintro k it it' ⟨s, c⟩ hk e ⟨j, g, d, h⟩
        obtain ⟨j', d1, d2⟩ := drawsAll_snoc k.val (by omega) hd d
        simp only [hash.expand_loop0.body, e, bind_tc_ok]
        step with value_spec _ s g d1 as ⟨y, t, hy, ht⟩
        have : c.val.length ≤ k.val := h.length_eq.trans_le (List.length_take_le _ _)
        step as ⟨c', hc⟩
        refine ⟨_, rfl, j', ht, d2, ?_⟩
        rw [hc, List.take_add_one, List.getElem?_eq_getElem (by omega)]
        exact List.rel_append h (.cons hy .nil)
      · rintro it it' ⟨s, c⟩ e ⟨j, g, d, h⟩
        simp only [hash.expand_loop0.body, e, bind_tc_ok]
        rw [← hA, List.drop_length] at d
        rw [← hA, List.take_length] at h
        exact (WP.spec_ok _).2 ⟨_, rfl, (show i = j from d) ▸ g, h⟩
    step with l0 as ⟨t, c, ht, hc⟩
    have l1 : hash.expand_loop1 { start := 0#usize, «end» := n } t (alloc.vec.Vec.with_capacity _ n) ⦃ m =>
        m.val.map (fun x => bytes x.val) = (List.range n.val).map fun j => read f (i + 32 * j) 32 ⦄ := by
      unfold hash.expand_loop1
      refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec (Array U8 32#usize)) => Gives x.1 f (i + 32 * k) ∧
        x.2.val.map (fun x => bytes x.val) = (List.range k).map fun j => read f (i + 32 * j) 32) _ _ _ _ (by simp)
        ⟨ht, by simp⟩ ?_ ?_
      · rintro k it it' ⟨s, m⟩ hk e ⟨g, h⟩
        simp only [hash.expand_loop1.body, e, bind_tc_ok]
        step with word_spec s g as ⟨y, t, hy, ht⟩
        have : m.val.length = k.val := by simpa using congrArg List.length h
        step as ⟨m', hm⟩
        exact ⟨_, rfl, ht, by rw [hm, List.range_succ, List.map_append, List.map_append, h]; simp [hy]⟩
      · rintro it it' ⟨s, m⟩ e ⟨_, h⟩
        simp only [hash.expand_loop1.body, e, bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
    step with l1 as ⟨m, hm⟩
    exact ⟨hc, hm⟩
end Refine.OwnKeysHash
