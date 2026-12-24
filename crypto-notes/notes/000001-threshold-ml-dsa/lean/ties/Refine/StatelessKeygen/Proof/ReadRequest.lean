import Refine.StatelessKeygen.Proof.ReadSteps
/-! # Requests, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

theorem both_bind {α β δ : Type} (p : Reads α) (r : Reads β) (k : α × β → Reads δ) :
    both p r >>= k = p >>= fun a => r >>= fun b => k (a, b) := by simp only [both, reads_assoc, reads_pure]
theorem ended_as {α β : Type} {r} {p q : Reads β} {rel : α → β → Prop} {m : Result (Res α)} (e : q = p)
    (h : m ⦃ y => Ended r q rel y ⦄) : m ⦃ y => Ended r p rel y ⦄ := e ▸ h
/-- A byte that is none of 0 to 14. -/
theorem over_fourteen (v : U8) (h : ∀ n < 15, v ≠ ⟨BitVec.ofNat 8 n⟩) : ∃ n, v.val = n + 15 :=
  Nat.exists_eq_add_of_le' (by by_contra c; exact h v.val (by omega) (by cases v; simp [UScalar.val]))
theorem step_spec' (x : Slice U8) : keygen.wire.Request.step x ⦃ y =>
    Ended ⟨x, 0#usize⟩ Step.read (fun a b => toStep a = b ∧ GoodStep a) y ⦄ := by
  unfold keygen.wire.Request.step Step.read
  rw [new_eq, bind_tc_ok]
  refine ended_try (byte_took _ (inside_new x)) fun v _ r₁ e i₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · exact ended_done ⟨rfl, trivial⟩ i₁
  · simp only [reads_map]
    refine ended_try (read_hellos_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · refine ended_try (read_list_request_took r₁ i₁) fun a _ s ⟨L, d, f, w, e, e', g⟩ j => ?_
    subst e e'; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, g⟩ j
  · simp only [reads_map]
    refine ended_try (read_list_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (hello_read_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · simp only [bind_tc_ok, reads_map, values_cap_eq]
    refine ended_try (read_certificate_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_vector_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_windows_took s1 _ (by rw [windows_cap_eq]; rfl) j1) fun c _ s2 ⟨e, f⟩ j2 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g, f⟩ j2
  · simp only [bind_tc_ok, reads_map, values_cap_eq]
    refine ended_try (read_vector_took r₁ i₁) fun b _ s0 ⟨e, g⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_windows_took s0 _ (by rw [windows_cap_eq]; rfl) j0) fun c _ s1 ⟨e, f⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, g, f⟩ j1
  · simp only [reads_map]
    refine ended_try (decode_ends_took r₁ i₁) fun a _ s h j => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done h j
  · exact ended_done ⟨rfl, trivial⟩ i₁
  · refine ended_as (bind_pure _) (ended_try (read_cubes_took r₁ i₁) fun a _ s h j => ?_)
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done h j
  · refine ended_as (both_bind _ _ fun y => pure (Step.key y.1 y.2))
      (ended_try (decode_opening_took r₁ i₁) fun ⟨a, t⟩ _ s ⟨e, h⟩ j => ?_)
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j
  · refine ended_as (both_bind _ _ fun y => pure (Step.final y.1 y.2))
      (ended_try (decode_opening_took r₁ i₁) fun ⟨a, t⟩ _ s ⟨e, h⟩ j => ?_)
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j
  · simp only [reads_map]
    refine ended_try (read_party_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_party_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · refine ended_as (bind_pure _) (ended_try (read_repair_took r₁ i₁) fun a _ s h j => ?_)
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done h j
  · simp only [reads_map]
    refine ended_try (header_read_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (item_read_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · exact ended_done ⟨rfl, trivial⟩ i₁
  · obtain ⟨n, hn⟩ := over_fourteen v fun n hn e => by interval_cases n <;> contradiction
    rw [hn]
    exact ended_err
theorem in_order_spec (kind : U8) (k n : Usize) (hk : k.val < 7) :
    keygen.wire.in_order kind k n ⦃ b => b = true ↔ InOrder kind.val k.val n.val ⦄ := by
  have big := usize_big
  unfold keygen.wire.in_order InOrder keygen.wire.in_order.KINDS
  step as ⟨i, ei⟩
  step as ⟨a, ea⟩
  have e : [2, 4, 5, 6, 8, 9, 10][k.val]? = some a.val := by
    rw [ea, ← List.getElem_map (f := fun x : U8 => x.val) (h := by simpa using hk), ← List.getElem?_eq_getElem]
    rfl
  rw [e, ← ei]
  split_ifs <;> simp only [spec_ok, Option.some.injEq, decide_eq_true_eq, true_iff, false_iff, Bool.false_eq_true] <;>
    simp only [UScalar.eq_equiv] at * <;> scalar_tac
theorem read_step_took (r : bytes.Reader) (k n : Usize) (hk : k.val < 7) (i : Inside r) :
    keygen.wire.read_step r k n ⦃ y r' => Took r (stepAt n.val k.val) (fun a b => toStep a = b ∧ GoodStep a) y r' ⦄ := by
  unfold keygen.wire.read_step stepAt
  rw [step_cap_eq, bind_tc_ok]
  refine took_try (string_took r 262144#usize i) fun s _ r₁ ⟨e, _⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨b, eb⟩
  split
  · rw [must_no (by simp_all)]; exact took_err i₁
  have hl : 0 < s.val.length := List.length_pos_iff.2 (by simp_all)
  step as ⟨x, ex⟩
  have hd : (bytes s.val).head? = some (Rust.byte x) := by
    rw [ex]; obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos hl; simp [e]
  step with in_order_spec as ⟨c, ec⟩
  split
  swap; · rw [must_no (by simp_all)]; exact took_err i₁
  rw [must_yes (by simp_all)]
  refine spec_bind (step_spec' s) fun y g => (spec_ok _).2 ⟨rfl, i₁, ?_⟩
  rw [Ended, rest_new] at g
  cases h : Step.read.all (bytes s.val) <;> rw [h] at g <;> cases y <;> simp only [orRefused, Option.elim, Gives] at g
  · exact .inr ⟨g ▸ rfl, rfl⟩
  · exact .inl ⟨_, _, rfl, rfl, g⟩
theorem read_whole_spec (r : bytes.Reader) (i : Inside r) : keygen.wire.read_whole r ⦃ y _ =>
    Ended r (do let n ← byte; must (2 ≤ n ∧ n ≤ 7); (List.range n).mapM (stepAt n))
      (fun a b => toRequest a = .whole b ∧ GoodRequest a) y ⦄ := by
  have drop {m : Result (Res keygen.wire.Request × bytes.Reader)} {P} (h : (m >>= fun y => ok y.1) ⦃ P ⦄) :
      m ⦃ y _ => P y ⦄ := by
    cases m <;> simp_all [uncurry']
  refine drop ?_
  unfold keygen.wire.read_whole
  rw [bind_assoc_eq]
  refine ended_try (byte_took r i) fun v _ r₁ e i₁ => ?_
  subst e
  have := size8 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, steps_cap_eq, core.ops.range.RangeInclusive.new, contains_usize]
  split
  swap; · rw [must_no (by scalar_tac), bind_tc_ok]; exact ended_err
  rw [must_yes (by scalar_tac), ← this, bind_assoc_eq]
  have hn : (UScalar.cast .Usize v).val ≤ 7 := by scalar_tac
  generalize UScalar.cast .Usize v = n at *
  refine ended_as (bind_pure _) (ended_try (rel := fun g l => ∃ x, g = id x ∧ x.val.length = n.val ∧
    List.Forall₂ (fun a b => toStep a = b ∧ GoodStep a) x.val l) ?_ fun g l r₂ ⟨x, e, h1, h2⟩ i₂ => ?_)
  · unfold keygen.wire.read_steps keygen.wire.read_steps_loop
    refine push_loop _ (fun k r => keygen.wire.read_step r k n) id n r₁ _ i₁ rfl
      (fun k r hk => read_step_took r k n (by omega)) ?_ ?_
    all_goals
      intros
      simp only [keygen.wire.read_steps_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
      all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
        simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  · obtain ⟨rfl, h3⟩ := forall₂_abs h2
    obtain rfl : x = g := e.symm
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, done_eq r₂ i₂]
    have := ended_done (rel := fun a b => toRequest a = .whole b ∧ GoodRequest a) (v := .Whole x) ⟨rfl, by omega, h3⟩ i₂
    rw [done_eq r₂ i₂, bind_tc_ok] at this
    split <;> rename_i c
    · rw [bind_tc_ok]; rwa [if_pos c] at this
    · rw [bind_tc_ok]; rwa [if_neg c] at this
theorem gives_map {α β γ δ : Type} {y : Res α} {o : Option β} {rel : α → β → Prop} {rel' : γ → δ → Prop} (f : α → γ) (g : β → δ)
    (h : Gives y (orRefused o) rel) (hr : ∀ a b, rel a b → rel' (f a) (g b)) :
    Gives (match y with | .Ok a => .Ok (f a) | .Err e => .Err e) (orRefused (o.map g)) rel' := by
  cases o <;> cases y <;> first | exact h | exact hr _ _ h
theorem all_both {β : Type} (n : ℕ) (p : Reads β) (x : Bytes) :
    (both (take n) p).all x = if n ≤ x.length then (p.all (x.drop n)).map (x.take n, ·) else none := by
  unfold Reads.all both
  split_ifs with c
  · rw [bind_some (take_some c)]
    cases e : p (x.drop n) with
    | none => rw [bind_none e]; rfl
    | some y => rw [bind_some (w := y.1) (y := y.2) e]; by_cases c : y.2 = [] <;> simp [c, pure, StateT.pure]
  · rw [bind_none (take_none (by omega))]; rfl
theorem head_byte {x : Slice U8} {v : U8} {y} (e : byte (bytes x.val) = some (v.val, y)) :
    (bytes x.val).head? = some (Rust.byte v) ∧ y = (bytes x.val).tail := by
  by_cases c : 1 ≤ (bytes x.val).length
  · rw [byte_some c] at e
    obtain ⟨a, l, h⟩ := List.exists_cons_of_length_pos (show 0 < (bytes x.val).length from c)
    rw [h] at e ⊢
    simp only [List.take_succ_cons, List.take_zero, number_cons, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨congrArg some (Fin.ext (by simpa [number] using e.1)), e.2.symm⟩
  · rw [byte_none (by omega)] at e; cases e

theorem unstamped_spec (x : Slice U8) : keygen.wire.unstamped x ⦃ r => bytes r.val = unstamped (bytes x.val) ⦄ := by
  have n : keygen.wire.STAMP = 32#usize := by unfold keygen.wire.STAMP; rfl
  have k : keygen.wire.STAMPED = 17#u8 := by unfold keygen.wire.STAMPED; rfl
  unfold keygen.wire.unstamped unstamped
  simp only [n, k, bytes_length]
  split
  swap
  · exact (spec_ok _).2 (if_neg fun c => by scalar_tac).symm
  have l : 32 < x.val.length := by scalar_tac
  step as ⟨b, eb⟩
  have hd : (bytes x.val).head? = some (Rust.byte b) := by
    rw [eb, List.head?_eq_getElem?, bytes, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  split
  · rename_i c
    step as ⟨i, ei⟩
    step as ⟨s, es⟩
    rw [if_pos ⟨l, by rw [hd, c]; rfl⟩, es, bytes_drop, ei]
  · rename_i c
    refine (spec_ok _).2 (if_neg fun g => c ?_).symm
    have := congrArg Fin.val (Option.some.inj (hd.symm.trans g.2))
    exact UScalar.eq_of_val_eq this
theorem request_bare_spec (x : Slice U8) : keygen.wire.Request.bare x ⦃ r =>
    Gives r (orRefused (Request.bare (bytes x.val))) fun a b => toRequest a = b ∧ GoodRequest a ⦄ := by
  unfold keygen.wire.Request.bare Request.bare
  rw [new_eq, bind_tc_ok]
  refine spec_bind (byte_took _ (inside_new x)) ?_
  rintro ⟨y, r₁⟩ ⟨g1, i₁, ⟨v, _, rfl, e, rfl⟩ | ⟨rfl, e⟩⟩
  swap
  · have : bytes x.val = [] := List.length_eq_zero_iff.1 (by
      by_contra c
      rw [rest_new, byte_some (by omega)] at e; cases e)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err, spec_ok, this]
    rfl
  obtain ⟨hd, tl⟩ := head_byte e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, hd, ← tl]
  split
  · rw [if_pos (by decide), all_both]
    refine spec_bind (view_took r₁ i₁) ?_
    have len : (rest r₁).length = x.val.length - 1 := by rw [tl]; simp
    rintro ⟨y, r₂⟩ ⟨-, -, ⟨a, _, rfl, e, rfl⟩ | ⟨rfl, e⟩⟩
    · have c : 64 ≤ (rest r₁).length := by
        by_contra c
        rw [take_none (by omega)] at e; cases e
      rw [take_some c] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
      step as ⟨i, ei⟩
      have ei : i.val = 65 := by simpa using ei
      have : i.val ≤ x.val.length := by omega
      step as ⟨s, es⟩
      have es : bytes s.val = (rest r₁).drop 64 := by rw [es, bytes_drop, ei, tl, List.drop_tail]
      refine spec_bind (step_spec' s) fun y g => ?_
      rw [Ended, rest_new, es] at g
      rw [if_pos c, Option.map_map, e.1]
      have := gives_map (rel' := fun a b => toRequest a = b ∧ GoodRequest a) (.At a) (Request.on (bytes a.val)) g
        fun _ _ h => ⟨h.1 ▸ rfl, h.2⟩
      cases y <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok, spec_ok] <;> exact this
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err, spec_ok]
      rw [if_neg fun c => by rw [take_some c] at e; cases e]; rfl
  · rw [if_neg (by decide), if_pos (by decide)]
    refine spec_bind (read_whole_spec r₁ i₁) fun ⟨y, _⟩ g => (spec_ok _).2 ?_
    have := gives_map (rel' := fun a b => toRequest a = b ∧ GoodRequest a) id Request.whole g fun _ _ h => h
    cases y <;> exact this
  · rename_i h15 h16
    have ne (k : U8) (h : v = k → False) : some (Rust.byte v) ≠ some (Rust.byte k) := fun e =>
      h (byte_injective (Option.some.inj e))
    rw [if_neg (c := _ = some 15) (ne _ h15), if_neg (c := _ = some 16) (ne _ h16)]
    refine spec_mono (step_spec' x) fun y g => ?_
    have := gives_map (rel' := fun a b => toRequest a = b ∧ GoodRequest a) id Request.one g (by
      rintro a _ ⟨rfl, h⟩
      cases a <;> first | exact ⟨rfl, h⟩ | exact h.elim)
    cases y <;> exact this
theorem request_decode_spec (x : Slice U8) : keygen.wire.Request.decode x ⦃ r =>
    Gives r (orRefused (Request.read (bytes x.val))) fun a b => toRequest a = b ∧ GoodRequest a ⦄ := by
  unfold keygen.wire.Request.decode Request.read
  exact spec_bind (unstamped_spec x) fun s e => e ▸ request_bare_spec s

end Refine.StatelessKeygen
