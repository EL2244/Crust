import Refine.StatelessKeygen.Proof.Coord.ListsChosen
import Refine.StatelessKeygen.Proof.Coord.ListsTake
import Refine.StatelessKeygen.Proof.Coord.Reads3
import Refine.StatelessKeygen.Proof.Coord.Goes
import Refine.StatelessKeygen.Proof.ReadWire
import Rust.NunatakStatelessKeygen.Funs.KeygenDisk
/-! # Loading the stored bytes of a coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 branch_ok branch_err try_err)

abbrev Loaded := core.result.Result Bool Abort × Coordinator × bytes.Reader
/-- The state has its shape, and the asked parties, replies, identities, π and key of o. -/
def Sh (o : Coordinator) (D : ℕ) (c : Coordinator) : Prop := Shape D c ∧ Quiet o c ∧ c.ids = o.ids ∧ (c.pi, c.key, c.stamps) = (o.pi, o.key, o.stamps)
theorem Sh.mono {o D D' c} (h : Sh o D c) (hD : D ≤ D') : Sh o D' c := ⟨h.1.mono hD, h.2⟩
theorem Sh.next {o D D' c c'} (h : Sh o D c) (g : Shape D' c' ∧ Once (fun _ => False) c c' ∧ Quiet c c') :
    Sh o D' c' := ⟨g.1, h.2.1.trans g.2.2, g.2.1.1.2.2.1.trans h.2.2.1, g.2.1.1.2.2.2.trans h.2.2.2⟩
theorem Sh.alike {o D D' c c'} (h : Sh o D c) (g : Shape D' c') (a : Alike c' c) : Sh o D' c' :=
  ⟨g, h.2.1.trans ⟨a.2.2.2.2, a.1⟩, a.2.2.1.trans h.2.2.1, a.2.2.2.1.trans h.2.2.2⟩
variable {o : Coordinator}
/-- After a part of the load, the state is as in Sh and the reader stands inside its bytes. -/
def Ld (o : Coordinator) (D : ℕ) (z : Loaded) : Prop := Sh o D z.2.1 ∧ Inside z.2.2
theorem Ld.mono {D D' z} (h : Ld o D z) (hD : D ≤ D') : Ld o D' z := ⟨h.1.mono hD, h.2⟩
theorem load_try {α β γ : Type} {r : bytes.Reader} {p : Reads β} {rel : α → β → Prop}
    {m : Result (core.result.Result α Abort × bytes.Reader)} (hm : m ⦃ y r' => Took r p rel y r' ⦄)
    {K : core.result.Result α Abort × bytes.Reader → Result γ} {post : γ → Prop}
    (good : ∀ v w r', rel v w → Inside r' → K (.Ok v, r') ⦃ post ⦄) (bad : ∀ r', Inside r' → K (.Err .Malformed, r') ⦃ post ⦄) :
    (m >>= K) ⦃ post ⦄ := by
  refine spec_bind hm ?_
  rintro ⟨y, r'⟩ ⟨-, i, ⟨v, w, rfl, -, h⟩ | ⟨rfl, -⟩⟩
  exacts [good v w r' h i, bad r' i]
theorem part_try {γ : Type} {D : ℕ} {m : Result Loaded} (hm : m ⦃ Ld o D ⦄) {K : Loaded → Result γ} {post : γ → Prop}
    (good : ∀ v c r, Sh o D c → Inside r → K (.Ok v, c, r) ⦃ post ⦄)
    (bad : ∀ e c r, Sh o D c → Inside r → K (.Err e, c, r) ⦃ post ⦄) : (m >>= K) ⦃ post ⦄ := by
  refine spec_bind hm ?_
  rintro ⟨v | e, c, r⟩ ⟨h, i⟩
  exacts [good v c r h i, bad e c r h i]
theorem flag_try' {γ : Type} {r : bytes.Reader} (i : Inside r) {K : core.result.Result Bool Abort × bytes.Reader → Result γ}
    {post : γ → Prop} (good : ∀ v r', Inside r' → K (.Ok v, r') ⦃ post ⦄) (bad : ∀ e r', Inside r' → K (.Err e, r') ⦃ post ⦄) :
    (keygen.disk.read_flag r >>= K) ⦃ post ⦄ := by
  have : keygen.disk.read_flag r ⦃ z => Inside z.2 ⦄ := by
    unfold keygen.disk.read_flag
    refine load_try (byte_took r i) (fun v _ r' _ i' => ?_) fun r' i' => ?_
    · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      split <;> exact (spec_ok _).2 i'
    · simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 i'
  refine spec_bind this ?_
  rintro ⟨v | e, r'⟩ i'
  exacts [good v r' i', bad e r' i']
/-- A loop of the load, in which a turn raises the bound by at most k. -/
theorem load_loop {ty : UScalarTy} {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst) (k B : ℕ) (a n : UScalar ty)
    (ha : a.val = 0) (body : Stretch ty × Coordinator × bytes.Reader × Bool →
      Result (ControlFlow (Stretch ty × Coordinator × bytes.Reader × Bool) Loaded)) {c r b} (h : Sh o B c) (i : Inside r)
    (hs : ∀ (j : UScalar ty) it it' c r b D, j.val < n.val → core.iter.range.IteratorRange.next inst it = ok (some j, it') →
      D + k ≤ B + k * n.val → Sh o D c → Inside r → body (it, c, r, b) ⦃ z =>
        (∃ c' r' b', z = cont (it', c', r', b') ∧ Sh o (D + k) c' ∧ Inside r') ∨ ∃ y, z = done y ∧ Ld o (D + k) y ⦄)
    (hd : ∀ it it' c r b, core.iter.range.IteratorRange.next inst it = ok (none, it') →
      body (it, c, r, b) = ok (done (.Ok b, c, r))) : loop body (⟨a, n⟩, c, r, b) ⦃ Ld o (B + k * n.val) ⦄ := by
  refine span_loop hi body (fun j s => Sh o (B + k * j) s.1 ∧ Inside s.2.1) _ a n _ ⟨by simpa [ha] using h, i⟩ ?_ ?_
  · rintro j it it' ⟨c, r, b⟩ - hj e ⟨h, i⟩
    have le : B + k * j.val + k ≤ B + k * n.val := by nlinarith
    refine spec_mono (hs j it it' c r b _ hj e le h i) ?_
    rintro z (⟨c', r', b', rfl, h', i'⟩ | ⟨y, rfl, hy⟩)
    · exact .inl ⟨_, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact h', i'⟩
    · exact .inr ⟨y, rfl, hy.mono le⟩
  · rintro it it' ⟨c, r, b⟩ e ⟨h, i⟩
    rw [hd it it' c r b e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ha] using h, i⟩

variable [Outside] {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} {c : Coordinator} {r : bytes.Reader}
include law w

theorem load_hello_spec (h : Sh o B c) (hB : B + 1 < 2 ^ 32) (i : Inside r) (j : Usize) (hj : j.val < 4) :
    stored.Coordinator.load_hello c j r ⦃ Ld o (B + 1) ⦄ := by
  have h' := h.mono (Nat.le_succ B)
  unfold stored.Coordinator.load_hello
  refine flag_try' i (fun v r₁ i₁ => ?_) fun e r₁ i₁ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  · split
    · refine load_try (hello_read_took r₁ i₁) (fun x _ r₂ hx i₂ => ?_) fun r₂ i₂ => ?_ <;>
        simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
      · refine spec_bind (take_hello_quiet (S := fun _ => False) law w h.1 hB j x hj hx.2) ?_
        rintro ⟨b, c'⟩ h₁
        exact (spec_ok _).2 ⟨h.next h₁, i₂⟩
      · exact (spec_ok _).2 ⟨h', i₂⟩
    · exact (spec_ok _).2 ⟨h', i₁⟩
  · exact (spec_ok _).2 ⟨h', i₁⟩
theorem load_hellos_spec (h : Sh o B c) (hB : B + 4 < 2 ^ 32) (i : Inside r) :
    stored.Coordinator.load_hellos c r ⦃ Ld o (B + 4) ⦄ := by
  unfold stored.Coordinator.load_hellos stored.Coordinator.load_hellos_loop
  refine spec_mono (load_loop stepsSize 1 B _ params.PARTIES rfl _ h i ?_ ?_) fun z hz => hz.mono (by rw [parties])
  · intro j it it' c r b D hj e hD h i
    rw [parties] at hj hD
    simp only [stored.Coordinator.load_hellos_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine part_try (load_hello_spec law w h (by omega) i j hj) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · split <;> exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h, i⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, h, i⟩)
  · intro it it' c r b e
    simp only [stored.Coordinator.load_hellos_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem load_item_spec (h : Sh o B c) (hB : B + 1 < 2 ^ 32) (a j : Usize) (x : keygen.seeds.Header × keygen.seeds.Item) (b)
    (hx : (toHeader x.1).Fits) (hy : (toItem x.2).Fits) :
    stored.Coordinator.load_item c a j x b ⦃ z => Sh o (B + 1) z.2 ⦄ := by
  obtain ⟨g, y⟩ := x
  have keep : (do let c' ← lists.Coordinator.keep_item c g y; ok (true, c')) ⦃ z => Sh o (B + 1) z.2 ⦄ :=
    spec_bind (keep_item_spec law w h.1 hB g y hx hy) fun c' e =>
      (spec_ok _).2 (h.alike e.1 (by rw [e.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have stay : (ok (false, c) : Result (Bool × Coordinator)) ⦃ z => Sh o (B + 1) z.2 ⦄ := (spec_ok _).2 (h.mono (by omega))
  unfold stored.Coordinator.load_item
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (header_valid_spec (E := ⟨C, _, _⟩) law _ _ _ rfl rfl) fun v _ => ?_
  have : (if v = true then lists.Coordinator.item_fits c g y else ok false) ⦃ _ => True ⦄ := by
    split
    · exact item_fits_spec law c g y hx.1 hy h.1.dealt
    · simp
  refine spec_bind this fun fits _ => ?_
  split_ifs <;> simp only [Std.uncurry_apply_pair, bind_tc_ok] <;> first | (split <;> first | exact keep | exact stay) | exact stay
theorem load_items_spec (h : Sh o B c) (hB : B + 255 < 2 ^ 32) (i : Inside r) (a j : Usize) (b) :
    stored.Coordinator.load_items c a j r b ⦃ Ld o (B + 255) ⦄ := by
  unfold stored.Coordinator.load_items stored.Coordinator.load_items_loop
  refine load_try (byte_took r i) (fun n _ r₁ _ i₁ => ?_) fun r₁ i₁ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  · have : n.val ≤ 255 := by scalar_tac
    refine spec_mono (load_loop steps8 1 B _ n rfl _ h i₁ ?_ ?_) fun z hz => hz.mono (by omega)
    · intro k it it' c r b D _ e hD h i
      simp only [stored.Coordinator.load_items_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine load_try (read_deal_took r i) (fun x _ r₂ hx i₂ => ?_) fun r₂ i₂ => ?_ <;>
        simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
      · refine spec_bind (load_item_spec law w h (by omega) a j x b hx.2.1 hx.2.2) ?_
        rintro ⟨v, c'⟩ h'
        exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h', i₂⟩)
      · exact (spec_ok _).2 (.inr ⟨_, rfl, h.mono (by omega), i₂⟩)
    · intro it it' c r b e
      simp only [stored.Coordinator.load_items_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨h.mono (by omega), i₁⟩
theorem load_dealer_spec (h : Sh o B c) (hB : B + 1020 < 2 ^ 32) (i : Inside r) (a : Usize) (b) :
    stored.Coordinator.load_dealer c a r b ⦃ Ld o (B + 1020) ⦄ := by
  unfold stored.Coordinator.load_dealer stored.Coordinator.load_dealer_loop
  refine spec_mono (load_loop stepsSize 255 B _ params.PARTIES rfl _ h i ?_ ?_) fun z hz => hz.mono (by rw [parties])
  · intro j it it' c r b D hj e hD h i
    rw [parties] at hj hD
    simp only [stored.Coordinator.load_dealer_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine part_try (load_items_spec law w h (by omega) i a j b) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h, i⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, h, i⟩)
  · intro it it' c r b e
    simp only [stored.Coordinator.load_dealer_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
theorem load_dealers_spec (h : Sh o B c) (hB : B + 4080 < 2 ^ 32) (i : Inside r) (b) :
    stored.Coordinator.load_dealers c r b ⦃ Ld o (B + 4080) ⦄ := by
  unfold stored.Coordinator.load_dealers stored.Coordinator.load_dealers_loop
  refine spec_mono (load_loop stepsSize 1020 B _ params.PARTIES rfl _ h i ?_ ?_) fun z hz => hz.mono (by rw [parties])
  · intro j it it' c r b D hj e hD h i
    rw [parties] at hj hD
    simp only [stored.Coordinator.load_dealers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine part_try (load_dealer_spec law w h (by omega) i j b) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h, i⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, h, i⟩)
  · intro it it' c r b e
    simp only [stored.Coordinator.load_dealers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem load_forwards_to_spec (h : Sh o B c) (hB : B + 255 < 2 ^ 32) (i : Inside r) (j : Usize) (hj : j.val < 4) (b) :
    stored.Coordinator.load_forwards_to c j r b ⦃ Ld o (B + 255) ⦄ := by
  unfold stored.Coordinator.load_forwards_to stored.Coordinator.load_forwards_to_loop
  refine load_try (byte_took r i) (fun n _ r₁ _ i₁ => ?_) fun r₁ i₁ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  · have : n.val ≤ 255 := by scalar_tac
    refine spec_mono (load_loop steps8 1 B _ n rfl _ h i₁ ?_ ?_) fun z hz => hz.mono (by omega)
    · intro k it it' c r b D _ e hD h i
      simp only [stored.Coordinator.load_forwards_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine load_try (forward_read_took r i) (fun x _ r₂ hx i₂ => ?_) fun r₂ i₂ => ?_ <;>
        simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
      · refine spec_bind (take_forward_quiet (S := fun _ => False) law w h.1 (by omega) x.from j x hx.2.1 hj hx.2) ?_
        rintro ⟨v, c'⟩ h'
        replace h' := h.next h'
        simp only [Std.uncurry_apply_pair]
        split <;> exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h', i₂⟩)
      · exact (spec_ok _).2 (.inr ⟨_, rfl, h.mono (by omega), i₂⟩)
    · intro it it' c r b e
      simp only [stored.Coordinator.load_forwards_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨h.mono (by omega), i₁⟩
theorem load_forwards_spec (h : Sh o B c) (hB : B + 1020 < 2 ^ 32) (i : Inside r) (b) :
    stored.Coordinator.load_forwards c r b ⦃ Ld o (B + 1020) ⦄ := by
  unfold stored.Coordinator.load_forwards stored.Coordinator.load_forwards_loop
  refine spec_mono (load_loop stepsSize 255 B _ params.PARTIES rfl _ h i ?_ ?_) fun z hz => hz.mono (by rw [parties])
  · intro j it it' c r b D hj e hD h i
    rw [parties] at hj hD
    simp only [stored.Coordinator.load_forwards_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine part_try (load_forwards_to_spec law w h (by omega) i j hj b) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · exact (spec_ok _).2 (.inl ⟨_, _, _, rfl, h, i⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, h, i⟩)
  · intro it it' c r b e
    simp only [stored.Coordinator.load_forwards_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem load_list_spec (h : Sh o B c) (hB : B + 1021 < 2 ^ 32) (i : Inside r) :
    stored.Coordinator.load_list c r ⦃ Ld o (B + 1021) ⦄ := by
  have h' := h.mono (Nat.le_add_right B 1021)
  unfold stored.Coordinator.load_list
  refine load_try (read_list_took r i) (fun L _ r₁ hL i₁ => ?_) fun r₁ i₁ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨h', i₁⟩
  refine load_try (read_certificate_took r₁ i₁) (fun x _ r₂ hx i₂ => ?_) fun r₂ i₂ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨h', i₂⟩
  refine load_try (read_sigs_took r₂ i₂) (fun s _ r₃ hs i₃ => ?_) fun r₃ i₃ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨h', i₃⟩
  step as ⟨k, ek⟩
  refine spec_bind (shown_signatures_spec law c L s k hL.2 hs.2 (by simp [ek])) fun commits hc => ?_
  step as ⟨n, _⟩
  have on : (if n = s.len then stored.Coordinator.stands_on c L x commits else ok false) ⦃ _ => True ⦄ := by
    split
    · unfold stored.Coordinator.stands_on
      rcases x with _ | y
      · simp only [StatelessKeygen.commits, bind_tc_ok]
        step*
      · exact spec_mono (certified_spec law c L y hL.2 (hx.2 y rfl)) fun _ _ => trivial
    · simp
  refine spec_bind on fun good _ => ?_
  have last (c₁ : Coordinator) (h₁ : Sh o (B + 1) c₁) : (do
      let self2 ← lists.Coordinator.note_signers c₁ commits
      let i2 ← signers commits
      let i3 ← keygen.seeds.COMMITS
      stored.Coordinator.load_forwards { self2 with chosen :=
        { self2.chosen with certificate := x, shown := true, commits, bound := (i2 >= i3) } } r₃ good) ⦃ Ld o (B + 1021) ⦄ := by
    refine spec_bind (note_signers_spec c₁ commits) fun c₂ e₂ => ?_
    have h₂ : Sh o (B + 1) c₂ := by rw [e₂]; exact ⟨{ h₁.1 with chosen := { h₁.1.chosen with } }, h₁.2⟩
    step as ⟨m, _⟩
    simp only [StatelessKeygen.commits, bind_tc_ok]
    refine load_forwards_spec (B := B + 1) law w ?_ (by omega) i₃ good
    exact ⟨{ h₂.1 with chosen := { h₂.1.chosen with signed := ⟨h₂.1.chosen.signed.1, hc.1⟩, certificate := hx.2 } }, h₂.2⟩
  rcases x with _ | y
  · simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (set_list_spec law w h.1 (by omega) L hL.2) fun c₁ h₁ => last c₁ (h.alike h₁.1 h₁.2.1)
  · simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k', ek'⟩
    refine spec_bind (shown_signatures_spec law c L y.accepts k' hL.2 (hx.2 y rfl).1 (by simp [ek'])) fun a _ => ?_
    refine spec_bind (set_list_spec law w h.1 (by omega) L hL.2) fun c₁ h₁ => ?_
    refine spec_bind (note_signers_spec c₁ a) fun c₂ e₂ => last c₂ ?_
    rw [e₂]; exact ⟨{ h₁.1 with chosen := { h₁.1.chosen with } }, (h.alike h₁.1 h₁.2.1).2⟩

theorem load_spec (h : Sh o 0 c) (x : Slice U8) : stored.Coordinator.load c x ⦃ z => Sh o (2 ^ 13) z.2 ⦄ := by
  have fin (c₁ : Coordinator) (r₁ b) (h₁ : Sh o 1025 c₁) (i₁ : Inside r₁) : (do
      let (r7, self3, r8) ← stored.Coordinator.load_dealers c₁ r₁ b
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        if val3 then do
          let b ← bytes.Reader.done r8
          ok (core.result.Result.Ok b, self3)
        else ok (core.result.Result.Ok false, self3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r9 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame Abort) residual
        ok (r9, self3)) ⦃ z => Sh o (2 ^ 13) z.2 ⦄ := by
    refine part_try (load_dealers_spec law w h₁ (by norm_num) i₁ b) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · split
      · simp only [done_eq r i, bind_tc_ok]; exact (spec_ok _).2 (h.mono (by norm_num))
      · exact (spec_ok _).2 (h.mono (by norm_num))
    · exact (spec_ok _).2 (h.mono (by norm_num))
  unfold stored.Coordinator.load
  simp only [new_eq, bind_tc_ok]
  refine part_try (load_hellos_spec law w h (by norm_num) (inside_new x)) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 (h.mono (by norm_num))
  refine flag_try' i (fun f r₁ i₁ => ?_) fun e r₁ i₁ => ?_ <;>
    simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
  swap
  · exact (spec_ok _).2 (h.mono (by norm_num))
  split
  · refine part_try (load_list_spec law w h (by norm_num) i₁) (fun v c r h i => ?_) fun e c r h i => ?_ <;>
      simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · split <;> simp only [bind_tc_ok] <;> exact fin c r _ h i
    · exact (spec_ok _).2 (h.mono (by norm_num))
  · exact fin c r₁ _ (h.mono (by norm_num)) i₁

end Refine.StatelessKeygen.Coord
