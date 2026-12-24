import Refine.StatelessKeygen.Proof.Coord.Stored
import Refine.StatelessKeygen.Proof.ReadHeld
import Refine.StatelessKeygen.Proof.RoundTripForms
/-! # The load of a stored disk that holds a list with its certificate and nothing else -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 branch_ok branch_err try_err)
open Coord (Shape Loaded)

/-- A reader that meets the value w takes it. -/
theorem sure {α β γ : Type} {r : bytes.Reader} {p : Reads β} {rel : α → β → Prop} {w x}
    {m : Result (core.result.Result α Abort × bytes.Reader)} (hm : m ⦃ y r' => Took r p rel y r' ⦄) (e : p (rest r) = some (w, x))
    {K : core.result.Result α Abort × bytes.Reader → Result γ} {post : γ → Prop}
    (good : ∀ v r', rel v w → Inside r' → rest r' = x → K (.Ok v, r') ⦃ post ⦄) : (m >>= K) ⦃ post ⦄ := by
  refine spec_bind hm ?_
  rintro ⟨y, r'⟩ ⟨-, i, ⟨v, w', rfl, e', h⟩ | ⟨-, e'⟩⟩ <;> rw [e] at e' <;> cases e'
  exact good v r' h i rfl
/-- A part of the load left the state c and the flag b alone, with the bytes t to come. -/
def Passed (c : Coordinator) (b : Bool) (t : Bytes) (z : Loaded) : Prop :=
  z.1 = .Ok b ∧ z.2.1 = c ∧ Inside z.2.2 ∧ rest z.2.2 = t
theorem zeros_add (a b : ℕ) (t : Bytes) : zeros (a + b) ++ t = zeros a ++ (zeros b ++ t) := by
  simp only [zeros, List.replicate_add, List.append_assoc]
theorem byte_zero (t : Bytes) : byte (zeros 1 ++ t) = some (0, t) := rfl
theorem flag_zero (t : Bytes) : flag (zeros 1 ++ t) = some (false, t) := by
  unfold flag
  rw [bind_some (byte_zero t), bind_some (show must (0 < 2) t = some ((), t) from if_pos (by decide))]; rfl
/-- Four turns, each of which passes k zero bytes. -/
theorem four_turns (k : ℕ) (body : Span × Coordinator × bytes.Reader × Bool →
      Result (ControlFlow (Span × Coordinator × bytes.Reader × Bool) Loaded)) {c r b t} (i : Inside r)
    (e : rest r = zeros (k * 4) ++ t)
    (hs : ∀ (j : Usize) it it' r t, nextOf it = ok (some j, it') → Inside r → rest r = zeros k ++ t →
      body (it, c, r, b) ⦃ z => ∃ r', z = cont (it', c, r', b) ∧ Inside r' ∧ rest r' = t ⦄)
    (hd : ∀ it it' r, nextOf it = ok (none, it') → body (it, c, r, b) = ok (done (.Ok b, c, r))) :
    loop body (⟨0#usize, params.PARTIES⟩, c, r, b) ⦃ Passed c b t ⦄ := by
  refine index_loop body (fun j s => s.1 = c ∧ s.2.2 = b ∧ Inside s.2.1 ∧ rest s.2.1 = zeros (k * (4 - j)) ++ t) _ _ _ _
    (by simp [parties]) ⟨rfl, rfl, i, e⟩ ?_ ?_
  · rintro j it it' ⟨_, r, _⟩ hj n ⟨rfl, rfl, i, e⟩
    rw [parties] at hj
    rw [show k * (4 - j.val) = k + k * (4 - (j.val + 1)) by rw [show 4 - j.val = 4 - (j.val + 1) + 1 by omega]; ring,
      zeros_add] at e
    exact spec_mono (hs j it it' r _ n i e) fun z ⟨r', h, i', e'⟩ => ⟨_, h, rfl, rfl, i', e'⟩
  · rintro it it' ⟨_, r, _⟩ n ⟨rfl, rfl, i, e⟩
    rw [hd it it' r n]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, i, by simpa [parties, zeros] using e⟩
theorem no_turn {σ β : Type} {ty} {inst : core.iter.range.Step (UScalar ty)} (hi : ByOne inst) (a n : UScalar ty) (h : n.val = 0)
    (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) β)) (s : σ) (y : β)
    (hd : ∀ it it', core.iter.range.IteratorRange.next inst it = ok (none, it') → body (it, s) = ok (done y)) :
    loop body (⟨a, n⟩, s) ⦃ z => z = y ⦄ := by
  refine span_loop hi body (fun _ x => x = s) _ a n s rfl (fun _ _ _ _ _ hj => by omega) ?_
  rintro it it' _ e rfl
  rw [hd it it' e]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩

variable [Outside] {c : Coordinator} {r : bytes.Reader} {t : Bytes} {b : Bool}
theorem hellos_pass (i : Inside r) (e : rest r = zeros 4 ++ t) : stored.Coordinator.load_hellos c r ⦃ Passed c true t ⦄ := by
  unfold stored.Coordinator.load_hellos stored.Coordinator.load_hellos_loop
  refine four_turns 1 _ i e (fun j it it' r t n i e => ?_) fun it it' r n => ?_ <;>
    simp only [stored.Coordinator.load_hellos_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
  simp only [stored.Coordinator.load_hello, bind_assoc_eq]
  refine sure (read_flag_took r i) (e ▸ flag_zero t) ?_
  rintro _ r' rfl i' e'
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
  exact (spec_ok _).2 ⟨r', rfl, i', e'⟩
theorem items_pass (a j : Usize) (i : Inside r) (e : rest r = zeros 1 ++ t) :
    stored.Coordinator.load_items c a j r b ⦃ Passed c b t ⦄ := by
  unfold stored.Coordinator.load_items stored.Coordinator.load_items_loop
  refine sure (byte_took r i) (e ▸ byte_zero t) fun n r' h i' e' => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_mono (no_turn steps8 _ n h _ _ (.Ok b, c, r') fun it it' n => ?_) (by rintro _ rfl; exact ⟨rfl, rfl, i', e'⟩)
  simp only [stored.Coordinator.load_items_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
theorem forwards_to_pass (j : Usize) (i : Inside r) (e : rest r = zeros 1 ++ t) :
    stored.Coordinator.load_forwards_to c j r b ⦃ Passed c b t ⦄ := by
  unfold stored.Coordinator.load_forwards_to stored.Coordinator.load_forwards_to_loop
  refine sure (byte_took r i) (e ▸ byte_zero t) fun n r' h i' e' => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_mono (no_turn steps8 _ n h _ _ (.Ok b, c, r') fun it it' n => ?_) (by rintro _ rfl; exact ⟨rfl, rfl, i', e'⟩)
  simp only [stored.Coordinator.load_forwards_to_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
theorem passed_bind {γ : Type} {m : Result Loaded} (hm : m ⦃ Passed c b t ⦄) {K : Loaded → Result γ} {post : γ → Prop}
    (h : ∀ r', Inside r' → rest r' = t → K (.Ok b, c, r') ⦃ post ⦄) : (m >>= K) ⦃ post ⦄ := by
  refine spec_bind hm ?_
  rintro ⟨_, _, r'⟩ ⟨rfl, rfl, i, e⟩
  exact h r' i e
theorem forwards_pass (i : Inside r) (e : rest r = zeros 4 ++ t) : stored.Coordinator.load_forwards c r b ⦃ Passed c b t ⦄ := by
  unfold stored.Coordinator.load_forwards stored.Coordinator.load_forwards_loop
  refine four_turns 1 _ i e (fun j it it' r t n i e => ?_) fun it it' r n => ?_ <;>
    simp only [stored.Coordinator.load_forwards_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
  refine passed_bind (forwards_to_pass j i e) fun r' i' e' => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨r', rfl, i', e'⟩
theorem dealer_pass (a : Usize) (i : Inside r) (e : rest r = zeros 4 ++ t) :
    stored.Coordinator.load_dealer c a r b ⦃ Passed c b t ⦄ := by
  unfold stored.Coordinator.load_dealer stored.Coordinator.load_dealer_loop
  refine four_turns 1 _ i e (fun j it it' r t n i e => ?_) fun it it' r n => ?_ <;>
    simp only [stored.Coordinator.load_dealer_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
  refine passed_bind (items_pass a j i e) fun r' i' e' => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨r', rfl, i', e'⟩
theorem dealers_pass (i : Inside r) (e : rest r = zeros 16 ++ t) : stored.Coordinator.load_dealers c r b ⦃ Passed c b t ⦄ := by
  unfold stored.Coordinator.load_dealers stored.Coordinator.load_dealers_loop
  refine four_turns 4 _ i e (fun j it it' r t n i e => ?_) fun it it' r n => ?_ <;>
    simp only [stored.Coordinator.load_dealers_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
  refine passed_bind (dealer_pass j i e) fun r' i' e' => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact (spec_ok _).2 ⟨r', rfl, i', e'⟩

variable {E : Setting} (law : Laws E.toCalls) (w : Words64) (hi : owned c.ids.val = E.ids) (hp : bytes c.pi.val = E.π)
include law w hp in
/-- A list with another Λ than the present one becomes the list. -/
theorem list_set (h : Shape 0 c) (L) (hL : (toList L).Fits) (ne : E.lambda (toList L) ≠ bytes c.lambda.val) :
    lists.Coordinator.set_list c L ⦃ c' => c'.chosen.list = L ⦄ := by
  have big := usize_big
  unfold lists.Coordinator.set_list lists.Coordinator.set_list_loop0
  refine spec_bind (list_digest_spec law _ L hp (by simpa [toList] using hL.1)) fun a ea => ?_
  simp only [arrays_eq, bind_tc_ok]
  split
  · rename_i e
    obtain rfl : a = c.lambda := by simpa using e
    exact absurd ea.symm ne
  refine spec_bind (Coord.drop_list_spec law w h) ?_
  rintro x ⟨hx, -⟩
  have := hx.counts.2.1
  have h' := hx.mono (Nat.le_succ 0)
  step as ⟨n, en⟩
  let I (y : Coordinator) := Shape 1 y ∧ y.chosen.list = L
  refine spec_mono (index_loop _ (fun _ y => I y) I _ _ _ (by simp [parties]) ?_ ?_ ?_) fun y hy => hy.2
  · exact ⟨{ h' with chosen := { h'.chosen with list := hL }, counts := ⟨h'.counts.1, by dsimp only; omega, h'.counts.2.2⟩ }, rfl⟩
  · intro i it it' y hi e hy
    rw [parties] at hi
    simp only [lists.Coordinator.set_list_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lists.Coordinator.set_list_loop0_loop0]
    refine spec_bind (index_loop _ (fun _ y => I y) I _ _ _ (by simp [parties]) hy ?_ ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · intro j it it' z hj e hz
      rw [parties] at hj
      simp only [lists.Coordinator.set_list_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Coord.thin_items_spec law w hz.1 (by norm_num) i j hi hj) ?_
      rintro u ⟨hu, eu⟩
      exact (spec_ok _).2 ⟨_, rfl, hu, by rw [eu]; exact hz.2⟩
    · intro it it' z e hz
      simp only [lists.Coordinator.set_list_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y e hy
    simp only [lists.Coordinator.set_list_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
include law hi hp in
theorem none_shown (L) (hL : (toList L).Fits) (s : alloc.vec.Vec _) (hs : s.val = []) (k : Slice U8) :
    lists.Coordinator.shown_signatures c L s k ⦃ x => ∀ y, some y ∉ x.val ⦄ := by
  unfold lists.Coordinator.shown_signatures lists.Coordinator.shown_signatures_loop
  refine spec_bind (list_valid_spec law _ _ L hi hp) fun v _ => ?_
  split
  · refine spec_bind (list_digest_spec law _ L hp (by simpa [toList] using hL.1)) fun a _ => ?_
    refine spec_mono (no_turn stepsSize _ s.len (by simp [hs]) _ _ (Std.Array.make 4#usize [none, none, none, none])
      fun it it' n => ?_) (by rintro _ rfl; simp [Std.Array.make])
    simp only [lists.Coordinator.shown_signatures_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
  · simp [Std.Array.make]
include law w hi hp in
/-- A valid list with a certificate that holds, no commits and no forwards loads, and is kept. -/
theorem list_loads (h : Shape 0 c) (i : Inside r) {L : Listed} {x : Certificate} {y z}
    (e₁ : Listed.read (rest r) = some (L, y)) (e₂ : maybe Certificate.read y = some (some x, z))
    (e₃ : Sigs.read z = some ([], zeros 4 ++ t)) (v : E.ValidList L) (ne : E.lambda L ≠ bytes c.lambda.val)
    (g : E.Certifies (strings c.coordinators.val) (E.lambda L) x) :
    stored.Coordinator.load_list c r ⦃ o => ∃ c', Passed c' true t o ∧ Kept c' ⦄ := by
  unfold stored.Coordinator.load_list
  refine sure (read_list_took r i) e₁ ?_
  rintro l r₁ ⟨rfl, hL⟩ i₁ rfl
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine sure (read_certificate_took r₁ i₁) e₂ ?_
  rintro o r₂ ⟨eo, ho⟩ i₂ rfl
  obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 eo
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine sure (read_sigs_took r₂ i₂) e₃ ?_
  rintro s r₃ ⟨es, -⟩ i₃ e
  have es : s.val = [] := List.map_eq_nil_iff.1 es
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine spec_bind (none_shown law hi hp l hL s es _) fun commits hc => ?_
  refine spec_bind (Coord.signers_spec commits) fun n hn => ?_
  have : n = s.len := by
    have : ¬ 0 < n.val := fun p => (hn.2 p).elim hc
    refine UScalar.eq_of_val_eq ?_
    simp [es]; omega
  rw [if_pos this]
  have on : stored.Coordinator.stands_on c l (some k) commits ⦃ b => b = true ⦄ := by
    unfold stored.Coordinator.stands_on lists.Coordinator.certified
    refine spec_bind (list_digest_spec law _ l hp (by simpa [toList] using hL.1)) fun a ea => ?_
    refine spec_bind (list_valid_spec law _ _ l hi hp) fun b eb => ?_
    rw [if_pos (eb.2 v)]
    exact spec_mono (certificate_valid_spec law k _ _ _ a hi hp (ho k rfl)) fun _ q => q.2 (by rw [ea]; simpa using g)
  refine spec_bind on ?_
  rintro _ rfl
  simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Coord.shown_signatures_spec law c l k.accepts _ hL (ho k rfl).1 (by simp)) fun a _ => ?_
  refine spec_bind (list_set law w hp h l hL ne) fun c₁ h₁ => ?_
  refine spec_bind (Coord.note_signers_spec c₁ a) fun c₂ h₂ => spec_bind (Coord.note_signers_spec c₂ commits) fun c₃ h₃ => ?_
  refine spec_bind (Coord.signers_spec commits) fun m _ => ?_
  simp only [StatelessKeygen.commits, bind_tc_ok]
  refine spec_mono (forwards_pass i₃ e) fun o ho => ⟨_, ho, .inl rfl, ?_⟩
  show c₃.chosen.list.val ≠ []
  rw [h₃, h₂]
  show c₁.chosen.list.val ≠ []
  rw [h₁]
  intro n
  have := v.1
  simp [toList, n] at this
include law w hi hp in
theorem loads (h : Shape 0 c) (s : Slice U8) {L : Listed} {x : Certificate} {y z u} (e : bytes s.val = zeros 4 ++ (bit true ++ u))
    (e₁ : Listed.read u = some (L, y)) (e₂ : maybe Certificate.read y = some (some x, z))
    (e₃ : Sigs.read z = some ([], zeros 4 ++ (zeros 16 ++ []))) (v : E.ValidList L) (ne : E.lambda L ≠ bytes c.lambda.val)
    (g : E.Certifies (strings c.coordinators.val) (E.lambda L) x) :
    stored.Coordinator.load c s ⦃ o => o.1 = .Ok true ∧ Kept o.2 ⦄ := by
  unfold stored.Coordinator.load
  simp only [new_eq, bind_tc_ok]
  refine passed_bind (hellos_pass (inside_new s) e) fun r i e => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine sure (read_flag_took r i) (e ▸ Trip.flag_ok true u) ?_
  rintro _ r₁ rfl i₁ rfl
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, if_true]
  refine spec_bind (list_loads law w hi hp h i₁ e₁ e₂ e₃ v ne g) ?_
  rintro ⟨_, _, r₂⟩ ⟨c', ⟨rfl, rfl, i₂, e⟩, k⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, if_true]
  refine passed_bind (dealers_pass i₂ e) fun r₃ i₃ e => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, done_eq r₃ i₃, e, decide_true]
  exact (spec_ok _).2 ⟨rfl, k⟩

end Refine.StatelessKeygen.Witness
