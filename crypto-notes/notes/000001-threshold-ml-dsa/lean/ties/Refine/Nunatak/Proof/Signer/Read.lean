import Rust.Std.Spec
import Refine.Nunatak.Proof.Signer.Methods
import Refine.Nunatak.Proof.Signer.Shape
import Refine.Nunatak.Proof.Signer.CodesOpen
import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Proof.Signer.Reader
/-! # Signer::read -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

theorem Kept.refl (x : nunatak.engine.Signer) : Kept x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Kept.trans {x y z : nunatak.engine.Signer} (a : Kept x y) (b : Kept y z) : Kept x z :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2⟩
theorem run_bind {α β : Type} (r : Reader α) (f : α → Reader β) (y : Bytes) :
    (r >>= f) y = match r y with | .error e => .error e | .ok (a, w) => f a w := by
  show r y >>= _ = _
  rcases r y with e | ⟨a, w⟩ <;> rfl
/-- The two ends of a call that follows a reader. -/
theorem Follows.split {α β : Type} {r : Reader α} {y a} {res : core.result.Result β Abort} {a' Q} (h : Follows r y a res a' Q) :
    (∃ e, r ((bytes y.val).drop a) = .error e ∧ res = .Err e) ∨ ∃ v z, r ((bytes y.val).drop a) = .ok (v, (bytes y.val).drop a') ∧
      res = .Ok z ∧ a ≤ a' ∧ a' ≤ y.val.length ∧ Q v z := by
  unfold Follows at h
  split at h
  · exact .inl ⟨_, ‹_›, h⟩
  · obtain ⟨z, a, b, c, rfl, d⟩ := h; exact .inr ⟨_, z, ‹_›, a, b, c, d⟩
theorem flag_head {y : Bytes} {v z} (h : flagged y = .ok (v, z)) : y = (if v then 1 else 0) :: z := by
  obtain ⟨a, w, e, h⟩ := bind_ok.1 h
  unfold cut at e
  split at e
  · cases e
  obtain ⟨rfl, rfl⟩ : y.take 1 = a ∧ y.drop 1 = w := by simpa using e
  rw [← List.take_append_drop 1 y]
  split at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.1 h; simp [*]
  · split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 h; simp [*]
    · cases h
theorem one_byte {z w : Bytes} {v : Slice U8} (h : cut (1#usize : Usize).val z = .ok (bytes v.val, w)) : ∃ b, v.val = [b] := by
  unfold cut at h
  split at h
  · cases h
  have : (bytes v.val).length = 1 := by
    obtain ⟨e, -⟩ : z.take 1 = bytes v.val ∧ _ := by simpa using h
    rename_i l
    have l' : ¬ z.length < 1 := l
    rw [← e, List.length_take]; omega
  exact List.length_eq_one_iff.1 (by simpa [bytes] using this)
theorem close_eq {α : Type} (c : Prop) (b : α) (z : Bytes) : (do refuse ((← get) ≠ [] ∨ c) .Malformed; pure b : Reader α) z =
    if z ≠ [] ∨ c then .error .Malformed else .ok (b, z) := by
  show (refuse (z ≠ [] ∨ c) .Malformed >>= fun _ => pure b) z = _
  unfold refuse; split <;> rfl
theorem optional_eq {α β : Type} (r : Reader α) (k : Option α → Reader β) (y : Bytes) : (optional r >>= k) y =
    match flagged y with
    | .error e => .error e
    | .ok (false, w) => k none w
    | .ok (true, w) => (r >>= fun v => k (some v)) w := by
  unfold optional
  rw [bind_assoc, run_bind]
  rcases flagged y with e | ⟨_ | _, w⟩
  · rfl
  · rfl
  · simp only [if_true, bind_map_left]

variable (S I P st) in
/-- What a signer that waits in the state st holds of the link, once the first part has passed. -/
structure Waits (x : nunatak.engine.Signer) : Prop where
  told : bytes x.transcript.val = told S I P st ∧ x.transcript.val.length < 2 ^ 40
  normal : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2
  turn : Ended st.theirs ∨ st.mine.length + I.me.val = st.theirs.length + 1
  peer : x.peer_ended = decide (Ended st.theirs)
variable (S I P st) in
/-- After the parts o of the body, with the halves hs formed. x₀ is the signer after the first part. -/
structure Stage (x₀ x : nunatak.engine.Signer) (mine : List (alloc.vec.Vec U64)) (hs : List (Opening .commit))
    (o : Body gfField) : Prop where
  core : CoreAt S I P { view st with
    mine := (view st).mine ++ hs, theirs := (view st).theirs ++ o.halves,
    coins := (view st).coins ++ o.coin.toList, levels := (view st).levels ++ o.level.toList } x
  halves : IsHalves I.rq.plan (mineN st) mine hs ∧ mineN st + hs.length = max (mineN st) (theirsN st + o.halves.length)
  kept : Kept x₀ x
variable (S I P st) in
/-- The end of read: the abort, or the signer after the body b. -/
def Took (y : Slice U8) (x₀ : nunatak.engine.Signer) (r : core.result.Result Unit Abort) (x : nunatak.engine.Signer)
    (mine : alloc.vec.Vec (alloc.vec.Vec U64)) : Prop :=
  x.failed = x₀.failed ∧ match (readBody S I P st).run' (bytes y.val) with
    | .error e => r = .Err e
    | .ok b => r = .Ok () ∧ (theirsN st + b.halves.length = I.total → x.prover.isSome) ∧
        ∃ hs, Stage S I P st { x₀ with peer_ended := x₀.peer_ended || b.fin.isSome } x mine.val hs b
theorem Took.error {y x₀ x mine e} (h : readBody S I P st (bytes y.val) = .error e) (f : x.failed = x₀.failed) :
    Took S I P st y x₀ (.Err e) x mine := by
  refine ⟨f, ?_⟩
  rw [show (readBody S I P st).run' (bytes y.val) = .error e by simp [StateT.run', h]]

variable [nunatak.Ext] (W : Words64) (M : Methods S I P) {y : Slice U8} (hy : y.val.length < 2 ^ 40)
  {x₀ : nunatak.engine.Signer} {mine : alloc.vec.Vec (alloc.vec.Vec U64)} {hs : List (Opening .commit)} {o : Body gfField}
  {a : Usize}
theorem readLast_spec {fin} (ha : a.val ≤ y.val.length)
    (E : readBody S I P st (bytes y.val) = (do
      refuse ((← get) ≠ [] ∨ Bare { o with fin := fin }) .Malformed
      pure { o with fin := fin } : Reader _) ((bytes y.val).drop a.val))
    (five : a.val = y.val.length → (a.val = 5 ↔ Bare { o with fin := fin }))
    (s : Stage S I P st { x₀ with peer_ended := x₀.peer_ended || fin.isSome } x mine.val hs { o with fin := fin })
    (p : theirsN st + o.halves.length = I.total → x.prover.isSome) :
    readLast x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  have f : x.failed = x₀.failed := s.kept.2.2.2.2.2.2.2
  have len : (bytes y.val).drop a.val = [] ↔ a.val = y.val.length := by simp [bytes]; omega
  have bad (h : (bytes y.val).drop a.val ≠ [] ∨ Bare { o with fin := fin }) : readBody S I P st (bytes y.val) = .error .Malformed := by
    rw [E, close_eq, if_pos h]
  unfold readLast
  dsimp only
  split
  · rename_i e
    exact (WP.spec_ok _).2 (.error (bad (.inl fun z => by have := len.1 z; scalar_tac)) f)
  rename_i e
  have e' : a.val = y.val.length := by scalar_tac
  split
  · exact (WP.spec_ok _).2 (.error (bad (.inr ((five e').1 (by scalar_tac)))) f)
  · have n : ¬ ((bytes y.val).drop a.val ≠ [] ∨ Bare { o with fin := fin }) := fun z =>
      z.elim (· (len.2 e')) fun z => by have := (five e').2 z; scalar_tac
    refine (WP.spec_ok _).2 ⟨f, ?_⟩
    have : readBody S I P st (bytes y.val) = .ok ({ o with fin := fin }, (bytes y.val).drop a.val) := by
      rw [E, close_eq, if_neg n]
    rw [show (readBody S I P st).run' (bytes y.val) = .ok { o with fin := fin } by simp [StateT.run', this]]
    exact ⟨rfl, p, hs, s⟩
theorem take_of_split {z w : Bytes} {n : ℕ} (h : z = w ++ z.drop n) (l : n ≤ z.length) : z.take n = w ∧ w.length = n := by
  have e : w.length = n := by have := congrArg List.length h; simp at this; omega
  exact ⟨by rw [h, ← e]; simp, e⟩
include W M hy
theorem fromEnd_spec (w : Waits S I P st x₀) (ha : a.val ≤ y.val.length)
    (E : readOpen S I P st (bytes y.val) = .ok (o, (bytes y.val).drop a.val)) (s : Stage S I P st x₀ x mine.val hs o)
    (p : theirsN st + o.halves.length = I.total → x.prover.isSome) (few : o.level.isSome → (levelsIn st).length < 5) :
    fromEnd x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  obtain ⟨st', -, c⟩ := s.core.get
  obtain ⟨none, normal, split⟩ := readOpen_bytes c.fixed.plan.2 E
  obtain ⟨front, len⟩ := take_of_split split (by simpa [bytes] using ha)
  have E' := (congrFun readBody_eq (bytes y.val)).trans ((run_bind ..).trans (by rw [E]))
  simp only [readClose, optional_eq] at E'
  have bare := bare_length (a := atTheirs I st) (b := o) c.fixed.plan.2 fun z => levelCount_pos c.fixed.plan.2 (few z)
  have pos : 0 < (bodyBytes gfEnc I.rq.plan (atTheirs I st) o).length := by simp [bodyBytes, flag]
  have room := room64 W
  unfold fromEnd
  refine WP.spec_bind (M.flag y a ha hy) fun ⟨r, a₁⟩ F₀ => ?_
  rcases Follows.split F₀ with ⟨e, F, rfl⟩ | ⟨_, v, F, rfl, -, l₁, rfl, e₁⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (by rw [E', F]) s.kept.2.2.2.2.2.2.2)
  rw [F] at E'
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  cases v
  · refine readLast_spec (fin := .none) l₁ E' (fun _ => ?_) ⟨s.core, s.halves, by simpa using s.kept⟩ p
    rw [show ({ o with fin := .none } : Body gfField) = o by rw [← none], ← bare]
    simp only [List.length_dropLast] at len; omega
  have front' : (bytes y.val).take a₁.val = (bodyBytes gfEnc I.rq.plan (atTheirs I st) o).dropLast ++ [1] := by
    rw [e₁, List.take_add, front, flag_head F]; rfl
  simp only [if_true]
  dsimp only at E'
  refine WP.spec_bind (M.readEnd st x y a₁ o c.fixed (s.kept.1 ▸ w.told.1) (s.kept.1 ▸ w.told.2) w.normal
    (s.kept.2.2.2.2.2.1 ▸ w.peer) w.turn l₁ hy none normal front') fun ⟨r, x₁⟩ ⟨f, G₀⟩ => ?_
  rcases Follows.split G₀ with ⟨e, G, rfl⟩ | ⟨t, _, G, rfl, -, l₂, rfl⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (by rw [E', run_bind, G]) (f.trans s.kept.2.2.2.2.2.2.2))
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  step as ⟨a₂, e₂⟩
  refine readLast_spec (fin := some t) (e₂ ▸ l₂) (by rw [E', run_bind, G, e₂]) (fun _ => ⟨by omega, fun z => ?_⟩)
    ⟨s.core.relink _ _ _ _ _ _ _ _, s.halves, ?_⟩ p
  · cases z.2.2.2.2
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, -, k₇, k₈⟩ := s.kept
    exact ⟨k₁, k₂, k₃, k₄, k₅, by simp, k₇, k₈⟩
theorem fromLevel_spec (w : Waits S I P st x₀) (ha : a.val ≤ y.val.length) (none : o.level = none)
    (E : readOpen S I P st (bytes y.val) = (optional (readLevel S I P st) >>= fun v => pure { o with level := v })
      ((bytes y.val).drop a.val)) (s : Stage S I P st x₀ x mine.val hs o)
    (p : theirsN st + o.halves.length = I.total → x.prover.isSome) (quiet : 0 < coinsOut st → hs = [] ∧ o.halves = []) :
    fromLevel x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  obtain ⟨st', v', c⟩ := s.core.get
  obtain ⟨b₁, b₂, -, b₄, b₅, -⟩ := view_parts v'
  have same : readLevel S I P st' = readLevel S I P st := readLevel_eq (by simpa [none, view] using b₄) b₅ fun z => by
    obtain ⟨q₁, q₂⟩ := quiet (z.trans_eq b₅); exact ⟨by simpa [q₁, view] using b₁, by simpa [q₂, view] using b₂⟩
  have fail {e} (h : readOpen S I P st (bytes y.val) = .error e) : readBody S I P st (bytes y.val) = .error e := by
    rw [readBody_eq, run_bind, h]
  rw [optional_eq] at E
  unfold fromLevel
  refine WP.spec_bind (M.flag y a ha hy) fun ⟨r, a₁⟩ F₀ => ?_
  rcases Follows.split F₀ with ⟨e, F, rfl⟩ | ⟨_, v, F, rfl, -, l₁, rfl, e₁⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, F])) s.kept.2.2.2.2.2.2.2)
  rw [F] at E
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  cases v
  · exact fromEnd_spec W M hy w l₁ (o := { o with level := .none }) E ⟨by simpa [none] using s.core, s.halves, s.kept⟩ p
      fun z => by cases z
  simp only [if_true]
  dsimp only at E
  refine WP.spec_bind (M.readLevel st' x y a₁ c l₁ hy) fun ⟨r, x₁, a₂⟩ ⟨f, G₀⟩ => ?_
  rw [same] at G₀
  rcases Follows.split G₀ with ⟨e, G, rfl⟩ | ⟨t, _, G, rfl, -, l₂, k, q, c'⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, run_bind, G])) (f.trans s.kept.2.2.2.2.2.2.2))
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  exact fromEnd_spec W M hy w l₂ (o := { o with level := some t }) (by rw [E, run_bind, G]; rfl)
    ⟨by simpa [v', none] using c', s.halves, s.kept.trans k⟩ (q ▸ p) fun _ => ((guards_level _ _ _).1 G).2.1.1
theorem fromCoin_spec (w : Waits S I P st x₀) (ha : a.val ≤ y.val.length) (none : o.coin = none ∧ o.level = none)
    (E : readOpen S I P st (bytes y.val) = (optional (readCoin I st (max (mineN st) (theirsN st + o.halves.length))) >>= fun c =>
      optional (readLevel S I P st) >>= fun v => pure { o with coin := c, level := v }) ((bytes y.val).drop a.val))
    (s : Stage S I P st x₀ x mine.val hs o) (p : theirsN st + o.halves.length = I.total → x.prover.isSome)
    (quiet : 0 < coinsOut st → hs = [] ∧ o.halves = []) :
    fromCoin x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  obtain ⟨st', v', c⟩ := s.core.get
  obtain ⟨-, -, b₃, -, -, b₆, b₇, -⟩ := view_parts v'
  have same : readCoin I st' (mineN st') = readCoin I st (max (mineN st) (theirsN st + o.halves.length)) := by
    rw [readCoin_eq (st' := st) (by simpa [none.1, view] using b₃) b₆, b₇, ← s.halves.2, List.length_append]; rfl
  have fail {e} (h : readOpen S I P st (bytes y.val) = .error e) : readBody S I P st (bytes y.val) = .error e := by
    rw [readBody_eq, run_bind, h]
  rw [optional_eq] at E
  unfold fromCoin
  refine WP.spec_bind (M.flag y a ha hy) fun ⟨r, a₁⟩ F₀ => ?_
  rcases Follows.split F₀ with ⟨e, F, rfl⟩ | ⟨_, v, F, rfl, -, l₁, rfl, e₁⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, F])) s.kept.2.2.2.2.2.2.2)
  rw [F] at E
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  cases v
  · exact fromLevel_spec W M hy w l₁ (o := { o with coin := .none }) none.2 E ⟨by simpa [none.1] using s.core, s.halves, s.kept⟩
      p quiet
  simp only [if_true]
  dsimp only at E
  refine WP.spec_bind (M.readCoin st' x y a₁ c l₁ hy) fun ⟨r, x₁, a₂⟩ ⟨f, G₀⟩ => ?_
  rw [same] at G₀
  rcases Follows.split G₀ with ⟨e, G, rfl⟩ | ⟨t, _, G, rfl, -, l₂, k, q, c'⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, run_bind, G])) (f.trans s.kept.2.2.2.2.2.2.2))
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  exact fromLevel_spec W M hy w l₂ (o := { o with coin := some t }) none.2 (by rw [E, run_bind, G])
    ⟨by simpa [v', none.1] using c', s.halves, s.kept.trans k⟩ (q ▸ p) quiet
theorem fromProofs_spec (w : Waits S I P st x₀) (ha : a.val ≤ y.val.length) (none : o.coin = none ∧ o.level = none)
    (E : readOpen S I P st (bytes y.val) = (optional (readCoin I st (max (mineN st) (theirsN st + o.halves.length))) >>= fun c =>
      optional (readLevel S I P st) >>= fun v => pure { o with coin := c, level := v }) ((bytes y.val).drop a.val))
    (s : Stage S I P st x₀ x mine.val hs o) (quiet : 0 < coinsOut st → hs = [] ∧ o.halves = []) :
    fromProofs x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  obtain ⟨st', v', c⟩ := s.core.get
  have d : x.done.val = theirsN st + o.halves.length := by
    rw [c.adding.counts.1, (view_parts v').2.2.2.2.2.2.2, List.length_append]; rfl
  unfold fromProofs
  refine WP.spec_bind (M.total x c.fixed) fun n hn => ?_
  split
  · rename_i e
    have e' : theirsN st' = I.total := by rw [← c.adding.counts.1, e, hn]
    dsimp only
    split
    · rename_i z
      refine WP.spec_bind (M.start st' x c e' (by simpa using z)) fun ⟨r, x₁⟩ ⟨h₁, h₂, h₃, h₄⟩ => ?_
      obtain rfl : r = .Ok () := h₁
      simp only [uncurry, res_branch_ok, bind_tc_ok]
      exact fromCoin_spec W M hy w ha none E ⟨v' ▸ M.at_ _ _ h₂, s.halves, s.kept.trans h₃⟩ (fun _ => h₄) quiet
    · rename_i z
      exact fromCoin_spec W M hy w ha none E s (fun _ => by cases h : x.prover <;> simp_all) quiet
  · rename_i e
    exact fromCoin_spec W M hy w ha none E s (fun z => absurd (by scalar_tac) e) quiet
omit W M hy in
theorem mapM_error {α : Type} {r : ℕ → Reader α} {z : Bytes} {i n e} (h : (List.range i).mapM r z = .error e) (l : i ≤ n) :
    (List.range n).mapM r z = .error e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [List.range_add, List.mapM_append, run_bind, h]
theorem halves_loop (first) (n : Usize) (hn : n.val < 256) (ha : a.val ≤ y.val.length) (m : mine.val = [])
    (c : Core S I P st x) (k : Kept x₀ x) :
    Signer.read_loop0 ⟨0#usize, n⟩ x y mine a true .Malformed ⦃ x' mine' a' ok why => x'.failed = x₀.failed ∧
      match (List.range n.val).mapM (fun i => readHalf I (theirsN st + i)) ((bytes y.val).drop a.val) with
      | .error e => ok = false ∧ why = e
      | .ok (l, rest) => ok = true ∧ rest = (bytes y.val).drop a'.val ∧ a'.val ≤ y.val.length ∧ x'.prover = x.prover ∧
          ∃ hs, Stage S I P st x₀ x' mine'.val hs ⟨first, l, none, none, none⟩ ⦄ := by
  unfold Signer.read_loop0
  refine range_loop _ n.val (fun i (s : nunatak.engine.Signer × alloc.vec.Vec (alloc.vec.Vec U64) × Usize × Bool × Abort) =>
    s.1.failed = x₀.failed ∧ match (List.range i).mapM (fun i => readHalf I (theirsN st + i)) ((bytes y.val).drop a.val) with
      | .error e => s.2.2.2.1 = false ∧ s.2.2.2.2 = e
      | .ok (l, rest) => s.2.2.2.1 = true ∧ rest = (bytes y.val).drop s.2.2.1.val ∧ s.2.2.1.val ≤ y.val.length ∧
          s.1.prover = x.prover ∧ ∃ hs, Stage S I P st x₀ s.1 s.2.1.val hs ⟨first, l, none, none, none⟩) _ _ _ rfl
    (Nat.zero_le _) ⟨k.2.2.2.2.2.2.2, rfl, rfl, ha, rfl, [], by simpa using M.at_ _ _ c,
      ⟨m ▸ .nil, by simpa using c.adding.counts.2.2.1⟩, k⟩ ?_ ?_
  · rintro i it it' ⟨x₁, v₁, a₁, ok, why⟩ hi next ⟨f, h⟩
    simp only [Signer.read_loop0.body, next, bind_tc_ok, uncurry]
    dsimp only at f h
    split at h
    · rename_i e E
      obtain ⟨rfl, rfl⟩ := h
      refine (WP.spec_ok _).2 ⟨_, rfl, f, ?_⟩
      rw [mapM_error E (Nat.le_succ _)]; exact ⟨rfl, rfl⟩
    rename_i l rest E
    obtain ⟨rfl, rfl, l₁, q, hs, s⟩ := h
    have len : l.length = i.val := by simpa using mapM_length E
    obtain ⟨st', v', c'⟩ := s.core.get
    obtain ⟨-, -, -, -, -, -, b₇, b₈⟩ := view_parts v'
    have t : theirsN st' = theirsN st + i.val := by rw [b₈, List.length_append, len]; rfl
    have u : mineN st' = mineN st + hs.length := by rw [b₇, List.length_append]; rfl
    have few : v₁.val.length < 2 ^ 20 := by
      have := s.halves.1.1; have := c'.adding.counts.2.2.2.2
      have : I.total ≤ 31 := by unfold Nunatak.Engine.Inputs.total Nunatak.Engine.Inputs.nonceOpenings; split <;> omega
      omega
    simp only [if_true]
    refine WP.spec_bind (M.readHalf st' x₁ y a₁ v₁ c' l₁ hy few) fun ⟨r, x₂, a₂, v₂⟩ ⟨f₂, G₀⟩ => ?_
    rw [t] at G₀
    rcases Follows.split G₀ with ⟨e, G, rfl⟩ | ⟨g, _, G, rfl, -, l₂, ⟨w, e₁, e₂⟩, k₂, q₂, c₂⟩
    · refine (WP.spec_ok _).2 ⟨_, rfl, f₂.trans f, ?_⟩
      rw [List.range_succ, List.mapM_append, run_bind, E]
      simp only [List.mapM_cons, run_bind, G]; exact ⟨trivial, trivial⟩
    · refine (WP.spec_ok _).2 ⟨_, rfl, f₂.trans f, ?_⟩
      rw [List.range_succ, List.mapM_append, run_bind, E]
      simp only [List.mapM_cons, List.mapM_nil, run_bind, G]
      refine ⟨trivial, rfl, l₂, q₂.trans q, _, by simpa [v', t, u] using c₂, ⟨e₁ ▸ s.halves.1.append (u ▸ e₂), ?_⟩, s.kept.trans k₂⟩
      have := s.halves.2
      have := c'.adding.counts.2.2.1
      simp only [List.length_append, List.length_singleton] at *
      split <;> simp <;> omega
  · rintro it ⟨x₁, v₁, a₁, ok, why⟩ next h
    simp only [Signer.read_loop0.body, next, bind_tc_ok, uncurry]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem fromCount_spec (w : Waits S I P st x₀) (ha : a.val ≤ y.val.length) (first) (m : mine.val = [])
    (E : readOpen S I P st (bytes y.val) = (do
      let count := number (← cut 1)
      let halves ← (List.range count).mapM fun i => readHalf I (theirsN st + i)
      let coin ← optional (readCoin I st (max (mineN st) (theirsN st + count)))
      let level ← optional (readLevel S I P st)
      pure ⟨first, halves, coin, level, none⟩ : Reader _) ((bytes y.val).drop a.val))
    (c : Core S I P st x) (k : Kept x₀ x) : fromCount x y mine a ⦃ r x' mine' => Took S I P st y x₀ r x' mine' ⦄ := by
  have fail {e} (h : readOpen S I P st (bytes y.val) = .error e) : readBody S I P st (bytes y.val) = .error e := by
    rw [readBody_eq, run_bind, h]
  unfold fromCount
  refine WP.spec_bind (M.take y a 1#usize ha hy (by decide)) fun ⟨r, a₁⟩ F₀ => ?_
  rcases Follows.split F₀ with ⟨e, F, rfl⟩ | ⟨_, v, F, rfl, -, l₁, rfl, e₁⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, run_bind]; erw [F])) k.2.2.2.2.2.2.2)
  obtain ⟨b, hb⟩ := one_byte F
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  step as ⟨i, hi⟩
  simp only [ct.open, bind_tc_ok]
  step as ⟨n, hn⟩
  have cnt : number (bytes v.val) = n.val := by simp [hn, hi, hb, bytes, number, Nat.ofDigits]
  rw [run_bind] at E
  erw [F] at E
  dsimp only at E
  rw [cnt, run_bind] at E
  refine WP.spec_bind (halves_loop W M hy first n (by scalar_tac) l₁ m c k) fun ⟨x₁, v₁, a₂, ok, why⟩ ⟨f, h⟩ => ?_
  split at h
  · rename_i e G
    obtain ⟨rfl, rfl⟩ := h
    exact (WP.spec_ok _).2 (.error (fail (by rw [E, G])) f)
  rename_i l rest G
  obtain ⟨rfl, rfl, l₂, -, hs, s⟩ := h
  have len : l.length = n.val := by simpa using mapM_length G
  refine fromProofs_spec W M hy w l₂ ⟨rfl, rfl⟩ (by rw [E, G, ← len]) s fun z => ?_
  have t := c.proving.counts.2.2.2.2.2.2.2.1 z
  obtain ⟨st', v', c'⟩ := s.core.get
  obtain ⟨-, -, -, -, -, -, b₇, b₈⟩ := view_parts v'
  obtain ⟨-, -, d₁, -, d₂⟩ := c'.adding.counts
  obtain ⟨-, -, d₃, -, -⟩ := c.adding.counts
  have b₇' : mineN st' = mineN st + hs.length := by rw [b₇, List.length_append]; rfl
  have b₈' : theirsN st' = theirsN st + l.length := by rw [b₈, List.length_append]; rfl
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)⟩
theorem read_spec (w : Waits S I P st x) (m : mine.val = []) (c : Core S I P st x) (sw : x.swapped = decide (st.theirs ≠ [])) :
    Signer.read x y mine ⦃ r x' mine' => Took S I P st y { x with swapped := true } r x' mine' ⦄ := by
  have fail {e} (h : readOpen S I P st (bytes y.val) = .error e) : readBody S I P st (bytes y.val) = .error e := by
    rw [readBody_eq, run_bind, h]
  have w' : Waits S I P st { x with swapped := true } := ⟨w.told, w.normal, w.turn, w.peer⟩
  rw [read_eq]
  refine WP.spec_bind (M.take y 0#usize 1#usize (Nat.zero_le _) hy (by decide)) fun ⟨r, a₁⟩ F₀ => ?_
  rcases Follows.split F₀ with ⟨e, F, rfl⟩ | ⟨_, v, F, rfl, -, l₁, rfl, e₁⟩
  · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
    refine (WP.spec_ok _).2 (.error (fail ?_) rfl)
    rw [readOpen, run_bind, flagged, run_bind]; erw [F]
  obtain ⟨b, hb⟩ := one_byte F
  have G : flagged (bytes y.val) = if b.val = 0 then .ok (false, (bytes y.val).drop a₁.val)
      else if b.val = 1 then .ok (true, (bytes y.val).drop a₁.val) else .error .Malformed := by
    rw [flagged, run_bind]; erw [F]
    simp only [hb, bytes, List.map_cons, List.map_nil, List.cons.injEq, and_true, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    split_ifs <;> first | rfl | simp_all
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  step as ⟨i, hi⟩
  obtain rfl : i = b := by simp [hi, hb]
  simp only [ct.open, bind_tc_ok]
  step as ⟨j, hj⟩
  have hj' : j.val = if st.theirs = [] then 1 else 0 := by rw [hj, sw]; split <;> simp [*]
  split
  · rename_i e
    have e' : i.val ≠ j.val := by scalar_tac
    refine (WP.spec_ok _).2 (.error (fail ?_) rfl)
    rw [readOpen, run_bind, G]
    by_cases z : st.theirs = [] <;> simp only [z, if_true, if_false] at hj' <;> split_ifs <;>
      first | omega | rfl | (simp [refuse, z]; rfl)
  rename_i e
  have e' : i.val = j.val := by scalar_tac
  split
  · rename_i o
    have o' : i.val = 1 := by scalar_tac
    have z : st.theirs = [] := by by_contra z; simp [z] at hj'; omega
    have E : readOpen S I P st (bytes y.val) = (readFirst S I P st >>= fun f => do
        let count := number (← cut 1)
        let halves ← (List.range count).mapM fun i => readHalf I (theirsN st + i)
        let coin ← optional (readCoin I st (max (mineN st) (theirsN st + count)))
        let level ← optional (readLevel S I P st)
        pure ⟨some f, halves, coin, level, none⟩ : Reader _) ((bytes y.val).drop a₁.val) := by
      rw [readOpen, run_bind, G, if_neg (by omega), if_pos o']
      simp only [z, refuse, decide_true, ne_eq, not_true_eq_false, if_false, pure_bind, if_true, bind_map_left]
    refine WP.spec_bind (M.swap st x y a₁ c l₁ hy) fun ⟨r, x₁, a₂⟩ ⟨f, G₀⟩ => ?_
    rcases Follows.split G₀ with ⟨e, K, rfl⟩ | ⟨t, _, K, rfl, -, l₂, rfl⟩
    · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
      exact (WP.spec_ok _).2 (.error (fail (by rw [E, run_bind, K])) f)
    simp only [uncurry, res_branch_ok, bind_tc_ok]
    exact fromCount_spec W M hy w' l₂ (some t) m (by rw [E, run_bind, K]) (c.relink _ _ _ _ _ _ _ _) (.refl _)
  · rename_i o
    have o' : i.val ≠ 1 := by scalar_tac
    have z : st.theirs ≠ [] := fun z => by simp [z] at hj'; omega
    refine fromCount_spec W M hy w' l₁ none m ?_ c ⟨rfl, rfl, rfl, by simp [sw, z], rfl, rfl, rfl, rfl⟩
    rw [readOpen, run_bind, G, if_pos (by simp [z] at hj'; omega)]
    simp only [z, refuse, decide_false, ne_eq, not_true_eq_false, if_false, pure_bind, Bool.false_eq_true]

end Refine.Nunatak.Engine.Exchange
