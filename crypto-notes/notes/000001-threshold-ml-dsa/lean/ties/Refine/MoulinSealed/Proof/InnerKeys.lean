import Refine.MoulinSealed.Statement.InnerKeys
import Refine.MoulinSealed.Proof.KeyFrames
/-! # The rounds of key generation and resharing, read from the values that they return -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig}

/-- After the reply has landed on c, the step leaves c' with the same hashes, round and places, and with the same pair keys in each round but round 2. -/
def After (c c' : channel.Channel) : Prop := c'.group = c.group ∧ c'.me = c.me ∧ c'.session = c.session ∧ c'.view = c.view ∧ c'.round = c.round ∧
  (c.round.val ≠ 2 → c'.pair_keys = c.pair_keys)
theorem Near.after {c c'} (h : Near c c') : After c c' ∧ c'.fields = c.fields := by rw [h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
theorem Rekeyed.after {c c'} (h : Rekeyed c c') (r : c.round.val = 2) : After c c' ∧ c'.fields = c.fields := by
  rw [h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun n => absurd r n⟩, rfl⟩
theorem After.send [moulin_majority.Ext] {c c' c'' : channel.Channel} {m v} (h : After c c') (e : c'.send m = ok (v, c'')) : After c c'' := by rw [send_of e]; exact h
theorem After.refl (c) : After c c := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
/-- A reply lands by open in round 1 and by take after it. -/
def Lands (T : Tables) (t : committee.Task) (ch : channel.Channel) (y : Slice U8) (r : Outcome wire.Landed) (c : channel.Channel) : Prop :=
  (if ch.round = 1#usize then ch.open (X := T.ext) t y else ch.take (X := T.ext) y) = ok (r, c)
theorem Lands.shut (hw : System.Platform.numBits = 64) {T t ch y r c} (h : Lands T t ch y r c) : c.fields.val = [] := by
  unfold Lands at h
  split at h
  · have := open_of T hw h; cases r <;> [rw [this.1]; rw [this]] <;> rfl
  · have := take_of T hw h; cases r <;> [rw [this.1]; rw [this]] <;> rfl
theorem Lands.moves (hw : System.Platform.numBits = 64) {t ch y l c c'} (h : Lands R.X t ch y (.Ok l) c) (a : After c c') (ne : ch.tail.val ≠ []) :
    Moves R t ch c' (bytes y.val) (bytes ch.tail.val) ∧ c'.group = ch.group ∧ c'.me = ch.me ∧ (ch.round.val ≠ 1 → c'.pair_keys = ch.pair_keys) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  unfold Lands at h
  unfold Moves
  rw [a1, a2, a3, a4, a5]
  split at h
  · next u =>
    have r : ch.round.val = 1 := by rw [u]; rfl
    obtain ⟨b, -, -, -, v⟩ := open_of R.X hw h
    rw [if_pos r, if_pos r]
    exact ⟨⟨by rw [b, r]; rfl, open_prefix R.X hw h, v ne⟩, by rw [b]; rfl, by rw [b]; rfl, fun n => absurd r n⟩
  · next u =>
    have r : ch.round.val ≠ 1 := fun z => u (by scalar_tac)
    obtain ⟨b, n, -, v⟩ := take_of R.X hw h
    rw [if_neg r, if_neg r]
    exact ⟨⟨n, by rw [b]; rfl, v ne⟩, by rw [b]; rfl, by rw [b]; rfl, fun _ => (a6 (by omega)).trans (by rw [b]; rfl)⟩

section
variable (T : Tables)
theorem key_land {p p' : keygen.KeyGen} {y r} (e : keygen.KeyGen.land (X := T.ext) p y = ok (r, p')) :
    Lands T p.task p.ch y r p'.ch ∧ p' = { p with ch := p'.ch } := by
  unfold keygen.KeyGen.land at e
  unfold Lands
  split at e
  all_goals
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₁, e⟩ := e
    cases Result.ok_injective e
    exact ⟨by simp only [*, if_true, if_false], rfl⟩
theorem move_land {p p' : reshare.Reshare} {y r} (e : reshare.Reshare.land (X := T.ext) p y = ok (r, p')) :
    Lands T p.task p.ch y r p'.ch ∧ p' = { p with ch := p'.ch } := by
  unfold reshare.Reshare.land at e
  unfold Lands
  split at e
  all_goals
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₁, e⟩ := e
    cases Result.ok_injective e
    exact ⟨by simp only [*, if_true, if_false], rfl⟩
/-- What a step after the landing leaves. -/
def KeyStep (p : keygen.KeyGen) (r : Outcome (moulin_majority.Step committee.Share)) (p' : keygen.KeyGen) : Prop :=
  After p.ch p'.ch ∧ p'.task = p.task ∧
  match r with | .Err _ => p'.ch.fields = p.ch.fields | .Ok (.Done x _) => x.public.name = p'.ch.view | _ => True
variable {T}
theorem Kept.sent [moulin_majority.Ext] {p p' : keygen.KeyGen} {m v c} (h : Kept p p') (e : p'.ch.send m = ok (v, c)) :
    KeyStep p (.Ok (.Send v)) { p' with ch := c } :=
  ⟨h.1.after.1.send e, h.2, trivial⟩
theorem Kept.failed {p p' : keygen.KeyGen} {a} (h : Kept p p') : KeyStep p (.Err a) p' := ⟨h.1.after.1, h.2, h.1.after.2⟩
theorem store_step [moulin_majority.Ext] {p p' : keygen.KeyGen} {l r} (e : keygen.KeyGen.store p l = ok (r, p')) : KeyStep p r p' := by
  unfold keygen.KeyGen.store at e
  replace e := of_bind e; obtain ⟨⟨r1, q⟩, e₁, e⟩ := e
  have h := share_kept e₁
  cases r1 <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact h.failed
  have n := share_name e₁
  rcases ex : q.extra with ⟨x1, x2⟩
  simp only [ex, uncurry_apply_pair] at e
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨q2, e₄, e⟩ := e
  have same : q2.ch = q.ch ∧ q2.task = q.task := by
    clear e; have e := e₄
    split at e
    · unfold keygen.KeyGen.forget at e
      iterate 6 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      cases Result.ok_injective e; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  iterate 5 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨_, c⟩, e₃, e⟩ := e
  cases Result.ok_injective e
  have a : After p.ch c := by rw [send_of e₃, same.1]; exact h.1.after.1
  exact ⟨a, same.2.trans h.2, n.trans a.2.2.2.1.symm⟩
theorem key_round {p p' : keygen.KeyGen} {y seed r} (e : keygen.KeyGen.round (X := T.ext) p y seed = ok (r, p')) :
    ∃ q c₁, Lands T p.task p.ch y q c₁ ∧ match q with
      | .Err a => r = .Err a ∧ p' = { p with ch := c₁ } | .Ok _ => KeyStep { p with ch := c₁ } r p' := by
  letI := T.ext
  unfold keygen.KeyGen.round at e
  replace e := of_bind e; obtain ⟨⟨q, p₁⟩, e₁, e⟩ := e
  obtain ⟨l, h⟩ := key_land T e₁
  refine ⟨q, p₁.ch, l, ?_⟩
  rw [← h]
  clear h l e₁
  cases q <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  have same : Kept p₁ p₁ := ⟨rfl, rfl⟩
  dsimp only
  split at e
  · next two =>
    replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, c₂⟩, e₂, e⟩ := e
    obtain ⟨k, rfl⟩ := finish_of e₂
    simp only [uncurry_apply_pair, go_on, bind_tc_ok] at e
    replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e; exact ⟨(k.after two).1.send e₃, rfl, trivial⟩
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e; exact ⟨(After.refl _).send e₃, rfl, trivial⟩
  · replace e := of_bind e; obtain ⟨⟨_, _⟩, e₂, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e; exact (keep_kept e₂).sent e₃
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e; exact same.sent e₃
  · iterate 8 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e; exact ⟨(After.refl _).send e₃, rfl, trivial⟩
  · replace e := of_bind e; obtain ⟨⟨r₁, q⟩, e₂, e⟩ := e
    have h : Kept p₁ q := by first | exact image_kept e₂ | exact program_kept e₂ | exact check_kept e₂
    cases r₁ <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
    · replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
      cases Result.ok_injective e; exact h.sent e₃
    · cases Result.ok_injective e; exact h.failed
  · replace e := of_bind e; obtain ⟨r₁, -, e⟩ := e
    cases r₁ <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
    · replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
      cases Result.ok_injective e; exact same.sent e₃
    · cases Result.ok_injective e; exact same.failed
  · exact store_step e
  · split_ifs at e
    all_goals first
      | (cases Result.ok_injective e; exact same.failed)
      | replace e := of_bind e; obtain ⟨⟨r₁, q⟩, e₂, e⟩ := e
        have h : Kept p₁ q := by first | exact image_kept e₂ | exact program_kept e₂ | exact check_kept e₂
        cases r₁ <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
        · replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
          cases Result.ok_injective e; exact h.sent e₃
        · cases Result.ok_injective e; exact h.failed
/-- The same in a resharing. -/
def MoveStep (p : reshare.Reshare) (r : Outcome (moulin_majority.Step (Option committee.Share))) (p' : reshare.Reshare) : Prop :=
  After p.ch p'.ch ∧ p'.task = p.task ∧ match r with | .Err _ => p'.ch.fields = p.ch.fields | .Ok (.Done none _) => p'.ch.fields.val = [] | _ => True
theorem rows_step [moulin_majority.Ext] {p p' : reshare.Reshare} {l r} (e : reshare.Reshare.rows p l = ok (r, p')) : MoveStep p r p' := by
  unfold reshare.Reshare.rows at e
  simp only [secret_new, close_eq, bind_tc_ok] at e
  replace e := of_bind e; obtain ⟨r₁, -, e⟩ := e
  cases r₁ <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
  replace e := of_bind e; obtain ⟨r₂, -, e⟩ := e
  cases r₂ <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
  iterate 10 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨_, c⟩, e₃, e⟩ := e
  have a := (After.refl _).send e₃
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  split at e
  · replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    cases Result.ok_injective e; exact ⟨a, rfl, rfl⟩
  · cases Result.ok_injective e; exact ⟨a, rfl, trivial⟩
theorem stored_step [moulin_majority.Ext] {p p' : reshare.Reshare} {l r} (e : reshare.Reshare.store p l = ok (r, p')) : MoveStep p r p' := by
  unfold reshare.Reshare.store at e
  simp only [secret_deref, secret_new, bind_tc_ok] at e
  replace e := of_bind e; obtain ⟨r₁, -, e⟩ := e
  cases r₁ <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
  replace e := of_bind e; obtain ⟨r₂, -, e⟩ := e
  cases r₂ <;> simp only [go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
  replace e := of_bind e; obtain ⟨b, -, e⟩ := e
  cases b <;> simp only [req_true, req_false, go_on, go_off, go_back, bind_tc_ok] at e
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
  iterate 15 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨_, c⟩, e₃, e⟩ := e
  cases Result.ok_injective e; exact ⟨(After.refl _).send e₃, rfl, trivial⟩
theorem move_round {p p' : reshare.Reshare} {y r} (e : reshare.Reshare.step (X := T.ext) p y = ok (r, p')) :
    ∃ q c₁, Lands T p.task p.ch y q c₁ ∧ match q with
      | .Err a => r = .Err a ∧ p' = { p with ch := c₁ } | .Ok _ => MoveStep { p with ch := c₁ } r p' := by
  letI := T.ext
  unfold reshare.Reshare.step at e
  replace e := of_bind e; obtain ⟨⟨q, p₁⟩, e₁, e⟩ := e
  obtain ⟨l, h⟩ := move_land T e₁
  refine ⟨q, p₁.ch, l, ?_⟩
  rw [← h]
  clear h l e₁
  cases q <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  have sent {m q v c} (h : Held p₁ q) (e : q.ch.send m = ok (v, c)) : MoveStep p₁ (.Ok (.Send v)) { q with ch := c } := ⟨h.1.after.1.send e, h.2, trivial⟩
  dsimp only
  split at e
  · next two =>
    replace e := of_bind e; obtain ⟨⟨r₁, p₂⟩, e₂, e⟩ := e
    obtain ⟨k, t⟩ := deal_rekeyed e₂
    cases r₁ <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
    · replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
      cases Result.ok_injective e; exact ⟨(k.after two).1.send e₃, t, trivial⟩
    · cases Result.ok_injective e; exact ⟨(k.after two).1, t, (k.after two).2⟩
  iterate 3
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₂, e⟩ := e
    replace e := of_bind e; obtain ⟨⟨_, _⟩, e₃, e⟩ := e
    cases Result.ok_injective e
    first | exact sent (dealt_held e₂) e₃ | exact sent (sum_held e₂) e₃ | exact sent (coin_held e₂) e₃
  · exact rows_step e
  · exact stored_step e
  · cases Result.ok_injective e; exact ⟨.refl _, rfl, rfl⟩
end
section
variable [X : moulin_majority.Ext]
/-- The layer's test closes the channel or sets its list. -/
theorem layer_of {y y' : sealed.party.Layer} {ch c : channel.Channel} {incoming r} (e : y.take ch incoming = ok (r, y', c)) :
    match r with | .Err _ => c.fields.val = [] | .Ok _ => c = { ch with tail := c.tail } := by
  unfold sealed.party.Layer.take at e
  split at e
  swap
  · cases Result.ok_injective e; rfl
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  replace e := of_bind e; obtain ⟨⟨r₁, c₁⟩, e₁, e⟩ := e
  have h : c₁ = { ch with tail := c₁.tail } := by
    clear e; have e := e₁
    unfold sealed.unwrap at e
    repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    all_goals cases Result.ok_injective e; rfl
  cases r₁ <;> simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, if_true, close_eq] at e <;>
    cases Result.ok_injective e
  · exact h
  · rfl
theorem key_shut {p : keygen.KeyGen} (h : Ended p.ch) (y) :
    (∀ seed, p.round y seed = ok (.Err .OutOfTurn, { p with ch := closed p.ch })) ∧ p.confirm y = ok (.Err .OutOfTurn) := by
  refine ⟨fun seed => ?_, ?_⟩
  · unfold keygen.KeyGen.round keygen.KeyGen.land
    simp only [uncurry_apply_pair, take_closed h, open_closed h, bind_tc_ok, ite_self, go_off, go_back]
  · unfold keygen.KeyGen.confirm
    cases decide (p.ch.round = 28#usize) <;> simp only [req_true, req_false, take_closed h, bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back]
theorem step_shut {p : reshare.Reshare} (h : Ended p.ch) (y) : p.step y = ok (.Err .OutOfTurn, { p with ch := closed p.ch }) := by
  unfold reshare.Reshare.step reshare.Reshare.land
  simp only [uncurry_apply_pair, take_closed h, open_closed h, bind_tc_ok, ite_self, go_off, go_back]
theorem move_shut {p : reshare.Reshare} (h : Ended p.ch) (y) :
    p.round y = ok (.Err .OutOfTurn, { p with ch := closed p.ch }) ∧ p.confirm y = ok (.Err .OutOfTurn) := by
  refine ⟨?_, ?_⟩
  · unfold reshare.Reshare.round
    simp only [step_shut h, reshare.leaves, uncurry_apply_pair, bind_tc_ok, Bool.false_eq_true, if_false]
  · unfold reshare.Reshare.confirm
    cases decide (p.ch.round = 7#usize) <;> simp only [req_true, req_false, take_closed h, bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back]
/-- The wrapper's round is a refusal of the layer, or the inner round on the cut reply. -/
theorem key_wrapped {s s' : sealed.party.KeyGen} {incoming r} (e : s.round incoming = ok (r, s')) : ∃ t y c, s.layer.take s.inner.ch incoming = ok (t, y, c) ∧
    match t with
    | .Err a => r = .Err a ∧ s'.inner = { s.inner with ch := c }
    | .Ok n => ∃ cut seed q, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } = ok cut ∧
      keygen.KeyGen.round { s.inner with ch := c } cut seed = ok (q, s'.inner) ∧ (∀ a, r = .Err a ↔ q = .Err a) ∧
      ∀ x m, r = .Ok (.Done x m) → ∃ m', q = .Ok (.Done x m') := by
  unfold sealed.party.KeyGen.round at e
  replace e := of_bind e; obtain ⟨⟨t, y, c⟩, e₁, e⟩ := e
  refine ⟨t, y, c, e₁, ?_⟩
  cases t <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok, secret_deref] at e
  swap
  · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  replace e := of_bind e; obtain ⟨cut, e₂, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨seed, _⟩, -, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨q, p⟩, e₃, e⟩ := e
  refine ⟨cut, seed, q, e₂, ?_⟩
  rcases q with (m | ⟨x, m⟩) | a <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
  on_goal 3 => cases Result.ok_injective e; exact ⟨e₃, fun _ => Iff.rfl, nofun⟩
  all_goals
    replace e := of_bind e; obtain ⟨_, -, e⟩ := e
    cases Result.ok_injective e
    exact ⟨e₃, fun _ => ⟨nofun, nofun⟩, fun _ _ u => by cases u <;> exact ⟨_, rfl⟩⟩
theorem move_wrapped {s s' : sealed.party.Reshare} {incoming r} (e : s.round incoming = ok (r, s')) : ∃ t y c, s.layer.take s.inner.ch incoming = ok (t, y, c) ∧
    match t with
    | .Err a => r = .Err a ∧ s'.inner = { s.inner with ch := c }
    | .Ok n => ∃ cut q p, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } = ok cut ∧
      reshare.Reshare.step { s.inner with ch := c } cut = ok (q, p) ∧ (∀ a, r = .Err a ↔ q = .Err a) ∧
      ((∀ m, r ≠ .Ok (.Done none m)) ∧ s'.inner = p ∨ ∃ m m' z, r = .Ok (.Done none m) ∧ q = .Ok (.Done none m') ∧ s' = left p z) := by
  unfold sealed.party.Reshare.round at e
  replace e := of_bind e; obtain ⟨⟨t, y, c⟩, e₁, e⟩ := e
  refine ⟨t, y, c, e₁, ?_⟩
  cases t <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
  swap
  · cases Result.ok_injective e; exact ⟨rfl, rfl⟩
  replace e := of_bind e; obtain ⟨cut, e₂, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨q, p⟩, e₃, e⟩ := e
  refine ⟨cut, q, p, e₂, e₃, ?_⟩
  rcases q with (m | ⟨_ | x, m⟩) | a <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok, empty_eq] at e
  on_goal 4 => cases Result.ok_injective e; exact ⟨fun _ => Iff.rfl, .inl ⟨nofun, rfl⟩⟩
  all_goals
    replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e
    cases Result.ok_injective e
    exact ⟨fun _ => ⟨nofun, nofun⟩, by first | exact .inr ⟨_, _, _, rfl, rfl, rfl⟩ | exact .inl ⟨nofun, rfl⟩⟩
end
/-- A reply that passes gives the inner call its cut and the list. -/
theorem passed (L : LayerClaim R i keys hedge) {ch olds news y due} {incoming : Slice U8} {inner list t y' c} (S : Seated R ch olds news i keys)
    (hl : R.listed = olds ++ news) (W : Waits y due) (T : Tested R i keys hedge due (bytes incoming.val) (.inr (inner, list))) (e : y.take (X := R.X.ext) ch incoming = ok (t, y', c)) :
    ∃ n, t = .Ok n ∧ c = { ch with tail := c.tail } ∧ bytes c.tail.val = list ∧ c.tail.val ≠ [] ∧
      ∀ cut, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) incoming { «end» := n } = ok cut → bytes cut.val = inner := by
  obtain ⟨-, n, tail, rfl, hn, rfl, ht⟩ := of_spec (L.take ch olds news y due incoming _ S hl W T) e
  have pre : inner <+: bytes incoming.val ∧ list ≠ [] := by
    generalize u : (Sum.inr (inner, list) : Abort ⊕ _) = o at T
    cases T with
    | short => cases u
    | long w =>
      split_ifs at u
      cases u
      refine ⟨⟨_, by rw [w.whole, List.append_assoc]⟩, fun z => ?_⟩
      have := congrArg List.length z; have := (List.getElem?_eq_some_iff.1 S.me).1
      simp only [flat_length, hl, List.length_nil] at *; omega
  refine ⟨n, rfl, rfl, ht, fun z => pre.2 (by rw [← ht, z]; rfl), fun cut u => ?_⟩
  have le := pre.1.length_le
  rw [(of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ incoming (by simpa [hn] using le)) u).1, List.slice_zero_j, bytes_take, hn]
  exact (List.prefix_iff_eq_take.1 pre.1).symm
theorem Seated.moved {ch c : channel.Channel} {olds news} (S : Seated R ch olds news i keys) (g : c.group = ch.group) (m : c.me = ch.me)
    (k : c.pair_keys = ch.pair_keys) : Seated R c olds news i keys := ⟨S.rising, S.few, g ▸ S.old, g ▸ S.new, S.number, m ▸ S.me, k ▸ S.keys⟩
theorem inner_keys_claim (hw : System.Platform.numBits = 64) (L : LayerClaim R i keys hedge) : InnerKeysClaim R i keys hedge where
  keyMoves s s' olds news due incoming inner list z S hl W T e := by
    obtain ⟨t, y, c₁, e₁, h⟩ := key_wrapped (X := R.X.ext) e
    obtain ⟨n, rfl, u, ht, ne, cuts⟩ := passed L S hl W T e₁
    obtain ⟨cut, seed, q, e₂, e₃, err, done⟩ := h
    obtain ⟨r, c₂, l, k⟩ := key_round (p := { s.inner with ch := c₁ }) e₃
    cases r with
    | Err a => exact absurd ((err a).2 k.1) nofun
    | Ok d =>
      obtain ⟨m, g, me, pk⟩ := l.moves hw k.1 ne
      rw [cuts _ e₂, ht, u] at m
      refine ⟨m, k.2.1, fun r => S.moved (g.trans (by rw [u])) (me.trans (by rw [u])) ((pk (by rwa [u])).trans (by rw [u])), fun x m' a => ?_⟩
      obtain ⟨_, rfl⟩ := done x m' (by rw [a])
      exact k.2.2
  keyEnds s s' incoming a e := by
    obtain ⟨t, y, c₁, e₁, h⟩ := key_wrapped (X := R.X.ext) e
    cases t with
    | Err b => rw [h.2]; exact layer_of (X := R.X.ext) e₁
    | Ok n =>
      obtain ⟨cut, seed, q, -, e₃, err, -⟩ := h
      obtain rfl := (err a).1 rfl
      obtain ⟨r, c₂, l, k⟩ := key_round (p := { s.inner with ch := c₁ }) e₃
      cases r with
      | Err b => rw [k.2]; exact l.shut hw
      | Ok d => rw [Ended, show s'.inner.ch.fields = _ from k.2.2]; exact l.shut hw
  keyStays s incoming h := by
    letI := R.X.ext
    refine ⟨fun r s' e => ?_, fun r e => ?_, key_shut h incoming⟩
    · obtain ⟨t, y, c₁, e₁, k⟩ := key_wrapped e
      cases t with
      | Err b => exact ⟨b, k.1⟩
      | Ok n =>
        obtain ⟨cut, seed, q, -, e₃, err, -⟩ := k
        rw [(key_shut (p := { s.inner with ch := c₁ }) (by rw [layer_of e₁]; exact h) cut).1] at e₃
        exact ⟨_, (err _).2 (congrArg (·.1) (Result.ok_injective e₃)).symm⟩
    · unfold sealed.party.KeyGen.confirm at e
      replace e := of_bind e; obtain ⟨⟨t, y, c₁⟩, e₁, e⟩ := e
      cases t <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
      · replace e := of_bind e; obtain ⟨cut, -, e⟩ := e
        rw [(key_shut (p := { s.inner with ch := c₁ }) (by rw [layer_of e₁]; exact h) cut).2] at e
        exact ⟨_, (Result.ok_injective e).symm⟩
      · exact ⟨_, (Result.ok_injective e).symm⟩
  moveMoves s s' olds news due incoming inner list z S hl W T e := by
    obtain ⟨t, y, c₁, e₁, h⟩ := move_wrapped (X := R.X.ext) e
    obtain ⟨n, rfl, u, ht, ne, cuts⟩ := passed L S hl W T e₁
    obtain ⟨cut, q, p, e₂, e₃, err, done⟩ := h
    obtain ⟨r, c₂, l, k⟩ := move_round e₃
    cases r with
    | Err a => exact absurd ((err a).2 k.1) nofun
    | Ok d =>
      obtain ⟨m, g, me, pk⟩ := l.moves hw k.1 ne
      rw [cuts _ e₂, ht, u] at m
      obtain ⟨no, rfl⟩ | ⟨_, _, _, a, rfl, rfl⟩ := done
      · exact ⟨m, k.2.1, fun r _ => S.moved (g.trans (by rw [u])) (me.trans (by rw [u])) ((pk (by rwa [u])).trans (by rw [u])), fun m' a => absurd (by rw [a]) (no m')⟩
      · cases a; exact ⟨m, k.2.1, fun _ no => absurd rfl (no _), fun _ _ => ⟨k.2.2, rfl⟩⟩
  moveEnds s s' incoming a e := by
    obtain ⟨t, y, c₁, e₁, h⟩ := move_wrapped (X := R.X.ext) e
    cases t with
    | Err b => rw [h.2]; exact layer_of (X := R.X.ext) e₁
    | Ok n =>
      obtain ⟨cut, q, p, -, e₃, err, ⟨-, rfl⟩ | ⟨_, _, _, u, -⟩⟩ := h
      swap; · cases u
      obtain rfl := (err a).1 rfl
      obtain ⟨r, c₂, l, k⟩ := move_round e₃
      cases r with
      | Err b => rw [k.2]; exact l.shut hw
      | Ok d => rw [Ended, show s'.inner.ch.fields = _ from k.2.2]; exact l.shut hw
  moveStays s incoming h := by
    letI := R.X.ext
    refine ⟨fun r s' e => ?_, fun r e => ?_, move_shut h incoming⟩
    · obtain ⟨t, y, c₁, e₁, k⟩ := move_wrapped e
      cases t with
      | Err b => exact ⟨b, k.1⟩
      | Ok n =>
        obtain ⟨cut, q, p, -, e₃, err, -⟩ := k
        rw [step_shut (p := { s.inner with ch := c₁ }) (by rw [layer_of e₁]; exact h) cut] at e₃
        exact ⟨_, (err _).2 (congrArg (·.1) (Result.ok_injective e₃)).symm⟩
    · unfold sealed.party.Reshare.confirm at e
      replace e := of_bind e; obtain ⟨⟨t, y, c₁⟩, e₁, e⟩ := e
      cases t <;> simp only [uncurry_apply_pair, go_on, go_off, go_back, bind_tc_ok] at e
      · replace e := of_bind e; obtain ⟨cut, -, e⟩ := e
        rw [(move_shut (p := { s.inner with ch := c₁ }) (by rw [layer_of e₁]; exact h) cut).2] at e
        exact ⟨_, (Result.ok_injective e).symm⟩
      · exact ⟨_, (Result.ok_injective e).symm⟩
end Refine.MoulinSealed
