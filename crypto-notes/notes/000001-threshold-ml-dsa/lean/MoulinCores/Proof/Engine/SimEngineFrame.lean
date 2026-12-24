import MoulinCores.Proof.Engine.Relation

/-! # Moves of the functionality that leave the signers, the desk and the vault as they are -/
noncomputable section
namespace MoulinCores.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

/-- The record changes in named values, stage or first pass alone. -/
structure Keep (B B₁ : (F.setting C C').Record) : Prop where
  (x : B₁.x = B.x) (req : B₁.req = B.req) (car : B₁.car = B.car) (priv : B₁.priv = B.priv) (given : B₁.given = B.given)
  (terms : B₁.terms = B.terms) (done : B.first.isSome → B₁ = B)
  inputs : 1 ≤ B.stage → ∀ c i, B₁.named (.input c i) = B.named (.input c i)
theorem Keep.refl (B : (F.setting C C').Record) : Keep B B := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩
theorem Keep.joined {B B₁ : (F.setting C C').Record} (k : Keep B B₁) : B₁.Joined ↔ B.Joined := by unfold Record.Joined; rw [k.req, k.priv]
theorem Keep.born {B B₁ : (F.setting C C').Record} (k : Keep B B₁) {o} : Born B₁ o ↔ Born B o := by unfold Born Unsent; rw [k.joined, k.given]

/-- A quiet move. -/
structure Move (f f₁ : (F.setting C C').Func) : Prop where
  (store : f₁.store = f.store) (count : f₁.count = f.count) (salt : f₁.salt = f.salt)
  records : ∀ rid, Option.Rel Keep (f.records rid) (f₁.records rid)
  streams : ∀ rid B, f.records rid = some B → ∀ {P}, f₁.streams P rid = f.streams P rid
  idle : ∀ j m, f₁.stand j m = .idle ↔ f.stand j m = .idle
  back : ∀ j m rid, RunsOn f₁ j m rid → RunsOn f j m rid
  forth : ∀ j m rid, f.stand j m = .over ∨ RunsOn f j m rid → f₁.stand j m = .over ∨ RunsOn f₁ j m rid
  passed : ∀ j m out, f.stand j m = .passed out → f₁.stand j m = .passed out

variable {f f₁ : (F.setting C C').Func} {s : F.Home C C'} {name : ℕ → Option F.Dg}
theorem Move.up (M : Move f f₁) {rid B} (h : f.records rid = some B) : ∃ B₁, f₁.records rid = some B₁ ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f₁.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem Move.down (M : Move f f₁) {rid B₁} (h : f₁.records rid = some B₁) : ∃ B, f.records rid = some B ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem Move.upAt (M : Move f f₁) {n o rid B} (h : At s f name n o rid B) : ∃ B₁, At s f₁ name n o rid B₁ ∧ Keep B B₁ :=
  let ⟨B₁, e, k⟩ := M.up h.2.2.1; ⟨B₁, ⟨h.1, h.2.1, e, k.x.trans h.2.2.2⟩, k⟩
theorem Move.downAt (M : Move f f₁) {n o rid B₁} (h : At s f₁ name n o rid B₁) : ∃ B, At s f name n o rid B ∧ Keep B B₁ :=
  let ⟨D, e, k⟩ := M.down h.2.2.1; ⟨D, ⟨h.1, h.2.1, e, k.x.symm.trans h.2.2.2⟩, k⟩
theorem Move.fixedAt (M : Move f f₁) {n o rid B} (h : At s f name n o rid B) (d : B.first.isSome) : At s f₁ name n o rid B :=
  let ⟨_, a, k⟩ := M.upAt h; k.done d ▸ a

theorem at_unique {n o rid B o' rid' B'} (a : At s f name n o rid B) (b : At s f name n o' rid' B') : o = o' ∧ rid = rid' ∧ B = B' := by
  obtain rfl := Option.some.inj (a.2.1.symm.trans b.2.1)
  exact ⟨Option.some.inj (a.1.symm.trans b.1), rfl, Option.some.inj (a.2.2.1.symm.trans b.2.2.1)⟩
/-- A batch that a signer has passed has its first pass. -/
theorem first_of_passed (h : Names N s f name) {n o rid B j} (a : At s f name n o rid B) (hj : s.desk.book.status j n = .passed) :
    B.first.isSome := by
  obtain ⟨out, e⟩ := Option.isSome_iff_exists.1 ((h.results j n).1.2 hj)
  obtain ⟨-, m, r, st⟩ := (h.results j n).2 out e
  obtain ⟨-, -, o', rid', B', a', -, z | z | ⟨_, z⟩ | ⟨_, B'', y, -, u, v⟩⟩ := h.runs.1 j m n r
  · cases st.symm.trans z
  · cases st.symm.trans z
  · cases st.symm.trans z
  obtain ⟨-, rfl, rfl⟩ := at_unique a a'
  obtain rfl := Option.some.inj (a.2.2.1.symm.trans u)
  simp [v]

theorem Move.names (M : Move f f₁) (h : Names N s f name) : Names N s f₁ name where
  key := by rw [M.store, M.count, M.salt]; exact h.key
  plain := h.plain
  orders := h.orders
  salts := by rw [M.count]; exact h.salts
  named n o e := let ⟨rid, _, a⟩ := h.named n o e; let ⟨B₁, a₁, _⟩ := M.upAt a; ⟨rid, B₁, a₁⟩
  request := h.request
  unlisted rid B₁ o e x u j hj := by
    obtain ⟨B, e', k⟩ := M.down e
    rw [k.priv]; exact h.unlisted rid B o e' (k.x.symm.trans x) u j hj
  status := ⟨fun n o rid B₁ a j => by
    obtain ⟨B, a', k⟩ := M.downAt a
    rw [k.priv]; exact h.status.1 n o rid B a' j, h.status.2⟩
  runs := ⟨fun j m n e => by
    obtain ⟨u, v, o, rid, B, a, hj, z⟩ := h.runs.1 j m n e
    obtain ⟨B₁, a₁, -⟩ := M.upAt a
    exact ⟨M.count ▸ u, fun c => v ((M.idle j m).1 c), o, rid, B₁, a₁, hj, M.forth j m rid z⟩,
    fun j m n o rid B₁ a hj r => let ⟨D, a', _⟩ := M.downAt a; h.runs.2 j m n o rid D a' hj (M.back j m rid r)⟩
  batch g n e := let ⟨o, rid, D, y, a, u, v⟩ := h.batch g n e; ⟨o, rid, D, y, M.fixedAt a (by simp [u]), u, v⟩
  results j n := ⟨(h.results j n).1, fun out e => let ⟨u, m, v, z⟩ := (h.results j n).2 out e; ⟨u, m, v, M.passed j m out z⟩⟩
  held := h.held
  carried := h.carried
  phase := h.phase
  rounded := h.rounded
  tries := h.tries

variable {W : Desk F.rings}
theorem rounded_first (h : Names N s f name) (d : Desks s f name W) {n o rid B} {a : ℕ} (A : At s f name n o rid B)
    (r : (n, a) ∈ W.book.rounded) : B.first.isSome := by
  rw [d.book] at r
  obtain ⟨-, j, hj⟩ := (h.rounded (n, a)).1 r
  exact first_of_passed h A hj
theorem Move.exists_at (M : Move f f₁) {n} {P : F.Order → (F.setting C C').Record → Prop} (hP : ∀ o B B₁, Keep B B₁ → (P o B₁ ↔ P o B)) :
    (∃ o rid B, At s f₁ name n o rid B ∧ P o B) ↔ ∃ o rid B, At s f name n o rid B ∧ P o B :=
  ⟨fun ⟨o, rid, _, a, u⟩ => let ⟨D, a', k⟩ := M.downAt a; ⟨o, rid, D, a', (hP o _ _ k).1 u⟩,
    fun ⟨o, rid, _, a, u⟩ => let ⟨D, a', k⟩ := M.upAt a; ⟨o, rid, D, a', (hP o _ _ k).2 u⟩⟩
theorem Move.desks (M : Move f f₁) (h : Names N s f name) (d : Desks s f name W) : Desks s f₁ name W where
  book := d.book
  marks := d.marks
  tested := d.tested
  made y := (d.made y).trans ⟨fun ⟨o, rid, _, r, a, u, v⟩ => let ⟨D, a', k⟩ := M.upAt a; ⟨o, rid, D, r, a', k.born.2 u, v⟩,
    fun ⟨o, rid, _, r, a, u, v⟩ => let ⟨D, a', k⟩ := M.downAt a; ⟨o, rid, D, r, a', k.born.1 u, v⟩⟩
  started a := (d.started a).trans (M.exists_at fun o B B₁ k => by rw [k.born]).symm
  entered a j := (d.entered a j).trans (M.exists_at fun o B B₁ k => by rw [k.given]).symm
  tries := d.tries
  key := d.key
  passed n := ⟨(d.passed n).1, fun o rid B₁ g y j a u v => by
    obtain ⟨B, a', k⟩ := M.downAt a
    obtain rfl := k.done (first_of_passed h a' v)
    exact (d.passed n).2 o rid _ g y j a' u v⟩
  lead n o rid B₁ a A r := by
    obtain ⟨B, a', k⟩ := M.downAt A
    obtain rfl := k.done (rounded_first h d a' r)
    exact d.lead n o rid _ a a' r

theorem Move.secrets {s₁ T key V y} (M : Move f f₁) (S : Sound X s₁ f T) (h : Names N s f name) (d : Desks s f name W)
    (z : Secrets key s f name W V y) : Secrets key s f₁ name W V y where
  nonces n o rid B₁ a A b u := by
    obtain ⟨B, a', k⟩ := M.downAt A
    rw [M.streams rid B a'.2.2.1, k.req]; exact z.nonces n o rid B a a' (k.born.1 b) u
  kits n o rid B₁ a A b u := by
    obtain ⟨B, a', k⟩ := M.downAt A
    rw [M.streams rid B a'.2.2.1, k.req]; exact z.kits n o rid B a a' (k.born.1 b) u
  cores n o rid B₁ a b A bo u := by
    obtain ⟨B, a', k⟩ := M.downAt A
    rw [M.streams rid B a'.2.2.1, k.req]
    exact z.cores n o rid B a b a' (k.born.1 bo) u
  carried rid B₁ o a b w e x u v v' := by
    obtain ⟨B, e', k⟩ := M.down e
    obtain ⟨n', o', rid', B', y', ω, A, h1, h2⟩ := z.carried rid B o a b w e' (k.x.symm.trans x) u v v'
    exact ⟨n', o', rid', B', y', ω, M.fixedAt A (by simp [h1]), h1, by rwa [k.car, M.streams rid' B' A.2.2.1]⟩
  tries n o rid B₁ r a A b u v := by
    obtain ⟨B, a', k⟩ := M.downAt A
    rw [M.streams rid B a'.2.2.1, k.req, k.priv, k.terms]; exact z.tries n o rid B r a a' (k.born.1 b) u v
  noise := z.noise
  rounded n o rid B₁ a x i A r := by
    obtain ⟨B, a', k⟩ := M.downAt A
    obtain rfl := k.done (rounded_first h d a' r)
    rw [M.streams rid _ a'.2.2.1]; exact z.rounded n o rid _ a x i a' r

/-- The whole relation after a quiet move on both sides. -/
theorem rel_move {key : Key} {c : F.Copy C C'} {w T T' g₁} (R : Rel N X key ((s, f), T) ((c, w), T')) (M : Move f f₁)
    (S : Sound X key.2.1 f₁ T) (S' : Sound X 0 g₁ T) (t : Twin key.2.1 f₁ g₁) : Rel N X key ((s, f₁), T) (({ c with func := g₁ }, w), T') :=
  ⟨R.tables, R.front, R.pub, S, S', t, M.names R.names, M.desks R.names R.desks, M.secrets R.sound R.names R.desks R.secrets⟩

end MoulinCores.Run.Over.Quiet
