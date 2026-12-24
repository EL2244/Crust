import Gyre.Keyed.Proof.TypedRel
import Gyre.Engine.Proof.Safe
/-! # The relation lasts while the record grows, and shared routines give equal values -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}
  {c c' : Core p π} {ap ap' : Approvals p} {c₀ : Option (Record p π)}

theorem Logged.mono {x e} (h : Logged r x e) (L : Later r r') : Logged r' x e := h.imp fun _ q => L.log _ q
/-- Two logged inputs with one digest are equal. -/
theorem Logged.eq {x x' e} (W : Wf mat Γ H E r.1 r.2) (h : Logged r x e) (h' : Logged r x' e) : x = x' := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'
  exact In.hash.inj (W.apart _ _ _ _ _ h h')
theorem Signed.mono {c₁ l l' i m} (h : Signed g z enc₀ c₀ ap r l i m) (L : Later r r') (hl : ∀ y ∈ l, y ∈ l') (ha : ∀ y ∈ ap, y ∈ ap')
    (hc : ∀ c ∈ c₀, c ∈ c₁) : Signed g z enc₀ c₁ ap' r' l' i m := by
  obtain ⟨u, e⟩ := m
  have G := L.grows
  cases u with
  | link => exact h.imp fun _ q => q.mono L
  | hello => obtain ⟨a, v, k, n, j, h₁, h₂, h₃, h₄⟩ := h; exact ⟨a, v, k, n, j, h₁.mono L, G.get _ _ h₂, G.task h₃, hl _ h₄⟩
  | header => obtain ⟨a, k, b, w, h₁, h₂, h₃, h₄, h₅⟩ := h; exact ⟨a, k, b, w, h₁.mono L, G.batch h₂, G.wires h₃, h₄, hl _ h₅⟩
  | objection => obtain ⟨c, q, j, hj, h₁, h₂⟩ := h; exact ⟨c, hc _ q, j, hj, h₁.mono L, hl _ h₂⟩
  | statement => obtain ⟨b, y, h₁, h₂⟩ := h; exact ⟨b, y, G.get _ _ h₁, hl _ h₂⟩
  | approval => obtain ⟨k, m, a, b, h₁, h₂, h₃⟩ := h; exact ⟨k, m, a, b, h₁.imp fun _ q => q.mono L, G.get _ _ h₂, ha _ h₃⟩
  | certificate => trivial
theorem Books.grow {b'} (B : Books g z enc enc₀ c₀ ap r b b' b₀) (L : Later r r') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Books g z enc enc₀ c₀ ap' r' b b' b₀ :=
  ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono L (fun _ h => h) ha fun _ h => h⟩⟩
/-- One more digest is signed, and the log below may have grown. -/
theorem Books.sign {b' l₀} (B : Books g z enc enc₀ c₀ ap r b b' b₀) {i m} (hl : ∀ y ∈ b₀.signed, y ∈ l₀) (h : Signed g z enc₀ c₀ ap r l₀ i m) :
    Books g z enc enc₀ c₀ ap r { b with signed := (i, enc m) :: b.signed } { b' with signed := (i, enc m) :: b'.signed }
      { b₀ with signed := l₀ } :=
  ⟨B.1, by show _ :: _ = _ :: _; rw [B.2], B.3, B.4, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨m, rfl, h⟩
    · exact (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono (.refl _) hl (fun _ h => h) fun _ h => h⟩⟩
theorem Books.honest {b'} (B : Books g z enc enc₀ c₀ ap r b b' b₀) (inj : Function.Injective enc) {i m σ} (hi : i ∉ p.C)
    (h : peek z b (.verify i (enc m) σ)) : Signed g z enc₀ c₀ ap r b₀.signed i m := by
  simp only [peek, hi, if_false] at h
  obtain ⟨m', e, k⟩ := B.texts _ h.2
  exact inj e ▸ k
theorem Books.passes {b'} (B : Books g z enc enc₀ c₀ ap r b b' b₀) {i m σ m₀} (h : peek z b (.verify i m σ))
    (k : i ∉ p.C → (i, m₀) ∈ b₀.signed) : peek (lower z) b₀ (.verify i m₀ ()) := by
  simp only [peek] at h ⊢
  split_ifs at h ⊢ with hi
  · obtain ⟨a, ha, -⟩ := h
    exact ⟨((), a.2), by rw [B.below, Option.mem_def.1 ha]; rfl, trivial⟩
  · exact ⟨trivial, k hi⟩
theorem Backed.mono {x : Proc p π} {m} (h : Backed ap x m) (ha : ∀ y ∈ ap, y ∈ ap') : Backed ap' x m := fun k =>
  (h k).imp (ha _) fun q => q.trans (Nat.add_le_add_left (card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ha _ hj) _)
theorem Means.mono {j j₀} (h : Means c j j₀) (G : Grows c c') : Means c' j j₀ := by
  cases j; exacts [h, h.imp fun _ q => ⟨G.label q.1, q.2⟩]
theorem Joined.mono {x y f B a} (J : Joined g ap c x y f B a) (G : Grows c c') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Joined g ap' c' x y f B a :=
  ⟨G.listing J.listing, J.job, J.members, J.listed, by obtain ⟨h, w, w₀, a, b, e, k⟩ := J.own; exact ⟨h, w, w₀, a, b, G.wires e, k⟩,
    J.seen.imp id fun ⟨V, W, a, b, e, k₁, k₂, k₃, k₄⟩ => ⟨V, W, a, b, G.script e, k₁, k₂, k₃, fun W m q => (k₄ W m q).mono ha⟩,
    J.said.imp fun _ _ h => ⟨G.get _ _ h.1, fun W m q => (h.2 W m q).mono ha⟩⟩
theorem Joined.batch {x y f B a} (J : Joined g ap c x y f B a) : c.batch B.sid = some a := listing_batch J.listing
theorem Twins.mono {n x y f} (T : Twins g ap r n x y f) (L : Later r r') (ha : ∀ y ∈ ap, y ∈ ap' := by exact fun _ h => h) :
    Twins g ap' r' n x y f :=
  ⟨T.1, T.2, ⟨T.job.1.mono L.grows, L.grows.task T.job.2⟩, fun a w B e => ⟨(T.key a w B e).1, (T.key a w B e).2.1, L.grows.get _ _ (T.key a w B e).2.2⟩,
    L.grows.get _ _ T.nonce, T.face, T.same, T.objected, fun e he => (T.approved e he).imp fun _ q => ⟨q.1.mono L, ha _ q.2⟩, T.idle,
    fun B h => (T.joined B h).imp fun _ J => J.mono L.grows ha⟩
theorem seen_ev {o} {k : Code p π α} (h : Calm o k) {r n i j e} (hn : In.nonce n i j e ∈ (ev mat Γ H E g z b k r).2.1.seen) :
    In.nonce n i j e ∈ r.1.seen := by
  induction k generalizing r with
  | ret a => exact hn
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ (h.2 _) hn
    · exact seen_next h.1 (ih _ (h.2 _) hn)
theorem Rel.grow (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (L : Later r r') (good : Good mat Γ H E g r')
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n < s.procs.length) :
    Rel mat Γ H E g z enc enc₀ s (b, r') { d with core := r'.1 } t b₀ :=
  ⟨rfl, good, h.books.grow L, h.length, fun n x hx => by
    obtain ⟨y, f, a, e, T, q⟩ := h.procs n x hx; exact ⟨y, f, a, e, T.mono L, q⟩, hn, h.disk.imp fun _ _ k => ⟨k.1, L.grows.label k.2.1, k.2.2⟩,
    h.first.imp fun _ _ k => ⟨k.1.mono L.grows, L.grows.batch k.2.1, L.grows.script k.2.2.1, k.2.2.2⟩, h.desk, h.sound⟩
/-- Calm code keeps the relation. -/
theorem Rel.ev (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {o} {k : Code p π α} (hk : Calm o k)
    (nb : ¬ (ev mat Γ H E g z b k r).2.2.bad) :
    Rel mat Γ H E g z enc enc₀ s (b, (ev mat Γ H E g z b k r).2) { d with core := (ev mat Γ H E g z b k r).2.1 } t b₀ :=
  h.grow (ev_good b F.keeps F.ok k).1 ((ev_good b F.keeps F.ok k).2 h.good nb) fun _ _ _ _ e => h.asked _ _ _ _ (seen_ev hk e)
theorem Rel.rebook (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {a a' a₀} (B : Books g z enc enc₀ s.record s.approved r a a' a₀) :
    Rel mat Γ H E g z enc enc₀ s (a, r) { d with book := a' } t a₀ :=
  ⟨h.core, h.good, B, h.length, h.procs, h.asked, h.disk, h.first, h.desk, h.sound⟩
/-- One process changes on both sides. -/
theorem Rel.set (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (T : Twins g s.approved r n x y f) (q : shareOf t y = some x.s1) :
    Rel mat Γ H E g z enc enc₀ { s with procs := s.procs.set n x } (b, r) { d with faces := d.faces.set n f }
      { t with procs := t.procs.set n y } b₀ :=
  ⟨h.core, h.good, h.books, by simpa using h.length, fun k a ha => by
    by_cases e : n = k
    · subst e
      have hn : n < s.procs.length := by simpa using (List.getElem?_eq_some_iff.1 ha).1
      simp only [List.getElem?_set_self hn, Option.some.injEq] at ha
      exact ⟨y, f, List.getElem?_set_self (h.length.1 ▸ hn), List.getElem?_set_self (h.length.2 ▸ hn), ha ▸ T, ha ▸ q⟩
    · simp only [List.getElem?_set_ne e] at ha ⊢
      exact h.procs k a ha, by simpa using h.asked, h.disk, h.first, h.desk, ⟨h.sound.1.1, fun e => by simp [h.sound.1.2 e]⟩, fun c hc hs => h.sound.2 c hc (by simpa using hs)⟩
/-- One more approval. -/
theorem Rel.approve (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (a) :
    Rel mat Γ H E g z enc enc₀ { s with approved := a :: s.approved } (b, r) d t b₀ :=
  ⟨h.core, h.good, h.books.grow (.refl _) fun _ => List.mem_cons_of_mem _, h.length, fun n x hx => by
    obtain ⟨y, f, e₁, e₂, T, q⟩ := h.procs n x hx; exact ⟨y, f, e₁, e₂, T.mono (.refl _) fun _ => List.mem_cons_of_mem _, q⟩,
    h.asked, h.disk, h.first, h.desk, h.sound⟩
theorem Rel.same (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
theorem set_same {γ : Type} {l : List γ} {n a} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hn
theorem law2_status {n y} (hy : t.procs[n]? = some y) (d) : law2 Γ H E g z enc₀ (move (.status n)) d (t, b₀) =
    .pure (({ script := y.script, halted := y.halted, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) }, d), t, b₀) := by
  rw [law2_move]; simp only [Keyed.drive, Keyed.Move.proc, hy]; exact PMF.pure_map _ _

/-! ## Values of quiet inputs -/
section Values
variable {sid : Digest} {a : Below p π} (hb : c.batch sid = some a)
include hb
theorem val_mask (f K ct i l κ) : val g c (.mask f K ct sid i l κ) = g.1 (.mask f K ct a i l κ) := by simp [val, Core.route, hb]
theorem val_kappa (k i l) : val g c (.kappa k sid i l) = g.1 (.kappa k a i l) := by simp [val, Core.route, hb]
theorem val_stream (k i l) : val g c (.stream k sid i l) = g.1 (.stream k a i l) := by simp [val, Core.route, hb]
theorem val_half (k i l) : val g c (.half k sid i l) = g.1 (.half k a i l) := by simp [val, Core.route, hb]
theorem val_tagKey (k i l) : val g c (.tagKey k sid i l) = g.1 (.tagKey k a i l) := by simp [val, Core.route, hb]
theorem val_tag {y y₀} (hy : c.get y = some (.claim a y₀)) (k i l) : val g c (.tag k sid i l y) = g.1 (.tag k a i l y₀) := by
  simp [val, Core.route, hb, Core.claim, hy]
theorem val_pad {e W G} (he : c.get e = some (.group a W G)) (k i l n) : val g c (.pad k sid i l e n) = g.1 (.pad k a W G n i l) := by
  simp only [val, Core.route, hb, Option.bind_some]; rw [he]; simp
end Values
theorem val_coin {V a W} (hV : c.script V = some (a, W)) : val g c (.coin V) = g.1 (.coin a W) := by
  simp only [val, Core.route]; rw [script_get.1 hV]; rfl

/-! ## Calm routines -/
theorem calm_ask {o} {x : In p π} (h : ∀ n i j e, x ≠ .nonce n i j e := by intros; simp) : Calm o (ask x) := ⟨h, fun _ => trivial⟩
theorem calm_hash {o} (x : Node p π) : Calm o (hash x) := calm_ask
theorem calm_askR {o} (x : Keyed.In p π.bare) : Calm o (Keyed.ask x) := ⟨trivial, fun _ => trivial⟩
theorem calm_checked {o} (i u e σ) : Calm o (checked (p := p) (π := π) enc i u e σ) := by cases σ; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem calm_signedBy {o} (i u) (x : Node p π) (σ) : Calm o (signedBy enc i u x σ) := (calm_hash x).bind fun _ => calm_checked ..
theorem calm_signedByR {o} (i m σ) : Calm o (Keyed.signedBy enc₀ i m σ) := by cases σ; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem ev_checked (i u e σ) : ev mat Γ H E g z b (checked enc i u e σ) r = (∃ a ∈ σ, peek z b (.verify i (enc (u, e)) a), r) := by
  cases σ with
  | none => simp [checked]
  | some a => exact Prod.ext (propext ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩) rfl
theorem ev_signedBy (i u x σ) : ev mat Γ H E g z b (signedBy enc i u x σ) r =
    (∃ a ∈ σ, peek z b (.verify i (enc (u, g.2 (.hash x))) a), r.next mat Γ H E g (.hash x)) := by
  rw [signedBy, ev_bind, ev_hash, ev_checked]
theorem evR_signedBy (i m σ) : evR g z b₀ (Keyed.signedBy enc₀ i m σ) = (σ.isSome ∧ peek (lower z) b₀ (.verify i (enc₀ m) ())) := by
  cases σ with
  | none => simp [Keyed.signedBy]
  | some a => exact propext ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
theorem calm_two {o} {x : In p π} {f : x.Out → In p π} {k : (v : x.Out) → (f v).Out → α} (h : Open.ok x) (hf : ∀ v, Open.ok (f v)) :
    Calm o (do let v ← ask x; k v <$> ask (f v)) := ⟨h, fun v => ⟨hf v, fun _ => trivial⟩⟩
theorem calm_tagsOn {o} (x : Proc p π) (sid y) : Calm o (tagsOn x sid y) :=
  .each fun _ => .elim trivial fun _ => ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
theorem calm_tagsOnR {o} (x : Keyed.Proc p π.bare) (sid y) : Calm o (Keyed.tagsOn x sid y) :=
  .each fun _ => .elim trivial fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem ev_tag {sid a w w₀} (hb : r.1.batch sid = some a) (hw : r.1.get w = some (.claim a w₀)) (k i l) (φ : Key → α) :
    ev mat Γ H E g z b (do φ <$> ask (.tag (← ask (.tagKey k sid i l)) sid i l w)) r = (φ (g.1 (.tag (g.1 (.tagKey k a i l)) a i l w₀)), r) := by
  erw [ev_bind, ev_quiet, ev_map, ev_quiet, val_tagKey hb, val_tag hb hw]
theorem ev_tagsOn {n x y f sid a w w₀} (T : Twins g ap r n x y f) (hb : r.1.batch sid = some a) (hw : r.1.get w = some (.claim a w₀)) :
    ev mat Γ H E g z b (tagsOn x sid w) r = (evR g z b₀ (Keyed.tagsOn y a w₀), r) := by
  refine ev_each b fun l => ?_
  simp only [Keyed.tagsOn, evR_each, T.same.2.2.2.2.2.1]
  cases x.keys l
  · rfl
  · exact (ev_tag hb hw _ _ _ some).trans (T.party ▸ rfl)
theorem calm_valid {o} (x : Proc p π) (B y τ) : Calm o (valid enc x B y τ) := .map _ (.each fun i => by
  split; exacts [⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩, calm_checked .., trivial])
theorem calm_validR {o} (x : Keyed.Proc p π.bare) (sid y τ) : Calm o (Keyed.valid enc₀ x sid y τ) := .map _ (.each fun i => by
  split; exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, calm_signedByR .., trivial])
theorem calm_proofs {o} (y) (τ : Proofs p π) : Calm o (proofs enc y τ) := .each fun i => by
  split; exacts [trivial, .map _ (calm_checked ..), trivial]
/-- The proofs that the extractor passes on. -/
def passed (z : Seeds p.N π) (enc : Use × Digest → Bytes) (b : Book p.N π) (y : Party p → Digest) (τ : Proofs p π) :
    Proofs p π.bare := fun i => match τ i with
  | some (.inl a) => some (.inl a)
  | some (.inr σ) => if peek z b (.verify i (enc (.statement, y i)) σ) then some (.inr ()) else none
  | none => none
theorem ev_proofs (y) (τ : Proofs p π) : ev mat Γ H E g z b (proofs enc y τ) r = (passed z enc b y τ, r) :=
  ev_each b fun i => by unfold passed; rcases τ i with _ | _ | _ <;> simp [ev_checked]
theorem ev_valid (F : Fine Γ z z' enc enc₀) {b' n x y f B a w w₀} (Bk : Books g z enc enc₀ c₀ ap' r b b' b₀)
    (T : Twins g ap r n x y f) (J : Joined g ap r.1 x y f B a) (hw : ∀ i, r.1.get (w i) = some (.claim a (w₀ i))) (τ) :
    ev mat Γ H E g z b (valid enc x B w τ) r = (evR g z b₀ (Keyed.valid enc₀ y a w₀ (passed z enc b w τ)), r) := by
  simp only [valid, Keyed.valid, ev_map, evR_map, evR_each, J.listed]
  rw [ev_each' b fun i => ?_]
  · refine Prod.ext (filter_congr fun i _ => and_congr_right fun _ => ?_) rfl
    unfold passed
    dsimp only
    rcases τ i with _ | k | σ
    · rfl
    · dsimp only; erw [ev_tag J.batch (hw i)]; rw [← T.party, ← T.same.2.1]; rfl
    · simp only [ev_checked, Option.mem_def, Option.some.injEq, exists_eq_left']
      split_ifs with h
      · refine ⟨fun _ => ?_, fun _ => h⟩
        refine (evR_signedBy (g := g) i (.claim a (w₀ i)) (some ())).mpr ⟨rfl, Bk.passes h fun hi => ?_⟩
        obtain ⟨a', y₀, e₁, k⟩ := Bk.honest F.inj hi h
        rw [hw i] at e₁; cases e₁; exact k
      · exact ⟨h, False.elim⟩
  · rcases τ i with _ | k | σ
    · rfl
    · dsimp only; erw [ev_tag J.batch (hw i)]
    · simp only [ev_checked]
/-- A statement was made on one side exactly if its meaning was made on the other. -/
theorem said_iff {G x y f B a w w₀} (W : Wf mat Γ H E c G) (J : Joined g ap c x y f B a) (hw : c.get w = some (.claim a w₀)) :
    w ∈ x.said ↔ w₀ ∈ y.said := by
  have := J.said
  generalize x.said = l, y.said = l₀ at this
  induction this with
  | nil => simp
  | cons h _ ih =>
    simp only [List.mem_cons, ih]
    refine or_congr_left ⟨fun e => ?_, fun e => W.inj _ _ (.claim a w₀) trivial hw (e ▸ h.1)⟩
    rw [e, h.1] at hw; cases hw; rfl
theorem rows_eq {job : Job} {M : Hellos p π} {a : Below p π} (hj : Means c job a.1) (h : ∀ i, (a.2 i).isSome = (M i).isSome) :
    a.rows = rows job M := by
  obtain ⟨j₀, M₀⟩ := a
  unfold Keyed.Batch.rows rows rowsOf
  dsimp only at hj h ⊢
  rw [show #{i | (M₀ i).isSome} = #{i | (listed M i).isSome} by simp [listed, h]]
  cases job with
  | keygen => cases hj; rfl
  | sign d w B => obtain ⟨l, -, rfl⟩ := hj; rfl
theorem seeded_congr {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) (i) : seeded M i = seeded M' i := by simp only [seeded, h]
theorem roll_congr {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) : roll M = roll M' := by simp only [roll, h]
theorem values_congr {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) : values M = values M' := by
  funext i σ k; simp only [values, readers, roll_congr h, seeded_congr h]
theorem coefficients_congr {M M' : Members p} (h : ∀ i, (M i).isSome = (M' i).isSome) : coefficients M = coefficients M' := by
  funext i v; simp only [coefficients, values_congr h]
theorem Joined.some {x y f B a} (J : Joined g ap c x y f B a) (i) : (a.2 i).isSome = (Typed.listed B.M i).isSome := by
  rw [J.listed]; simp [Typed.listed]
/-- The program of a process is that of its twin. -/
theorem plan_eq {n x y f B a} (T : Twins g ap r n x y f) (J : Joined g ap r.1 x y f B a) (V : Seen p) :
    x.plan Γ H E B V = program Γ H E (Engine.size (y.job.task, a.2) V.D) x.s1 (tape V.D x.points) y.job.task := by
  have hr : Engine.size (y.job.task, a.2) V.D = rows x.job B.M * (#V.D - p.f) := by
    rw [← rows_eq (c := r.1) (a := a) (J.job ▸ T.job.1) J.listed, ← J.job]; rfl
  rw [Proc.plan, hr]
  have hj := T.job.1
  rcases hx : x.job with _ | ⟨name, w, B'⟩ <;> rw [hx] at hj
  · rw [show y.job = .keygen from hj]; rfl
  · obtain ⟨l, -, e⟩ := hj
    rw [(T.key _ _ _ e).1, (T.key _ _ _ e).2.1, e]; rfl
theorem place_eq {n x y f} (T : Twins g ap r n x y f) (q : shareOf t y = some x.s1) : Keyed.place Γ H E t y = place Γ H E x := by
  unfold Keyed.place place
  rcases hb : x.batch with _ | B
  · obtain ⟨-, -, a, e, -⟩ := T.idle hb; simp [a, e]
  obtain ⟨a, J⟩ := T.joined _ hb
  obtain ⟨sp, hm, -⟩ := J.members
  rcases J.seen with ⟨e, e'⟩ | ⟨V, W, e, e', -, hD, hr, -⟩
  · simp [e, e']
  simp only [e, e', hm, hD, hr, T.same.2.2.2.2.2.2.1, plan_eq T J]
  unfold shareOf at q
  rcases hj : y.job with _ | ⟨l, w, B'⟩ <;> simp only [hj] at q ⊢
  · rw [← Option.some.inj q]
  · rw [q]; rfl
/-- The extractor finds the lock and the number of the opening. -/
theorem shape_eq (F : Fine Γ z z' enc enc₀) {n x y f B a V W} (T : Twins g ap r n x y f) (J : Joined g ap r.1 x y f B a) (hb : x.batch = some B)
    (hV : x.seen = some V) (hD : W.D = V.D) (hr : W.rest = V.rest) :
    shape Γ H E a W = ((place Γ H E x).2, opens (x.plan Γ H E B V) V.rest) := by
  simp only [shape, place, hV, hb, plan_eq T J, hD, hr, J.job]
  exact Prod.ext (F.shaped ..).1.symm (F.shaped ..).2.symm
theorem store_keygen {x : Proc p π} {v note k o rho u s1} (h : (place Γ H E x).1 = .show v note k) (hs : k o = .store rho u s1) :
    x.job = .keygen := by
  unfold place at h
  split at h
  · rcases hj : x.job with _ | ⟨name, w, B⟩
    · rfl
    · rename_i V a _ _
      have : (x.plan Γ H E a V).Safe (fun _ => False) false := by
        unfold Proc.plan program Job.task; rw [hj]; dsimp only; split
        · exact safe_sign (S := Fq) ..
        · trivial
      have := this.run V.rest
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
/-- A move below of a process that has joined a batch. -/
theorem drive_joined {mv : Keyed.Move p π.bare} {y a sp} (hy : t.procs[mv.proc]? = some y) (hm : y.members = some (a, sp))
    (h₁ : ∀ i v e, mv ≠ .enrol i v e := by intros; simp) (h₂ : ∀ i j, mv ≠ .start i j := by intros; simp)
    (h₃ : ∀ n M e a o, mv ≠ .deal n M e a o := by intros; simp) (h₄ : ∀ n, mv ≠ .status n := by intros; simp) :
    Keyed.drive enc₀ Γ H E mv t = Keyed.step enc₀ Γ H E mv.proc y (y.job, a) sp mv t := by
  cases mv <;> first | exact absurd rfl (h₁ _ _ _) | exact absurd rfl (h₂ _ _) | exact absurd rfl (h₃ _ _ _ _ _) | exact absurd rfl (h₄ _) | simp only [Keyed.drive, hy, hm, Option.elim_some]
end Gyre.Keyed.Typed
