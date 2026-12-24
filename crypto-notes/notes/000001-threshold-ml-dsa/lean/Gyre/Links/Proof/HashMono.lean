import Gyre.Links.Proof.HashRel
import Gyre.Engine.Proof.Safe
/-! # The relation lasts while the record grows, and shared routines give equal values -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {c c' : Core p π}

theorem Signed.mono {l l' i m} (h : Signed g z enc₀ c l i m) (G : Grows c c') (hl : ∀ y ∈ l, y ∈ l') : Signed g z enc₀ c' l' i m := by
  cases m with
  | hello => obtain ⟨n, j, a, b, e⟩ := h; exact ⟨n, j, G.get _ _ a, G.job b, hl _ e⟩
  | head => obtain ⟨b, w, a, e, f, k⟩ := h; exact ⟨b, w, G.batch a, G.wires e, f, hl _ k⟩
  | objection => exact ⟨h.1, hl _ h.2⟩
  | claim => obtain ⟨b, y, a, e, k⟩ := h; exact ⟨b, y, G.batch a, G.claim e, hl _ k⟩
theorem Books.grow {b b' b₀} (B : Books g z enc enc₀ c b b' b₀) (G : Grows c c') : Books g z enc enc₀ c' b b' b₀ :=
  ⟨B.1, B.2, B.3, B.4, fun y hy => (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono G fun _ h => h⟩⟩
/-- One more text is signed on both sides. -/
theorem Books.sign {b b' b₀} (B : Books g z enc enc₀ c b b' b₀) {i m m₀} (h : Signed g z enc₀ c ((i, m₀) :: b₀.signed) i m) :
    Books g z enc enc₀ c { b with signed := (i, enc m) :: b.signed } { b' with signed := (i, enc m) :: b'.signed }
      { b₀ with signed := (i, m₀) :: b₀.signed } :=
  ⟨B.1, by show _ :: _ = _ :: _; rw [B.2], B.3, B.4, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨m, rfl, h⟩
    · exact (B.texts y hy).imp fun _ h => ⟨h.1, h.2.mono (.refl _) fun _ h => List.mem_cons_of_mem _ h⟩⟩
/-- A text that passes under an honest key was signed, and each text that passes has a counterpart that passes below. -/
theorem Books.honest {b b' b₀} (B : Books g z enc enc₀ c b b' b₀) (inj : Function.Injective enc) {i m s} (hi : i ∉ p.C)
    (h : peek z b (.verify i (enc m) s)) : Signed g z enc₀ c b₀.signed i m := by
  simp only [peek, hi, if_false] at h
  obtain ⟨m', e, k⟩ := B.texts _ h.2
  exact inj e ▸ k
theorem Books.passes {b b' b₀} (B : Books g z enc enc₀ c b b' b₀) {i m s m₀} (h : peek z b (.verify i m s))
    (k : i ∉ p.C → (i, m₀) ∈ b₀.signed) : peek (lower z) b₀ (.verify i m₀ ()) := by
  simp only [peek] at h ⊢
  split_ifs at h ⊢ with hi
  · obtain ⟨a, ha, -⟩ := h
    exact ⟨((), a.2), by rw [B.below, Option.mem_def.1 ha]; rfl, trivial⟩
  · exact ⟨trivial, k hi⟩
theorem Joined.mono {x y f sid M b} (J : Joined g c x y f sid M b) (G : Grows c c') : Joined g c' x y f sid M b :=
  ⟨G.batch J.batch, J.job, J.members, J.listed, by obtain ⟨h, w, a, b, e, k⟩ := J.own; exact ⟨h, w, a, b, G.wires e, k⟩,
    J.seen.imp id fun ⟨V, W, a, b, e, k⟩ => ⟨V, W, a, b, G.script e, k⟩, J.said.imp fun _ _ h => ⟨G.claim h.1, h.2⟩⟩
theorem Twins.mono {n x y f} (T : Twins g c n x y f) (G : Grows c c') : Twins g c' n x y f :=
  ⟨T.1, T.2, G.job T.job, G.get _ _ T.nonce, T.face, T.same, T.objected, T.idle, fun s M h => (T.joined s M h).imp fun _ J => J.mono G⟩
theorem seen_next {r : Rec p π} {x y : In p π} (h : y ∈ (r.next g x).1.seen) : y = x ∨ y ∈ r.1.seen := by
  simp only [Rec.next, Core.after] at h
  split at h
  · split_ifs at h
    · exact .inr (by rwa [(before_means _ _).2] at h)
    · exact (List.mem_cons.1 h).imp id fun h => by rwa [(before_means _ _).2] at h
  · exact .inr (by rwa [(before_means _ _).2] at h)
theorem seen_ev {o b} {k : Code p π α} (h : Calm o k) {r n i j e} (hn : In.nonce n i j e ∈ (ev g z b k r).2.1.seen) :
    In.nonce n i j e ∈ r.1.seen := by
  induction k generalizing r with
  | ret a => exact hn
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ (h.2 _) hn
    · exact (seen_next (ih _ (h.2 _) hn)).resolve_left fun e => h.1 _ _ _ _ e.symm
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}
theorem Rel.grow (h : Rel g z enc enc₀ s (b, r) d t b₀) (G : Grows r.1 r'.1) (good : Good g r')
    (hn : ∀ n i j e, In.nonce n i j e ∈ r'.1.seen → n < s.procs.length) : Rel g z enc enc₀ s (b, r') { d with core := r'.1 } t b₀ :=
  ⟨rfl, good, h.books.grow G, h.length, fun n x hx => by
    obtain ⟨y, f, a, e, T⟩ := h.procs n x hx; exact ⟨y, f, a, e, T.mono G⟩, h.holds, hn,
    h.disk.imp fun _ _ k => ⟨k.1, G.label k.2.1, k.2.2⟩, h.first.imp fun _ _ k => ⟨G.job k.1, G.batch k.2.1, G.script k.2.2.1, k.2.2.2⟩⟩
/-- Calm code keeps the relation. -/
theorem Rel.ev (hK : Keeps) (h : Rel g z enc enc₀ s (b, r) d t b₀) {o} {k : Code p π α} (hk : Calm o k) (nb : ¬ (ev g z b k r).2.2.bad) :
    Rel g z enc enc₀ s (b, (ev g z b k r).2) { d with core := (ev g z b k r).2.1 } t b₀ :=
  h.grow (ev_good b hK k).1 ((ev_good b hK k).2.2.2 h.good nb) fun _ _ _ _ e => h.asked _ _ _ _ (seen_ev hk e)
/-- Other books that are related. -/
theorem Rel.rebook (h : Rel g z enc enc₀ s (b, r) d t b₀) {a a' a₀} (B : Books g z enc enc₀ r.1 a a' a₀) :
    Rel g z enc enc₀ s (a, r) { d with book := a' } t a₀ := ⟨h.core, h.good, B, h.length, h.procs, h.holds, h.asked, h.disk, h.first⟩
/-- One process changes on both sides. -/
theorem Rel.set (h : Rel g z enc enc₀ s (b, r) d t b₀) {n x₀ x y f} (h₀ : s.procs[n]? = some x₀) (T : Twins g r.1 n x y f)
    (e₀ : x.party = x₀.party ∧ x.job = x₀.job := by exact ⟨rfl, rfl⟩) :
    Rel g z enc enc₀ { s with procs := s.procs.set n x } (b, r) { d with faces := d.faces.set n f } { t with procs := t.procs.set n y } b₀ :=
  ⟨h.core, h.good, h.books, by simpa using h.length, fun k a ha => by
    by_cases e : n = k
    · subst e
      have hn : n < s.procs.length := by simpa using (List.getElem?_eq_some_iff.1 ha).1
      simp only [List.getElem?_set_self hn, Option.some.injEq] at ha
      exact ⟨y, f, List.getElem?_set_self (h.length.1 ▸ hn), List.getElem?_set_self (h.length.2 ▸ hn), ha ▸ T⟩
    · simp only [List.getElem?_set_ne e] at ha ⊢
      exact h.procs k a ha, fun a ha => by
    rcases List.mem_or_eq_of_mem_set ha with ha | rfl
    · exact h.holds a ha
    · rw [e₀.1, e₀.2]; exact h.holds _ (List.mem_of_getElem? h₀), by simpa using h.asked, h.disk, h.first⟩
theorem set_same {γ : Type} {l : List γ} {n a} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hn
theorem Rel.short (h : Rel g z enc enc₀ s (b, r) d t b₀) : r.1.entries.length < 2 ^ 300 := h.good.wf.short
theorem law2_status {n y} (hy : t.procs[n]? = some y) (d) : law2 g z enc₀ Γ H E (move (.status n)) d (t, b₀) =
    .pure (({ script := y.script, halted := y.halted, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) }, d), t, b₀) := by
  rw [law2_move]; simp only [Links.drive, Links.Move.proc, hy]; exact PMF.pure_map _ _

/-! ## Values of quiet inputs -/
section Values
variable {sid : Digest} {a : Batch p π.bare} (hb : c.batch sid = some a)
include hb
theorem val_mask (f K ct i l κ) : val g c (.mask f K ct sid i l κ) = g.1 (.mask f K ct a i l κ) := by simp [val, Core.route, hb]
theorem val_kappa (k i l) : val g c (.kappa k sid i l) = g.1 (.kappa k a i l) := by simp [val, Core.route, hb]
theorem val_stream (k i l) : val g c (.stream k sid i l) = g.1 (.stream k a i l) := by simp [val, Core.route, hb]
theorem val_half (k i l) : val g c (.half k sid i l) = g.1 (.half k a i l) := by simp [val, Core.route, hb]
theorem val_tag {y y₀} (hy : c.claim a y = some y₀) (k i l) : val g c (.tag k sid i l y) = g.1 (.tag k a i l y₀) := by
  simp [val, Core.route, hb, hy]
theorem val_pad {V W} (hV : c.script V = some (a, W)) (k G v i l) : val g c (.pad k sid V G v i l) = g.1 (.pad k a W G v i l) := by
  simp [val, Core.route, hb, within_eq hV]
end Values
theorem val_coin {V a W} (hV : c.script V = some (a, W)) : val g c (.coin V) = g.1 (.coin a W) := by simp [val, Core.route, hV]

/-! ## Calm routines -/
theorem calm_ask {o} {x : In p π} (h : ∀ n i j e, x ≠ .nonce n i j e := by intros; simp) : Calm o (ask x) := ⟨h, fun _ => trivial⟩
theorem calm_hash {o} (x : Node p π) : Calm o (hash x) := calm_ask
theorem calm_askR {o} (x : Links.In p π.bare) : Calm o (Links.ask x) := ⟨trivial, fun _ => trivial⟩
theorem calm_signedBy {o} (i m s) : Calm o (signedBy enc i m s) := by cases s; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem calm_signedByR {o} (i m s) : Calm o (Links.signedBy enc₀ i m s) := by cases s; exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem ev_signedBy (i m s) : ev g z b (signedBy enc i m s) r = (∃ a ∈ s, peek z b (.verify i (enc m) a), r) := by
  cases s with
  | none => simp [signedBy]
  | some a => exact Prod.ext (propext ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩) rfl
theorem evR_signedBy (i m s) : evR g z b₀ (Links.signedBy enc₀ i m s) = (s.isSome ∧ peek (lower z) b₀ (.verify i (enc₀ m) ())) := by
  cases s with
  | none => simp [Links.signedBy]
  | some a => exact propext ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
theorem calm_tagsOn {o} (x : Proc p π) (sid y) : Calm o (tagsOn x sid y) := .each fun _ => .elim trivial fun _ => .map _ calm_ask
theorem calm_tagsOnR {o} (x : Links.Proc p π.bare) (sid y) : Calm o (Links.tagsOn x sid y) :=
  .each fun _ => .elim trivial fun _ => .map _ (calm_askR _)
theorem ev_tagsOn {n x y f sid a w w₀} (hs : r.1.entries.length < 2 ^ 300) (T : Twins g r.1 n x y f) (hb : r.1.batch sid = some a)
    (hw : r.1.claim a w = some w₀) : ev g z b (tagsOn x sid w) r = (evR g z b₀ (Links.tagsOn y a w₀), r) := by
  refine ev_each b fun l => ?_
  simp only [Links.tagsOn, evR_each, T.same.2.2.2.2.1, T.party]
  cases x.keys l
  · rfl
  · simp [ev_quiet b hs (x := .tag ..) rfl, val_tag hb hw]; exact T.party ▸ rfl
theorem calm_valid {o} (x : Proc p π) (sid M y τ) : Calm o (valid enc x sid M y τ) := .map _ (.each fun i => by
  split; exacts [.map _ calm_ask, calm_signedBy .., trivial])
theorem calm_validR {o} (x : Links.Proc p π.bare) (sid y τ) : Calm o (Links.valid enc₀ x sid y τ) := .map _ (.each fun i => by
  split; exacts [.map _ (calm_askR _), calm_signedByR .., trivial])
theorem calm_proofs {o} (sid y) (τ : Proofs p π) : Calm o (proofs enc sid y τ) := .each fun i => by
  split; exacts [trivial, .map _ (calm_signedBy ..), trivial]
/-- The proofs that the extractor passes on. -/
def passed (z : Seeds p.N π) (enc : Text p π → Bytes) (b : Book p.N π) (sid : Digest) (y : Party p → Claim) (τ : Proofs p π) :
    Proofs p π.bare := fun i => match τ i with
  | some (.inl a) => some (.inl a)
  | some (.inr s) => if peek z b (.verify i (enc (.claim sid (y i))) s) then some (.inr ()) else none
  | none => none
theorem ev_proofs (sid y) (τ : Proofs p π) : ev g z b (proofs enc sid y τ) r = (passed z enc b sid y τ, r) :=
  ev_each b fun i => by unfold passed; rcases τ i with _ | _ | _ <;> simp [ev_signedBy]
theorem ev_each' {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, (ev g z b (f i) r).2 = r) :
    ev g z b (each n f) r = (fun i => (ev g z b (f i) r).1, r) := ev_each b fun i => Prod.ext rfl (h i)
theorem ev_valid (F : Fine z z' enc enc₀) {b' n x y f sid M a w w₀} (hs : r.1.entries.length < 2 ^ 300) (B : Books g z enc enc₀ r.1 b b' b₀)
    (T : Twins g r.1 n x y f) (J : Joined g r.1 x y f sid M a) (hw : ∀ i, r.1.claim a (w i) = some (w₀ i)) (τ) :
    ev g z b (valid enc x sid M w τ) r = (evR g z b₀ (Links.valid enc₀ y a w₀ (passed z enc b sid w τ)), r) := by
  simp only [valid, Links.valid, ev_map, evR_map, evR_each, J.listed]
  rw [ev_each' fun i => ?_]
  · refine Prod.ext (filter_congr fun i _ => and_congr_right fun _ => ?_) rfl
    unfold passed
    dsimp only
    rcases τ i with _ | k | s
    · rfl
    · simp only [ev_map, evR_map, ev_quiet b hs (x := .tag ..) rfl, val_tag J.batch (hw i)]
      rw [← T.party, ← T.same.2.1]; rfl
    · simp only [ev_signedBy, Option.mem_def, Option.some.injEq, exists_eq_left']
      split_ifs with h
      · refine ⟨fun _ => ?_, fun _ => h⟩
        refine (evR_signedBy (g := g) i (.claim a (w₀ i)) (some ())).mpr ⟨rfl, B.passes h fun hi => ?_⟩
        obtain ⟨a', y₀, e₁, e₂, k⟩ := B.honest F.inj hi h
        rw [J.batch] at e₁; cases e₁; rw [hw i] at e₂; cases e₂; exact k
      · exact ⟨h, False.elim⟩
  · rcases τ i with _ | k | s
    · rfl
    · simp only [ev_map, ev_quiet b hs (x := .tag ..) rfl]
    · simp only [ev_signedBy]
/-- A claim was made on one side exactly if its meaning was made on the other. -/
theorem said_iff (F : Fine z z' enc enc₀) {G x y f sid M a w w₀} (W : Wf c G) (J : Joined g c x y f sid M a) (hw : c.claim a w = some w₀) :
    w ∈ x.said.map (·.1) ↔ w₀ ∈ y.said := by
  have := J.said
  generalize x.said = l, y.said = l₀ at this
  induction this with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.mem_cons, ih]
    refine or_congr_left ⟨fun e => ?_, fun e => (F.one p π c G W).2.2.2 _ _ _ _ hw (e ▸ h.1)⟩
    rw [e, h.1] at hw; exact (Option.some.inj hw).symm
theorem card_listed {M : Hellos p π} {M₀ : Members p} (h : ∀ i, (M₀ i).isSome = (M i).isSome) :
    #{i | (M₀ i).isSome} = #{i | (listed M i).isSome} := by simp [listed, h]
theorem rows_eq {job : Job} {M : Hellos p π} {a : Batch p π.bare} (hj : c.job job = some a.1) (h : ∀ i, (a.2 i).isSome = (M i).isSome) :
    a.rows = rows job M := by
  obtain ⟨j₀, M₀⟩ := a
  unfold Links.Batch.rows rows rowsOf
  dsimp only at hj h ⊢
  rw [card_listed h]
  cases job with
  | keygen => cases hj; rfl
  | sign d w B => obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hj; rfl
theorem stored_eq (F : Fine z z' enc enc₀) (h : Rel g z enc enc₀ s (b, r) d t b₀) {name l} (hl : r.1.label name = some l) (i) :
    t.stored i l = (s.stored i name).map (·.s1) ∧ ∀ k ∈ s.stored i name, k.rho = l.rho ∧ k.t = l.t := by
  have := h.disk
  unfold Links.State.stored State.stored
  generalize s.disk = u, t.disk = u₀ at this
  induction this with
  | nil => simp
  | @cons a a₀ _ _ k _ ih =>
    have e : a.name = name ↔ a₀.2.1 = l := ⟨fun e => by rw [e, hl] at k; exact (Option.some.inj k.2.1).symm, fun e => by
      have := (F.one p π _ _ h.good.wf).2.2.1 (.sign a.name 0 0) (.sign name 0 0) (.sign l 0 0) (by simp [Core.job, k.2.1, e])
        (by simp [Core.job, hl])
      cases this; rfl⟩
    by_cases c : a.party = i ∧ a.name = name
    · have c₀ : a₀.1 = i ∧ a₀.2.1 = l := ⟨k.1.trans c.1, e.1 c.2⟩
      simp [List.find?_cons, c, c₀, k.2.2.2.2, ← k.2.2.1, ← k.2.2.2.1]
    · have c₀ : ¬ (a₀.1 = i ∧ a₀.2.1 = l) := fun x => c ⟨k.1.symm.trans x.1, e.2 x.2⟩
      simpa only [List.find?_cons, c, c₀, decide_false] using ih
theorem place_eq (F : Fine z z' enc enc₀) (h : Rel g z enc enc₀ s (b, r) d t b₀) {n x y f} (hx : s.procs[n]? = some x)
    (T : Twins g r.1 n x y f) : Links.place Γ H E t y = place Γ H E s x := by
  unfold Links.place place
  rcases hb : x.batch with _ | ⟨sid, M⟩
  · obtain ⟨-, -, a, e, -⟩ := T.idle hb; simp [a, e]
  obtain ⟨a, J⟩ := T.joined _ _ hb
  obtain ⟨sp, hm, -⟩ := J.members
  rcases J.seen with ⟨e, e'⟩ | ⟨V, W, e, e', -, hD, hr, -⟩
  · simp [e, e']
  have hrows : Engine.size (y.job.task, a.2) V.D = rows x.job M * (#V.D - p.f) := by
    rw [← rows_eq (c := r.1) (a := a) (J.job ▸ T.job) J.listed, ← J.job]; rfl
  simp only [e, e', hm, hD, hrows, hr, T.same.2.2.2.2.2.1, T.party]
  have hj := T.job
  rcases hjob : x.job with _ | ⟨name, w, B⟩ <;> rw [hjob] at hj
  · rw [← Option.some.inj hj]; rfl
  · obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.holds x (List.mem_of_getElem? hx) _ _ _ hjob)
    obtain ⟨e₁, e₂⟩ := stored_eq F h hl x.party
    simp only [← e, e₁, hk, Option.map_some, Option.getD_some, (e₂ k hk).1, (e₂ k hk).2]; rfl
theorem store_keygen {x : Proc p π} {v note k o rho t s1} (h : (place Γ H E s x).1 = .show v note k) (hs : k o = .store rho t s1) :
    x.job = .keygen := by
  unfold place at h
  split at h
  · rcases hj : x.job with _ | ⟨name, w, B⟩
    · rfl
    · rename_i V a _ _
      simp only [hj] at h
      generalize (s.stored x.party name).getD _ = k' at h
      have : (program Γ H E (rows (.sign name w B) a.2 * (#V.D - p.f)) k'.s1 (tape V.D x.points)
          (Job.task (p := p) k'.rho k'.t (.sign name w B))).Safe (fun _ => False) false := by
        unfold program Job.task; dsimp only; split
        · exact safe_sign (S := Fq) ..
        · trivial
      have := this.run V.rest
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
/-- How a move of a process that has joined a batch unfolds on the three sides. -/
theorem enter (h : Rel g z enc enc₀ s (b, r) d t b₀) {mv : Move p π} (h₁ : ∀ i v e, mv ≠ .enrol i v e) (h₂ : ∀ i j, mv ≠ .start i j)
    (h₃ : ∀ n M a o, mv ≠ .deal n M a o)
    (step : ∀ x y f sid M a, s.procs[mv.proc]? = some x → t.procs[mv.proc]? = some y → d.faces[mv.proc]? = some f →
      Twins g r.1 mv.proc x y f → x.batch = some (sid, M) → Joined g r.1 x y f sid M a →
      Coupled (Alike g z enc enc₀) 1 0 (law1 g z (step enc Γ H E mv.proc x sid M mv s) (b, r)) (law2 g z enc₀ Γ H E (act z' enc mv.proc f sid M
        { script := y.script, halted := y.halted, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) } mv) d (t, b₀))) :
    Coupled (Alike g z enc enc₀) 1 0 (law1 g z (drive enc Γ H E mv s) (b, r)) (law2 g z enc₀ Γ H E (mimic z' enc mv) d (t, b₀)) := by
  have stay : Coupled (Alike g z enc enc₀) 1 0 (law1 g z (pure (({} : Sent p π), s)) (b, r)) (law2 g z enc₀ Γ H E (pure {}) d (t, b₀)) :=
    Coupled.pure (.inr ⟨rfl, h⟩)
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[mv.proc]? with _ | x
  · have hf : d.faces[mv.proc]? = none := by simpa [h.length.2] using hx
    cases mv <;> first | exact absurd rfl (h₁ _ _ _) | exact absurd rfl (h₂ _ _) | (simp only [drive, hx, hf]; exact stay)
  · obtain ⟨y, f, hy, hf, T⟩ := h.procs _ _ hx
    have go : Coupled (Alike g z enc enc₀) 1 0 (law1 g z (x.batch.elim (pure ({}, s)) fun a => Hashed.step enc Γ H E mv.proc x a.1 a.2 mv s) (b, r))
        (law2 g z enc₀ Γ H E (f.batch.elim (pure {}) fun a => do act z' enc mv.proc f a.1 a.2 (← move (.status mv.proc)) mv) d (t, b₀)) := by
      rw [T.face.2.2.2.1]
      rcases hb : x.batch with _ | ⟨sid, M⟩
      · exact stay
      · obtain ⟨a, J⟩ := T.joined _ _ hb
        simp only [Option.elim_some]
        rw [law2_bind, law2_status hy, PMF.pure_bind]
        exact step x y f sid M a hx hy hf T hb J
    cases mv <;> first | exact absurd rfl (h₁ _ _ _) | exact absurd rfl (h₂ _ _) | exact absurd rfl (h₃ _ _ _ _) | (simp only [drive, hx, hf]; exact go)
/-- A move below of a process that has joined a batch. -/
theorem drive_joined {mv : Links.Move p π.bare} {y a sp} (hy : t.procs[mv.proc]? = some y) (hm : y.members = some (a, sp))
    (h₁ : ∀ i v e, mv ≠ .enrol i v e := by intros; simp) (h₂ : ∀ i j, mv ≠ .start i j := by intros; simp)
    (h₃ : ∀ n M e a o, mv ≠ .deal n M e a o := by intros; simp) (h₄ : ∀ n, mv ≠ .status n := by intros; simp) :
    Links.drive enc₀ Γ H E mv t = Links.step enc₀ Γ H E mv.proc y (y.job, a) sp mv t := by
  cases mv <;> first | exact absurd rfl (h₁ _ _ _) | exact absurd rfl (h₂ _ _) | exact absurd rfl (h₃ _ _ _ _ _) | exact absurd rfl (h₄ _) | simp only [Links.drive, hy, hm, Option.elim_some]
end Gyre.Links.Hashed
