import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.RepairFacts

/-! # Bytes and symbols: tests of cells -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u v : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p : ℕ} {sh sh' : Sheet (On T)}
namespace Case
/-- No place binds a cell under a known salt from now on. -/
theorem knows_spent {D : Picks (On T)} (h : Trace X.G.D D k (s' :: tr)) {x} (e : s'.Knows X.G.D x) : X.Spent s' tr x :=
  .inr fun _ _ _ _ c lt => h.salt_ended X.G.H_inj (by simpa using lt) (c ▸ e)
theorem Next.sealed_iff (n : X.Next S u v) (m : u.mode.sealing = false) {y} : y ∈ v.book.sealed ↔ y ∈ u.book.sealed :=
  ⟨fun h => (n.sealed y h).resolve_right (by simp [m]), fun h => n.le.2 h⟩
theorem Fine.seal_named (f : X.Fine b) {z x c} (hx : Simple x) (e : b.seal X.G z = .named x c) : b.Has (.cell x c) := by
  have ns {y : KeyMoves.Key (On T)} : x ≠ .stray 0 0 y := by rintro rfl; rcases hx with h | ⟨_, h⟩; exacts [h, nomatch h]
  unfold Book.seal at e
  split at e
  · split at e
    · cases e
    · next a => cases e; exact f.find_has a
    · exact (Fine.simple_ne hx (Seal.named.inj e).1.symm).elim
  · exact (Fine.simple_ne hx (Seal.named.inj e).1.symm).elim
  · exact (ns (Seal.named.inj e).1.symm).elim
theorem lookup_snd_map {α β : Type} (l : List (ℕ × α)) (g : α → β) (j : ℕ) : (l.map fun y => (y.1, g y.2)).lookup j = (l.lookup j).map g := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, List.lookup]; split <;> simp [ih]
theorem meets_gives {salt salt' c} {j l : ℕ} (hs : X.Stays u.book (·.sheet X.G sh) sh') (hk : X.Key u.book salt salt') (m : u.mode.sealing = false)
    (sealed : ∀ y, y ∈ u.book.sealed ↔ y ∈ s'.bound) (ok : S (.cell salt' c)) : X.Gives S u (meets sh j l salt c) (sh'.meets s' j l salt' c) fun _ => True := by
  refine (seal_test hk m (.inr ok)).bind fun v n has => (Gives.pure trivial).eq ?_
  have f := n.fine
  have e : (sh'.seals.lookup j).bind (·.lookup l) = ((sh.seals.lookup j).bind (·.lookup l)).map (v.book.seal X.G) := by
    rw [← hs _ n.le f]
    simp only [Book.sheet, Book.seals, Book.sealRow, lookup_snd_map]
    cases sh.seals.lookup j <;> simp [lookup_snd_map]
  have simple : Simple salt' := hk _ n.le f ▸ f.key_simple
  rw [Sheet.meets, e, decide_eq_decide]
  rcases (sh.seals.lookup j).bind (·.lookup l) with _ | z
  · simp
  simp only [Option.some.injEq, Option.map_some, Option.mem_def, exists_eq_left']
  by_cases c' : (salt', c) ∈ u.book.sealed
  · rw [if_pos c'] at has ⊢
    have a : v.book.seal X.G (.honest (.own (X.str (.seal salt')))) = .honest salt' := by simp [Book.seal, f.find_of has rfl]
    refine ⟨fun h => .inl ⟨h ▸ a, (sealed _).1 c'⟩, fun h => h.elim (fun h => f.seal_inj (h.1.trans a.symm)) fun h => ?_⟩
    exact ((f.shape _ (f.seal_named simple h)).2 (n.le.2 c')).elim
  · rw [if_neg c'] at has ⊢
    have a : v.book.seal X.G (.honest (.own (X.str (.cell salt' c)))) = .named salt' c := by simp [Book.seal, f.find_of has rfl]
    exact ⟨fun h => .inr (h ▸ a), fun h => h.elim (fun h => (c' ((sealed _).2 h.2)).elim) fun h => f.seal_inj (h.trans a.symm)⟩
theorem claimed_iff {x x' : KeyMoves.Local (On T)} (h : X.Local b p x x') (f : X.Fine b) {K j d n g} (e : X.Name b d n) :
    (K, j, d, g) ∈ x.claims ↔ (X.G.com K, j, n, g) ∈ x'.claims := by
  have := h.claims
  generalize x.claims = l, x'.claims = l' at this
  induction this with
  | nil => simp
  | @cons y y' _ _ r _ ih =>
    obtain ⟨_, _, _, _⟩ := y; obtain ⟨_, _, _, _⟩ := y'
    dsimp only at r
    obtain ⟨rfl, rfl, a, rfl⟩ := r
    simp only [List.mem_cons, ih, Prod.mk.injEq, X.G.com_inj.eq_iff, e.iff a f]
/-- The cell of line `j` passes at the place of line `u`. -/
def Passes (D : Design (On T)) (s : State (On T)) (p : Place) (sh : Sheet (On T)) (K : Com (On T)) (u j : ℕ) : Prop :=
  ∃ c ∈ (s.place p).cells (D.H (.sheet sh)) j, ((∃ salt ∈ c.2, sh.meets s j u salt c.1) ∨ sh.meets s u j (KeyMoves.saltOf D p sh.rid K j) c.1) ∧
    (D.at p).Comb sh.coin c.1 = sh.hat (D.at p) j u
/-- The tests of a repair on symbols. -/
def wants (s' : State (On T)) (p : Place) (sh' : Sheet (On T)) (W Q : Finset ℕ) : Option (Com (On T) × ℕ) := (val X.t (s'.member X.G.D p)).bind fun y =>
  (if sh'.key = y.2.2.key ∧ y.1.f + 1 ≤ #W ∧ ∀ j ∈ W, (y.1, j, X.G.H (.sheet sh'), y.2.2.key) ∈ (s'.place p).claims then some () else none).bind fun _ =>
  (if ∀ j ∈ rising Q, Passes X.G.D s' p sh' y.1 y.2.1 j then some () else none).bind fun _ => some (y.1, y.2.1)
theorem rel_none_eq {α β : Type} {R : α → β → Prop} {x y} (h : Option.Rel R x y) : x.isNone = y.isNone := by cases h <;> rfl
theorem passing_sim (h : X.Base C k u s s' tr) (m : u.mode.sealing = false) (hs : X.Stays u.book (·.sheet X.G sh) sh') (W Q : Finset ℕ) :
    X.Sim (X.Calm s' tr) u (passing s p sh W Q) (X.wants s' p sh' W Q)
      fun v a c => c = (X.G.com a.1, a.2.1) ∧ X.Name v.book a.2.2 (X.G.H (.sheet sh')) := by
  have f : X.Fine u.book := ⟨h.good, h.wf.fit⟩
  have same : sh'.key = sh.key ∧ sh'.coin = sh.coin ∧ sh'.rows = sh.rows := by rw [← hs _ le_rfl f]; exact ⟨rfl, rfl, rfl⟩
  have rid : X.Name u.book sh.rid sh'.rid := fun b le f => by rw [← hs b le f]; rfl
  refine (member_sim h.rel).bind fun u₁ ⟨K, j, G⟩ ⟨K', j', G'⟩ _ n₁ ⟨eK, ej, sits, _, _, g⟩ => ?_
  dsimp only at eK ej sits g ⊢; subst eK ej
  have key : G'.key = G.key := by rw [← g _ le_rfl f]; rfl
  refine Sim.given (hash_gives (w' := .sheet sh') fun b le f => by simp only [Book.word, hs b (n₁.le.trans le) f]) fun u₂ n₂ has => ?_
  have n := n₁.trans n₂
  have name := stays_name has n₂.wf.fit
  have loc := (h.rel.place p).up n.fine n.le
  refine (Sim.guard (by simp only [same.1, key, Scene.com_f, claimed_iff loc n.fine name])).bind fun u₃ _ _ _ n₃ ⟨_, _, many, claims⟩ => ?_
  refine (Sim.all fun u₄ n₄ l _ => ?_).bind fun u₅ _ _ _ n₅ _ => .pure ⟨rfl, (name.up n₃.le).up n₅.le⟩
  have n' := n.trans (n₃.trans n₄)
  refine ⟨((s'.place p).cells (X.G.H (.sheet sh')) l).map fun c => (c.2.elim false (sh'.meets s' l j' · c.1) ||
    sh'.meets s' j' l (KeyMoves.saltOf X.G.D p sh'.rid (X.G.com K) l) c.1) && decide ((F.at p).Comb sh'.coin c.1 = sh'.hat (F.at p) l j'), ?_, ?_⟩
  · rw [Option.map_eq_bind]
    refine (Sim.need ((loc.cells l).rel _ _ name)).bind fun u₅ ⟨c, o⟩ ⟨c', o'⟩ e n₅ ⟨ec, eo⟩ => ?_
    dsimp only at ec eo; subst ec
    have sealed {w} (a : X.Next (X.Calm s' tr) u w) (y) : y ∈ w.book.sealed ↔ y ∈ s'.bound := (a.sealed_iff m).trans (h.sealed y)
    have n'' := n'.trans n₅
    refine Sim.given (a := o'.elim false (sh'.meets s' l j' · c')) (Q := fun _ => True) ?_ fun u₆ n₆ _ => ?_
    · cases eo with
      | none => exact .pure trivial
      | some a =>
        exact meets_gives (hs.up n''.le) (a.up (n₃.le.trans (n₄.le.trans n₅.le))) (n''.mode ▸ m) (sealed n'')
          ⟨.inr fun _ _ _ _ c lt => h.trace.cell_ended X.G.H_inj (by simpa using lt) (c ▸ e), id, nofun⟩
    have n₆' := n''.trans n₆
    refine Sim.given (saltOf_gives (rid.up n₆'.le)) fun u₇ n₇ has => ?_
    have n₇' := n₆'.trans n₇
    refine Sim.given (meets_gives (hs.up n₇'.le) (key_of has n₇.wf.fit) (n₇'.mode ▸ m) (sealed n₇') ⟨.inr fun _ _ _ _ c _ => ?_, id, nofun⟩)
      fun u₈ _ _ => .pure (by simp only [Function.comp, Sheet.hat, same.2.1, same.2.2]; congr)
    simp only [KeyMoves.saltOf, KeyMoves.Key.prf.injEq, Scene.D_H, X.G.H_inj.eq_iff, KeyMoves.Word.salt.injEq] at c
    exact .inl (c.2.1 ▸ h.trace.wanted X.G.H_inj sits.seat' many claims)
  · simp only [Passes, Scene.D_H, Scene.D_at, Frame.at]
    rcases (s'.place p).cells (X.G.H (.sheet sh')) l with _ | ⟨c, _ | o⟩ <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, Bool.and_eq_true, Option.mem_def, exists_eq_left', reduceCtorEq, false_and, exists_false]
    all_goals exact and_congr (by simp) decide_eq_true_iff
theorem mend_keepRow (h : X.Base C k u s s' tr) (n : X.Next (X.Calm s' tr) u v) (hs : X.Stays u.book (·.sheet X.G sh) sh') {K j row y} (hy : tagsOnly y = true) :
    X.Done (X.Calm s' tr) (fun _ _ => False) v (keepRow s p K j row sh) (val X.t (s'.keepRow X.G.D p (X.G.com K) j row sh')) (X.Post C i u s' tr y fun _ _ => False) := by
  simp only [State.keepRow, val_bind, val_guard, val_pure]
  refine Done.given (hash_gives (w' := .sheet sh') fun b le f => by simp only [Book.word, hs b (n.le.trans le) f]) fun u₂ n₂ has => ?_
  have n' := n.trans n₂
  have name := stays_name has n₂.wf.fit
  have rel := h.rel.up n'.fine n'.le
  have look := lookup_rel (rel.place p).rows n'.fine name
  refine Done.bind (Sim.guard (by rw [rel_none_eq look]; rfl)) fun u₃ _ _ _ n₃ _ => .of (.pure ?_)
  have n'' := n'.trans n₃
  replace rel := rel.up n₃.fine n₃.le
  have off : sh'.offset = sh.offset := by rw [← hs _ n''.le n''.fine]; rfl
  refine Post.tags (t := []) (l := []) hy h n₃.wf n₃.fine n''.le rfl ?_ rfl (by simp) nofun (by simp) nofun n''.signed rfl
  have := rel.put (p := p) (x := { s.place p with rows := (s.place p).rows ++ [(X.str (.hash (.sheet sh')), ⟨sh.offset + (row 0).1, some (row, sh)⟩)] })
    (x' := { s'.place p with rows := (s'.place p).rows ++ [(X.G.H (.sheet sh'), ⟨sh'.offset + (row 0).1, some (row, sh')⟩)] })
    { rel.place p with rows := List.rel_append (rel.place p).rows (.cons ⟨name.up n₃.le, by rw [off], .some ⟨rfl, hs.up n''.le⟩⟩ .nil) }
  exact { this with }
end Case
open Case

theorem step_testCell' (p sh Q j) : X.StepOk C i (.testCell p sh Q j) := .untested rfl fun k u u₁ s s' tr b₀ ev st h le m => by
  have hs := (Kept.sheet st.kept).up le
  refine ⟨fun _ _ => False, ?_⟩
  have e : val X.t (KeyMoves.testCell X.G.D s' p (b₀.sheet X.G sh) Q j) = (X.wants s' p (b₀.sheet X.G sh) Q {j}).bind fun _ => some ([], s') := by
    simp only [KeyMoves.testCell, val_bind, val_guard, val_pure]
    simp only [wants, Option.bind_assoc, mem_rising, mem_singleton, forall_eq, Passes, Scene.D_H, Option.bind_some]
    congr!
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, KeyMoves.step, e]
  exact Done.bind (passing_sim h (by rw [m]; rfl) hs Q {j}) fun v _ _ _ n _ => .of (.pure
    (Post.tags (t := []) (l := []) rfl h n.wf n.fine n.le rfl (h.rel.up n.fine n.le) rfl (by simp) nofun (by simp) nofun n.signed rfl))
theorem step_mend' (p sh W Q) : X.StepOk C i (.mend p sh W Q) := .untested rfl fun k u u₁ s s' tr b₀ ev st h le m => by
  have hs := (Kept.sheet st.kept).up le
  refine ⟨fun _ _ => False, ?_⟩
  have e : val X.t (KeyMoves.mend X.G.D s' p (b₀.sheet X.G sh) W Q) = (X.wants s' p (b₀.sheet X.G sh) W Q).bind fun y =>
      (if #Q = y.1.f + 1 then some () else none).bind fun _ => val X.t (s'.keepRow X.G.D p y.1 y.2 (fun y => (X.G.D.at p).through Q
        (fun j => (((s'.place p).cells (X.G.H (.sheet (b₀.sheet X.G sh))) j).map (·.1)).getD 0) ((X.G.D.at p).pt y)) (b₀.sheet X.G sh)) := by
    simp only [KeyMoves.mend, val_bind, val_guard]
    simp only [wants, Option.bind_assoc, mem_rising, Passes, Scene.D_H, Option.bind_some]
    refine congrArg _ (funext fun y => ?_)
    refine congrArg₂ _ (by congr!) (funext fun _ => ?_)
    by_cases a : #Q = y.1.f + 1 <;> simp only [a, true_and, false_and, if_true, if_false, Option.bind_some, Option.bind_none]
    split <;> rfl
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, KeyMoves.step, e]
  refine Done.bind (passing_sim h (by rw [m]; rfl) hs W Q) fun v ⟨K, j, d⟩ _ _ n ⟨c, name⟩ => ?_
  subst c
  refine Done.bind (Sim.guard (by simp)) fun v' _ _ _ n' _ => ?_
  have same (l) : ((s.place p).cells d l).map (·.1) = ((s'.place p).cells (X.G.H (.sheet (b₀.sheet X.G sh))) l).map (·.1) := by
    have := ((((h.rel.place p).up n.fine n.le).cells l).rel _ _ name)
    revert this; rcases (s.place p).cells d l with _ | _ <;> rcases (s'.place p).cells _ l with _ | _ <;> rintro ⟨⟩ <;> simp_all
  simp only [same]
  exact mend_keepRow h (n.trans n') hs rfl

end KeyMoves.Bytes
