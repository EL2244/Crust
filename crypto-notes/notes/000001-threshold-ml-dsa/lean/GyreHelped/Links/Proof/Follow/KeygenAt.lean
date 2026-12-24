import GyreHelped.Links.Proof.Follow.KeygenThird
/-! # A process of key generation before and after a step -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}
  {n : ℕ} {x y : Proc p L 1}

theorem shadow_at (h : Rel X w s t) (hx : s.keys[n]? = some x) : t.keys[n]? = some x.face := by
  rw [h.shadow.keys, List.getElem?_map, hx]; rfl
theorem ideal_at (h : Rel X w s t) (hx : s.keys[n]? = some x) : w.I.keys[n]? = some x.face.core := by
  rw [h.keys, List.getElem?_map, hx]; rfl
theorem keyOk (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) : KeyOk X.E X.sl X.ω w.I x.face.core :=
  (F.basic _ h.reached).2.key _ (List.mem_of_getElem? (ideal_at h hx))
theorem counted_of {k} {x : Proc p L k} (h : Engine.Counted x.face.core) : Engine.Counted x.core :=
  ⟨h.got, by simpa [Proc.face] using h.takeNamed, by simpa [Proc.face] using h.dealNamed, h.counts,
    fun a => by simpa [Proc.face] using h.deals a⟩
theorem plan_at (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) :
    x.keyAt X.E X.sl x.core.view = x.face.core.keyAt X.E X.sl X.ω x.core.view :=
  (F.keyAt w x _ (h.key x (List.mem_of_getElem? hx)) (keyOk F h hx).honest (counted_of (keyOk F h hx).counted) le_rfl).1
theorem find_set {P : Proc p L 1 → Bool} {l : List (Proc p L 1)} (hx : l[n]? = some x) (e : P y = P x) {z} (hz : l.find? P = some z) :
    (l.set n y).find? P = some z ∨ z = x ∧ (l.set n y).find? P = some y := by
  induction l generalizing n with
  | nil => simp at hz
  | cons a l ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
      simp only [List.set_cons_zero, List.find?_cons, e] at hz ⊢
      cases hP : P a <;> simp_all
    | succ n =>
      simp only [List.set_cons_succ, List.find?_cons] at hz ⊢
      cases hP : P a <;> simp only [hP] at hz ⊢
      · exact ih (by simpa using hx) hz
      · exact .inl hz

/-- A step of the process at place `n`. -/
theorem rel_set (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) {born said}
    (wire : Wire X w') (le : w.c.Le w'.c) (starts : w'.c.starts = w.c.starts) (nonces : w'.c.nonces = w.c.nonces)
    (ends : w'.b.ends = w.b.ends) (hI : w'.I = { w.I with keys := w.I.keys.set n y.face.core, born, said })
    (reached : Reached X.H X.E X.sl X.ω w'.I) (ext : Extends w.I w'.I) (coins : Coins X w'.I) (key : KeyTie X w' y)
    (kids : ∀ r k, w'.c.kids r = some k → w.c.kids r = some k ∨ ∃ j ∈ p.first, ∃ x o, LastEcho X w' j r k.2 k.1 x o)
    (made : ∀ r a b z, .tag r a b z ∈ w'.b.made → .tag r a b z ∈ w.b.made ∨ ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w' r j b z) :
    Rel X w' { s with keys := s.keys.set n y, born } { t with keys := t.keys.set n y.face, born } := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have now : w'.I.keys[n]? = some y.face.core := by
    rw [hI]; exact List.getElem?_set_self (by rw [h.keys, List.length_map]; exact lt)
  obtain ⟨y', e, g⟩ := ext.keys n _ (ideal_at h hx)
  rw [now] at e; cases e
  have := rel_keys (ks := s.keys.set n y) (born := born) (said := said) F h wire le starts nonces
    (by rw [hI, h.keys, List.map_set]) reached ext coins (by rw [List.length_set]; exact h.caps.2.1) (fun z hz => ?_) kids made
    fun i r z a b => ?_
  · rwa [List.map_set, ← h.shadow.keys] at this
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
    by_cases e : n = m
    · subst e; rw [List.getElem?_set_self lt] at hm; cases hm; exact key
    · rw [List.getElem?_set_ne e] at hm
      refine keyTie_mono F h.reached reached le ext (fun _ _ a => ends ▸ a) ?_ (h.key z (List.mem_of_getElem? hm))
      rw [hI]; exact List.mem_of_getElem? ((List.getElem?_set_ne e).trans (ideal_at h hm))
  · rcases find_set (y := y) hx (by rw [show y.core.party = x.core.party from g.same.1, show y.core.run = x.core.run from g.same.2.1]) a
      with e | ⟨rfl, e⟩
    · exact ⟨z, e, b⟩
    · refine ⟨y, e, fun c => b ?_⟩
      have := g.dealNamed.length_le
      simp only [Proc.face, List.length_map, c, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
      exact this

theorem firstPass_of {k α} {f : List (Input k) → Plan k Fq α} {V W o} (hW : W <+: V) (e : f W = .pass o) : (firstPass f V).isSome := by
  rw [firstPass, List.findSome?_isSome_iff]
  exact ⟨W, (List.mem_inits _ _).2 hW, by rw [e]; rfl⟩
/-- The tie of the process after its step. -/
theorem tie_of (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (le : w.c.Le w'.c) (ends : w'.b.ends = w.b.ends)
    (reached : Reached X.H X.E X.sl X.ω w'.I) (ext : Extends w.I w'.I) (now : w'.I.keys[n]? = some y.face.core)
    (rid : y.rid = x.rid) (kid : ∀ kid ∈ y.kid, x.kid = some kid ∨ ∃ j V o, y.core.party = .inl j ∧ LastEcho X w' j y.core.run V kid y.face.core o)
    (kid' : ∀ k ∈ x.kid, y.kid = some k) (dg : w'.c.get y.dg = some (.key y.core.run (Input.hashed y.core.view)))
    (streams : TrueStreams X.ω y (.inr ()))
    (own : y.core.dealNamed ≠ [] → (∀ i ∈ holderOf y.core.party, y.key = X.ω.key y.core.run i) ∧
      ∀ a, y.core.party = .inl a → y.blind = X.ω.blind y.core.run a)
    (made : ∀ m ∈ y.made, m ≤ y.core.view.length)
    (said : y.core.view.length ∈ y.made → ∀ j, y.core.party = .inl j →
      (∀ k, y.face.core.keyAt X.E X.sl X.ω y.core.view = .echo k →
        (j, .keyEcho y.core.run y.core.view) ∈ w'.I.said ∧ ∀ o, k = .pass o → y.kid.isSome) ∧
      ∀ v k, y.face.core.keyAt X.E X.sl X.ω y.core.view = .sealed v k → (j, .sealed y.core.run y.core.view (v.map (·.1))) ∈ w'.I.said)
    (view : y.core.view = x.core.view ∨ ∃ i, y.core.view = x.core.view ++ [i] ∧ ∀ o, y.face.core.keyAt X.E X.sl X.ω y.core.view = .pass o →
      ∃ k, w'.c.kids y.core.run = some k ∧ y.kid = some k.1) : KeyTie X w' y := by
  have tie := h.key x (List.mem_of_getElem? hx)
  obtain ⟨y', e, g⟩ := ext.keys n _ (ideal_at h hx)
  rw [now] at e; cases e
  have e1 : y.core.party = x.core.party := g.same.1
  have e2 : y.core.run = x.core.run := g.same.2.1
  refine ⟨rid.trans tie.rid, by rw [ends, e1, e2]; exact tie.linked, dg, streams, own, made, said, fun k hk => ?_, fun a => ?_⟩
  · rcases kid k hk with e | e
    · obtain ⟨j, V, o, h1, h2⟩ := tie.kid k e
      exact ⟨j, V, o, e1.trans h1, e2 ▸ lastEcho_at F h.reached reached le ext h2 (List.mem_of_getElem? now) (e1.trans h1) e2⟩
    · exact e
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨W, hW, e⟩ := Luck.firstPass_some ho
    have old (hW : W <+: x.core.view) : ∃ k, w'.c.kids y.core.run = some k ∧ y.kid = some k.1 := by
      rw [keyAt_stable X.E X.sl X.ω g (keyOk F h hx).counted (takesIn_mono hW)] at e
      obtain ⟨k, h1, h2⟩ := tie.passed (firstPass_of hW e)
      exact ⟨k, e2 ▸ le.kids _ _ h1, kid' _ h2⟩
    rcases view with v | ⟨i, v, f⟩
    · exact old (v ▸ hW)
    · rw [v] at hW
      rcases List.prefix_concat_iff.1 hW with hW | hW
      · exact f o (by rw [v, ← hW]; exact e)
      · exact old hW
end GyreHelped.Links.Keygen
