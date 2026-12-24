import GyreHelped.Links.Proof.Follow.KeygenAt
import GyreHelped.Engine.Proof.Luck.Late
import GyreHelped.Engine.Proof.Luck.EarlySeen
/-! # What the MACs of key generation say of the ideal game's log -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s t : State p L}
  {n : ℕ} {x : Proc p L 1} {j : Fin p.M}

/-- The text of an echo of key generation. -/
abbrev echoText (x : Proc p L 1) : Text p := x.kid.elim (.keyEcho x.core.run x.dg) (.kid x.core.run)
theorem keyProc_at (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) :
    w.I.keyProc (.inl j) x.core.run = some x.face.core := hp ▸ keyProc_of_mem F h.reached (List.mem_of_getElem? (ideal_at h hx))
/-- A process that has named its key and stands at an echo stands at its last echo. -/
theorem last_here (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {kid c}
    (hk : x.kid = some kid) (hc : x.face.core.keyAt X.E X.sl X.ω x.core.view = .echo c) :
    ∃ o, c = .pass o ∧ LastEcho X w j x.core.run x.core.view kid x.face.core o := by
  obtain ⟨j', V, o, h1, h2⟩ := (h.key x (List.mem_of_getElem? hx)).kid kid hk
  cases h1.symm.trans hp
  rcases F.last x.face.core V x.core.view o h2.2.2.1 h2.2.1 le_rfl with e | e | e
  · subst e; exact ⟨o, Plan.echo.inj (hc.symm.trans h2.2.2.1), h2⟩
  · cases hc.symm.trans e
  · cases hc.symm.trans e
/-- Two last echoes under one name are on one view. -/
theorem last_same (F : Facts X) (h : Rel X w s t) {r a b V W kid y z o o'} (h1 : LastEcho X w a r V kid y o)
    (h2 : LastEcho X w b r W kid z o') : V = W := by
  obtain ⟨d, m1, e1, g1⟩ := h1.2.2.2.1
  obtain ⟨d', m2, e2, g2⟩ := h2.2.2.2.1
  obtain rfl : d = d' := by have := h.wire.inj _ m1 _ m2 (e1.trans e2.symm); injection this
  have : Input.hashed V = Input.hashed W := by rw [g1] at g2; injection g2 with g2; injection g2
  exact F.sameKey _ h.reached h.coins r a b y z V W h1.1 h2.1 h1.2.1 h2.2.1 this (.inl ⟨_, h1.2.2.1⟩) (.inl ⟨_, h2.2.2.1⟩)
theorem vouched (F : Facts X) (h : Rel X w s t) {r} {b : Fin p.M} {a z} (e : .tag r (party (.inl b)) a z ∈ w.b.made) :
    Vouches X w r b a z := by
  obtain ⟨b', -, h2, h3⟩ := h.made _ _ _ _ e
  cases F.partyInl _ _ h2
  exact h3
theorem pass_ok (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j)
    (hm : x.core.view.length ∈ x.made) {c} (hc : x.face.core.keyAt X.E X.sl X.ω x.core.view = .echo c)
    (ht : ∀ b, b ∉ p.Ch → b ≠ j → .tag x.core.run (party (.inl b)) (party (.inl j)) (echoText x) ∈ w.b.made) :
    ∀ a, a ∉ p.Ch → (a, .keyEcho x.core.run x.core.view) ∈ w.I.said := fun a ha => by
  have tie := h.key x (List.mem_of_getElem? hx)
  by_cases e : a = j
  · exact e ▸ ((tie.said hm j hp).1 c hc).1
  have v := vouched F h (ht a ha e)
  cases hk : x.kid with
  | none =>
    simp only [echoText, hk, Option.elim] at v
    obtain ⟨-, V, g, sd⟩ := v
    obtain ⟨y, hy, pre, k⟩ := ((F.basic _ h.reached).1.said _ _ sd).2
    have : Input.hashed V = Input.hashed x.core.view := by rw [tie.dg] at g; injection g with g; injection g with _ g; exact g.symm
    exact F.sameKey _ h.reached h.coins _ a j y _ V _ hy (keyProc_at F h hx hp) pre List.prefix_rfl this (.inl k) (.inl ⟨_, hc⟩) ▸ sd
  | some kid =>
    simp only [echoText, hk, Option.elim] at v
    obtain ⟨-, V, y, o, l⟩ := v
    obtain ⟨o', -, l'⟩ := last_here F h hx hp hk hc
    exact last_same F h l l' ▸ l.2.2.2.2.1
theorem sealed_ok (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {v c}
    (hc : x.face.core.keyAt X.E X.sl X.ω x.core.view = .sealed v c) {b l}
    (ht : .tag x.core.run (party (.inl b)) (party (.inl j)) (.sealed x.core.run x.dg l) ∈ w.b.made) :
    (b, .sealed x.core.run x.core.view l) ∈ w.I.said := by
  have tie := h.key x (List.mem_of_getElem? hx)
  obtain ⟨-, V, g, sd⟩ := vouched F h ht
  obtain ⟨y, hy, pre, u, k, e, -⟩ := ((F.basic _ h.reached).1.said _ _ sd).2
  have : Input.hashed V = Input.hashed x.core.view := by rw [tie.dg] at g; injection g with g; injection g with _ g; exact g.symm
  exact F.sameKey _ h.reached h.coins _ b j y _ V _ hy (keyProc_at F h hx hp) pre List.prefix_rfl this (.inr ⟨_, _, e⟩)
    (.inr ⟨_, _, hc⟩) ▸ sd
/-- A helper passes its last echo only under the name that the least honest helper fixed. -/
theorem passed_ok (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j)
    (hm : x.core.view.length ∈ x.made) {o} (hc : x.face.core.keyAt X.E X.sl X.ω x.core.view = .echo (.pass o))
    (ht : ∀ b, b ∉ p.Ch → b ≠ j → .tag x.core.run (party (.inl b)) (party (.inl j)) (echoText x) ∈ w.b.made) :
    ∃ k, w.c.kids x.core.run = some k ∧ x.kid = some k.1 := by
  have tie := h.key x (List.mem_of_getElem? hx)
  obtain ⟨kid, hk⟩ := Option.isSome_iff_exists.1 (((tie.said hm j hp).1 _ hc).2 o rfl)
  obtain ⟨a, ha, hb⟩ := Luck.first_honest X.ok
  by_cases e : a = j
  · obtain ⟨_, -, l⟩ := last_here F h hx hp hk hc
    exact ⟨_, l.2.2.2.2.2 (e ▸ ha), hk⟩
  · have v := vouched F h (ht a hb e)
    simp only [echoText, hk, Option.elim] at v
    obtain ⟨-, V, y, o, l⟩ := v
    exact ⟨_, l.2.2.2.2.2 ha, hk⟩
/-- A plan passes only right after an echo at which it stood before. -/
theorem pass_after {y : Engine.Proc p 1} {V i o} (e : y.keyAt X.E X.sl X.ω (V ++ [i]) = .pass o) :
    i = .echoed ∧ ∀ c, y.keyAt X.E X.sl X.ω V = .echo c → c = .pass o := by
  have hn := Luck.near_key X.E X.sl X.ω y (V ++ [i])
  rw [e] at hn
  obtain ⟨W, hW⟩ := Luck.nearOf_one hn
  obtain ⟨rfl, hi⟩ := List.append_inj' hW rfl
  cases hi
  refine ⟨rfl, fun c hc => ?_⟩
  rw [Engine.Proc.keyAt, Luck.keyPlan_takes X.E X.sl X.ω y (V' := V) (by simp [takesIn_snoc]), Plan.run, List.foldl_append] at e
  rw [Engine.Proc.keyAt, Plan.run] at hc
  rw [hc] at e
  exact e
end GyreHelped.Links.Keygen
