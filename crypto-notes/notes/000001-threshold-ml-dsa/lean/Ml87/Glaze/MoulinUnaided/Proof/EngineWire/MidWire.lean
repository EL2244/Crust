import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidOpen
-- A copy of `MoulinUnaided.Proof.EngineWire.MidWire`, cut to what is used here, with no constant changed.
/-! # The moves, and the middle step -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
  {c k : ℕ} {a b : Run G} {r : Seen G × World G} {τ : Tag G}
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod

theorem Late.of_eq {x y y' : Core Γ} {t v last} (l : Late x y c a t v last) (h1 : y'.vowed = y.vowed) (h2 : y'.opened = y.opened)
    (h3 : y'.done = y.done) (h4 : y'.fours = y.fours) (h5 : y'.rows = y.rows) (h6 : y'.tags = y.tags) : Late x y' c a t v last :=
  ⟨l.ne, l.late, h1 ▸ l.vowed, h1 ▸ l.vowed', h2 ▸ l.opened, h2 ▸ l.opened', h3 ▸ l.done, h3 ▸ l.done', h4 ▸ l.lead,
    h4 ▸ h6 ▸ l.four, h5 ▸ l.rows, h5 ▸ l.rows', h5 ▸ l.planted⟩
/-- The desk after a reply to run `c`. -/
def Fits (u : St K Γ) (D D' : Desk G) (c : ℕ) : Prop := D'.nonces = D.nonces ∧ (∀ c' ≠ c, D'.listed c' = D.listed c') ∧
  ∀ h k m, D'.seeded (h, k) = some m → ∀ j ∈ G.on h, u.rows (row k j) = some (nth m (G.point j - 1))
theorem quiet_inv (hG : G.Ok) (I : Inv L (u.core D)) (P : Pre (u.core D) c k a) (h1 : r.2.runs = u.w.runs.set c b)
    (h2 : r.2.tags.head? = none) (M : Moved a b a.dg.2.length k r.1 none) (y) {D'} (h : Fits u D D' c) :
    Inv L ((u.after c a.party a.Leads r y).core D') :=
  I.reply hG P M ⟨h1, by simp only [St.core, St.after, h2]; rfl, fun _ e => update_of_ne e .., nofun, h.1, h.2.1, h.2.2, fun _ => .inl,
    fun _ _ => .inl, fun _ => id, nofun, .inl ⟨nofun, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem tri_emit (hG : G.Ok) (hP : Plants) (I : Inv L (u.core D)) (P : Pre (u.core D) c k a) (h1 : r.2.runs = u.w.runs.set c b)
    (h2 : r.2.tags.head? = some τ) (M : Moved a b a.dg.2.length k r.1 (some τ)) (hR : u.cr.length < G.R) {m} (hm : r.1 = some m) :
    TriS ρ s L (u.after c a.party a.Leads r) (emit a.party a.dg ⟨m.1, some τ.echo, fun j => τ.dealing j⟩) (emit a.party a.dg ⟨m.1, some τ.echo, m.2⟩)
      fun x x' u' => x = x' ∧ u'.cr.length ≤ u.cr.length + 1 ∧ ∀ D', Fits u D D' c → Inv L (u'.core D') := by
  refine TriS.ite (tri_open hG hP I P h1 h2 M hR) ?_
  rintro x _ u₁ ⟨rfl, y, g1, g2, g3, g4, g5, g6, g7⟩
  refine Tri.bind (Tri.mapM (fun _ _ u' => ∃ T, u' = { u₁ with tags := T } ∧ ∀ z, T z ≠ none → u₁.tags z ≠ none ∨
    ∃ j, z = .inl (τ.echo, a.party, j, between a.party j a.dg, x)) ?_ _ [] u₁ ⟨_, rfl, fun _ => .inl⟩) ?_
  · rintro j l acc _ ⟨T, rfl, h⟩
    refine (tri_tag _ _ _ _ _).mono ?_
    rintro t _ _ ⟨rfl, T', rfl, h'⟩
    exact ⟨rfl, T', rfl, fun z hz => (h' z hz).elim (h z) fun e => .inr ⟨j, e⟩⟩
  rintro ts _ _ ⟨rfl, T, rfl, hT⟩
  have fin (S : Name G × Party G × Party G → Option (Dealt × Dealt)) (s1 : ∀ p y, S p = some y → u.seals p = some y ∨ τ.echo = .one ∧ ∃ j, p = (nameOf a.dg, a.party, j) ∧ τ.dealing j = y.2)
      (s2 : ∀ p, u.seals p ≠ none → S p ≠ none)
      (s3 : τ.echo = .one → a.party ∈ a.dg.1.old → ∀ j ∈ a.dg.1.new.erase a.party \ G.C, S (nameOf a.dg, a.party, j) ≠ none) (D') (h : Fits u D D' c) :
      Inv L (({ u₁ with tags := T, seals := S } : St K Γ).core D') :=
    I.reply hG P (M.recoin a.Leads y) ⟨g1.trans h1, g2, fun _ e => (congrFun g3 _).trans (update_of_ne e ..),
      by rintro _ ⟨⟩; exact (congrFun g3 _).trans (update_self ..), h.1, h.2.1, h.2.2,
      fun z hz => (hT z hz).imp (fun h e => h ((congrFun g4 z).trans e)) fun ⟨j, e⟩ => ⟨_, rfl, j, x, e⟩,
      fun p y h => (s1 p y h).imp id fun h => ⟨_, rfl, h⟩, s2, by rintro _ ⟨⟩; exact s3,
      g7.imp id fun ⟨v, last, l⟩ => ⟨_, v, last, rfl, l.of_eq rfl rfl rfl rfl rfl rfl⟩⟩
  refine Tri.ite (Q := fun x x' u' => x = x' ∧ u'.cr = u₁.cr ∧ ∀ D', Fits u D D' c → Inv L (u'.core D')) ?_ ?_
  swap
  · rintro _ _ u' ⟨rfl, e, h⟩
    exact .pure ⟨rfl, e ▸ g6, h⟩
  split_ifs with q
  swap
  · exact .pure ⟨rfl, rfl, fin u₁.seals (fun _ _ h => .inl (g5 ▸ h)) (fun _ h => g5 ▸ h) fun e o => absurd ⟨e, o⟩ q⟩
  refine (Tri.mapM (fun l _ u' => l.Nodup ∧ (∀ j ∈ l, j ∈ a.dg.1.new) ∧ ∃ S, u' = { u₁ with tags := T, seals := S } ∧
    (∀ p y, S p = some y → u.seals p = some y ∨ τ.echo = .one ∧ ∃ j, p = (nameOf a.dg, a.party, j) ∧ τ.dealing j = y.2) ∧
    (∀ p, u.seals p ≠ none → S p ≠ none) ∧ (∀ j ∈ l, S (nameOf a.dg, a.party, j) = none) ∧
    ∀ j ∈ a.dg.1.new.erase a.party \ G.C, j ∉ l → S (nameOf a.dg, a.party, j) ≠ none) ?_ _ [] _
    ⟨sort_nodup .., fun j hj => mem_of_mem_erase ((mem_sort _).1 hj), u₁.seals, rfl, fun _ _ h => .inl (g5 ▸ h), fun _ h => g5 ▸ h,
      fun j _ => ?_, fun j hj h => absurd ((mem_sort _).2 (mem_sdiff.1 hj).1) h⟩).mono ?_
  · rintro j l acc _ ⟨nd, sub, S, rfl, s1, s2, s3, s4⟩
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    refine (tri_encrypt _ _ j (fun hj => (M.tag τ rfl).2.2.2.2 m hm j (sub j (by simp)) hj) (s3 j (by simp))).mono ?_
    rintro x _ _ ⟨rfl, ⟨hj, rfl⟩ | ⟨hj, S', rfl, t1, t2⟩⟩ <;> refine ⟨rfl, nd, fun i h => sub i (by simp [h]), _, rfl, ?_⟩
    · exact ⟨s1, s2, fun i h => s3 i (by simp [h]), fun i hi h => s4 i hi (by
        simp only [List.mem_cons, not_or]; exact ⟨fun e => (mem_sdiff.1 hi).2 (e ▸ hj), h⟩)⟩
    have ne {i} (h : i ≠ j) : S' (nameOf a.dg, a.party, i) = S (nameOf a.dg, a.party, i) := t2 _ (by simp [h])
    refine ⟨fun p y h => ?_, fun p h => ?_, fun i h => (ne fun e => nj (e ▸ h)).trans (s3 i (by simp [h])), fun i hi h => ?_⟩
    · by_cases e : p = (nameOf a.dg, a.party, j)
      · subst e; cases t1.symm.trans h; exact .inr ⟨q.1, j, rfl, rfl⟩
      · exact s1 p y ((t2 p e).symm.trans h)
    · by_cases e : p = (nameOf a.dg, a.party, j)
      · rw [e, t1]; nofun
      · rw [t2 p e]; exact s2 p h
    · by_cases e : i = j
      · rw [e, t1]; nofun
      · rw [ne e]; exact s4 i hi (by simp [e, h])
  · rw [g5]
    refine Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_
    obtain ⟨τ', m', p, e, nm, -⟩ := I.sealed _ _ _ _ hy
    exact P.new I ((M.tag τ rfl).2.2.2.1 (by simp [q.1])).1 (by simp [q.1]) m' p nm (e.trans q.1.symm)
  · rintro _ _ _ ⟨rfl, -, -, S, rfl, s1, s2, -, s4⟩
    exact ⟨rfl, rfl, fin S s1 s2 fun _ _ j hj => s4 j hj (by simp)⟩
end MoulinUnaided.EngineWire
