import RimeCapped.Levers.Proof.Any.Front.Mid
/-! # Any T of N: facts on the state of the middle game -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G}

/-- Facts on the record of a session. -/
structure Rec.Well (u : Rec G) : Prop where
  stage : u.stage = 0 ∨ u.stage = u.passed
  passed : 1 ≤ u.passed ∧ u.passed ≤ 5
  honest : u.i ∉ G.C.1
  listed : 2 ≤ u.passed → ∃ S n, u.S = some S ∧ S.at n = u.i ∧ u.list n = (u.cm, u.cm')
  two : u.passed = 2 → u.last = u.vw
  three : u.passed = 3 → u.last = u.vw'
  kept : 3 ≤ u.passed → ∀ j, ∀ k ∈ u.kept j, (u.es j).isSome ∧ k.y.1 = (u.y j).1
  live : 4 ≤ u.passed → u.mu.length = 64 ∧ ∀ j, (u.live j).isSome → (u.kept j).isSome
/-- The runs of Commit have numbers of their own. -/
structure St.Shape (t : St G) : Prop where
  nodup : (t.all.map (·.run)).Nodup
  lt : ∀ u ∈ t.all, u.run < t.count
  length : t.all.length ≤ t.count
  gid : 0 < t.count → t.gid.isSome
  dead : ∀ u ∈ t.dead, u.stage = 0 ∧ u.passed = 0
/-- Facts that hold as long as the records agree. -/
structure St.Sane (t : St G) : Prop where
  shape : t.Shape
  well : ∀ u ∈ t.sessions, u.Well
  keyed : t.gid.isSome → t.key.isSome
  room : ∀ u ∈ t.sessions, 2 ≤ u.passed → u.first + G.ρ.ns ≤ (t.books u.i).next
  /-- All honest signers have opened a joined view. -/
  joined : ∀ vw, ∀ J ∈ t.joined vw, (∃ u ∈ t.sessions, 2 ≤ u.passed ∧ u.vw = vw ∧ u.S = some J.S ∧ u.list = J.list ∧ u.sums = J.sums ∧ u.pk = J.pk ∧ u.file = J.file) ∧
    ∀ l ∈ J.S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 2 ≤ v.passed ∧ v.vw = vw
  /-- All honest signers have revealed an aimed view, and the record that aimed it is one of theirs. -/
  aims : ∀ vw, ∀ X ∈ t.aims vw, (∃ u ∈ t.sessions, 4 ≤ u.passed ∧ u.last = vw ∧ u.S = some X.S ∧ (t.joined u.vw).isSome ∧
    X.lead = { u with stage := 4, passed := 4, ready := X.lead.ready }) ∧ ∀ l ∈ X.S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = vw
  ready : ∀ u ∈ t.sessions, u.passed = 5 → ∃ X ∈ t.aims u.last, ∀ j, ∀ r ∈ u.ready j, u.target X j = some r
  tags : ∀ vw i l, t.tags (vw, i, l) ≠ none → ∃ v ∈ t.sessions, v.i = i ∧ 4 ≤ v.passed ∧ v.last = vw
  done : ∀ vw j, ∀ l ∈ t.done (vw, j), ∃ v ∈ t.sessions, v.i = l ∧ v.passed = 5 ∧ v.last = vw ∧ (v.ready j).isSome ∧
    v.first + j % G.ρ.ns ∉ (t.books l).slots
  zero : ∀ z, t.done z = ∅ → t.given z = 0 ∧ t.owed z = 0
  buried : ∀ u ∈ t.dead, u.i ∉ G.C.1
/-- The Signs that can still be run: attempts that holders may still open, and sessions between Open and Sign. -/
def St.left (t : St G) : ℕ := ∑ i ∈ G.C.1ᶜ, (G.ρ.Qa - (t.books i).att) + t.sessions.countP fun u => 2 ≤ u.stage ∧ u.stage ≤ 4
/-- The move is a Sign on a session that has passed Reveal. -/
def St.tested (t : St G) : Move G → ℕ
  | .sign h .. => if ∃ u ∈ t.sessions[h]?, u.stage = 4 then 1 else 0
  | _ => 0
/-- Each session is gone or waits for its next step. -/
def St.Steady (t : St G) : Prop := ∀ u ∈ t.sessions, u.stage = 0 ∨ u.stage = u.passed
/-- What each move keeps. -/
def Keeps : Prop := ∀ G : Sharing, 1 ≤ G.ρ.ns → G.ρ.ns ≤ G.ρ.K → ∀ (D : Draws G) a key m t T, ∀ r ∈ (answer D a key m (t, T)).support,
  (t.Steady → r.2.1.Steady ∧ (r.2.1.Sound → t.Sound)) ∧ (t.Sane → r.2.1.Sound → r.2.1.Sane) ∧ (t.Sane → r.2.1.left + t.tested m ≤ t.left) ∧
    r.2.1.count ≤ t.count + (!m.isOracle).toNat ∧ ((∀ i, m ≠ .commit i) → r.2.1.count = t.count)

/-! ## Small facts -/
variable {t : St G} {u v : Rec G} {h : ℕ}
theorem Signers.at_inj (S : Signers G) : Injective S.at := (S.1.orderEmbOfFin S.2).injective
theorem Signers.at_mem (S : Signers G) (n : Fin G.ρ.T) : S.at n ∈ S.1 := S.1.orderEmbOfFin_mem S.2 n
theorem Signers.exists_at {S : Signers G} {i : Party G} (hi : i ∈ S.1) : ∃ n, S.at n = i := by
  have : i ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [range_orderEmbOfFin]; exact hi
  exact this
theorem Signers.card_le (S : Signers G) : G.ρ.T ≤ G.N := by simpa [S.2] using card_le_univ S.1
theorem place_eq_some {S : Signers G} {i : Party G} {n : Fin G.ρ.T} : place S i = some n ↔ S.at n = i := by
  refine ⟨fun e => by simpa using List.find?_some e, fun e => ?_⟩
  rcases c : place S i with _ | m
  · simpa [e] using List.find?_eq_none.1 c n (List.mem_finRange n)
  · exact congrArg some (Signers.at_inj S ((by simpa using List.find?_some c : S.at m = i).trans e.symm))
theorem place_eq_none {S : Signers G} {i : Party G} : place S i = none ↔ ∀ n, S.at n ≠ i := by
  simp [place, List.find?_eq_none]
theorem St.mem_all (hu : u ∈ t.sessions) : u ∈ t.all := List.mem_append_left _ hu
theorem St.Shape.eq (hs : t.Shape) (hu : u ∈ t.all) (hv : v ∈ t.all) (e : u.run = v.run) : u = v :=
  List.inj_on_of_nodup_map hs.nodup hu hv e
theorem St.Shape.ne (hs : t.Shape) {h h' : ℕ} (hu : t.sessions[h]? = some u) (hv : t.sessions[h']? = some v) (e : h ≠ h') : u.run ≠ v.run := fun c => by
  have n : t.sessions.Nodup := (List.Nodup.of_map _ hs.nodup).of_append_left
  cases hs.eq (St.mem_all (List.mem_of_getElem? hu)) (St.mem_all (List.mem_of_getElem? hv)) c
  exact e ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hu).1 n).1 (hu.trans hv.symm))
/-- The sessions after one has changed. -/
theorem St.mem_put (hs : t.Shape) (hu : t.sessions[h]? = some u) {u' : Rec G} :
    v ∈ (t.put h u').sessions ↔ v = u' ∨ v ∈ t.sessions ∧ v.run ≠ u.run := by
  have hl := (List.getElem?_eq_some_iff.1 hu).1
  simp only [St.put, List.mem_iff_getElem?, List.getElem?_set]
  constructor
  · rintro ⟨n, e⟩
    split_ifs at e with c
    · exact .inl (Option.some.inj e).symm
    · exact .inr ⟨⟨n, e⟩, hs.ne e hu (Ne.symm c)⟩
  · rintro (rfl | ⟨⟨n, e⟩, c⟩)
    · exact ⟨h, by simp [hl]⟩
    · exact ⟨n, by rw [if_neg fun q => by subst q; cases hu.symm.trans e; exact c rfl]; exact e⟩
theorem St.mem_put_all (hs : t.Shape) (hu : t.sessions[h]? = some u) {u' : Rec G} :
    v ∈ (t.put h u').all ↔ v = u' ∨ v ∈ t.all ∧ v.run ≠ u.run := by
  rw [St.all, List.mem_append, St.mem_put hs hu, St.all, List.mem_append, or_assoc, or_and_right]
  refine or_congr_right (or_congr_right ⟨fun c => ⟨c, fun e => ?_⟩, And.left⟩)
  have m := List.mem_of_getElem? hu
  cases hs.eq (List.mem_append_right _ c) (St.mem_all m) e
  exact (List.nodup_append.1 (List.Nodup.of_map _ hs.nodup)).2.2 _ m _ c rfl
theorem St.Shape.put (hs : t.Shape) (hu : t.sessions[h]? = some u) {u' : Rec G} (e : u'.run = u.run) : (t.put h u').Shape := by
  have m : (t.put h u').all.map (·.run) = t.all.map (·.run) := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    simp only [St.all, St.put, List.map_append, List.map_set, e]
    rw [← List.getElem_map (fun u : Rec G => u.run) (h := by simpa using hl), List.set_getElem_self]
  refine ⟨m ▸ hs.nodup, fun v hv => ?_, by simpa [St.all, St.put] using hs.length, hs.gid, hs.dead⟩
  rcases (St.mem_put_all hs hu).1 hv with rfl | c
  · exact e ▸ hs.lt u (St.mem_all (List.mem_of_getElem? hu))
  · exact hs.lt v c.1
theorem Rec.Well.mem (w : u.Well) (h2 : 2 ≤ u.passed) {S : Signers G} (hS : u.S = some S) : u.i ∈ S.honest := by
  obtain ⟨S', n, e, e', -⟩ := w.listed h2
  cases hS.symm.trans e
  exact mem_sdiff.2 ⟨e' ▸ Signers.at_mem S n, w.honest⟩
/-- A party has one session on a view. -/
theorem St.Sane.one_view (s : t.Sane) (o : t.Sound) (hu : u ∈ t.sessions) (hv : v ∈ t.sessions) (h2 : 2 ≤ u.passed) (h2' : 2 ≤ v.passed)
    (e : u.vw = v.vw) (ei : u.i = v.i) : u = v := by
  obtain ⟨S, n, a1, a2, a3⟩ := (s.well u hu).listed h2
  obtain ⟨S', n', b1, b2, b3⟩ := (s.well v hv).listed h2'
  obtain ⟨c1, c2, -⟩ := o.view u hu v hv h2 h2' e
  cases a1.symm.trans (c1.trans b1)
  cases Signers.at_inj S (a2.trans (ei.trans b2.symm))
  exact s.shape.eq (St.mem_all hu) (St.mem_all hv) (o.cm u hu v hv ei (congrArg Prod.fst (a3.symm.trans (c2 ▸ b3))))
theorem St.Sane.one_last (s : t.Sane) (o : t.Sound) (hu : u ∈ t.sessions) (hv : v ∈ t.sessions) (h4 : 4 ≤ u.passed) (h4' : 4 ≤ v.passed)
    (e : u.last = v.last) (ei : u.i = v.i) : u = v :=
  s.one_view o hu hv (by omega) (by omega) (o.last u hu v hv h4 h4' e).1 ei
theorem sane_start : (St.start : St G).Sane := by
  constructor <;> try simp [St.start]
  constructor <;> simp [St.all]
theorem left_start : (St.start : St G).left ≤ holders G * G.ρ.Qa := by
  simp only [St.left, St.start, Books.empty, Nat.sub_zero, sum_const, card_compl, G.C.2, Fintype.card_fin, smul_eq_mul, List.countP_nil, add_zero, holders]
  exact Nat.mul_le_mul_right _ (by omega)
end RimeCapped.Levers.Any.Middle
