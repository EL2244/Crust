import GyreHelped.Links.Proof.Route.Ghost
/-! # Places: where a cell is read, that two cells share none, and that its law is the cell's -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {cap : Cap p}

theorem role_inl (j : Fin p.M) : role (party (.inl j : Role p)) = .inl j := Equiv.symm_apply_apply ..
theorem role_inr (i : Fin p.N) : role (party (.inr i : Role p)) = keyDealer i := Equiv.symm_apply_apply ..
theorem role_inj : Injective (role (p := p)) := finSumFinEquiv.symm.injective
theorem holderOf_dealer (i : Fin p.N) : holderOf (keyDealer i) = some i := by
  unfold keyDealer; split
  · next h => simp only [holderOf]; rw [dif_pos ⟨h.1, i.2⟩]
  · rfl
theorem inl_of_party {a b : Fin p.M} (h : party (.inl a : Role p) = party (.inl b)) : a = b := by
  have := congrArg role h; rw [role_inl, role_inl] at this; exact Sum.inl.inj this
theorem inr_of_party {a b : Fin p.N} (h : party (.inr a : Role p) = party (.inr b)) : a = b := by
  have := congrArg (fun x => holderOf (role x)) h
  simp only [role_inr, holderOf_dealer] at this; exact Option.some.inj this
theorem party_of_helper {a : Party p} {j} (h : (role a).helper = some j) : a = party (.inl j) := by
  refine role_inj ?_
  rw [role_inl]
  cases e : role a <;> rw [e] at h <;> cases h; rfl
theorem party_of_holder {a : Party p} (ha : a ∈ (net p L).members) {i} (h : holderOf (role a) = some i) : a = party (.inr i) := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 ha
  cases x with
  | inr i' => rw [role_inr, holderOf_dealer] at h; cases h; rfl
  | inl j =>
    rw [role_inl, holderOf] at h
    split at h
    · next e =>
      cases h
      refine role_inj ?_
      rw [role_inl, role_inr, keyDealer, dif_pos ⟨e.1, j.2⟩]
    · cases h

namespace Core
variable {c c' : Core p}
/-- The cell `x` is the one that the ideal name `w` stands for. -/
def From (c : Core p) : Near p L → Own p L κ → Prop
  | .slot r (.inl d) k a b, x => ∃ rid a' b', x = .inr (.inr (.use r a' b' (.deal rid k))) ∧
      c.get rid = some (.batch ⟨r, d.1, d.2⟩ []) ∧ role a' = a ∧ role b' = b
  | .slot r (.inr _) k a b, x => ∃ a' b', x = .inr (.inr (.use r a' b' (.keyDeal r k))) ∧ role a' = a ∧ role b' = b
  | .key r i, x => x = .inr (.inr (.use r (party (.inr i)) (party (.inr i)) (.key r)))
  | .blind r j, x => x = .inr (.inr (.use r (party (.inl j)) (party (.inl j)) (.blind r)))
  | .coin (.inl y, t), x => ∃ d, x = .inl (.coin d t) ∧ c.get d = some (.batch y.1 y.2)
  | .coin (.inr y, t), x => ∃ d, x = .inl (.coin d t) ∧ c.get d = some (.key y.1 y.2)
  | .g y, x => ∃ d, x = .inl (.lock d y.2.1 y.2.2) ∧ c.get d = some (.d3 y.1)
  | .stream lb g i j, x => ∃ d, x = .inr (.inr (.use lb.rid.run (party (.inl i)) (party (.inr j)) (.handoff d g))) ∧
      c.get d = some (.label lb)
  | .pad1 m i j, x => ∃ d, x = .inr (.inr (.use m.1.1.rid.run (party (.inr i)) (party (.inr j)) (.pad1 d))) ∧ c.get d = some (.d1 m)
  | .pad2 m i j, x => ∃ d, x = .inr (.inr (.use m.1.1.rid.run (party (.inr i)) (party (.inr j)) (.pad2 d))) ∧ c.get d = some (.d2 m)
  | .pad3 m i j, x => ∃ d, x = .inr (.inr (.use m.1.1.rid.run (party (.inr i)) (party (.inr j)) (.pad3 d))) ∧ c.get d = some (.d3 m)
  | .draw m j, x => ∃ d, x = .inr (.inr (.use m.1.1.rid.run (party (.inr j)) (party (.inr j)) (.draw d))) ∧ c.get d = some (.d3 m)
theorem From.unique (hc : c.Inj) {w : Near p L} {x y : Own p L κ} (h : c.From w x) (h' : c.From w y) : x = y := by
  match w, h, h' with
  | .slot r (.inl d) k a b, ⟨_, _, _, e1, e2, e3, e4⟩, ⟨_, _, _, f1, f2, f3, f4⟩ =>
    rw [e1, f1, hc _ _ _ (by simp) e2 f2, role_inj (e3.trans f3.symm), role_inj (e4.trans f4.symm)]
  | .slot r (.inr d) k a b, ⟨_, _, e1, e3, e4⟩, ⟨_, _, f1, f3, f4⟩ =>
    rw [e1, f1, role_inj (e3.trans f3.symm), role_inj (e4.trans f4.symm)]
  | .key .., h, h' | .blind .., h, h' => exact h.trans h'.symm
  | .coin (.inl _, _), ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ | .coin (.inr _, _), ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ | .g _, ⟨_, e1, e2⟩, ⟨_, f1, f2⟩
  | .stream .., ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ | .pad1 .., ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ | .pad2 .., ⟨_, e1, e2⟩, ⟨_, f1, f2⟩
  | .pad3 .., ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ | .draw .., ⟨_, e1, e2⟩, ⟨_, f1, f2⟩ => rw [e1, f1, hc _ _ _ (by simp) e2 f2]
theorem from_value {r : Run p} {a b : Party p} (ha : a ∈ (net p L).members) (hb : b ∈ (net p L).members) {y : Value p} {w}
    (h : c.value (L := L) r a b y = some w) : c.From (κ := κ) w.1 (.inr (.inr (.use r a b y))) := by
  cases y with
  | deal rid k =>
    obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split at h
      · next R e' => cases h; subst e'; exact ⟨rid, a, b, rfl, e, rfl, rfl⟩
      · cases h
    · cases h
  | keyDeal r' k =>
    simp only [value] at h; split at h
    · next e => cases h; subst e; exact ⟨a, b, rfl, rfl, rfl⟩
    · cases h
  | key r' =>
    simp only [value] at h; split at h
    · next e =>
      obtain ⟨i, e', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := e
      rw [From, ← party_of_holder ha e']
    · cases h
  | blind r' =>
    simp only [value] at h; split at h
    · next e =>
      obtain ⟨i, e', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := e
      rw [From, ← party_of_helper e']
    · cases h
  | handoff lab g =>
    obtain ⟨lb, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next e' =>
      obtain ⟨i, e1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨j, e2, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨lab, by rw [e', ← party_of_helper e1, ← party_of_holder hb e2], label_eq.1 e⟩
    · cases h
  | pad1 d | pad2 d | pad3 d =>
    obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split at h
      · next e' =>
        obtain ⟨i, e1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨j, e2, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨d, by rw [e', ← party_of_holder ha e1, ← party_of_holder hb e2], e⟩
      · cases h
    · cases h
  | draw d =>
    obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split at h
      · next e' =>
        obtain ⟨j, e2, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨e', rfl⟩ := e'
        exact ⟨d, by rw [e', ← party_of_holder ha e2], e⟩
      · cases h
    · cases h
/-- A cell is read at its own place, or at an ideal name that stands for it. -/
theorem place_cases (c : Core p) (x : Own p L κ) :
    c.place x = ⟨.inl x, rfl⟩ ∨ ∃ w h, c.place x = ⟨.inr w, h⟩ ∧ c.From w x := by
  rcases x with (y | ⟨d, t⟩ | ⟨d, j, g⟩) | y | _ | _ | ⟨r, a, b, y⟩ | _ | _ <;> try exact .inl rfl
  · simp only [place]
    cases e : c.coin d t with
    | none => exact .inl rfl
    | some y =>
      refine .inr ⟨.coin y, rfl, rfl, ?_⟩
      obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases m <;> cases e2 <;> exact ⟨d, rfl, e1⟩
  · simp only [place]
    cases e : c.lock d j g with
    | none => exact .inl rfl
    | some y =>
      refine .inr ⟨.g y, rfl, rfl, ?_⟩
      obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases m <;> cases e2 <;> exact ⟨d, rfl, e1⟩
  · simp only [place]
    cases e : (c.value r a b y).filter fun _ => a ∈ (net p L).members ∧ b ∈ (net p L).members with
    | none => exact .inl rfl
    | some w =>
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      have e2 := @of_decide_eq_true _ (_) e2
      exact .inr ⟨w.1, w.2, rfl, from_value e2.1 e2.2 e1⟩
theorem place_inl {x y : Own p L κ} (h : (c.place x).1 = .inl y) : x = y := by
  rcases c.place_cases x with e | ⟨w, _, e, -⟩ <;> rw [e] at h <;> cases h; rfl
theorem place_inj (hc : c.Inj) {x y : Own p L κ} (h : (c.place x).1 = (c.place y).1) : x = y := by
  rcases c.place_cases x with e | ⟨w, _, e, f⟩
  · rw [e] at h; exact (place_inl h.symm).symm
  · rcases c.place_cases y with e' | ⟨w', _, e', f'⟩ <;> rw [e, e'] at h <;> cases h
    exact f.unique hc f'
theorem place_fresh {x : Own p L κ} (h : x.Fresh) : c.place x = ⟨.inl x, rfl⟩ := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
/-- A place reads the record only at the digest that the cell names. -/
theorem place_congr {x : Own p L κ} (h : ∀ e, x.names = some e → c.get e = c'.get e) : c.place x = c'.place x := by
  rcases x with (y | ⟨d, t⟩ | ⟨d, j, g⟩) | y | _ | _ | ⟨r, a, b, y⟩ | _ | _ <;> try rfl
  · simp only [place, coin, h d rfl]
  · simp only [place, lock, h d rfl]
  · have : c.value (L := L) r a b y = c'.value r a b y := by
      cases y <;> simp only [value, label] <;> rw [h _ rfl]
    simp only [place, this]

/-- A uniform law. -/
def Flat {A : Type} (l : PMF A) : Prop := ∃ (_ : Fintype A) (_ : Nonempty A), l = unif A
theorem flat_unif (A : Type) [Fintype A] [Nonempty A] : Flat (unif A) := ⟨‹_›, ‹_›, rfl⟩
theorem Flat.cast {A B : Type} {l : PMF A} {l' : PMF B} (h : Flat l) (h' : Flat l') (e : A = B) : l.map (cast e) = l' := by
  subst e
  obtain ⟨i, j, rfl⟩ := h; obtain ⟨i', j', rfl⟩ := h'
  cases Subsingleton.elim i i'
  exact PMF.map_id _
theorem flat_far (x : Far p L κ) : Flat x.law := by
  rcases x with ((_ | _ | _) | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Far.law, Own.law, In.law, Net.Cell.law, Net.Raw.law, Net.Hidden.law, Near.law] <;> exact flat_unif _
theorem place_law (c : Core p) (x : Own p L κ) : (Far.law (c.place x).1).map (cast (c.place x).2) = x.law :=
  (flat_far _).cast (flat_far (.inl x)) _
end Core
end GyreHelped.Links
