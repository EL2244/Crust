import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Box.GateMean
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} (O : Table)

theorem member_rest (K : Known) {v v' : Noise} (h : v'.2 = v.2) (u : Run G) (b : PartyRun G) :
    K.member v' u b = K.member v u b := by
  obtain ⟨_, _⟩ := v; obtain ⟨_, _⟩ := v'; cases h; rfl
structure Grows (D : Duo G) (n : Noises G) (D' : Duo G) (n' : Noises G) (u : Run G) : Prop where
  runs : D'.1.s.runs = D.1.s.runs ++ [u]
  member : ∀ r ≠ D.1.s.runs.length, D'.1.s.place r = D.1.s.place r
  waves : D'.1.s.requests = D.1.s.requests
  held : ∀ r ≠ D.1.s.runs.length, D'.1.s.held r = D.1.s.held r
  started : ∀ a ∈ D.1.s.requests, a.run < D.1.s.runs.length
  known : ∀ r u', D.1.s.runs[r]? = some u' → D'.known O n' r u' = D.known O n r u'
  rest : ∀ r ≠ D.1.s.runs.length, (nth n' r).2 = (nth n r).2
variable {O} {D D' : Duo G} {n n' : Noises G} {u : Run G}
theorem Grows.old (g : Grows O D n D' n' u) {r : ℕ} (hr : r ≠ D.1.s.runs.length) : D'.1.s.runs[r]? = D.1.s.runs[r]? := by
  rw [g.runs]
  rcases lt_or_gt_of_ne hr with h | h
  · exact List.getElem?_append_left h
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
theorem Grows.new (g : Grows O D n D' n' u) : D'.1.s.runs[D.1.s.runs.length]? = some u := by rw [g.runs]; simp
theorem Grows.plus (g : Grows O D n D' n' u) {M : ℕ → Party G → PartyRun G} {H : ℕ → Party G → Held}
    (hM : ∀ r ≠ D.1.s.runs.length, M r = (D.plus O n).place r) (hH : ∀ r ≠ D.1.s.runs.length, H r = (D.plus O n).held r)
    (hM' : ∀ j, let r := D.1.s.runs.length; M r j = if lead u.parties = some j then
      (D'.known O n' r u).member (nth n' r) u (D'.1.s.place r j) else D'.1.s.place r j)
    (hH' : ∀ j, let r := D.1.s.runs.length; H r j = D'.1.s.held r j + (D'.known O n' r u).held (nth n' r) u j) :
    { D'.1.s with place := M, requests := (D.plus O n).requests, held := H } = D'.plus O n' := by
  have e1 : M = (D'.plus O n').place := funext₂ fun r j => by
    by_cases hr : r = D.1.s.runs.length
    · subst hr
      rw [hM' j, Duo.plus_member, Duo.onMember, g.new]
    · rw [hM r hr, Duo.plus_member, Duo.plus_member, g.member r hr, Duo.onMember, Duo.onMember, g.old hr]
      cases hu : D.1.s.runs[r]? with
      | none => rfl
      | some u' => simp only [g.known r u' hu, member_rest _ (g.rest r hr)]
  have e2 : (D.plus O n).requests = (D'.plus O n').requests := by
    rw [Duo.plus_waves, Duo.plus_waves, g.waves]
    refine List.map_congr_left fun a ha => ?_
    have hr := (g.started a ha).ne
    rw [Duo.onWave, Duo.onWave, g.old hr]
    cases hu : D.1.s.runs[a.run]? with
    | none => rfl
    | some u' => simp only [g.known _ u' hu, Known.wave_congr _ (congrArg (·.2.2.2.2.2) (g.rest _ hr))]
  have e3 : H = (D'.plus O n').held := funext₂ fun r j => by
    by_cases hr : r = D.1.s.runs.length
    · subst hr
      rw [hH' j, Duo.plus_held O _ g.new]
    · rw [hH r hr]
      cases hu : D.1.s.runs[r]? with
      | none => rw [Duo.plus_held_none O _ hu, Duo.plus_held_none O _ ((g.old hr).trans hu), g.held r hr]
      | some u' =>
        rw [Duo.plus_held O _ hu, Duo.plus_held O _ ((g.old hr).trans hu), g.held r hr, g.known r u' hu,
          Known.held_congr _ (congrArg (·.1) (g.rest r hr)) (congrArg (·.2.1) (g.rest r hr))]
  rw [e1, e2, e3]
  rfl

theorem holder_set {m : Sim G} {l : List KeyState} {of : ℕ} (h : of < l.length) (k : KeyState) :
    Duo.holder (m, l.set of k) of = k := by simp [Duo.holder, h]
theorem holder_ne {m m' : Sim G} {l : List KeyState} {of i : ℕ} (h : i ≠ of) (k : KeyState) :
    Duo.holder (m, l.set of k) i = Duo.holder (m', l) i := by simp [Duo.holder, List.getElem?_set_ne h.symm]
theorem holder_append {m m' : Sim G} {l : List KeyState} {i : ℕ} (h : i < l.length) (k : KeyState) :
    Duo.holder (m, l ++ [k]) i = Duo.holder (m', l) i := by simp [Duo.holder, List.getElem?_append_left h]
theorem set_holder (D : Duo G) {of : ℕ} (h : of < D.2.length) : D.2.set of (D.holder of) = D.2 := by
  simp [Duo.holder, h]
theorem holder_mem (D : Duo G) {of : ℕ} (h : of < D.2.length) : D.holder of ∈ D.2 :=
  List.mem_of_getElem? (Duo.holder_at h)
theorem known_ext {r : ℕ} (hs : (D'.holder u.of).s = (D.holder u.of).s) (hq : (D'.holder u.of).shown = (D.holder u.of).shown)
    (ht : ∀ i, (D'.holder u.of).tries.get (blockNo r i) i.2 = (D.holder u.of).tries.get (blockNo r i) i.2)
    (hk : (nth n' u.of).1 = (nth n u.of).1) (h1 : D'.1.told r = D.1.told r) (h2 : D'.1.notes r = D.1.notes r) :
    D'.known O n' r u = D.known O n r u := by
  have e : D'.try u.of r = D.try u.of r := funext fun i => by rw [Duo.try, Duo.try, ht]
  unfold Duo.known Noise.tk
  dsimp only
  rw [hs, hq, e, hk, h1, h2]
theorem lt_of_run {r : ℕ} (h : D.1.s.runs[r]? = some u) : r < D.1.s.runs.length := (List.getElem?_eq_some_iff.1 h).1
theorem started_lt (f : D.Facts O) : ∀ a ∈ D.1.s.requests, a.run < D.1.s.runs.length := fun a ha => by
  obtain ⟨_, _, h⟩ := f.started a ha
  exact lt_of_run h
theorem lookup_none {γ : Type} {j : ℕ} {L : List (ℕ × γ)} (h : ∀ x ∈ L, x.1 ≠ j) : L.lookup j = none := by
  rw [List.lookup_eq_none_iff]
  exact fun x hx => by simpa using (h x hx).symm

theorem record_shares {key : StoredShare} (hk : D.Has O key) (n : Noises G) : ∃ ψ ψq, ∀ j,
    (D.plus O n).sh key j = D.1.s.sh key j +
      curve Moulin.Fp key.home (whole (G.cls key.home).row (D.holder key.of).s (nth n key.of).1) ψ j ∧
    (D.plus O n).sq key j = D.1.s.sq key j + curve Fq key.home (modq (D.holder key.of).s.1) ψq j := by
  obtain ⟨u, hu, hy, h1, h2⟩ := hk.run
  refine ⟨(nth n key.run).ψ, (nth n key.run).ψq, fun j => ?_⟩
  rw [State.sh, State.sq, State.sh, State.sq, Duo.plus_held O n hu, ← h1, ← h2]
  cases u with
  | batch => exact hy.elim
  | keygen => exact ⟨add_right_comm _ _ _, add_right_comm _ _ _⟩
  | reshare => exact ⟨add_right_comm _ _ _, add_right_comm _ _ _⟩
theorem padded {F V : Type} [CommRing F] [Inv F] [AddCommGroup V] [Module F V] {P : Finset (Party G)} {h : Party G}
    (e : lead P = some h) {c : Party G → V} {k : V} (hc : ∑ j ∈ P \ G.C, weight F P j • c j = k) (π : Streams G V)
    (x : V) {j : Party G} (hj : j ∈ P \ G.C) :
    weight F P j • (x + c j) + pad (π + fan h fun j => weight F P j • c j) P j =
      weight F P j • x + pad π P j + if j = h then k else 0 := by
  rw [← pad_fan e hc hj, pad_add, smul_add]
  abel
end MoulinUnaided.Box.Gate
