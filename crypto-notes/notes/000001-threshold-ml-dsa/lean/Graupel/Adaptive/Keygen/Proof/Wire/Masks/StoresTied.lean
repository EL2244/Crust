import Graupel.Adaptive.Keygen.Proof.Wire.Masks.StoresReads
/-! # The layer hides the secrets of h: the relation after a store -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View honest)
open Graupel.Keygen.Links (Tools Seat Peer)
open Graupel.Keygen.Links.Trim (Inside)
open Graupel.Release (Entry)
open MoulinUnaided (shareBits shareBits_injective)
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {P : Stand} {k : Desk Λ} {z z' : Solo} {n n' : Notes Λ}
  {g g' g'' : Config (scheme F T N)} {l l' : List Entry} {i : Party} {x y : Party → Point} {L : Party → Option Point} {m : Bool}
  {K : Party × Party → Key} {w : Vault Λ} {b : Seat Λ} {d : Digest} {f : Party → Key}

/-- The state b follows the state a at a store. -/
structure Ends (a b : Seat Λ) : Prop where
  (me : b.me = a.me) (round : b.round = 32) (held : b.held = a.held) (draw : b.draw = a.draw) (points : b.points = a.points)
  (vow : b.vow = a.vow) (opening : b.opening = a.opening) (name : b.hist.1 = a.hist.1)
/-- The desk after party i has stored under the handle d. -/
abbrev stored (k : Desk Λ) (i : Party) (b : Seat Λ) (w : Vault Λ) (d : Digest) : Desk Λ := { k with
  seats := update k.seats i b, vault := w, said := update k.said i (update (k.said i) b.round (b.hist, b.view)), handle := d }
/-- The secrets that party i stores, from the keys f that it read for fallen peers. -/
def kept' (T N : ℕ) (P : Stand) (k : Desk Λ) (i : Party) (d : Digest) (f : Party → Key) : Secrets :=
  ⟨i, T, N, (k.seats i).view.table, d, coefficientElement fun a => (k.seats i).view.opened (.ok a) + (k.seats i).points.1 a,
    update (fun j => if Peer N i j then pick P k.fallen i j (f j) else 0) i (P.keys (i, i))⟩
def placed (g : Config (scheme F T N)) (i : Party) (p : Secrets) : Config (scheme F T N) :=
  ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩
theorem Keyed.pick {j κ κ'} (a : Keyed P k n i j κ) (a' : Looked k.fallen k.vault n i j (k.seats i).hist.1 κ') :
    pick P k.fallen i j κ' = κ := by
  unfold Keyed at a; unfold Hide.pick
  by_cases u : j ∈ k.fallen
  · obtain ⟨_, e1, rfl⟩ := (if_pos u).mp a
    obtain ⟨_, e2, rfl⟩ := a' u
    rw [if_pos u, Option.some.inj (e1.symm.trans e2)]
  · rw [if_neg u, (if_neg u).mp a]
/-- The stored state is the state of the game with one party, trimmed to the committee. -/
theorem kept_eq (lt : i.val < N) {p : Secrets} (own : p.keys i = P.keys (i, i))
    (form : p = ⟨i, T, N, (k.seats i).view.table, d,
      coefficientElement fun a => (k.seats i).view.opened (.ok a) + (k.seats i).points.1 a, p.keys⟩)
    (keys : ∀ j, Peer N i j → Keyed P k n i j (p.keys j)) (read : ∀ j, Peer N i j → Looked k.fallen k.vault n i j (k.seats i).hist.1 (f j)) :
    holding (E := E) (kept' T N P k i d f) = trimmed N (holding p) := by
  rw [form]
  refine congrArg (fun κ => holding ⟨i, T, N, _, d, _, κ⟩) (funext fun j => ?_)
  by_cases q : j = i
  · rw [q, update_self]; exact (own.symm.trans (if_pos lt).symm :)
  rw [update_of_ne q]
  by_cases s : j.val < N
  · exact (if_pos ⟨s, q⟩).trans (((keys j ⟨s, q⟩).pick (read j ⟨s, q⟩)).trans (if_pos s).symm)
  · exact (if_neg fun a => s a.1).trans (if_neg s).symm
section
variable (o : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
  (r : (k.seats i).round = 31) (hi : i ∈ honest N k.fallen) (ends : Ends (k.seats i) b)
  (names : Same k.vault w .names) (given : Same k.vault w .given) (pad : Same k.vault w .pad)
theorem stored_self : (stored k i b w d).seats i = b := update_self ..
theorem placed_self {p} : (placed g i p).state i = holding p := update_self ..
include ends in
theorem stored_round : ((stored k i b w d).seats i).round = 32 := (congrArg Seat.round stored_self).trans ends.round
include ends in
theorem stored_field {β : Type} (φ : Seat Λ → β) (s : φ b = φ (k.seats i)) (j) : φ ((stored k i b w d).seats j) = φ (k.seats j) := by
  by_cases q : j = i
  · rw [q]; exact (congrArg φ stored_self).trans s
  · exact congrArg φ (update_of_ne q ..)
include ends in
theorem stored_said (j) {ι} (q : ι ≠ 32) : (stored k i b w d).said j ι = k.said j ι := by
  show update k.said i _ j ι = _
  by_cases s : j = i
  · rw [s, update_self, ends.round, update_of_ne q]
  · rw [update_of_ne s]
include ends names in
theorem Keyed.stored {j j' κ} (a : Keyed P k n j j' κ) : Keyed P (stored k i b w d) n j j' κ := by
  have e1 := congrArg (·.1) names; have e3 := congrArg (·.2.2) names
  dsimp only [linked] at e1 e3
  unfold Keyed Vault.cell at *
  rw [stored_field ends (·.hist.1) ends.name j]
  dsimp only
  rwa [e1, e3]
include o points r hi ends names given pad in
/-- All parts of the relation but the states of signing. -/
theorem tied_store (grows : ∀ z y, n z = some y → n' z = some y) (hz : z' = { z with changed := true }) (y')
    (G : Games T N F P (stored k i b w d) n' (placed g i (kept' T N P k i d f)) g'') :
    Tied T N h F P (stored k i b w d, placed g i (kept' T N P k i d f), l) (veiled h (stored k i b w d) x y' L) (m, K, z', g'', l') n' := by
  subst hz
  have order := o.order; have sync := o.sync.holds grows
  dsimp only at order sync
  have other {j} (q : j ≠ i) : (stored k i b w d).seats j = k.seats j := update_of_ne q ..
  have ne {j} (q : ((stored k i b w d).seats j).round ≠ 32) : j ≠ i := by
    rintro rfl; exact q (stored_round ends)
  have ne' {j u} (q : ((stored k i b w d).seats j).round ≤ u) (p : u < 32 := by omega) : j ≠ i := ne (by omega)
  have early (q : k.named = false) : (stored k i b w d).seats h = k.seats h := other (by rintro rfl; have := order.waits q; omega)
  have listed : (L i).isSome := points.late i 31 (by omega) (by rw [← r, order.now i (by omega) (by omega)]; rfl)
  have later (ι) (a : 24 ≤ ι) (c : ((stored k i b w d).said h ι).isSome) : k.dealt := by
    by_cases s : h = i
    · subst s; exact order.later 31 (by omega) (by rw [← r, order.now h (by omega) (by omega)]; rfl)
    · rw [show (stored k i b w d).said h = k.said h from update_of_ne s ..] at c; exact order.later ι a c
  refine ⟨o.safe, o.fallen, o.named, o.keys, o.record, ⟨fun j => (stored_field ends (·.me) ends.me j).trans (order.me j),
      fun q => (congrArg Seat.round (early q)).trans (order.waits q), fun j ι v q => ?_, fun j a c => ?_, fun j q => ⟨?_, rfl⟩, fun j hj q => ?_, ?_,
      fun j => (congrFun (congrArg (·.2.2) names) j).trans_subset (order.out j), later⟩,
    ⟨_, y', L, rfl, fun j a c => ?_, fun j ι a c => ?_, fun j v q => ?_, fun j a c => ?_, fun a => ?_, points.before, fun u j hj => ?_⟩,
    ⟨sync.draw, sync.held.trans (stored_field ends (·.held) ends.held h).symm, sync.lift,
      fun q => ⟨(sync.fresh q).1, (congrArg Seat.view (early q)).trans (sync.fresh q).2⟩, rfl,
      fun q => ?_, fun q => ?_, fun a c => ?_, fun a c => ?_, fun v q => ?_, fun v q => ?_⟩, G⟩
  · by_cases s : j = i
    · subst s
      have up : ((stored k j b w d).seats j).round = 32 := stored_round ends
      dsimp only at up ⊢
      by_cases u : ι = 32
      · omega
      · have := order.range j ι v ((stored_said ends j u).symm.trans q); omega
    · rw [other s]; exact order.range j ι v ((congrFun (update_of_ne s ..) ι).symm.trans q)
  · have s := ne' c; rw [other s] at a c ⊢; exact (stored_said ends j (by omega)).trans (order.now j a c)
  · by_cases s : j = i
    · exact s ▸ (mem_honest.1 hi).1
    · rw [other s] at q; exact (order.stored j q).1
  · have s := ne' q.le
    rw [stored_said ends h (by omega), stored_field ends (·.vow) ends.vow h]; rw [other s] at q ⊢; exact order.listed j hj q
  · rw [stored_said ends h (by omega)]; exact order.dealt
  · have s := ne' c; rw [other s] at a c; exact points.early j a c
  · by_cases s : j = i
    · exact s ▸ listed
    · exact points.late j ι a (by rwa [show (stored k i b w d).said j = k.said j from update_of_ne s ..] at c)
  · obtain ⟨a1, a2, a3, a4⟩ := points.got j v q
    rw [stored_said ends h (by omega), stored_field ends (·.points) ends.points j]
    exact ⟨a1, a2, a3, fun s => by have t := ne' s.le; rw [other t] at s ⊢; exact a4 s⟩
  · rw [stored_field ends (·.points) ends.points j]; exact points.other j a c
  · have s : h ≠ i := by rintro rfl; rw [a] at listed; cases listed
    rw [other s]; exact points.own a
  · exact (congrFun given j).trans (points.after u j hj)
  · have s := ne' q.le; rw [other s] at q ⊢; exact sync.masks q
  · rw [stored_field ends (·.draw) ends.draw h]
    by_cases s : h = i
    · exact sync.errors (by rw [s]; omega)
    · rw [other s] at q; exact sync.errors q
  · have s := ne c; rw [other s] at a c ⊢; exact sync.round a c
  · have s := ne' c; rw [other s] at a c ⊢; exact sync.view a c
  · exact sync.list v ((stored_said ends h (by omega)).symm.trans q)
  · rw [stored_field ends (·.opening) ends.opening h, stored_field ends (·.vow) ends.vow h, stored_field ends (·.held) ends.held h,
      show (stored k i b w d).vault.pad = k.vault.pad from pad]
    exact sync.last v ((stored_said ends h (by omega)).symm.trans q)
include o r hi ends names in
/-- A later store. -/
theorem games_later (grows : ∀ z y, n z = some y → n' z = some y) (some : k.handle = some d)
    (read : ∀ j, Peer N i j → Looked k.fallen k.vault n' i j (k.seats i).hist.1 (f j)) :
    Games T N F P (stored k i b w d) n' (placed g i (kept' T N P k i d f)) g' := by
  have G := o.games.holds grows; have order := o.order
  dsimp only at G order
  obtain ⟨v, pub, all⟩ := G.after d some
  obtain ⟨⟨u, said⟩, -, form, own, keys, idle⟩ := all i hi
  obtain rfl : (k.seats i).view = v := congrArg Prod.snd (Option.some.inj (((r ▸ order.now i (by omega) (by omega) :).symm).trans said))
  rw [if_neg (by omega)] at idle
  refine ⟨?_, fun j q => ?_, nofun, fun d' q => ⟨_, rfl, fun j hj => ?_⟩⟩
  · show g'.log = { g.log with pub := (k.seats i).view.table }
    rw [← pub]; exact G.log
  · have s : j ≠ i := by rintro rfl; exact q (stored_round ends)
    exact (update_of_ne s ..).trans (G.idle j (by rwa [show (stored k i b w d).seats j = _ from update_of_ne s ..] at q))
  cases q
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := all j hj
  refine ⟨by rwa [stored_said ends j (by omega)], a2, by rw [stored_field ends (·.points) ends.points j]; exact a3, a4,
    fun j' hj' => (a5 j' hj').stored ends names, ?_⟩
  by_cases s : j = i
  · subst s
    refine (if_pos (stored_round ends)).mpr (placed_self.trans ?_)
    rw [idle]; exact kept_eq (mem_honest.1 hi).1 own form keys read
  · rw [show (stored k i b w d).seats j = _ from update_of_ne s .., show (placed g i _).state j = _ from update_of_ne s ..]
    exact a6
include o points r hi ends names in
/-- The first store. -/
theorem games_first (none : k.handle = none) (table : z.view.table = (k.seats i).view.table)
    (echo : ∀ j ∈ honest N k.fallen, ∃ u, k.said j 31 = some (u, (k.seats i).view))
    (read : ∀ j, Peer N i j → Looked k.fallen k.vault n' i j (k.seats i).hist.1 (f j)) {κ : Party × Party → Key}
    (named : ∀ i ∈ honest N k.fallen, ∀ j ∈ k.fallen, j.val < N → Looked k.fallen k.vault n' i j (k.seats i).hist.1 (κ (min i j, max i j))) :
    Games T N F P (stored k i b w d) n' (placed g i (kept' T N P k i d f)) (z.seated T N F K ⟨d, κ,
      fun j => coefficientElement fun a => (k.seats i).view.opened (.ok a) + (x j).1 a⟩ g') := by
  have G := o.games; have order := o.order; have keys : K = P.keys := o.keys; have fell : k.fallen = fallen T N F g := o.fallen
  dsimp only at G order
  subst keys
  let p (j : Party) : Secrets := ⟨j, T, N, (k.seats i).view.table, d,
    coefficientElement fun a => (k.seats i).view.opened (.ok a) + (k.seats j).points.1 a,
    fun j' => (if j ∈ k.fallen ∨ j' ∈ k.fallen then κ else P.keys) (min j j', max j j')⟩
  have seat (j) (hj : j ∈ honest N k.fallen) : (z.seated T N F P.keys ⟨d, κ,
      fun j => coefficientElement fun a => (k.seats i).view.opened (.ok a) + (x j).1 a⟩ g').state j = holding (p j) := by
    obtain ⟨u, said⟩ := echo j hj
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (points.late j 31 (by omega) (by rw [said]; rfl))
    obtain ⟨zero, -, sum, -⟩ := points.got j v hv
    refine congrArg holding ?_
    rw [table, show fallen T N F g' = fallen T N F g by unfold fallen; rw [G.log], ← fell]
    refine congrArg (Secrets.mk j T N _ d · _) ((map_add coefficientElement _ _).symm.trans (congrArg _ (funext fun a => ?_)))
    rw [sum (mem_honest.1 hj).2, Solo.point, show z.lift = 0 from o.sync.lift]
    simp only [Pi.add_apply, Prod.fst_add, Prod.fst_sub, Pi.sub_apply, zero, Pi.zero_apply, Prod.fst_zero]
    ring
  have own (j) (hj : j ∈ honest N k.fallen) : (p j).keys j = P.keys (j, j) := by
    simp only [p, (mem_honest.1 hj).2, or_self, if_false, min_self, max_self]
  have keyed (j) (hj : j ∈ honest N k.fallen) (j') (hj' : Peer N j j') : Keyed P k n' j j' ((p j).keys j') := by
    simp only [p, (mem_honest.1 hj).2, false_or]
    unfold Keyed
    by_cases u : j' ∈ k.fallen
    · simp only [u, if_true]; exact named j hj j' u hj'.1 u
    · simp only [u, if_false]
  refine ⟨?_, fun j q => ?_, nofun, fun d' q => ⟨_, rfl, fun j hj => ?_⟩⟩
  · show ({ g'.log with pub := z.view.table } : Log _) = { g.log with pub := (k.seats i).view.table }
    rw [table, G.log]
  · have s : j ≠ i := by rintro rfl; exact q (stored_round ends)
    exact (update_of_ne s ..).trans (G.idle j (by rwa [show (stored k i b w d).seats j = _ from update_of_ne s ..] at q))
  cases q
  rw [seat j hj]
  refine ⟨by rw [stored_said ends j (by omega)]; exact echo j hj, ⟨rfl, rfl, fun _ => trivial, fun _ _ e => nomatch e⟩,
    by rw [stored_field ends (·.points) ends.points j]; rfl, own j hj, fun j' hj' => (keyed j hj j' hj').stored ends names, ?_⟩
  by_cases s : j = i
  · subst s
    exact (if_pos (stored_round ends)).mpr (placed_self.trans
      (kept_eq (mem_honest.1 hi).1 (own j hj) rfl (keyed j hj) read))
  · refine (if_neg fun q => ?_).mpr rfl
    have := (order.stored j (by rwa [show (stored k i b w d).seats j = _ from update_of_ne s ..] at q)).2
    rw [none] at this; cases this
include o r hi in
/-- Once a party passes its last tests and the guard, the game with one party takes the change. -/
theorem ready (fit : Plays.Fit T N h) (none : k.handle = none) {ρ : Party → Digest}
    (echo : k.said h 31 = some ((k.seats i).hist, (k.seats i).view)) (own : ρ h = (k.seats h).opening)
    (grows : ∀ z y, n z = some y → n' z = some y) (cell : n' (.inl (Λ.sid (k.seats i).hist.1, h, ρ h)) = some (w.opened h))
    (bound : ∀ j, Peer N h j → (partialInv shareBits (((k.seats i).vows j).2 - (w.opened j).2)).getD 0 = k.commits j)
    (sum : ∑ j : Party with j.val < N, (partialInv shareBits (((k.seats i).vows j).2 - (w.opened j).2)).getD 0 = 0) :
    z.Ready N h ∧ z.view.table = (k.seats i).view.table := by
  obtain ⟨round, sent, set⟩ := o.sync.last _ echo
  dsimp only at round sent set
  have view : z.view = { (k.seats i).view with commits := update k.commits h k.vault.pad } := by unfold Solo.view; rw [round, sent]; rfl
  refine ⟨⟨by rw [show z.changed = _ from o.sync.changed]; dsimp only; rw [none]; nofun, round, ?_⟩, by rw [view]⟩
  have mem : h ∈ ({j | j.val < N} : Finset Party) := mem_filter.2 ⟨mem_univ _, fit.2.2.trans_le fit.1⟩
  rw [own] at cell
  rw [← add_sum_erase _ _ mem, Option.some.inj (cell.symm.trans (grows _ _ set)), (o.order.listed i hi r).2, sub_sub_cancel,
    partialInv_left shareBits_injective, Option.getD_some, add_assoc] at sum
  rw [view, show z.held = _ from o.sync.held]
  refine Eq.trans (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (update_self ..) (sum_congr ?_ fun j hj => ?_))) sum
  · ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
  · exact (update_of_ne (ne_of_mem_erase hj) ..).trans (bound j ⟨(mem_filter.1 (mem_of_mem_erase hj)).2, ne_of_mem_erase hj⟩).symm
end
end Graupel.Adaptive.Keygen.Wire.Hide
