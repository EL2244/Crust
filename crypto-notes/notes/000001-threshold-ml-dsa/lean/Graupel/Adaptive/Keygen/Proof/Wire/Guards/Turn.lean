import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Frame
/-! # From the game over three parts to the game over the tables: a party stops or moves to its next round -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k k' : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {i : Party} {s : Seat Λ} {o : Answers}

/-! ## One seat changes -/
/-- The state k' has the seat s for party i, with the same names of keys and the same fallen parties. -/
structure Turned (k k' : Desk Λ) (i : Party) (s : Seat Λ) : Prop where
  seats : k'.seats = update k.seats i s
  fallen : k'.fallen = k.fallen
  named : k'.named = k.named
  names : k'.vault.store.1.names = k.vault.store.1.names
  out : k'.vault.store.2 = k.vault.store.2
  name : s.hist.1 = (k.seats i).hist.1
namespace Turned
variable (t : Turned k k' i s)
include t
theorem self : k'.seats i = s := by rw [t.seats, update_self]
theorem other {j} (n : j ≠ i) : k'.seats j = k.seats j := by rw [t.seats, update_of_ne n]
theorem field {β : Type} (f : Seat Λ → β) (c : f s = f (k.seats i)) (j) : f (k'.seats j) = f (k.seats j) := by
  by_cases n : j = i
  exacts [n ▸ t.self ▸ c, by rw [t.other n]]
theorem names_eq : Guard.names k' = Guard.names k := by funext x y; rw [Guard.names, t.names]; rfl
theorem keyed : Keyed N k' B = Keyed N k B := by
  funext z; simp only [Keyed, Vault.cell, t.names, t.out, t.field (·.hist.1) t.name]
theorem sealed : Sealed k' = Sealed k := by funext z; unfold Sealed; rw [t.fallen]
theorem apart : Apart N h k' B = Apart N h k B := by funext z; unfold Apart; rw [t.fallen, t.keyed, t.sealed]
/-- The cells, if neither seat has stored, the round does not fall back into the run, and the dealing of h stays. -/
theorem cells {q x U y} (r : Cells T N h F e P a b k B q g x U y) (l : (k.seats i).round ≠ 32) (l' : s.round ≠ 32)
    (up : ∀ n, Upto k' n i → Upto k n i) (dealt : k'.dealt = k.dealt) (given : k'.vault.given = k.vault.given)
    (d : k.dealt → i = h → s.dealt = (k.seats i).dealt) : Cells T N h F e P a b k' B q g x U y := by
  have up' (n j) (m : Upto k' n j) : Upto k n j := by
    by_cases c : j = i
    exacts [c ▸ up n (c ▸ m), by rwa [Upto, t.other c] at m]
  have last (j) : (k'.seats j).round = 32 ↔ (k.seats j).round = 32 := by
    by_cases c : j = i
    exacts [by rw [c, t.self]; exact iff_of_false l' l, by rw [t.other c]]
  refine ⟨t.apart ▸ r.same, t.apart ▸ t.fallen ▸ r.blind, fun m => r.masks (up' _ _ m), fun m => r.errors (up' _ _ m), fun j m => ?_,
    fun j m => ?_, t.keyed ▸ t.fallen ▸ r.keys, t.keyed ▸ t.sealed ▸ r.blank, r.fresh, fun j m u => t.fallen ▸ r.secrets j (t.fallen ▸ m) ((last j).1 u)⟩
  · obtain ⟨c, c'⟩ := r.coins j (t.fallen ▸ m)
    refine ⟨fun u => c (mt (last j).2 u), fun d z => (c' d z).trans (if_congr ?_ rfl rfl)⟩
    by_cases n : j = i
    exacts [iff_of_false (fun u => l (n ▸ u.1)) fun u => l (n ▸ (last j).1 u.1), by rw [t.other n]]
  · obtain ⟨c, c'⟩ := r.deals j (t.fallen ▸ m)
    refine ⟨dealt ▸ c, fun z u => (c' z u).trans ?_⟩
    rw [dealt, dealValue, dealValue, given]
    refine if_congr (and_congr_right fun m => ?_) rfl rfl
    have : (k'.seats h).dealt = (k.seats h).dealt := by
      by_cases c : h = i
      exacts [t.field (·.dealt) (d m c.symm) h, by rw [t.other c]]
    rw [dealCell, dealCell, t.names_eq, this]
end Turned

/-! ## A party stops -/
theorem turned_stopped {V : Vault Λ} (c : V.store = k.vault.store) : Turned k (stopped k i V) i { k.seats i with round := 0 } :=
  ⟨rfl, rfl, rfl, by rw [← c]; rfl, by rw [← c]; rfl, rfl⟩
theorem Midway.stop {n x V y} (c : Midway T N h F e P a b k B g i (Tested k i) n x V y) (r : 22 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31) :
    Core T N h F e P a b (stopped k i V) B g n x y := by
  have t := turned_stopped (i := i) c.store
  have zero : ((stopped k i V).seats i).round = 0 := by rw [t.self]
  have off {j} (m : ((stopped k i V).seats j).round ≠ 0) : (stopped k i V).seats j = k.seats j := t.other (by rintro rfl; exact m zero)
  have w := c.order; have p := c.prints
  refine ⟨c.answers, c.hashes, c.size, ⟨w.safe, fun j => (t.field (·.me) rfl j).trans (w.me j), fun j => ?_,
    fun j m => ?_, fun j => t.out ▸ w.out j, fun j ι d v m => ?_, fun j m => ?_, w.dealt, w.base,
    w.within, t.out ▸ w.early, fun m j u => w.idle m j (off (by rw [u]; nofun) ▸ u), t.names_eq ▸ w.pact⟩, fun n i' j z d u v m => ?_, ⟨p.apart, ?_, fun m => ?_, fun m => ?_, ?_⟩,
    t.cells c.cells (by omega) nofun (fun n m => by have := m.1; omega) rfl (by rw [c.vault]; rfl) fun _ _ => rfl⟩
  · by_cases m : ((stopped k i V).seats j).round = 0
    exacts [.inl m, off m ▸ w.range j]
  · have m' := m.1; rw [Upto, off (by omega)] at m; rw [off (by omega)]; exact w.blank j m
  · have u := w.sent j ι d v m
    refine ⟨⟨u.range.1, u.range.2.1, ?_⟩, (t.field (·.hist.1) rfl j).symm ▸ u.name, u.view, u.back,
      (t.field (·.dealt) rfl j).symm ▸ u.dealt, (t.field (·.vows) rfl j).symm ▸ u.vows⟩
    by_cases m : ((stopped k i V).seats j).round = 0
    exacts [.inl m, off m ▸ u.range.2.2]
  · have q := off (j := j) (by omega); rw [q] at m ⊢; exact w.now j m
  · by_cases q : i' = i
    · exact .inr (.inl (q ▸ zero))
    rw [t.other q, t.names_eq]
    refine ((c.tags n i' j z d u v m).resolve_left fun m => q m.1).imp_left fun m => ⟨m.1, ?_⟩
    have := m.2
    cases z <;> simp only [Made, t.field (·.vow) rfl, t.field (·.opening) rfl] <;> exact this
  · rw [t.field (·.hist) rfl, t.field (·.vows) rfl]; exact p.bound
  · have m' := m.1; rw [Upto, off (by omega)] at m; exact p.unvowed m
  · have q := off (j := h) (by omega); rw [q] at m ⊢; rw [show (stopped k i V).vault.pad = k.vault.pad by rw [c.vault]; rfl]; exact p.vowed m
  · rw [t.field (·.opening) rfl, t.field (·.vows) rfl]; exact p.stored

/-! ## A party sends -/
/-- The list of commitments after the common part p. -/
def listed (a : Seat Λ) : Part → Party → Vow | .vows c => c | _ => a.vows
theorem after_vows (a : Seat Λ) (p sealed v) : (a.after p sealed v).vows = listed a p := by cases p <;> rfl
/-- The seat s follows the seat a on the common part p, with the view v. -/
structure Next (a s : Seat Λ) (p : Part) (v : View) : Prop where
  me : s.me = a.me
  round : s.round = a.round + 1
  hist : s.hist = (a.hist.1, .inr p :: a.hist.2)
  view : s.view = v
  held : s.held = a.held
  dealt : s.dealt = if a.round = 23 then s.hist else a.dealt
  vows : s.vows = listed a p
  vow : a.round ≠ 29 → s.vow = a.vow
  opening : a.round ≠ 30 → s.opening = a.opening
/-- The state k' follows k by a message of party i. -/
structure Moved (o : Answers) (k k' : Desk Λ) (i : Party) (s : Seat Λ) (p : Part) (v : View) : Prop where
  turned : Turned k k' i s
  next : Next (k.seats i) s p v
  said : k'.said = update k.said i (update (k.said i) s.round (s.hist, s.view))
  takes : Takes (part o) (k.seats i).view (k.seats i).round (p.reply 0 0 0 0 0) v
theorem takes_low {t v ι v'} {p : Part} (m : Takes t v ι (p.reply 0 0 0 0 0) v') : 23 ≤ ι ∧ ι ≤ 31 ∧ ((∃ c, p = .vows c) ↔ ι = 30) ∧
    ((∃ r, p = .openings r) ↔ ι = 31) := by
  cases p <;> cases m <;> simp
namespace Moved
variable {p : Part} {v : View} (m : Moved o k k' i s p v) (w : Orderly N h k B o)
include m
theorem range : 23 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31 := ⟨(takes_low m.takes).1, (takes_low m.takes).2.1⟩
theorem said_new : k'.said i s.round = some (s.hist, s.view) := by rw [m.said, update_self, update_self]
theorem said_old {j ι} (n : j ≠ i ∨ ι ≠ s.round) : k'.said j ι = k.said j ι := by
  rw [m.said]
  by_cases c : j = i
  exacts [by rw [c, update_self, update_of_ne (n.resolve_left (not_not.2 c))], by rw [update_of_ne c]]
theorem vows (l : (k.seats i).round ≠ 30) (j) : (k'.seats j).vows = (k.seats j).vows := m.turned.field (·.vows) (by
  rw [m.next.vows]; have := (takes_low m.takes).2.2.1; cases p <;> first | rfl | exact absurd (this.1 ⟨_, rfl⟩) l) j
include w
theorem unsaid {ι} (l : (k.seats i).round < ι) : k.said i ι = none := Option.eq_none_iff_forall_ne_some.2 fun y c => by
  have := (w.sent i ι y.1 y.2 c).range; have := m.range; omega
theorem said_keeps {j ι y} (c : k.said j ι = some y) : k'.said j ι = some y := by
  refine (m.said_old ?_).trans c
  by_contra n
  push Not at n
  obtain ⟨rfl, rfl⟩ := n
  exact nomatch (m.unsaid w (by rw [m.next.round]; omega)).symm.trans c
theorem said_some {j ι} (c : (k.said j ι).isSome) : (k'.said j ι).isSome := by
  obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 c; rw [m.said_keeps w c]; rfl
/-- The order of the run, where B' is the set at the first store after the step. -/
theorem order {B' V G G' u} (prints : Prints N h k B G' u) (hi : i ∈ honest N k.fallen) (heard : Heard N k i p V G) (dealt : k'.dealt ↔ (k'.said h 24).isSome)
    (base : B'.isSome ↔ k'.handle.isSome) (same : B' = if (k.seats i).round = 31 then some (B.getD k.fallen) else B) :
    Orderly N h k' B' o := by
  have t := m.turned; have r := m.range; have x := m.next; have rd := x.round
  have now := w.now i r.1
  have getD : B'.getD k'.fallen = B.getD k.fallen := by rw [same, t.fallen]; split_ifs <;> rfl
  refine ⟨t.fallen ▸ w.safe, fun j => (t.field (·.me) x.me j).trans (w.me j), fun j => ?_,
    fun j c => ?_, fun j => t.out ▸ t.fallen ▸ w.out j, fun j ι d u c => ?_,
    fun j c => ?_, dealt, base, fun B'' c => ?_, fun B'' c j => ?_, fun c j => ?_, fun j j' c c' n => ?_⟩
  · by_cases n : j = i
    exacts [by rw [n, t.self]; omega, t.other n ▸ w.range j]
  · have n : j ≠ i := by rintro rfl; have := c.2; rw [t.self] at this; omega
    rw [Upto, t.other n] at c; exact t.other n ▸ w.blank j c
  · by_cases n : j = i ∧ ι = s.round
    · obtain ⟨rfl, rfl⟩ := n
      cases m.said_new.symm.trans c
      have old := w.sent j _ _ _ now
      refine ⟨by rw [t.self]; omega, by rw [t.self], ?_, fun _ => m.said_some w ?_, fun _ => ?_, fun l => ?_⟩
      · rw [x.hist, x.view, rd]; exact .next old.view m.takes
      · rw [rd, Nat.add_sub_cancel, now]; rfl
      · rw [t.self, x.dealt]
        split_ifs with q
        · rw [rd, q]; rfl
        · rw [old.dealt (by omega), x.hist, show s.round - 24 = (k.seats j).round - 24 + 1 by omega]; rfl
      · obtain ⟨c', rfl⟩ := (takes_low m.takes).2.2.1.2 (by omega)
        rw [t.self, x.hist, x.vows]; rfl
    rw [m.said_old (not_and_or.1 n)] at c
    have u := w.sent j ι d u c
    refine ⟨⟨u.range.1, u.range.2.1, ?_⟩, (t.field (·.hist.1) t.name j).symm ▸ u.name, u.view, fun l => m.said_some w (u.back l),
      fun l => ?_, fun l => ?_⟩ <;> by_cases q : j = i
    · subst q; rw [t.self]; have := u.range; omega
    · exact t.other q ▸ u.range.2.2
    · subst q; rw [t.self, x.dealt, if_neg (by have := u.range; omega)]; exact u.dealt l
    · exact t.other q ▸ u.dealt l
    · subst q; rw [m.vows (by have := u.range; omega)]; exact u.vows l
    · exact t.other q ▸ u.vows l
  · by_cases q : j = i
    · subst q; rw [t.self]; exact m.said_new
    · rw [t.other q] at c ⊢; exact m.said_keeps w (w.now j c)
  · rw [t.fallen]
    rw [same] at c
    split_ifs at c
    · cases c
      cases B
      exacts [Subset.rfl, w.within _ rfl]
    · exact w.within _ c
  · rw [t.out]
    rw [same] at c
    split_ifs at c
    · cases c
      cases B
      exacts [w.out j, w.early _ rfl j]
    · exact w.early _ c j
  · rw [same] at c
    split_ifs at c with q
    by_cases n : j = i
    exacts [by rw [n, t.self]; omega, t.other n ▸ w.idle c j]
  · rw [getD] at c'
    rw [t.names_eq]
    by_cases q : j = i ∧ 31 = s.round
    swap
    · rw [m.said_old (not_and_or.1 q)] at c
      exact (w.pact j j' c c' n).imp_left (m.said_some w)
    obtain ⟨rfl, q⟩ := q
    rcases B with _ | B
    · have := heard.echo (.inr (by omega)) j' c' n
      exact ⟨m.said_some w (by rw [show 30 = (k.seats j).round by omega, this.1]; rfl), this.2.1⟩
    · obtain ⟨d, u, z, a, -⟩ := prints.stored B rfl
      have := a j (mem_honest.2 ⟨(mem_honest.1 hi).1, fun l => (mem_honest.1 hi).2 (w.within B rfl l)⟩)
      exact nomatch (m.unsaid w (by omega)).symm.trans this
/-- The tags, if each cell that was left out is one that i tested or one that it has now made. -/
theorem tags {X : Secret Λ → Prop} {t : Streams Λ} (c : TagsBut k X t) (new : ∀ n j j' z d, X (.inl ((n, min j j', max j j'), j', j, .tag z d)) →
    j = i ∧ d = (k.seats i).hist ∨ n = names k j' j ∧ Made k' j' d z) : Tags k' t := fun n j j' z d u v q => by
  have r := m.range; have x := m.next; have t := m.turned
  rw [t.names_eq]
  rcases c n j j' z d (t.fallen ▸ u) (t.fallen ▸ v) q with q | ⟨q, q'⟩ | q
  · rcases new _ _ _ _ _ q with ⟨rfl, rfl⟩ | q
    exacts [.inr (.inr (by rw [t.self, x.round, x.hist]; exact ⟨by omega, Nat.lt_succ_self _⟩)), .inl q]
  · refine .inl ⟨q, ?_⟩
    have late {ι y} (c : k.said j' ι = some y) (l : j' = i) : ι ≤ (k.seats i).round := by
      have := (w.sent j' ι y.1 y.2 c).range; subst l; omega
    cases z with
    | weights => exact q'.imp fun _ => m.said_keeps w
    | stored => exact m.said_some w q'
    | vow c =>
      obtain ⟨⟨y, q₁⟩, q₂⟩ := q'
      refine ⟨⟨y, m.said_keeps w q₁⟩, q₂.trans ?_⟩
      by_cases l : j' = i
      exacts [by rw [l, t.self, x.vow (by have := late q₁ l; omega)], by rw [t.other l]]
    | opening c =>
      obtain ⟨⟨y, q₁⟩, q₂⟩ := q'
      refine ⟨⟨y, m.said_keeps w q₁⟩, q₂.trans ?_⟩
      by_cases l : j' = i
      exacts [by rw [l, t.self, x.opening (by have := late q₁ l; omega)], by rw [t.other l]]
  · by_cases l : j = i
    · subst l
      rw [t.self, x.round, x.hist]
      exact .inr (.inr ⟨by omega, (q.resolve_left (by omega)).2.trans (Nat.lt_succ_self _)⟩)
    · exact .inr (t.other l ▸ q)
/-- The commitments, but for the two rounds in which h commits and opens, and for the first store. -/
theorem prints {G u} (c : Prints N h k B G u) (l : i ≠ h ∨ (k.seats i).round ≠ 29 ∧ (k.seats i).round ≠ 30) (pad : k'.vault.pad = k.vault.pad)
    (commits : k'.commits = k.commits) (handle : k'.handle = k.handle) : Prints N h k' B G u := by
  have r := m.range; have x := m.next; have t := m.turned; have rd := x.round
  have vows : (k'.seats h).vows = (k.seats h).vows := by
    rcases l with l | l
    exacts [by rw [t.other l.symm], m.vows l.2 h]
  refine ⟨c.apart, fun q => ?_, fun q => c.unvowed ?_, fun q => ?_, fun B' q => ?_⟩
  · rw [vows, commits, t.field (·.hist.1) t.name]
    have n : h ≠ i ∨ 31 ≠ s.round := l.imp Ne.symm fun l => by omega
    exact c.bound (by rwa [m.said_old n] at q)
  · by_cases n : h = i
    exacts [by subst n; rw [Upto, t.self] at q; unfold Upto; omega, by rwa [Upto, t.other n] at q]
  · have n : h ≠ i := fun c => by
      rw [c, t.self] at q
      exact l.elim (· c.symm) fun l => by omega
    rw [t.other n] at q ⊢; rw [pad]; exact c.vowed q
  · obtain ⟨d, u, z, a₁, a₂, a₃, a₄, a₅⟩ := c.stored B' q
    refine ⟨d, u, z, fun j q => m.said_keeps w (a₁ j q), handle ▸ a₂, a₃, a₄.trans ?_, vows ▸ a₅⟩
    rcases l with l | l
    exacts [by rw [t.other l.symm], (t.field (·.opening) (x.opening l.2) h).symm]
end Moved
end Graupel.Adaptive.Keygen.Wire.Guard
