import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Dealing
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Plain
/-! # From the game over three parts to the game over the tables: the message of round 24 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard.Deal
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message among prim less)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {i j : Party} {C B' : Finset Party}

theorem speak_deal (s : Seat Λ) (me : s.me = i) : ∃ f, ∃ u : _ → _ → _ → Message × Seat Λ, (s.speak T N 24 = if i.val < T then
    dealing T N i s.hist f u else pure ({}, { s with round := 24 })) ∧
    ∀ t z c, ∃ y w, (u t z c).2 = { s with round := 24, draw := y, points := w } :=
  me ▸ ⟨_, _, rfl, fun _ _ _ => ⟨_, _, rfl⟩⟩
/-- No party has stored while h is in round 23. -/
theorem unstored {X n x V y} (c : Midway T N h F e P a b k B g h X n x V y) (r : (k.seats h).round = 23) : B = none := by
  rcases B with _ | B
  · rfl
  obtain ⟨d, w, _, all, -⟩ := c.prints.stored B rfl
  have := (c.order.sent _ _ _ _ (all h (mem_honest.2 ⟨(mem_honest.1 c.mem).1, fun l => c.order.safe (c.order.within B rfl l)⟩))).range
  omega
theorem unkeyed {z} : ¬ Keyed N k none z := fun ⟨_, m, _⟩ => nomatch m
theorem loose_first {n x V y d} (c : Midway T N h F e P a b k none g h (Tested k h) n x V y) (r : (k.seats h).round = 23) :
    Loose T N h e k x.1 d n (fun _ => False) x V y := by
  have undealt : ¬ k.dealt := fun m => by
    obtain ⟨u, m⟩ := Option.isSome_iff_exists.1 (c.order.dealt.1 m)
    have := (c.order.sent _ _ u.1 u.2 m).range
    omega
  refine ⟨⟨c.store, by rw [c.vault]⟩, c.answers, fun _ _ => id, c.hashes, c.size, c.tags, c.prints, c.cells.same, c.cells.blind, fun i m =>
    ⟨(c.cells.coins i m).1 (c.order.idle rfl i), fun d z => ((c.cells.coins i m).2 d z).trans (if_neg fun u => c.order.idle rfl i u.1)⟩,
    fun z m => c.cells.blank z m unkeyed, c.cells.fresh rfl, fun j m => ⟨fun _ => (c.cells.deals j m).1 undealt, fun z l => ?_⟩⟩
  rw [(c.cells.deals j m).2 z l, if_neg fun u => undealt u.1, if_neg fun u => u.1]
/-- The relation once h has dealt and sent. -/
theorem loose_last {n x V y x' V' y' s p v G} (c : Midway T N h F e P a b k none g h (Tested k h) n x V y) (r : (k.seats h).round = 23)
    (heard : Heard N k h p V G) (next : Next (k.seats h) s p v)
    (takes : Takes (part x.1) (k.seats h).view (k.seats h).round (p.reply 0 0 0 0 0) v)
    (l : Loose T N h e k x.1 s.hist n (Peer N h) x' V' y') :
    Core T N h F e P a b { sent k h s V' with dealt := true } none g n x' y' := by
  have w := c.order.gain l.grows
  have m : Moved x'.1 k { sent k h s V' with dealt := true } h s p v :=
    ⟨⟨rfl, rfl, rfl, by rw [← l.vault.1]; rfl, by rw [← l.vault.1]; rfl, by rw [next.hist]⟩, next, rfl, One.takes_mono l.grows takes⟩
  have t := m.turned
  have rd : s.round = 24 := by rw [next.round, r]
  have order := m.order w l.prints c.mem heard (iff_of_true rfl (by rw [← rd, m.said_new]; rfl)) w.base (if_neg (by omega)).symm
  have late (n) (u : Upto { sent k h s V' with dealt := true } n h) : 24 ≤ n := by rw [Upto, t.self] at u; omega
  refine ⟨l.answers, l.hashes, l.size, order, m.tags w l.tags fun _ _ _ _ _ u => .inl u,
    m.prints w l.prints (.inr (by omega)) l.vault.2 rfl rfl, t.apart ▸ l.same, t.apart ▸ l.blind, fun u => absurd (late _ u) (by omega),
    fun u => absurd (late _ u) (by omega), fun i u => ⟨fun _ => (l.coins i u).1, fun d z => ((l.coins i u).2 d z).trans
      (if_neg fun u => order.idle rfl i u.1).symm⟩, fun j u => ⟨fun u => (u rfl).elim, fun z u' => ?_⟩, nofun,
    fun z u _ => l.blank z (t.sealed ▸ u), fun _ => l.fresh, fun i _ u => absurd u (order.idle rfl i)⟩
  have cell : dealCell T N h { sent k h s V' with dealt := true } j = cellAt T N h k s.hist j := by
    rw [dealCell, t.names_eq, t.self, next.dealt, if_pos r]; rfl
  rw [(l.deals j u).2 z u', cell]
  exact if_congr (iff_of_eq (true_and _).symm |>.trans (and_congr_left fun _ => by simp)) rfl rfl
theorem deals : Speaks (· = 23) := by
  intro Λ T N h loads E F e P a b fit keep _ k i r B g l n x V y p sealed tags z v c heard takes pass
  have sound {s V'} (w : V'.store = k.vault.store) : k.Sound N h i (.reply p sealed tags) s V' :=
    heard.sound (by rw [w]) fun u => by omega
  have me := c.order.me i
  let s : Seat Λ := Seat.after { k.seats i with points := z } (p.cut N) sealed v
  have next (y w) : Next (k.seats i) { s with round := 24, draw := y, points := w } (p.cut N) v :=
    ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun _ => rfl⟩
  have other (ne : i ≠ h) {x' y'} (q : Quiet (Free N h k B) x x' y y') (m u w) :
      Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 128)
        ((some m, none, { s with round := 24, draw := u, points := w }), V.store, x')
        ((some m, none, { s with round := 24, draw := u, points := w }), V, y') :=
    ends_sent c.fell (sound c.store) (.inl ne) (((midway_free c q).sent heard (next u w) (One.takes_mono q.gains.answers.2 takes)
      ⟨by omega, .inl ne⟩ fun _ _ _ _ _ u => .inl u).more (Nat.le_add_right ..))
  obtain ⟨f, u, eq, shape⟩ := speak_deal (T := T) (N := N) s me
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_neg (by omega), show (k.seats i).round + 1 = 24 by omega]
  refine Coupled.mono (k := 1) (ε := 0) (map_on ?_) (fun _ _ => id) le_rfl zero_le
  rw [eq]
  by_cases ne : i = h
  swap
  · rw [← c.store]
    split_ifs
    · refine (deals_other ne c.answers fun z m => c.cells.same z m.1).imp ?_
      rintro ⟨r₁, w', x'⟩ - ⟨r₂, V', y'⟩ - ⟨⟨l₀, l₁, l₂, q⟩, t, z, c', l₃⟩
      dsimp only at l₀ l₁ l₂ l₃ q ⊢
      subst r₂ w' V' r₁
      obtain ⟨y, w, shape⟩ := shape t z c'
      rw [shape]
      exact other ne q _ _ _
    · exact Coupled.pure (other ne (.refl c.answers) _ _ _)
  subst ne
  obtain rfl := unstored c r
  rw [if_pos fit.2.2]
  have new := c.cells.errors ⟨by omega, by omega⟩
  refine (deals_own keep (c.order.out i) (loose_first c r) ⟨new.1, new.2 _ _⟩).imp ?_
  rintro ⟨_, _, x'⟩ - ⟨_, V', y'⟩ - ⟨rfl, ⟨t, z, c', rfl⟩, rfl, loose⟩
  obtain ⟨y, w, shape⟩ := shape t z c'
  dsimp only at loose ⊢
  rw [shape]
  intro o ho
  rw [endR, if_neg fun u => u.2 (sound loose.vault.1)] at ho
  dsimp only at ho
  simp only [if_neg (not_not.2 (rfl : i = i)), if_neg (show ¬ (k.seats i).round = 30 by omega)] at ho
  obtain rfl := mem_lawWith_pure.1 ho
  refine ⟨rfl, by rw [← loose.vault.1]; rfl, c.fell, ?_⟩
  simp only [decide_true, Bool.or_true]
  exact (loose_last c r heard (next y w) takes loose).more (Nat.le_add_right n 128)
end Graupel.Adaptive.Keygen.Wire.Guard.Deal
