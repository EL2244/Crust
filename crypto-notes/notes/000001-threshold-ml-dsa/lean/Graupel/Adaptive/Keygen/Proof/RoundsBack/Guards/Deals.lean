import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Dealing
/-! # Part (b) on real messages, the points and the commitment of h: the message of round 24 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Graupel.Keygen.Whole.Order (Takes)
open Wire.Guard (leaves_keep inside_stream turned_snd after_vows)
open Wire.Guard.Deal (among_count turned_off peer_of_follows said_back dealing speak_deal cellAt valueAt dealing_cell dealing_one)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i j : Party} {C : Finset Party}
namespace Dealer

theorem loose_first {n} {x : Ground Λ U} {V z s} (c : Midway h P e k B h (Wire.Guard.Tested k h) n x V z) (r : (k.seats h).round = 23) :
    Loose h P e k B (fixed P x.1) s n (fun _ => False) x V z := by
  have undealt : ¬ k.dealt := fun m => by
    obtain ⟨u, m⟩ := Option.isSome_iff_exists.1 (c.order.dealt.1 m)
    have := (c.order.sent _ _ u.1 u.2 m).range
    omega
  refine ⟨⟨c.store, by rw [c.vault]⟩, c.below, c.fell, fun _ _ => id, c.hashes, c.size, c.tags, c.prints, c.cells.same, c.cells.blind,
    fun j m => ⟨fun _ => (c.cells.deals j m).1 undealt, fun a l => ?_⟩, fun _ _ _ => False.elim⟩
  rw [(c.cells.deals j m).2 a l, if_neg fun u => undealt u.1, if_neg fun u => u.1]
/-- The relation once h has dealt and sent. -/
theorem loose_last {n} {x x' : Ground Λ U} {V z V' z' s p v G} (c : Midway h P e k B h (Wire.Guard.Tested k h) n x V z)
    (r : (k.seats h).round = 23) (heard : Heard N k h p V G) (next : Next (k.seats h) s p v)
    (takes : Takes (part (fixed P x.1)) (k.seats h).view (k.seats h).round (p.reply 0 0 0 0 0) v)
    (l : Loose h P e k B (fixed P x.1) s.hist n (Peer N h) x' V' z') : Core h P e { sent k h s V' with dealt := true } B n x' z' := by
  have w := c.order.gain l.grows
  have m : Moved (fixed P x'.1) k { sent k h s V' with dealt := true } h s p v :=
    ⟨⟨rfl, rfl, rfl, by rw [← l.vault.1]; rfl, by rw [← l.vault.1]; rfl, by rw [next.hist]⟩, next, rfl, One.takes_mono l.grows takes⟩
  have t := m.turned
  have rd : s.round = 24 := by rw [next.round, r]
  have order := m.order w l.prints c.mem heard (iff_of_true rfl (by rw [← rd, m.said_new]; rfl)) w.base (if_neg (by omega)).symm
  have cell (j) : dealCell T N h { sent k h s V' with dealt := true } j = cellAt T N h k s.hist j := by
    rw [dealCell, t.names_eq, t.self, next.dealt, if_pos r]; rfl
  refine ⟨l.below, l.fell, l.hashes, l.size, order, m.tags w l.tags fun _ _ _ _ _ u => .inl u,
    m.prints w l.prints (.inr (by omega)) l.vault.2 rfl rfl, turned_apart t ▸ l.same, l.blind,
    fun j u => ⟨fun u => (u rfl).elim, fun a u' => ?_⟩, fun _ j f => ?_⟩
  · rw [(l.deals j u).2 a u', cell]
    exact if_congr (iff_of_eq (true_and _).symm |>.trans (and_congr_left fun _ => by simp)) rfl rfl
  · rw [cell, t.out]
    by_cases fell : j ∈ k.fallen
    · exact l.given j f fell (peer_of_follows f)
    · rw [show turned _ (cellAt T N h k s.hist j) = cellAt T N h k s.hist j from
        turned_off (fun u => w.safe (w.out h u)) fun u => fell (w.out h u)]
      exact ⟨_, ((l.deals j fell).2 _ dealing_cell).trans (if_pos ⟨peer_of_follows f, rfl⟩), if_pos f⟩
end Dealer
open Dealer
theorem deals : Speaks (· = 23) := by
  intro Λ T N h loads E F U P d b o e y st keep fit _ k i r B n x V z p sealed tags g v c heard takes pass coins
  have sound {s V'} (w : V'.store = k.vault.store) : k.Sound N h i (.reply p sealed tags) s V' :=
    heard.sound (by rw [w]) fun u => by omega
  have me := c.order.me i
  let s : Seat Λ := Seat.after { k.seats i with points := g } (p.cut N) sealed v
  have next (f w) : Next (k.seats i) { s with round := 24, draw := f, points := w } (p.cut N) v :=
    ⟨rfl, by rw [r], rfl, rfl, rfl, rfl, after_vows _ _ sealed v, fun _ => rfl, fun _ => rfl⟩
  have other (ne : i ≠ h) {x' z'} (q : Quiet P (Free h k) x x' z z') (m u w) :
      Ends h U P d b o e y (standing (y h).2 st) k B i (.reply p sealed tags) (n + 128)
        ((some m, none, { s with round := 24, draw := u, points := w }), V.store, x')
        ((some m, none, { s with round := 24, draw := u, points := w }), V, z') :=
    ends_sent (sound c.store) (.inl ne) fun f => ((midway_free c q).sent heard (next f w) (One.takes_mono q.gains.below.2.1 takes)
      ⟨by omega, .inl ne⟩ fun _ _ _ _ _ u => .inl u).more (Nat.le_add_right ..)
  obtain ⟨f, u, eq, shape⟩ := speak_deal (T := T) (N := N) s me
  rw [Keygen.Links.Counts.finish, if_neg (not_not.2 pass), if_neg (by omega), show (k.seats i).round + 1 = 24 by omega]
  refine Coupled.mono (k := 1) (ε := 0) (map_on ?_) (fun _ _ => id) le_rfl zero_le
  rw [eq]
  by_cases ne : i = h
  swap
  · rw [← c.store]
    split_ifs
    · refine (deals_other keep ne c.below fun a m => c.cells.same a m.1).imp ?_
      rintro ⟨r₁, w', x'⟩ - ⟨r₂, V', z'⟩ - ⟨⟨l₀, l₁, l₂, q⟩, t, a, c', l₃⟩
      dsimp only at l₀ l₁ l₂ l₃ q ⊢
      subst r₂ w' V' r₁
      obtain ⟨f', w, shape⟩ := shape t a c'
      rw [shape]
      exact other ne q _ _ _
    · exact Coupled.pure (other ne (.refl c.below) _ _ _)
  subst ne
  rw [if_pos fit.2.2]
  refine (deals_own rfl (c.order.out i) (loose_first c r) (coins rfl r) rfl).imp ?_
  rintro ⟨_, _, x'⟩ - ⟨_, V', z'⟩ - ⟨rfl, ⟨t, a, c', rfl⟩, rfl, loose⟩
  obtain ⟨f', w, shape⟩ := shape t a c'
  dsimp only at loose ⊢
  rw [shape, ← loose.vault.1]
  obtain ⟨f'', q⟩ := exacted_keeps (T := T) (y i).1 { s with round := 24, draw := f', points := w } (u t a c').1
  rw [Ends, endL, endR, if_neg fun m => m.2 (sound_echoed (sound loose.vault.1)), if_neg fun m => m.2 (sound loose.vault.1)]
  dsimp only
  rw [q]
  simp only [if_neg (not_not.2 (rfl : i = i)), if_neg (show ¬ (k.seats i).round = 30 by omega), pure_bind, Nat.reduceEqDiff, if_false,
    decide_true, Bool.or_true]
  exact .pure ⟨rfl, ⟨rfl, (loose_last c r heard (next f'' w) takes loose).more (Nat.le_add_right n 128)⟩, rfl⟩
end Graupel.Adaptive.Keygen.RoundsBack.Guard
