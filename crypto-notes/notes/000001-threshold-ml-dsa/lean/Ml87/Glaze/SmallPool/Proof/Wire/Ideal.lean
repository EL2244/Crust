import Ml87.Glaze.Joined.Proof.Wire.Ideal
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Keep
-- At the constants of ML-DSA-87.
/-! # Through the compiler the alarm stays down, and the written draw gives what the late session gives

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ} {c : ℕ} {a : Lane (setup Γ C)}

theorem drawing_tied {z : Desk Γ C} (h : Seated r s z fed w l tab) (d : Due z l tab) (g : OnEngine.Gate w c a) {κ out} (hk : a.kept = some κ) (ho : κ.out = some out) :
    Tied (fun u u' => u = stripped u' ∧ Seated r s z fed w u' tab ∧ Due z u' tab) (drawing (w.past (rules r) s a κ) (a.hid (rules r) s κ) out (stripped l))
      (finishing (w.past (rules r) s a κ) (a.hid (rules r) s κ) out l) := by
  obtain ⟨id, p, v, x, -, tk, e, vo, -, -, tr, fresh, out', len, -, seen, sn⟩ := h.ended g.1 hk
  cases ho.symm.trans out'
  obtain ⟨_, e', set, ord, hd, -⟩ := h.pools id _ tk
  cases e.symm.trans e'
  have last : p.last = a.party := Option.some.inj (hd.symm.trans g.2.1)
  have all {j} (hj : j ∈ a.dg.1.old \ C) := h.gate g hk ho e hj
  have due : p.due = some (outside (w.past (rules r) s a κ) (a.hid (rules r) s κ) ⟨code (id, v), outputs a.dg⟩) := by
    rw [d id _ tk p e fun i hi => (all hi).1, outside_of (h.world.member' (List.mem_of_getElem? g.1)) fresh, last, tr, sum_congr rfl fun j hj => (all hj).2.2.2]
  rw [drawing, finishing, decode_code, Option.elim_some, finish_eq e due (last ▸ vo), lodge_at _ (show stripped l id = some (undue p) by rw [stripped, e]; rfl),
    if_pos (matches_of (w := w) (r := r) (s := s) len sn), show (undue p).shares = p.shares from rfl]
  by_cases sh : p.shares = none
  swap
  · rw [if_neg sh, if_neg fun q => sh q.1]
    exact .mapR (.pure ⟨rfl, h, d⟩)
  rw [if_pos sh, if_pos ⟨sh, fun j hj hC => (all (mem_sdiff.2 ⟨set ▸ hj, hC⟩)).2.1⟩, dealt]
  rw [show ({ set := (w.past (rules r) s a κ).t.old, order := order (w.past (rules r) s a κ).t, last := (w.past (rules r) s a κ).h } : Late Γ).values v = p.values v by
    unfold Late.values; rw [ord]; rfl]
  simp only [PMF.map_comp]
  refine .both _ fun x _ => ?_
  have f (X) : update l id (some { p with shares := some X }) = update l id ((l id).map fun p => { p with shares := some X }) := by rw [e]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [comp]
  · rw [stripped_update]
    refine congrArg (fun X => update (stripped l) id (some { undue p with shares := some X })) (funext₂ fun i g => ?_)
    simp only [Late.dealt, last, set]; rfl
  · exact h.follows (follows_shares e _)
  · rw [f]; exact d.update fun _ => ⟨rfl, rfl⟩
end Glaze.Game.Joined.OnEngine.Squares

namespace Glaze.Game.Joined.OnEngine.Wire.Squares
export OnEngine.Squares (drawing_tied)
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Trapdoor)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ} {c : ℕ} {a : Lane (setup Γ C)}
variable {Φ : Suite (setup Γ C)} (r) (S : Crs (Names Γ C)) (π : Trapdoor (Names Γ C))
/-- Channel code and runs agree, the alarm is down, and the two late sessions differ in the named part alone. -/
def Paired (fed : Feeds Γ) (z : Record Φ) (u : (Links Φ × Bool) × Pools Γ) (u' : (Links Φ × Table Γ) × Pools Γ) : Prop :=
  u.1.1 = u'.1.1 ∧ u.1.2 = false ∧ Sound r (shown S) u.1.1.1.1 u.1.1.2.2 ∧ Counts u.1.1.1.2.1 u.1.1.2.2 ∧ u.2 = stripped u'.2 ∧
    Seated r (shown S) z.toDesk fed u.1.1.2.2 u'.2 u'.1.2 ∧ Due z.toDesk u'.2 u'.1.2
def Twinned (u : (idealBelow Φ r S π).σ) (u' : (simBelow Φ r S π).σ) : Prop := u.1 = u'.1 ∧ Paired r S u.1.2 u.1.1 u.2 u'.2 ∧ Tracks u.1.1 u.2.1.1.1.1 u.2.1.1.2.2
variable {r S π}
theorem twinned_net (ok : Γ.OnLines) (N : Nets r Φ) (x u u') (h : Twinned r S π u u') :
    Tied (fun a b => a.1 = b.1 ∧ Twinned r S π a.2 b.2 ∨ False) ((idealBelow Φ r S π).net x u) ((simBelow Φ r S π).net x u') := by
  obtain ⟨⟨z, fed⟩, u⟩ := u; obtain ⟨_, u'⟩ := u'; obtain ⟨rfl, h, t⟩ := h
  refine .map ?_
  rcases x with x | y
  · rw [law_carry (fun _ _ => rfl), law_carry fun _ _ => rfl]
    refine .map ((carry_tied (ch := fun u => u.1.1.1.1) (wd := fun u => u.1.1.2.2) (I := Paired r S fed) (flag := fun _ => False) (fun _ _ _ q => q.2.2.1) ?_ ?_
      (fun _ _ _ q c k => let ⟨a, ha, _, v⟩ := (q.2.2.2.2.2.1.ready c k).1; ⟨a, ha, v⟩) x h t).mono fun a _ b _ q => q.imp_left fun ⟨e, q⟩ => ⟨congrArg (·.1) e, by rw [e], q⟩)
    · rintro z ⟨⟨k, _⟩, _⟩ ⟨⟨_, tab⟩, l⟩ x hx h
      dsimp only [Paired] at h
      obtain ⟨rfl, rfl, so, ct, rfl, st, du⟩ := h
      refine .map ((N S π drawing finishing (fun l l' => l = stripped l' ∧ Seated r (shown S) z.toDesk fed k.2.2 l' tab ∧ Due z.toDesk l' tab) x k _ l hx so ct ⟨rfl, st, du⟩
        fun c _ _ a κ out g hk ho => drawing_tied st du g hk ho).mono fun b _ b' _ ⟨e₁, e₂, d, so', ct', v, ps⟩ => ⟨e₁, d, .inl ⟨fun z' k₁ k₂ k₃ => ⟨e₂, rfl, so', ct', v.1, k₃ _ _ _ v.2.1, ?_⟩, ps⟩⟩)
      unfold Due; rw [k₁, k₂]; exact v.2.2
    · rintro z ⟨⟨k, _⟩, _⟩ ⟨⟨_, tab⟩, l⟩ id c a h ha q
      dsimp only [Paired] at h
      obtain ⟨rfl, rfl, so, ct, rfl, st, du⟩ := h
      have := named_seat ok st du ha q
      exact .pure ⟨rfl, rfl, rfl, rfl, so, ct, this.2.1, this.1, this.2.2⟩
  · obtain ⟨⟨k, _⟩, _⟩ := u; obtain ⟨⟨_, tab⟩, l⟩ := u'
    dsimp only [Paired] at h
    obtain ⟨rfl, rfl, so, ct, rfl, st, du⟩ := h
    rw [law_sync (fun _ _ => rfl), law_sync fun _ _ => rfl]
    simp only [stripped]
    rcases e : l y.1 with _ | p
    · exact .pure (.inl ⟨rfl, rfl, ⟨rfl, rfl, so, ct, rfl, st, du⟩, t⟩)
    rcases q : z.seat y with _ | c
    · exact .pure (.inl ⟨rfl, rfl, ⟨rfl, rfl, so, ct, rfl, st, du⟩, t⟩)
    obtain ⟨_, a, e', -, -, sat⟩ := st.seat y c q
    cases e.symm.trans e'
    refine .map ((feed_tied (ch := fun u : (Links Φ × Bool) × Pools Γ => u.1.1.1.1) (wd := fun u => u.1.1.2.2) (V := fun u (u' : (Links Φ × Table Γ) × Pools Γ) => u.1.1 = u'.1.1 ∧ u.1.2 = false ∧
      Sound r (shown S) u.1.1.1.1 u.1.1.2.2 ∧ Counts u.1.1.1.2.1 u.1.1.2.2 ∧ u.2 = stripped l ∧ u'.2 = l ∧ u'.1.2 = tab) (fun _ _ v => v.2.2.1) ?_ e _ q ⟨rfl, rfl, so, ct, rfl, rfl, rfl⟩ st t
      (Nat.add_sub_cancel' sat.count)).mono fun b _ b' _ ⟨e₁, v, e₂, st', t'⟩ => .inl ⟨congrArg (·.1) e₁, by rw [e₁]; rfl, ?_, t'⟩)
    · rintro ⟨⟨k, _⟩, _⟩ ⟨⟨_, _⟩, l₂⟩ x h
      dsimp only at h
      obtain ⟨rfl, rfl, so, ct, rfl, e₂, rfl⟩ := h
      rw [e₂]
      exact .map ((N S π drawing finishing (fun l₁ l₂ => l₁ = stripped l ∧ l₂ = l) (.reply c x 0 default) k _ _ trivial so ct ⟨rfl, rfl⟩ nofun).mono
        fun b _ b' _ ⟨e₁, e₂, d, so', ct', v, _⟩ => ⟨e₁, d, e₂, rfl, so', ct', v.1, v.2, rfl⟩)
    · obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := v
      exact ⟨v₁, v₂, v₃, v₄, v₅.trans (congrArg _ v₆.symm), by rw [v₆, v₇]; exact e₂ ▸ st', by rw [v₆, v₇]; exact e₂ ▸ du⟩
theorem twinned_own (i x u u') (h : Twinned r S π u u') : Tied (fun a b => a.1 = b.1 ∧ Twinned r S π a.2 b.2) ((idealBelow Φ r S π).own i x u) ((simBelow Φ r S π).own i x u') := by
  obtain ⟨⟨z, fed⟩, ⟨k, _⟩, _⟩ := u; obtain ⟨_, ⟨_, tab⟩, l⟩ := u'
  dsimp only [Twinned, Paired] at h
  obtain ⟨rfl, ⟨rfl, rfl, so, ct, rfl, st, du⟩, t⟩ := h
  show Tied _ (if i ∈ C then _ else PMF.map _ ((late Γ).own (· ∈ C) i x _)) (if i ∈ C then _ else PMF.map _ ((late Γ).own (· ∈ C) i x _))
  rw [late_own, late_own]
  split
  · exact .pure ⟨rfl, rfl, ⟨rfl, rfl, so, ct, rfl, st, du⟩, t⟩
  refine .map (.pure ⟨say_undue .., rfl, ⟨rfl, rfl, so, ct, ?_, st.follows (Follows.update fun p t => hear_keeps x t), du.update fun p => (hear_undue i x p).2⟩, t⟩)
  dsimp only
  rw [stripped_update, stripped, Option.map_map, Option.map_map]
  rw [show Late.hear i x ∘ undue = undue ∘ Late.hear i x from funext fun p => (hear_undue i x p).1]
theorem sound_start {seeded first} : Sound r s ⟨fun _ => none, first, fun _ => [], seeded⟩ ⟨[], [], [], []⟩ := ⟨orderly_empty, nofun, nofun, nofun, nofun⟩
theorem tracks_start {seeded first} : Tracks ({} : Record Φ) ⟨fun _ => none, first, fun _ => [], seeded⟩ ⟨[], [], [], []⟩ := ⟨rfl, nofun, nofun⟩
attribute [local irreducible] Prog.Same Prog.Below in
theorem ideal_tie (ok : Γ.OnLines) (N : Nets r Φ) {τ : Testing} (n : Numbers) (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))) : IdealTie r n B := by
  refine Prog.Below.pr (Prog.Below.right _ fun x => Prog.Below.right _ fun y => ?_) _
  refine (Prog.Below.of_same (Prog.Same.sample_pure _ ((idealBelow Φ r y.1 y.2).flagged τ C n.Qa n.Qs B _ x))).trans (.trans ?_
    (Prog.Below.of_same (Prog.Same.sample_pure _ ((simBelow Φ r y.1 y.2).flagged τ C n.Qa n.Qs B _ x)).symm))
  exact Machine.until B (I := Twinned r y.1 y.2) (twinned_net ok N) twinned_own (fun _ _ q k => Bool.false_ne_true (q.2.1.2.1.symm.trans k)) (fun _ q => q.elim) x
    ⟨rfl, ⟨rfl, rfl, sound_start, fun _ _ q => (by cases q), rfl, seated_start, fun _ _ q => (by cases q)⟩, tracks_start⟩
end Glaze.Game.Joined.OnEngine.Wire.Squares
