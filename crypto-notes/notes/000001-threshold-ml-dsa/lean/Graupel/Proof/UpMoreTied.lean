import Graupel.Proof.UpMoreSign
import Graupel.Proof.UpSumPlan
open Common
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel.Proof.Sign (Engine Top Caps Name Held Open staged)
variable {E : Engine} {C : Caps} {S : Setup E} (κ : Keys E)

def kept (h : Kept (Vec 5 Fq)) : Kept (Option (Fin P4)) := ⟨h.x, h.α, h.name, h.c, some (armed κ h.α h.x.k h.c).v⟩
def staging : Stage (Vec 5 Fq) → Stage (Option (Fin P4))
  | .new => .new | .picked h => .picked (kept κ h) | .told h => .told (kept κ h) | .over => .over
def lowered (t : Tries (Vec 5 Fq)) : Tries (Option (Fin P4)) := ⟨t.blocks, t.used, fun τ => staging κ (t.stage τ), t.mus⟩
def holding (h : Kept (Vec 5 Fq)) (j : Fin 16) : Held :=
  (h.name, { armed κ h.α h.x.k h.c with pick := j }, h.y + modq (scale h.c κ.k.s.1))
structure Tied (t : Tries (Vec 5 Fq)) (u : Sign.Tries E.Block) : Prop where
  blocks : u.blocks = t.blocks.map (E.generate (E.key κ.x))
  used : u.used = t.used
  mus : u.mus = t.mus
  new : ∀ τ, t.stage τ = .new → u.stage τ = .new
  held : ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → ∃ j, u.stage τ = staged (some (holding κ h j))
variable {κ} {t : Tries (Vec 5 Fq)} {u : Sign.Tries E.Block} {τ : Name} {g : (z : Sign.Top) → z.Ans E} {T : Table E}
theorem Tied.start : Tied κ Tries.start Sign.Tries.start := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ e => by simp [Tries.start] at e⟩
theorem Tied.ready (h : Tied κ t u) {x b} (r : Ready C S T x t b) (d w v) :
    Sign.Ready C ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, ⟨0, by decide⟩⟩ u (E.generate (E.key κ.x) b) :=
  ⟨by rw [h.blocks, List.getElem?_map, r.1]; rfl, h.new _ r.2.1, h.used ▸ r.2.2.1, h.used ▸ r.2.2.2.1⟩
theorem Tied.put (h : Tied κ t u) {t' : Tries (Vec 5 Fq)} {u' : Sign.Tries E.Block} {v w}
    (blocks : u'.blocks = t'.blocks.map (E.generate (E.key κ.x))) (used : u'.used = t'.used) (mus : u'.mus = t'.mus)
    (e : t'.stage = update t.stage τ v) (e' : u'.stage = update u.stage τ w) (old : v ≠ .new)
    (held : ∀ h, v = .picked h ∨ v = .told h → ∃ j, w = staged (some (holding κ h j))) : Tied κ t' u' := by
  refine ⟨blocks, used, mus, fun a => ?_, fun a => ?_⟩ <;> rw [e, e'] <;> by_cases c : a = τ
  · subst c; rw [update_self]; exact (absurd · old)
  · rw [update_of_ne c, update_of_ne c]; exact h.new a
  · subst c; rw [update_self, update_self]; exact held
  · rw [update_of_ne c, update_of_ne c]; exact h.held a
theorem Tied.told (h : Tied κ t u) {k} (e : t.stage τ = .picked k) : Tied κ (t.set τ (.told k)) u :=
  h.put h.blocks h.used h.mus rfl (update_eq_self τ _).symm nofun fun k' n => by
    obtain rfl : k = k' := by simpa using n
    exact h.held τ k (.inl e)
theorem add_modq {n : ℕ} (a b : Vec n ℤ) : modq (a + b) = modq a + modq b := funext fun _ => Int.cast_add ..
theorem held_cases (pk : κ.k.pk = κ.table.pk) (x : Moment) (b d w v) (y : Pair) :
    let h := heldOf g κ.k ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, ⟨0, by decide⟩⟩ (E.generate (E.key κ.x) b) y
    let o := x.pick g κ.table (Common.image κ.table.A y)
    o = none ∧ h = none ∨ ∃ p j, o = some p ∧ h = some (holding κ ⟨x, b, p.1, p.2, modq y.1⟩ j) := by
  simp only [heldOf, Moment.pick, pk, Open.rounded]
  cases x.m with
  | none => exact .inl ⟨rfl, rfl⟩
  | some m =>
    simp only [Option.bind_some, steerOf, Sign.keepOf, Sign.armOf, show κ.table.pk.A = κ.table.A from rfl]
    cases firstGood _ with
    | none => exact .inl ⟨rfl, rfl⟩
    | some j =>
      refine .inr ⟨_, j, rfl, ?_⟩
      simp only [Option.map_some, holding, armed, add_modq]
theorem Tied.after (h : Tied κ t u) (pk : κ.k.pk = κ.table.pk) (x : Moment) (b d w v) (y : Pair) :
    let o : Open := ⟨x.τ, x.no, x.k, x.m, d, w, v, x.uo, x.sh, ⟨0, by decide⟩⟩; let k := heldOf g κ.k o (E.generate (E.key κ.x) b) y
    let t' := t.after g κ.table x b (Common.image κ.table.A y, modq y.1)
    (lowered κ t).after g κ.table x b (Common.image κ.table.A y, k.map (·.2.1.v)) = lowered κ t' ∧
      Tied κ t' (opened g u κ.k.pk o k) := by
  intro o k t'
  have mus : (opened g u κ.k.pk o k).mus = t'.mus := by simp only [opened, t', Tries.after, h.mus, pk, o]
  have used : (opened g u κ.k.pk o k).used = t'.used := congrArg (_ :: ·) h.used
  rcases held_cases (g := g) pk x b d w v y with ⟨e, e'⟩ | ⟨p, j, e, e'⟩
  · refine ⟨congrArg (Tries.mk _ _ · _) ?_, h.put h.blocks used mus rfl rfl (by simp [e]) (by simp [e])⟩
    simp only [t', Tries.after, e]; exact (comp_update (staging κ) t.stage x.τ .over).symm
  · refine ⟨congrArg (Tries.mk _ _ · _) ?_, h.put h.blocks used mus rfl rfl (by simp [e]) fun k' n => ⟨j, ?_⟩⟩
    · simp only [t', Tries.after, e, k, o, e']
      exact (comp_update (staging κ) t.stage x.τ (.picked ⟨x, b, p.1, p.2, modq y.1⟩)).symm
    · obtain rfl : ⟨x, b, p.1, p.2, modq y.1⟩ = k' := by simpa [e] using n
      exact congrArg staged e'
end Graupel.Proof.Up.Sums
