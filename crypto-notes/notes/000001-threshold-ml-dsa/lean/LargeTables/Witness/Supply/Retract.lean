import LargeTables.Witness.Supply.Words

/-! # One additive map onto the words that fixes them -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical LargeTables.Setting LargeTables.Setting.Program Ring
variable {G : Setting} {ρ : G.Rg} (P : G.Program) (B : Finset G.H) (π : (ρ : G.Rg) → G.Held ρ → (G.σ → G.P ρ) →+ G.σ → G.P ρ)

/-- The values of the streams on a wire, moved into its domain. -/
def projected (x : G.Held ρ) : All G →+ G.σ → G.P ρ := (π ρ x).comp ((valuesH (P.held x)).comp (onWire x))
/-- What a value by elements adds to the slots of its wire. -/
def mend (x : G.Held ρ) (v : G.Value ρ) : All G →+ G.σ → G.P ρ := match P.value ρ v with
  | some ⟨w, a, e, .elements l⟩ => if Held.prog w = x then
      .mk' (fun d => (readH l d - (G.kind ρ).out (projected P π x d a.1) a.2) • e) fun _ _ => by
        simp only [map_add, Pi.add_apply, ← add_smul]; congr 1; ring else 0
  | _ => 0
def aimed (x : G.Held ρ) : All G →+ G.σ → G.P ρ := projected P π x + ∑ v, mend P π x v
def newWire (x : G.Held ρ) : All G →+ G.H → G.P ρ := if P.Drafted x then (fillH (P.held x).used B).comp ((aimed P π x).prod (onWire x)) else onWire x
/-- Adds the polynomial with the slots m that vanishes on B. -/
def moved {ρ : G.Rg} (y : All G →+ G.H → G.P ρ) (m : All G →+ G.σ → G.P ρ) : All G →+ G.H → G.P ρ := y + (fillH univ B).comp (m.prod 0)
def lanesH (ρ : G.Rg) : (G.σ → G.P ρ) →+ G.σ → G.P ρ := .mk' (fun m s => (G.kind ρ).inn ((G.kind ρ).out (m s))) fun _ _ => by funext s; simp
def redH (l : G.Lift ρ) : (G.σ → G.P ρ) →+ G.σ → G.P G.bit := .mk' (fun m s => (G.down ρ l).red (m s)) fun _ _ => by funext s; simp
def newVeil : (t : G.Veil ρ) → All G →+ G.H → G.P ρ
  | .prog t => onVeil (.prog t)
  | .square l => if P.liftRound l ≠ 0 then moved B (onVeil (.square l)) (-(lanesH ρ).comp ((slotsH ρ).comp (onVeil (.square l)))) else onVeil (.square l)
  | .opened t => if ρ ∈ P.rings then moved B (onVeil (.opened t)) (-(slotsH ρ).comp (onVeil (.opened t))) else onVeil (.opened t)
def newBits (l : G.Lift ρ) : All G →+ G.H → G.P G.bit := if P.Formed l then moved B (onBits l)
  ((lanesH _).comp ((redH l).comp ((slotsH ρ).comp (newWire P B π (.seed l))) - (slotsH _).comp (onBits l))) else onBits l
/-- The map. -/
def retract : All G →+ All G := .mk' (fun d j => (fun _ x => newWire P B π x d j, fun _ t => newVeil P B t d j, fun _ l => newBits P B π l d j)) fun a b => by
  funext j; simp only [map_add]; rfl

variable {P B π} (ok : G.Ok) (g : P.Good) (hB : #B = G.f) (hπ : ∀ ρ x, (∀ m, π ρ x m ∈ (P.held x).domain) ∧ ∀ m ∈ (P.held x).domain, π ρ x m = m)
theorem slots_moved (ok : G.Ok) (hB : #B = G.f) (y : All G →+ G.H → G.P ρ) (m : All G →+ G.σ → G.P ρ) (d) : slotsH ρ (moved B y m d) = slotsH ρ (y d) + m d := by
  simp only [moved, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, map_add, slots_fill ok hB]
theorem moved_zero {y : All G →+ G.H → G.P ρ} {m : All G →+ G.σ → G.P ρ} {d} (h : m d = 0) : moved B y m d = y d := by
  simp only [moved, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, h, AddMonoidHom.zero_apply]
  rw [show ((0, 0) : (G.σ → G.P ρ) × (G.H → G.P ρ)) = 0 from rfl, map_zero, add_zero]
theorem readH_retract (l : List (G.V ρ × G.Pos ρ × G.Cover ρ)) (d) : readH l (retract P B π d) = readH l d := rfl
include g hπ in
theorem aimed_mem (x : G.Held ρ) (d) : aimed P π x d ∈ (P.held x).domain := by
  simp only [aimed, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply]
  refine add_mem ((hπ ρ x).1 _) (sum_mem fun v _ => ?_)
  unfold mend
  split
  · rename_i w a e l h
    split_ifs with hx
    · subst hx; exact Shape.smul_mem _ (g.values ρ v _ h).2.2.1
    · exact zero_mem _
  · exact zero_mem _
include g in
theorem aimed_value {v u l} (h : P.value ρ v = some u) (h' : u.how = .elements l) (d) :
    (G.kind ρ).out (aimed P π (.prog u.wire) d u.pos.1) u.pos.2 = readH l d := by
  obtain ⟨w, a, e, how⟩ := u
  cases h'
  simp only [aimed, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, Pi.add_apply, Finset.sum_apply, map_add, map_sum]
  rw [sum_eq_single v (fun v' _ ne => ?_) (by simp)]
  · have one := (g.values ρ v _ h).2.2.2.1 v _ h rfl
    simp only [if_true] at one
    simp only [mend, h, if_true, AddMonoidHom.mk'_apply, Pi.smul_apply, map_smul, smul_eq_mul, one]
    ring
  · unfold mend
    split
    · rename_i w' a' e' l' hv
      split_ifs with hx
      · have := (g.values ρ v' _ hv).2.2.2.1 v _ h (Held.prog.inj hx).symm
        simp only [if_neg ne.symm] at this
        simp only [AddMonoidHom.mk'_apply, Pi.smul_apply, map_smul, smul_eq_mul, this, mul_zero]
      · simp
    · simp
include g in
theorem drafted_value {v u} (h : P.value ρ v = some u) : P.Drafted (.prog u.wire) := by
  have k := (g.values ρ v u h).1
  have w := (g.wires ρ u.wire).2.2
  rw [k] at w
  exact ⟨by simp only [Program.slice]; rw [k]; simp only; omega, by simp, by simp⟩
theorem drafted_seed {l : G.Lift ρ} (h : P.Formed l) : P.Drafted (.seed l) := by
  refine ⟨?_, by simp, by simp⟩
  rcases e : P.lift ρ l with _ | u <;> simp_all [Formed, Program.slice]
include ok g hB hπ in
theorem newWire_spec {x : G.Held ρ} (hx : P.Drafted x) (d) : newWire P B π x d ∈ wireCode (P.held x) ∧ valuesH (P.held x) (newWire P B π x d) = aimed P π x d := by
  simp only [newWire, if_pos hx, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply]
  exact fill_code ok hB _ (aimed_mem g hπ x d) _
include ok g hB hπ in
theorem retract_mem (d : All G) : retract P B π d ∈ free P := by
  refine ⟨fun ρ x hx => (newWire_spec ok g hB hπ hx d).1, fun ρ v u l h h' => ?_, fun ρ l h s => ?_, fun ρ l h s => ?_, fun ρ h t s => ?_⟩
  · rw [readH_retract, ← aimed_value (π := π) g h h' d, ← (newWire_spec ok g hB hπ (drafted_value g h) d).2]
    exact congrArg (fun z => (G.kind ρ).out z u.pos.2) (slots_on _ (g.values ρ v u h).2.1)
  · show (G.kind G.bit).out (slotsH _ (newBits P B π l d) s) = (G.kind G.bit).out ((G.down ρ l).red (slotsH ρ (newWire P B π (.seed l) d) s))
    simp [newBits, h, slots_moved ok hB, lanesH, redH, out_inn]
  · show (G.kind ρ).out (slotsH _ (newVeil P B (.square l) d) s) = 0
    simp [newVeil, h, slots_moved ok hB, lanesH, out_inn]
  · show slotsH _ (newVeil P B (.opened t) d) s = 0
    simp [newVeil, h, slots_moved ok hB]
include ok g hB hπ in
theorem newWire_fix {d : All G} (hd : d ∈ free P) (x : G.Held ρ) : newWire P B π x d = onWire x d := by
  unfold newWire
  split_ifs with hx
  · have c := hd.wire ρ x hx
    have e : projected P π x d = valuesH (P.held x) (onWire x d) := (hπ ρ x).2 _ c.2
    have z (v) : mend P π x v d = 0 := by
      unfold mend
      split
      · rename_i w a e' l hv
        split_ifs with hw
        · subst hw
          have := hd.value ρ v _ l hv rfl
          rw [slots_on (h := P.held (.prog w)) _ (g.values ρ v _ hv).2.1] at this
          simp only [AddMonoidHom.mk'_apply, e, ← this, sub_self, zero_smul]
        · rfl
      · rfl
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, aimed, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, z, sum_const_zero, add_zero, e]
    exact fill_self ok hB (held_nonempty ok g x) c
  · rfl
include ok g hB hπ in
theorem retract_fix {d : All G} (hd : d ∈ free P) : retract P B π d = d := by
  have veil (ρ) (t : G.Veil ρ) : newVeil P B t d = onVeil t d := by
    cases t with
    | prog => rfl
    | square l =>
      simp only [newVeil]; split_ifs with h
      · exact moved_zero (funext fun s => by simp [lanesH, hd.square ρ l h s])
      · rfl
    | opened t =>
      simp only [newVeil]; split_ifs with h
      · exact moved_zero (funext fun s => by simp [hd.opened ρ h t s])
      · rfl
  have bits (ρ) (l : G.Lift ρ) : newBits P B π l d = onBits l d := by
    simp only [newBits]; split_ifs with h
    · exact moved_zero (funext fun s => by simp [lanesH, redH, newWire_fix ok g hB hπ hd, hd.bits ρ l h s])
    · rfl
  funext j
  simp only [retract, AddMonoidHom.mk'_apply, newWire_fix ok g hB hπ hd, veil, bits]
  rfl

end LargeTables.Witness
