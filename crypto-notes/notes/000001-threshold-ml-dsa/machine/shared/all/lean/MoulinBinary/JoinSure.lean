import MoulinBinary.Join
import MoulinBinary.SureStmt
import Moulin.UTop
/-! Soundness of reports and stored shares of machine code, from that of the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop} {p p' : List (Past Store)}
/-- The reduction for machine code: that for the program, on the wrapped adversary. -/
noncomputable def reduceS (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans Unit) : (n k r g : Nat) → KemAdv :=
  Moulin.reduceS (fun e => opened (code e)) room W (wrap tr A)
/-- Records that differ in leakage only. -/
def Twin (x x' : Past Store) : Prop := x.P = x'.P ∧ x.wrote = x'.wrote ∧ replies x.seen = replies x'.seen ∧ stored x.seen = stored x'.seen
def Twins (p p' : List (Past Store)) : Prop := (∀ x ∈ p, ∃ x' ∈ p', Twin x x') ∧ ∀ x' ∈ p', ∃ x ∈ p, Twin x x'
theorem sound_of {m m' : Machine XQ Store} (hv : m.view = m'.view) (h : Twins p p') {w fs} (s : Sound m W w fs p) : Sound m' W w fs p' := by
  have R : ∀ {x x'}, Twin x x' → ∀ y k, x.Reports m y k ↔ x'.Reports m' y k := fun t y k => by
    unfold Past.Reports; rw [hv, t.1, t.2.2.1, t.2.2.2]
  have N : ∀ {x x'}, Twin x x' → ∀ y k, x'.Names m' y k → x.Names m y k := fun t y k n => n.imp (R t y k).2 fun z => t.2.1 ▸ z
  obtain ⟨s1, s2, s3, X, s4, s5⟩ := s
  refine ⟨s1, fun z hz => ?_, fun pk b => ?_, X, fun x' hx y pk r => ?_, fun x' hx y key n => ?_⟩
  · obtain ⟨x, hx, a, b⟩ := s2 z hz
    obtain ⟨x', hx', t⟩ := h.1 x hx
    exact ⟨x', hx', t.1 ▸ a, t.2.1 ▸ b⟩
  · obtain ⟨x, hx, y, a, r⟩ := s3 pk (by unfold World.Born at b ⊢; rwa [hv])
    obtain ⟨x', hx', t⟩ := h.1 x hx
    exact ⟨x', hx', y, t.1 ▸ a, (R t _ _).1 r⟩
  · obtain ⟨x, hx', t⟩ := h.2 x' hx
    exact t.1 ▸ s4 x hx' y pk ((R t _ _).2 r)
  · obtain ⟨x, hx', t⟩ := h.2 x' hx
    have k := s5 x hx' y key (N t _ _ n)
    rw [← t.1]
    refine ⟨k.1, fun z' hz y' key' r ns n' => ?_⟩
    obtain ⟨z, hz', u⟩ := h.2 z' hz
    rw [← u.1]; exact k.2 z hz' y' key' r ns (N u _ _ n')
theorem lost_le (O : Oracle) (w : World Store) (h : Twins p p') :
    (under O (lost W (codeMachine code) (w, p'))).E ind ≤ (under O (lost W (prog code) (w, p))).E ind := by
  unfold lost
  split
  · exact Rat.le_refl
  · rw [under_map, under_map]
    refine E_mono _ fun l => ?_
    by_cases k : ¬w.NoGood W ∧ ¬Sound (codeMachine code) W w (w.files.zip l) p'
    · have k' : ¬w.NoGood W ∧ ¬Sound (prog code) W w (w.files.zip l) p := ⟨k.1, fun s => k.2 (sound_of (m := prog code) rfl h s)⟩
      rw [decide_eq_true k, decide_eq_true k']
    · rw [decide_eq_false k]; exact ind_nonneg _
theorem Twins.add (h : Twins p p') {α : Type} (l : List α) {f f' : α → Past Store} (k : ∀ a, Twin (f a) (f' a)) :
    Twins (l.map f ++ p) (l.map f' ++ p') := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rcases List.mem_append.1 hx with m | m
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m; exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha), k a⟩
  · obtain ⟨y, hy, t⟩ := h.1 x m; exact ⟨y, List.mem_append_right _ hy, t⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m; exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha), k a⟩
  · obtain ⟨y, hy, t⟩ := h.2 x m; exact ⟨y, List.mem_append_right _ hy, t⟩

variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hB
theorem lost_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans Unit) : ∀ w p p', A.Budget (off B code) 0 →
    Short w → Twins p p' →
    (under O ((A.via (fun s c => stepL (machine B code c.2) W s c.1) (w, p')).bind fun r => lost W (codeMachine code) r.2)).E ind ≤
      (under O (((wrap tr A).via (stepL (prog code) W) (w, p)).bind fun r => lost W (prog code) r.2)).E ind := by
  induction A with
  | ret o => exact fun w p p' _ _ t => lost_le O w t
  | coin d k ih =>
    intro w p p' hA hw t
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w p p' (hA b hb) hw t
  | ask c k ih =>
    intro w p p' hA hw t
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind, stepL, stepL, under_map, under_map]
    refine step_le hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s z e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      refine ih a' w' _ _ ((hA.2 a').mono (Nat.sub_le ..)) s ?_
      cases c.1 <;> first | exact t | skip
      cases a <;> cases a' <;> first | exact t | exact z.elim | exact t.add _ fun _ => ⟨rfl, rfl, z⟩
    · simp only [e, Option.elim, Prog.via, Prog.bind, lost, f, if_true, under_ret, ind_true]
      exact Rat.le_refl

/-- **Reports and stored shares of machine code are sound.** -/
theorem sure_on (hR : Refines code room Rep) (hT : Tidy code) : SureOn B code (reduceS tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := sure_of (refines_opened hR) W (wrap tr A) q n k r g γ hW hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ =>
    lost_via hB hT hW O A _ _ _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩ ⟨nofun, nofun⟩

end Threshold.Moulin.On
