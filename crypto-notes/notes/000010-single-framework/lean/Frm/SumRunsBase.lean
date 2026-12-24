import Frm.SumBase
import Frm.StdDef
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C Q Y σ α β : Type}

def data (rec : Nat → Pb × X) (G : List Nat) : List Pb := G.map fun g => (rec g).1
def values (rec : Nat → Pb × X) : Nat → X := fun g => (rec g).2
/-- A session on the slot a and the input m can run: the public data give the allowed set W, which has an honest member; in the
state s the source gives the records rec of the slot to the honest members; and the maps of the program may open. -/
structure Session (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (s : S.σ) (a : Sl) (m : In)
    (W : List Pt) (rec : Nat → Pb × X) : Prop where
  set : Γ.W a (data rec (Γ.G a)) = some W
  ok : P.ok W
  nodup : W.Nodup
  one : ∃ i ∈ W, P.cor i = false
  gives : ∀ i ∈ W, P.cor i = false → ∀ g ∈ Γ.G a, Eqv (S.hon s (i, g)) (.pure (some (rec g), s))
  adm : ∀ vs φ, Yields (Γ.next a (data rec (Γ.G a)) m vs) (some φ) → B.adm (Γ.G a) φ
/-- The records G that were read before are those of rec. -/
def Fits (c : Cache Pb X) (G : List Nat) (rec : Nat → Pb × X) : Prop := ∀ g ∈ G, c g = none ∨ c g = some (rec g)
def inTurn (f : Pt → Prog Q Y Unit) : List Pt → Prog Q Y Unit
  | [] => .ret ()
  | i :: l => (f i).bind fun _ => inTurn f l

def Has (c : Cache Pb X) (G : List Nat) (rec : Nat → Pb × X) : Prop := ∀ g ∈ G, c g = some (rec g)
theorem Has.fits {c : Cache Pb X} {G rec} (h : Has c G rec) : Fits c G rec := fun g m => .inr (h g m)
theorem Has.ext {c c' : Cache Pb X} {G rec} (h : Has c G rec) (e : CExt c c') : Has c' G rec := fun g m => e _ _ (h g m)
theorem Has.val {c : Cache Pb X} {G rec} (h : Has c G rec) {φ : (Nat → X) → O} (r : Rd G φ) (x0 : X) : φ (c.val x0) = φ (values rec) :=
  r _ _ fun g m => by simp only [Cache.val, h g m, values, Option.map_some, Option.getD_some]
theorem keep_fits {c : Cache Pb X} {G rec g} (h : Fits c G rec) (m : g ∈ G) :
    Fits (c.keep g (rec g)) G rec ∧ c.keep g (rec g) g = some (rec g) := by
  have k : c.keep g (rec g) g = some (rec g) := by
    rcases h g m with e | e
    · simp [Cache.keep, e, put_self]
    · exact Run.keep_ext _ _ _ _ _ e
  refine ⟨fun g' m' => ?_, k⟩
  by_cases e : g' = g
  · exact .inr (e ▸ k)
  · unfold Cache.keep; split
    · exact h g' m'
    · rw [put_ne _ _ e]; exact h g' m'
section
variable {S : Src Pt Pb X A C} {s : S.σ} {i : Pt} {G : List Nat} {rec : Nat → Pb × X}
  (hS : ∀ g ∈ G, Eqv (S.hon s (i, g)) (.pure (some (rec g), s)))
include hS
theorem read1_gives {c : Cache Pb X} (h : Fits c G rec) {g} (m : g ∈ G) (F) :
    ((read1 c i g).run S.hon s).E F = F ((some (rec g).1, c.keep g (rec g)), s) := by
  rw [E_read1 S, hS g m, E_pure]; simp only [(keep_fits h m).2, Option.map_some]
theorem readAll_gives : ∀ (l : List Nat) (c : Cache Pb X), l ⊆ G → Fits c G rec →
    ∃ c', Fits c' G rec ∧ CExt c c' ∧ Has c' l rec ∧ ∀ F, ((readAll i l c).run S.hon s).E F = F ((true, c'), s)
  | [], c, _, h => ⟨c, h, CExt.refl _, nofun, fun _ => E_ret _ _ _ _⟩
  | g :: l, c, u, h => by
    have m := u List.mem_cons_self
    obtain ⟨c', a1, a2, a3, a4⟩ := readAll_gives l _ (fun _ x => u (List.mem_cons_of_mem _ x)) (keep_fits h m).1
    refine ⟨c', a1, (Run.keep_ext _ _ _).trans a2, fun k x => ?_, fun F => ?_⟩
    · rcases List.mem_cons.1 x with rfl | x
      · exact a2 _ _ (keep_fits h m).2
      · exact a3 k x
    · simp only [readAll, E_run_bind, read1_gives hS h m, Option.isSome_some, if_true, a4]
end

def Runs (st : Step σ Q Y) (T : Prog Q Y Unit) (s s' : σ) : Prop := ∀ F, (T.run st s).E F = F ((), s')
theorem inTurn_runs {st : Step σ Q Y} {f : Pt → Prog Q Y Unit} {L : List Pt} (I : List Pt → σ → Prop)
    (h : ∀ d i s, i ∈ L → i ∉ d → I d s → ∃ s', Runs st (f i) s s' ∧ I (i :: d) s') : ∀ (l d : List Pt) s, l ⊆ L → l.Nodup →
    (∀ i ∈ l, i ∉ d) → I d s → ∃ s' d', Runs st (inTurn f l) s s' ∧ I d' s' ∧ ∀ i, i ∈ d' ↔ i ∈ l ∨ i ∈ d
  | [], d, s, _, _, _, x => ⟨s, d, fun _ => E_ret _ _ _ _, x, by simp⟩
  | i :: l, d, s, u, n, o, x => by
    obtain ⟨s1, r1, x1⟩ := h d i s (u List.mem_cons_self) (o i List.mem_cons_self) x
    have n' := List.nodup_cons.1 n
    obtain ⟨s2, d', r2, x2, e⟩ := inTurn_runs I h l (i :: d) s1 (fun _ y => u (List.mem_cons_of_mem _ y)) n'.2 (fun j y z => by
      rcases List.mem_cons.1 z with rfl | z
      · exact n'.1 y
      · exact o j (List.mem_cons_of_mem _ y) z) x1
    exact ⟨s2, d', fun F => by rw [inTurn, E_run_bind, r1]; exact r2 F, x2, fun j => by rw [e]; simp only [List.mem_cons]; grind⟩
theorem E_hbind {uY : List HY} (h : HP HX HY α) (f : α → HP HX HY β) (τ : Table HX HY) (F) :
    ((Std.hbind h f).prog.run (lazy uY) τ).E F = (h.prog.run (lazy uY) τ).E fun r => ((f r.1).prog.run (lazy uY) r.2).E F := by
  induction h generalizing τ with
  | ret a => exact (E_ret _ a τ fun r => ((f r.1).prog.run (lazy uY) r.2).E F).symm
  | ask x k ih => simp only [Std.hbind, HP.prog, E_ask]; exact E_congr _ fun r => ih r.1 r.2
theorem E_hp_eq {uY : List HY} (h : HP HX HY α) (τ : Table HX HY) {F F' : α × Table HX HY → Rat}
    (e : ∀ o τ', det τ' h = some o → F (o, τ') = F' (o, τ')) : (h.prog.run (lazy uY) τ).E F = (h.prog.run (lazy uY) τ).E F' :=
  Rat.le_antisymm (Run.E_hp h τ fun o τ' d _ => le_of_eq' (e o τ' d)) (Run.E_hp h τ fun o τ' d _ => le_of_eq' (e o τ' d).symm)

end Frm.Sum
