import Adaptive.Records.Witness.Link
import Adaptive.Records.Proof.SeedsDirect
/-! # A seed that can be guessed gives the key of a pair -/
noncomputable section
namespace Adaptive.Records.Witness
open Classical Common Function Net Link Link.Seeds
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open scoped ENNReal

/-- A machine with no messages, whose oracle answers 0. The adversary's output is the verdict. -/
abbrev idle : Net Empty None Unit Prop where
  P := Bool
  Pid := Unit
  Hd := Unit
  St := Unit
  Act := Empty
  View := Unit
  O := Unit
  Body _ := ZMod 3
  RO _ := Fin 256
  start := pure ((), ())
  out _ := []
  owner _ _ := none
  fell _ _ := False
  oracle _ _ := pure 0
  act a := a.elim
  take _ _ _ s := pure ((), s)
  win a _ := pure a
abbrev tiny : Link idle (Fin 256) Unit (Fin 2) where
  n := 2
  E := Unit
  Sd := Fin 256
  Cn := Fin 256
  EK := Fin 256
  DK := Fin 256
  CT := Fin 256
  Y := Fin 2 × ZMod 3
  Γ := blank
  who j := decide (j = 1)
  lo _ := 1
  hi _ := 0
  gen d := (d, d)
  enc k c := (c + k, c)
  dec k c := c - k
  text := written
  cut | .tag .., y => y.1 | .pad .., y => y.2
  apart _ _ _ := rfl
  text_inj := (small took).text_inj
  cut_law := by rintro (_ | _) <;> exact ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_const, Cell.law]
/-- There is one seed alone. -/
abbrev lone : tiny.Seeds := { Λ := Unit, query := fun _ _ => (), value := fun | _, .key _, y => y | _, .coin .., y => y }
/-- It derives the seed of the pair's key, and tests it against the public key. -/
def guesser : lone.Foe := ⟨Wit.one 1, Wit.first 1, fun i => .ask (.derive () (.key ())) fun d => .ret (d = i.2.1.1 ())⟩
/-- It wins with seeds, and once in 256 runs with fresh draws. So the term for the search is needed. -/
def Derived : Prop := guesser.Meets Seeds.keyed (Law.Plain Seeds.queried · 1) 0 0 1 ∧ Seeds.real .closed 0 guesser = 1 ∧
  Link.real .closed 0 (wrap guesser) = 1 / 256

def coinLaw {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] (L : Link N K S T) : PMF L.box.Coins :=
  unif L.box.Coins
theorem coinLaw_first {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] (L : Link N K S T) (e : L.E)
    (g : L.Sd → ℝ≥0∞) : mean (coinLaw L) (fun z => g (z.1 e)) = mean (unif L.Sd) g := by
  rw [coinLaw, mean_unif_prod fun z : L.box.Coins => g (z.1 e)]
  simp only [mean_const]
  rw [unif_update e]
  simp only [update_self, mean_const]
theorem derived_holds : Derived := by
  have m : guesser.Meets Seeds.keyed (Law.Plain Seeds.queried · 1) 0 0 1 := ⟨Tables.Witness.one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have f := (seeded _ _ _ _ _ _ _ idle tiny lone .closed 0 guesser (fun _ => true) 0 0 1 0
    ⟨fun a => a.elim, fun _ _ _ _ => ⟨List.prefix_rfl, fun _ => id⟩⟩ m (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial)
    Tables.Witness.still).1
  have run (always : Prop) : (blank.beside 2 False .closed).law ((lone.game always 0).run guesser.shadow ()) True =
      mean (coinLaw tiny) fun z => ind ((if always then z.1 () else 0) = z.1 ()) := by
    refine (late_left (L := tiny) _).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ _))
    refine (ev_opening _ _).trans (mean_congr _ fun z _ => ?_)
    refine (ev_pure ..).trans ((ev_up (g := plainSide tiny .closed) (Sum.inr .keys) _).trans ((mean_map ..).trans
      ((mean_lawWith_pure ..).trans ((mean_congr _ fun b _ => ?_).trans (mean_const ..)))))
    simp only [guesser, Attacker.shadow, Tree.shadow, Prog.serve, ← Prog.bind_eq, evU, ev_bind, host, boxed_machine, ev_map]
    rw [boxed_derived (L := tiny) ()]
    simp only [ev_map, derived, Set.mem_empty_iff_false, or_false, true_and]
    by_cases a : always
    · simp only [if_pos a, ev_pure, ev_ret, bare, via_pure]; exact ind_congr ⟨fun _ => trivial, fun _ => ⟨rfl, Nat.le_refl 0⟩⟩
    · simp only [if_neg a, ev_map, ev_pure, ev_ret, bare, via_pure]; exact ind_congr ⟨And.left, fun h => ⟨h, Nat.le_refl 0⟩⟩
  refine ⟨m, ?_, ?_⟩
  · rw [Seeds.real, Env.Pr]
    exact (congrArg _ ((run True).trans ((mean_congr _ fun z _ => ind_pos (if_pos trivial)).trans (mean_const ..)))).trans ENNReal.toReal_one
  · rw [Link.real, Tables.Box.chance, pr_id, ← late_eq m f]
    refine (congrArg ENNReal.toReal ((run False).trans (?_ : _ = (256 : ℝ≥0∞)⁻¹))).trans (by simp)
    simp only [if_false]
    refine (coinLaw_first tiny () fun v => ind (0 = v)).trans ?_
    exact (mean_congr _ fun v _ => ind_congr eq_comm).trans ((mean_ind_eq ..).trans (by rw [unif_apply]; simp))

/-- The same machine, whose queries read a random oracle. -/
abbrev asking : Net (Empty ⊕ Option Unit × Option (Fin 256)) (Two None fun _ => Fin 256) Unit Prop :=
  { P := Bool, Pid := Unit, Hd := Unit, St := Unit, Act := Empty, View := Unit, O := Option Unit × Option (Fin 256), Body := fun _ => ZMod 3
    RO := fun _ => Fin 256, start := pure ((), ()), out := fun _ => [], owner := fun _ _ => none, fell := fun _ _ => False
    oracle := fun y _ => call (Sum.inr y), act := fun a => a.elim, take := fun _ _ _ s => pure ((), s), win := fun a _ => pure a }
abbrev linked : Link asking (Fin 256) Unit (Fin 2) :=
  { n := 2, E := Unit, Sd := Fin 256, Cn := Fin 256, EK := Fin 256, DK := Fin 256, CT := Fin 256, Y := Fin 2 × ZMod 3, Γ := blank
    who := fun j => decide (j = 1), lo := fun _ => 1, hi := fun _ => 0, gen := fun d => (d, d), enc := fun k c => (c + k, c)
    dec := fun k c => c - k, text := written, cut := fun | .tag .., y => y.1 | .pad .., y => y.2, apart := fun _ _ _ => rfl
    text_inj := (small took).text_inj
    cut_law := by rintro (_ | _) <;> exact ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_const, Cell.law] }
def spot (n : Option Unit) : linked.Label → Option Unit × Option (Fin 256) | .key _ => (n, none) | .coin _ k => (n, some k)
abbrev single : linked.Seeds := { Λ := Unit, query := spot, value := fun | _, .key _, y => y | _, .coin .., y => y }
def deriver : single.Foe := ⟨Wit.one 1, Wit.first 1, fun i => .ask (.derive () (.key ())) fun d => .ret (d = i.2.1.1 ())⟩
/-- In the direct game the key that the oracle gives at the seed is the key of the pair. The proof goes through Direct. -/
def Reads : Prop := Seeds.direct (hosted .closed (keeps fun _ => unif (Fin 256)) fun _ => none) 0 deriver = 1
theorem reads_holds : Reads := by
  refine (directly _ _ _ _ _ _ _ _ _ asking linked single .closed _ spot single.value 0 deriver ?_ (fun _ _ => PMF.map_id _)
    (fun _ _ _ => PMF.map_id _) (fun _ _ _ => rfl) trivial (fun a => a.elim) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (fun y _ h => ?_) fun _ => ⟨le_rfl, fun _ => trivial⟩).trans ?_
  · rintro _ _ (_ | _) (_ | _) h <;> simp_all [spot]
  · obtain ⟨n, _ | k⟩ := y
    exacts [absurd rfl (h n (.key ())), absurd rfl (h n (.coin () k))]
  · refine (congrArg ENNReal.toReal ((late_left (L := linked) _).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ 1)))).trans
      ENNReal.toReal_one
    refine (ev_opening _ _).trans ((mean_congr _ fun z _ => ?_).trans (mean_const _ _))
    refine (ev_pure ..).trans ((ev_up (g := plainSide linked _) (Sum.inr .keys) _).trans ((mean_map ..).trans
      ((mean_lawWith_pure ..).trans ((mean_congr _ fun b _ => ?_).trans (mean_const ..)))))
    simp only [deriver, Attacker.shadow, Tree.shadow, Prog.serve, ← Prog.bind_eq, evU, ev_bind, host, boxed_machine, ev_map]
    rw [boxed_derived (L := linked) ()]
    simp only [ev_map, derived, true_or, and_self, if_true, ev_pure, ev_ret, bare, via_pure]
    exact ind_pos ⟨rfl, Nat.le_refl 0⟩
end Adaptive.Records.Witness
