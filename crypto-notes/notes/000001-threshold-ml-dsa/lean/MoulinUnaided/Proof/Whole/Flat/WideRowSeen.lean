import Moulin.Proof.Chain.Unroll
import Moulin.Proof.Engine.WholeInside
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Proof.Shared.RowCells
import MoulinUnaided.Proof.Whole.Channels.LateRowAll
import MoulinUnaided.Proof.Whole.Committees.OneRowName
import MoulinUnaided.Proof.Whole.Committees.ToldWideNameLines
import MoulinUnaided.Proof.Whole.Flat.OneHost
import MoulinUnaided.Proof.Whole.Kem.SolveSeen
import MoulinUnaided.Whole.Solvers
open Common.Hop Shared.Gauss Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed upon forward)
open MoulinUnaided.Whole.Parts.Solvers (Room inOra inVal inBlock inOut inStream)
open MoulinUnaided.Whole.Real.Answers (code_of code_ora)
open Moulin.Proof.Called (serve_carry)
open Moulin.Proof.Late (seen_of)
open Moulin.Proof.Unroll (Kept)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → Box.X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem upon_ora {ι Q' : Type} {R' : Q' → Type} {level start ora x} (hx : (net l k last).free x) {p}
    (h : ∀ z, (code l k last).host x z = (·, z) <$> p) (t) :
    (upon (ι := ι) (R' := R') k.K (code l k last) k.nb (through k.base) (seen l k last) level start ora).host
      (.inl (.ora x)) t = (·, t) <$> (fun v => some v) <$> p.via fun z => call (Sum.inr (Sum.inl z)) := by
  refine (if_pos trivial).trans ((atop_ora (K := k.K.checks) (Λ := closed (code l k last)) (start := start)
    (p := Hop.lower p) fun _ => (congrArg Hop.lower (h _)).trans (Hop.via_map ..)).trans ?_)
  rw [if_pos hx]
  exact congrArg (fun q => (·, t) <$> (fun v => some v) <$> q) (congrArg _ (raise_lower p))
theorem sent_holds : Sent l k last := fun c t => by
  refine ⟨fun _ => rfl, fun _ => rfl, fun y => ?_⟩
  have a : (kem l k last c).host (.inl (.ora (ora l k last (.h y)))) t.2 =
      .ask (.inl (.inr (.inl y))) fun r => .ret (some (some (some ((r, none), []), [])), t.2) :=
    (congrArg (forward _) (upon_ora l k last rfl (p := .ask (.inl (.inl y)) fun r => .ret (some (some ((r, none), []), [])))
      (code_ora l k last (.h y) nofun) t.2)).trans rfl
  show _ <$> Prog.bind (Common.right ((kem l k last c).host (.inl (.ora (ora l k last (.h y)))) t.2)) _ = _
  rw [a]; rfl

set_option exponentiation.threshold 512 in
theorem look_still : ∃ view : (Lines.flat l k.nb last true).σ → DigestLayer.View (eng G) (Item G), ∀ z,
    (ofCoins (ProtocolLayer.stack ∅ last k.pk).look).serve (Lines.flat l k.nb last true).host z = pure (view z, z) := by
  have a : ∃ f : (Lines.flat l k.nb last true).σ → _, ∀ z,
    (Lines.flat l k.nb last true).host (.move .look) z = pure (f z, z) := ⟨_, fun _ => rfl⟩
  have b : ∃ f : (Lines.flat l k.nb last true).σ → _, ∀ z,
      (Lines.flat l k.nb last true).host (.move (.base (.inl look))) z = pure (f z, z) :=
    ⟨fun z => _, fun z => by
      show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _
        ((ofCoins (Moulin.Engine.answer (rules G k.nb) noStr (Engine.Shared.real (rules G k.nb)) (.base _) _)).serve _ _)) _) _ = _
      simp only [Moulin.Engine.answer]
      erw [if_pos ⟨_, rfl⟩]; rfl⟩
  obtain ⟨f, a⟩ := a; obtain ⟨g, b⟩ := b
  refine Classical.skolem (p := fun z v => (ofCoins (ProtocolLayer.stack ∅ last k.pk).look).serve
    (Lines.flat l k.nb last true).host z = pure (v, z)).1 fun z => ⟨?_, ?_⟩
  swap
  show Prog.bind ((Lines.flat l k.nb last true).host (.move .look) z) _ = _
  rw [a]
  show Prog.bind ((Lines.flat l k.nb last true).host (.move (.base (.inl look))) z) _ = _
  rw [b]; rfl
theorem leaves_closed {c} (h : Plain l k last c) (z) (P) (u : Leaves P ((digests l k last).host c z)) :
    Leaves P ((closed (code l k last)).host c z) := by
  have e : (closed (code l k last)).host c z = _ := congrArg Hop.lower (code_of l k last h z rfl)
  rw [e]
  exact Core.leaves_via _ (Core.leaves_via _ (Core.leaves_via _ u))
theorem begins : Begins (Λ := closed (code l k last)) (net l k last) (seen l k last)
    fun z c => Rows.Began z.2.lines c := by
  choose view look using fun _ : Fin 1 => look_still l k last
  have h := Rows.begins (Λ := sole l k last) (S := (family l k last).S) (view := view) (A := k.A)
    (Y := telling G) (nb := k.nb) (route := (family l k last).route) look false
  refine ⟨fun x z => ?_, h.refit, ?_⟩
  · by_cases ok : Plain l k last x
    · exact leaves_closed l k last ok z _ (h.host x z)
    · have e : (closed (code l k last)).host x z = .ret (DigestLayer.OnKeys.idle _ _ x, z) := congrArg Hop.lower (if_neg ok)
      erw [e]; exact fun _ => id
  rintro ⟨x, _ | y⟩ m z
  · exact nofun
  refine serve_carry (h := (digests l k last).host) (h' := (closed (code l k last)).host) (c := .book x) _
    (leaves_closed l k last (c := .book x) (fun _ e => by cases e) z) (Pairwise.leaves_imp (h.once (x, some y) m z) fun r w a ha e => ?_)
  exact serve_carry (h := (digests l k last).host) (h' := (closed (code l k last)).host) (c := .pass x y 0) _
    (leaves_closed l k last (c := .pass x y 0) (fun _ e => by cases e) r.2) (w a ha e)
attribute [local irreducible] Layer.run in
theorem named_holds : Named l k last := fun _ => KemCode.Owes.toPair_names (begins l k last) _

theorem given_fits (x) (hx : mark l k last x) : Nonempty ({r // Given l k last x r} ↪ Option (Solvers.Room G)) := by
  have one {β : Type} {a b : β} (h : a ∈ (PMF.pure b).support) : a = b := (PMF.mem_support_pure_iff ..).1 h
  have nothing {β : Type} : Unit ↪ Option β := ⟨fun _ => none, fun _ _ _ => rfl⟩
  have H := host G l k α last
  rcases x with (_ | _ | _ | _ | x | _ | _) | x | p <;> try cases hx
  · by_cases f : (net l k last).free x
    · rcases x with _ | _ | (((⟨⟨⟨y, j⟩⟩ | _ | _⟩ | y) | _ | _ | _ | _ | _ | _) | p) | _ <;> try cases f
      · cases y <;> try cases f
        rename_i z
        rcases z with y | rho | ⟨d, ω⟩
        · exact seen_of (fun o : Common.Out => some (some (some ((o, none), []), []))) (inOut.trans .some) fun r ⟨t, g, h⟩ =>
            ⟨_, congrArg Prod.fst (one ((H t).2.2.1 y ▸ h :))⟩
        · exact seen_of (fun _ : Unit => some none) nothing fun r ⟨t, g, h⟩ =>
            ⟨(), congrArg Prod.fst (one ((H t).2.2.2.2.2.2.1 rho ▸ h :))⟩
        · exact seen_of (fun o : Weights => some (some (some ((o, none), []), []))) ((inOra (.tie d ω)).trans .some) fun r ⟨t, g, h⟩ =>
            ⟨_, congrArg Prod.fst (one ((H t).2.2.2.1 d ω ▸ h :))⟩
      · refine seen_of (fun o : CrsLayer.Block => some (some (some o, []))) (inBlock.trans .some) fun r ⟨t, g, h⟩ => ?_
        have u := (H t).2.2.2.2.2.1 y
        cases e : values t.2.2.2.2.1 y <;> rw [e] at u <;> exact ⟨_, congrArg Prod.fst (one (u ▸ h :))⟩
      · exact seen_of (fun o : Val (eng G) => some (some o)) (inVal.trans .some) fun r ⟨t, g, h⟩ =>
          ⟨_, congrArg Prod.fst (one ((H t).2.2.2.2.1 p ▸ h :))⟩
    · exact seen_of (fun _ : Unit => none) nothing fun r ⟨t, g, h⟩ =>
        ⟨(), congrArg Prod.fst (one ((H t).2.2.2.2.2.2.2.1 x f ▸ h :))⟩
  · exact seen_of id (inOut.trans .some) fun r _ => ⟨r, rfl⟩
  · exact seen_of id (inStream.trans .some) fun r _ => ⟨r, rfl⟩
theorem housed : Housed l k last := fun I' Q' α' T R' L o' data fits j w a => by
  have i : Nonempty (Input k.base) := ⟨(fun _ => [], ()), fun _ => []⟩
  refine ⟨fun ⟨⟨U, u⟩, _⟩ => ?_, ?_⟩
  · obtain ⟨A, enc, side, h1, h2, h3, h4, h5⟩ := Unroll.roomy _ _ _ _ _ _ U (Option (Solvers.Room G)) _ _ L _ (Given l k last) i a
      ⟨.inr (.inr 0), rfl⟩ u inferInstance (given_fits l k last)
    refine ⟨A, enc, side, h1, h2, h3, h4, h5, fun n => ?_⟩
    have g (y) : Nonempty (Unroll.Kept L y) := by
      rcases y with y | z
      exacts [⟨(n y).some, trivial⟩, ⟨_, (L.ν z).support_nonempty.some_mem⟩]
    exact ⟨fun y _ => pure ((g y).some, ()), fun y _ _ => ⟨(g y).some, rfl⟩⟩
  · have : Infinite (Reply l k last (.inl (.act (.ora (ora l k last (.h [])))))) :=
      .of_injective (fun n : ℕ => some (some (none, [n]))) fun _ _ e =>
        List.singleton_injective (congrArg Prod.snd (Option.some.inj (Option.some.inj e)))
    exact Layouts.not_inside (.inl (.act (.ora (ora l k last (.h []))))) rfl
end MoulinUnaided.Whole.Real.Solvers
