import Moulin.Proof.Engine.WholeLift
import MoulinUnaided.Proof.Whole.Committees.KemHost
import MoulinUnaided.Proof.Whole.Committees.WideHost
import MoulinUnaided.Proof.Whole.Committees.WideRowAll
import MoulinUnaided.Proof.Whole.Flat.OneLiftCount
import MoulinUnaided.Proof.Whole.Flat.OneOwed
open Common.Hop Quantum MoulinUnaided.Layout MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits Cells keyed)
open MoulinUnaided.Whole.DigestLayer.Handed.Rows (Steady)
open MoulinUnaided.Whole.CrsLayer (Unset Strings)
open MoulinUnaided.Whole.Committees.Solvers (strung yields_inner)
open MoulinUnaided.Whole.Setting.Answers (keyed_ora keyed_keeps yields_right)
open MoulinUnaided.Whole.Parts.Solvers (acts)
open MoulinUnaided.Whole.Parts.Layouts.Wide (yields_via spends_via)
open Quantum (Yields yields_map yields_bind yields_all)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Box (X)
namespace Answers
variable {G : Box.Setup} {α β : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem digests_free {x} (hx : acts G x) (z : (digests l k last).σ) {p}
    (h : (sole l k last).host 0 x (z.2.lines 0).2 = (·, (z.2.lines 0).2) <$> p) :
    (digests l k last).host (.free x) z = (·, z) <$> some <$> p := by
  show _ <$> _ <$> (ofCoins (DigestLayer.Seeded.layer _ _ _ _ _ _)).serve _ _ = _
  simp only [DigestLayer.Seeded.layer]
  erw [if_pos hx]
  show _ <$> _ <$> ((sole l k last).host 0 x (z.2.lines 0).2 >>= _) = _
  rw [h]
  clear h
  induction p with
  | ret b =>
    exact congrArg (fun t => Prog.ret (some b, z.1, (⟨z.2.born, z.2.ended, t⟩ : All _ _ (sole l k last))))
      (Function.update_eq_self ..)
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z f ih => exact congrArg (Prog.ask _) (funext ih)
theorem code_of {x} (h : Plain l k last x) (z) {p} (e : (digests l k last).host x z = p) :
    (code l k last).host x z = (raise p).via (typed l k last) := e ▸ if_pos h
theorem code_refuses {y} (h : ¬ Plain l k last (.free y)) (z) : (code l k last).host (.free y) z = pure (none, z) := if_neg h
theorem code_ora (y) (h : Plain l k last (ora l k last y)) (z) : (code l k last).host (ora l k last y) z =
    typed l k last (.inl y) >>= fun r => pure (some (some ((r, none), []), []), z) :=
  (code_of l k last h z (digests_free l k last rfl z (host_ora y))).trans rfl
theorem code_point (p z) :
    (code l k last).host (.free (.oracle p)) z = .ask (.inr (.inr (.inl p))) fun r => .ret (some r, z) :=
  (code_of l k last (x := .free (.oracle p)) nofun z (digests_free l k last rfl z (host_point p))).trans rfl
theorem code_string (y z) : (code l k last).host (.free (strung y)) z = (values z y).elim
    (.ask (.inr (.inr (.inr y))) fun r => .ret (some (some r, []), z)) fun r => .ret (some (some r, []), z) := by
  refine (code_of l k last (x := .free (strung y)) nofun z (digests_free l k last rfl z (p := (values z y).elim
    (.ask (.inr (.inr (.inr y))) fun r => .ret (some r, [])) fun r => .ret (some r, [])) ?_)).trans ?_
  · show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> (values z y).elim _ _) _) _ = _
    cases values z y <;> rfl
  · cases values z y <;> rfl

theorem game_act (x) (t : (game l k last).σ) {p} (h : (linked l k last).host (.inl (.ora x)) t.2 = p) :
    (game l k last).host (.inl (.act (.ora x))) t = right (V₀ := Nothing) p >>= fun r => pure (r.1, t.1, r.2) :=
  h ▸ Law.bind_assoc ..
theorem game_ora {x} (hx : (net l k last).free x) (t : (game l k last).σ) {p} (h : (code l k last).host x t.2.2.2.2.1 = p) :
    (game l k last).host (.inl (.act (.ora x))) t = right (V₀ := Nothing)
      ((fun r => (some r.1, t.2.1, t.2.2.1, t.2.2.2.1, r.2, t.2.2.2.2.2)) <$>
        (Pairwise.OnHosts.inside (closed (code l k last)) (lower p) : Pairwise.OnHosts.KemCode.Cells (code l k last) _ Nothing _)) >>=
      fun r => pure (r.1, t.1, r.2) :=
  game_act l k last x t (h ▸ (keyed_ora k.K (code l k last) _ _ (seen l k last) x t.2).trans (if_pos hx))

theorem bare_host (x) (z : (code l k last).σ) (h : Steady Bare z.2.lines) :
    Quantum.Yields ((closed (code l k last)).host x z) (Steady Bare ·.2.2.lines) := by
  have line (x y) (z : (sole l k last).σ x) (h : Bare x z) : Quantum.Yields ((sole l k last).host x y z) (Bare x ·.2) :=
    yields_map.2 (Layouts.Wide.yields_fst (P := fun r : _ × (Any.layered true DigestLayer.sidOf (fun no => (recOf no).run)
      Marking.Whole (Lines.Early l G) (ProtocolLayer.bound true last) (Parts.rules G k.nb) 0 fun _ : Unit => pure none).σ =>
        Bare (l := l) (k := k) (last := last) x (r.2, ()))
      ((Rows.Flat.host_eq _ _ _ _ _ _ _ _ _ y z.1.1 z.1.2).symm ▸ yields_map.2
        (Rows.Flat.holds_layer (Rows.keeps_text (Parts.rules G k.nb) 0 (· = none)) y h)) _ _)
  have host : Quantum.Yields ((digests l k last).host x z) (Steady Bare ·.2.2.lines) :=
    yields_map.2 (Rows.yields_host (Λ := sole l k last) line z.1 x h)
  refine yields_via (p := (code l k last).host x z) ?_ _
  by_cases ok : Plain l k last x
  · rw [code_of l k last ok z rfl]
    exact yields_via (yields_via host _) _
  · exact (congrArg (Quantum.Yields · _) (if_neg ok)).mpr h
theorem bare_refit (x t j π r) (z : (code l k last).σ) (h : Steady Bare z.2.lines) :
    Steady Bare ((seen l k last).refit x t j π (r, z)).2.2.lines := by
  refine (Rows.sight_keeps (φ := fun _ _ => 0) (family l k last).S (fun p x y t j π r z h => ?_) x t j π r z h).1
  rcases j with _ | j
  · exact ⟨h, le_rfl⟩
  · simp only [DigestLayer.Seeded.sight]
    split <;> exact ⟨h, le_rfl⟩
theorem bare_linked (x) (t : (linked l k last).σ) (hx : ¬ Pairwise.KemCode.marks Up.isOra x) (h : Steady Bare t.2.2.2.1.2.lines) :
    Quantum.Yields ((linked l k last).host x t) (Steady Bare ·.2.2.2.2.1.2.lines) :=
  keyed_keeps (Λ := code l k last) (S := seen l k last) (Inv := fun z => Steady Bare z.2.lines) (bare_host l k last)
    (bare_refit l k last) x t hx h
theorem taking_quiet (x) (t) (hx : ¬ mark l k last x) : Law.Spends (Sum.elim (Pairwise.KemCode.marks Up.isOra) fun _ => true)
    ((registering (β := β) l k last).host x t) 0 fun _ _ => True := by
  rcases x with x | z
  swap
  · exact absurd rfl hx
  obtain ⟨y, e, rfl⟩ | e := taking_cases (β := β) l k last x t
  · trivial
  rw [e]
  exact spends_via (k := 1) (fun | .inl _ => ⟨(one_mul _).ge, fun _ => trivial⟩ | .inr e => e.elim)
    ((Committees.Register.taking_calls k.base _).host x t hx trivial)
theorem blank : ∃ Inv, (game l k last).Steps (mark l k last) (fun _ => false) Inv 0 ∧
    ∀ t, Inv t → Unset (values t.2.2.2.2.1) :=
  ⟨fun t => Steady Bare t.2.2.2.2.1.2.lines, ⟨fun _ => yields_bind.2 (yields_right (yields_bind.2 (yields_all _ fun _ _ =>
      ⟨⟨by show Strings (fun _ => none) _; simp [Strings], fun _ _ => rfl⟩, rfl⟩))),
    fun y t hy hs => yields_map.2 (yields_inner (L := linked l k last) (Inv := fun u => Steady Bare u.2.2.2.1.2.lines)
      (bare_linked l k last) (taking_quiet l k last y t.1 hy) hs),
    fun _ _ _ => Law.calls_iff.2 (yields_all _ fun _ => trivial)⟩, fun _ h => (h 0).1.2 (h 0).2⟩
end Answers
open MoulinUnaided.Whole.Real.Answers in
theorem host : Host := fun _ l k _ last t => by
  refine ⟨fun _ => rfl, fun _ => rfl, fun y => (game_ora l k last rfl t (code_ora l k last (.h y) nofun _)).trans rfl,
    fun a b => (game_ora l k last rfl t (code_ora l k last (.tie a b) nofun _)).trans rfl,
    fun p => (game_ora l k last rfl t (code_point l k last p _)).trans rfl,
    fun x => (game_ora l k last rfl t (code_string l k last x _)).trans ?_,
    fun rho => (game_ora l k last (x := ora l k last (.a rho)) rfl t (code_refuses l k last (fun h => h rho rfl) _)).trans rfl,
    fun x h => (game_act l k last x t ((keyed_ora k.K (code l k last) _ _ (seen l k last) x t.2).trans (if_neg h))).trans rfl,
    Answers.blank l k last⟩
  cases values t.2.2.2.2.1 x <;> rfl
end MoulinUnaided.Whole.Real
