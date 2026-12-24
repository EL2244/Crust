import MoulinUnaided.Proof.Whole.Flat.WideRowLine
import MoulinUnaided.Statement.Whole
open Common.Hop Moulin.Engine Moulin.Proof Moulin.Proof.Box Moulin.Proof.Unroll MoulinUnaided.Box MoulinUnaided.KeyOnly MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.Marking
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Sparse)
open _root_.Common (Layer Nothing)
open Common.Hop (tools lasts)
open Shared.Gauss.Top (Owed)
open MoulinUnaided.Whole.Parts.Layouts (tally)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Flat Fwd Own owed_bare leads_data)
open MoulinUnaided.Whole.Parts.Solvers (Room inOra inCell inOut acts open_hub)
open MoulinUnaided.Whole.Committees.Solvers (moves leads_of)
open MoulinUnaided.Whole.Parts.Wide (small_planted)
open MoulinUnaided.Whole.Parts.Sizes.Solvers (work)
open MoulinUnaided.Whole.Parts.Sizes.Scale (fair_bound)
open Moulin.Proof.Late (Shape)
open Moulin.Proof.Unroll (Small Kept small_all small_zero kept_of)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool}
  {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {name : (ℕ → ℕ) → α → α}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem leads_at {I Q β T : Type} {R : Q → Type} {C} {U : Layer I R β Unit Moulin.Proof.Box.Call.Reply Output} {ok o o'} (ω)
    {data : (Chain.Wide.planted C U ok).σ → T} {fits c w m j} (h : ShapedAbove (Chain.Wide.planted C U ok) o o' data fits c w m j False) :
    ShapedAbove (programmedAt C U ok ω) o o' data fits c w m j False :=
  let ⟨ans, Inv, r, a, b, f, _⟩ := h
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨fun i => a.first i ω (PMF.mem_support_uniformOfFintype ω), a.host, a.last⟩,
    ⟨fun i => b.first i ω (PMF.mem_support_uniformOfFintype ω), b.host, b.last⟩, f, False.elim⟩
theorem small_at {I Q β : Type} {R : Q → Type} {C} {U : Layer I R β Unit Moulin.Proof.Box.Call.Reply Output} {ok o o' X} (ω)
    (h : Moulin.Proof.Unroll.Small (Chain.Wide.planted C U ok) o o' X) : Moulin.Proof.Unroll.Small (programmedAt C U ok ω) o o' X := h
variable (hc : k.K.Costs k.c) (hB : k.K.Blank)
include hc hB
omit hc hB in
theorem made_solver {β : Type} (fin : Chain.Claim → Chain.State → β) :
    Hop.Shaped (KeyOnly.solver G.caps fin) Chain.Ask.isOra (fun _ => true) (·.set) (Chain.Written G.caps) id 18 2 False :=
  let ⟨ans, Inv, r, s, f, _⟩ := Chain.made_sis (j := 2) le_rfl False lasts G.caps
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨s.first, s.host, fun _ _ _ => trivial⟩, f, False.elim⟩
theorem finder_row {New} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} (x r) {β : Type} (fin : Chain.Claim → Chain.State → β) :
    Signer l k (Box.verdict New) idle onClaim x r forged (KeyOnly.solver G.caps fin) (·.set) fun _ => true :=
  have := Fact.mk passing
  signer hc hB x r Late.last_calls (made_solver fin) rfl le_rfl nofun fun _ _ => ⟨inOut⟩
theorem light {New} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} (x r ω) {β : Type} (fin : Chain.Claim → Chain.State → β) :
    Light (l := l) (k := k) (New := New) idle x r ω fin := by
  have := Fact.mk passing
  let last := Box.verdict (G := G) New
  let name := onClaim
  let out : Claim → Sim G → Box.Boxed Output := forged
  let L := KeyOnly.solver G.caps fin
  have ho : ∀ c b m, Law.Calls c (out b m) 1 := Late.last_calls
  have hL : Hop.Shaped L Chain.Ask.isOra (fun _ => true) (·.set) (Chain.Written G.caps) id 18 2 False := made_solver fin
  obtain ⟨-, -, -, p4, p5, p6, p7⟩ := Solvers.profiles G (places G) k.base Claim (fun _ _ => pure false) x
  have p3 := shape_flat (l := l) (k := k) (last := last)
  have pa := shape_apart (l := l) (k := k) (last := last) (idle := idle) (name := name) x
  obtain ⟨d1, d2, d3⟩ := (Chain.profiles G.caps).1 r
  have f := (Flat.of p3.1 p3.2.1 p3.2.2).comp ((Flat.of pa.1 pa.2.1 pa.2.2).comp ((Flat.of p4.1 p4.2.1 p4.2.2).comp ((Flat.of p5.1 p5.2.1 p5.2.2).comp
    ((Flat.of p6.1 p6.2.1 p6.2.2).comp ((Flat.of (p7 out ho).1 (p7 out ho).2.1 (p7 out ho).2.2).comp (.of d1 d2 d3))))))
  have one : Hop.Shaped (Chain.toOne G.caps r) Moulin.Proof.Box.Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) (fun _ => True) id 34 2 False :=
    ⟨_, _, Chain.reads_one _ r, d2, fun _ _ => trivial, False.elim⟩
  have m := Chain.widen (c' := (max · 1)) (Shaped.comp'' tools lasts (j := 2) (by omega) (leads_of p3) (.comp'' tools lasts (by omega) (leads_of pa) (.comp'' tools lasts
    (by omega) (Solvers.leads_coins (places G) k.base x) (.comp'' tools lasts (by omega) (Solvers.leads_boxing (places G) k.base x)
      (.comp'' tools lasts (by omega) (Solvers.leads_keeping (places G) x) (.comp'' tools lasts (by omega)
        (Solvers.leads_own (places G) x ho) one)))))) fun _ => by simp
  have u : Nonempty (above l k last idle name out x r).σ := (Parts.Layouts.Wide.some_result (fun
    | .inl (.ora z) => ⟨(Ora.law z).support_nonempty.some⟩ | .inl (.key _) | .inl (.under ..) => ⟨none⟩
    | .inr z => ⟨((above l k last idle name out x r).ν z).support_nonempty.some⟩) ((above l k last idle name out x r).first ())).map (·.2)
  have g := ((Owed.comp tools (leads_ahead hc hB) (Shaped.comp'' tools lasts (j := 2) (by omega)
    (leads_at ω (leads_data (C := G.caps) m f.calls f.sends u.some (sort_above out x r))) hL).owed).read
    (data' := fun t => ((points t.2.1.1.1.2.2.1, (t.2.1.1.2.1, t.2.1.1.2.2.1), t.2.1.2),
      t.2.2.set))
    (fun d => ((), (((), (), d.1.1, (), (), (), ()), d.1.2), d.2)) (fun _ => rfl)
    (fits' := fun d => Sparse d.1.1 ∧ Chain.Written G.caps d.2) fun _ d => ⟨d.2.1.2.2.1, d.2.2⟩).mono (fun _ => le_rfl)
    (w' := 29561441658 + work k) (e' := 0) (by simp only [id, max_self]; omega) le_rfl fun _ d => d
  have a := owed_bare g (F := fun A => L.run ((downAt idle x r ω).run A)) (k := 1)
    (fun A => ((tools.composes ..).trans ((tools.composes ..).trans (congrArg L.run (tools.composes ..).symm))).symm) (by simp)
  have top : Moulin.Proof.Unroll.Small (above l k last idle name out x r) (free l k last) Moulin.Proof.Box.Call.isOra (Room G) := small_flat.comp ((small_apart x).comp
    ((Solvers.small_coins (places G) k.base x).comp ((Solvers.small_boxing (places G) k.base x).comp
      ((Solvers.small_keeping (places G) x).comp ((Solvers.small_own (places G) x ho).comp
        (Moulin.Proof.Unroll.small_zero ((Chain.leads_one (j := 2) False _ r).profile tools) rfl))))))
  have b := g.unrolls (k := 2) ((small_ahead.comp ((small_at ω (small_planted (top.comp (small_all
    ((Chain.leads_core (j := 2) le_rfl False _).profile tools) fun z => kept_of (inOra z))))).comp
      (small_all (Late.Owed.profile hL.owed) nofun))).within fun _ _ => ⟨inOut⟩) (by simp) le_rfl (by simp only [id, Nat.reduceAdd]; omega)
  exact ⟨a, b⟩

end MoulinUnaided.Whole.Real.Solvers
