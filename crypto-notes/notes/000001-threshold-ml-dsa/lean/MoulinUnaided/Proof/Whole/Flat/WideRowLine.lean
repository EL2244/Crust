import MoulinUnaided.Proof.Shared.WholeRows
import MoulinUnaided.Proof.Whole.Channels.LateRowAll
import MoulinUnaided.Proof.Whole.Committees.OneRowScale
import MoulinUnaided.Proof.Whole.Committees.WideMid
import MoulinUnaided.Proof.Whole.Flat.WideRowLinks
open Common.Hop Moulin.Proof Moulin.Proof.Box Moulin.Proof.Late Moulin.Proof.Unroll MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Sizes MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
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

abbrev places (G : Box.Setup) : Split G := ⟨127, but, fun _ _ => none⟩
theorem shape_flat : Late.Shape (toFlat l k last) (free l k last) (acts G) (fun _ => ()) id 12288 6 :=
  let ⟨b1, b2, b3, b4, b5⟩ := Lines.world_counts l k.base last
  DigestLayer.OnKeys.passing (eng G) _ _ _ _ _ _ α _ 0 _ (family l k last).B k.A (telling G) k.nb (family l k last).route
    (family l k last).Λ (fun _ => []) (family l k last).ask 0 2 2048 b1 b2 b3 b4 b5
theorem shape_apart (x) : Late.Shape (apart l k.nb last (idle x) x name) (acts G) (acts G) (fun _ => ()) id 4096 2 :=
  Lines.passing G α l k.nb last (idle x) x name
theorem small_flat : Moulin.Proof.Unroll.Small (toFlat l k last) (free l k last) (acts G) (Room G) :=
  Moulin.Proof.Unroll.small_zero ((leads_of shape_flat).profile tools) rfl
theorem small_apart (x) : Moulin.Proof.Unroll.Small (apart l k.nb last (idle x) x name) (acts G) (acts G) (Room G) :=
  Moulin.Proof.Unroll.small_zero ((leads_of (shape_apart x)).profile tools) rfl
theorem fwd_flat {y} (hy : (family l k last).B.free y) : Fwd (toFlat l k last) (.inl (.free y)) y some := fun t =>
  (host_free (y := y) (f := call (Sum.inl y)) hy _ t (if_pos (.inr hy))).trans rfl
variable (hc : k.K.Costs k.c) (hB : k.K.Blank)
include hc hB
theorem lined_row {ι Q' β D : Type} {R' : Q' → Type} {x} {L : Layer Unit (Committees.Reply G) α ι R' β} {o} {data : L.σ → D}
    {fits c w e F n} (h : Owed L (acts G) o data fits c w e) (u : Moulin.Proof.Unroll.Small L (acts G) o (Room G))
    (hF : ∀ A, F A = L.run (lined idle name A x)) (b : 573440 + 294 * w + 1141 * e ≤ n) (c1 : c 1 = 1 := by rfl)
    (c4 : c 4 ≤ 6 := by decide) (a : ∀ y, o y → Nonempty (R' y ↪ Room G) := by exact nofun) :
    Row l k last (lower l k last idle name x L) o F (data ·.2.2) fits n :=
  row hc hB ((Owed.comp tools (leads_of shape_flat) (Owed.comp tools (leads_of (shape_apart x)) h)).read (fun d => ((), (), d))
      (fun _ => rfl) fun _ d => d.2.2)
    (small_flat.comp ((small_apart x).comp u)) (fun A => (hF A).trans ((tools.composes ..).trans (tools.composes ..)).symm)
    (by simp only [c1, id, max_self]; omega) c1 c4 a

section
variable (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t))
include hl
theorem planters : Planters l k last idle name := fun x _ n c =>
  have h := Rows.owed_text (F := ProtocolLayer.face G) (D := but x) (name := DigestLayer.sidOf) (gate := fun no => (recOf no).run)
    (o := Join.Ask.isOra) (Solvers.small_bound hl false) (rules G k.nb) n c
  lined_row hc hB h (small_all (Owed.profile h) fun | .inl z => kept_of (inOra z) | .inr z => kept_of (inCell z))
    (fun _ => rfl) (by omega)
theorem engines [Fact CrsLayer.Passing] : Engines l k last idle name := fun x => by
  have hK := fair_bound hl false
  have S := hK.hub Store.ring (KeyStore.withTrapdoors (G := eng G) (but x))
  have e {ι : Type} {L : Solvers.Core (places G) α x ι}
      (h : Owed L (Committees.Solvers.moves (places G) x) (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) 1024 1)
      (z : ∀ z, Nonempty (Moulin.Proof.Unroll.Kept L (.inr z) ↪ Room G)) : Engine l k last idle name x L :=
    lined_row hc hB ((Owed.comp tools (Committees.Solvers.leads_coins (places G) k.base x) h).read
        (data' := fun t => points t.1) (fits' := Sparse) (·, ()) (fun _ => rfl) fun _ d => d.1)
      ((Solvers.small_coins (places G) k.base x).comp (small_all (Owed.profile h) z)) (fun _ => (tools.composes ..).symm)
      (by simp only [max_self]; omega)
  exact ⟨fun _ => e (Scale.owed_byPlant _ S _ _) fun z => (hK.cells z).elim fun g => kept_of g,
    fun _ _ _ _ => e (Scale.owed_solving _ S _ _ _ _) fun z => (hK.cells z).elim fun g => kept_of g⟩
end
variable [Fact CrsLayer.Passing]

omit hc hB [Fact CrsLayer.Passing] in
theorem sort_above (out : α → Sim G → Box.Boxed Output) (x r c) (e : free l k last c) (ok : Whole l k last c) :
    Layouts.Wide.Own (above l k last idle name out x r) c ∨ ∃ z f, ¬ Chain.Wide.isA z ∧ Fwd (above l k last idle name out x r) c (.ora z) f := by
  rcases c with (_ | _ | ((((⟨y, hy⟩ | _ | _) | y) | _ | _ | _ | _ | _ | _) | p) | _) | _ <;> try cases e
  · cases y <;> try cases e
    rename_i z
    refine .inr ⟨z, _, fun n => ?_, fwd_above l k last idle name out x r z⟩
    cases z <;> first | exact ok _ rfl | cases n
  · refine .inl ((fwd_flat rfl).own (Fwd.own (m := id) (fun _ => rfl) (Own.comp fun t => ?_)))
    show Law.Calls _ (_ <$> Prog.bind (_ <$> (t.2.2.2.1 y).elim _ _) _) 0
    cases t.2.2.2.1 y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · refine .inl ((fwd_flat rfl).own (Fwd.own (m := id) (fun _ => rfl) (Own.comp fun t => ?_)))
    show Law.Calls _ (_ <$> Prog.bind (_ <$> (t.2.2.1 p).elim _ _) _) 0
    cases t.2.2.1 p
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem signer (x r) {out : α → Sim G → Box.Boxed Output} (ho : ∀ c b m, Law.Calls c (out b m) 1) {Q' β : Type} {R' : Q' → Type}
    {L : Layer _ _ _ _ R' β} {cells o c} (hL : Hop.Shaped L Chain.Ask.isOra o cells (Chain.Written G.caps) c 18 2 False)
    (h1 : c 1 = 1) (h3 : c 3 ≤ 3) (z : ∀ z, Nonempty (Moulin.Proof.Unroll.Kept L (.inr z) ↪ Room G)) (y : ∀ y, o y → Nonempty (R' y ↪ Room G)) :
    Signer l k last idle name x r out L cells o := by
  obtain ⟨-, -, -, p4, p5, p6, p7⟩ := Solvers.profiles G (places G) k.base α (fun _ _ => pure false) x
  have p3 := shape_flat (l := l) (k := k) (last := last)
  have pa := shape_apart (l := l) (k := k) (last := last) (idle := idle) (name := name) x
  obtain ⟨d1, d2, d3⟩ := (Chain.profiles G.caps).1 r
  have f := (Flat.of p3.1 p3.2.1 p3.2.2).comp ((Flat.of pa.1 pa.2.1 pa.2.2).comp ((Flat.of p4.1 p4.2.1 p4.2.2).comp ((Flat.of p5.1 p5.2.1 p5.2.2).comp
    ((Flat.of p6.1 p6.2.1 p6.2.2).comp ((Flat.of (p7 out ho).1 (p7 out ho).2.1 (p7 out ho).2.2).comp (.of d1 d2 d3))))))
  have one : Hop.Shaped (Chain.toOne G.caps r) Moulin.Proof.Box.Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) (fun _ => True) id 34 2 False :=
    ⟨_, _, Chain.reads_one _ r, d2, fun _ _ => trivial, False.elim⟩
  have m := Chain.widen (c' := (max · 1)) (Shaped.comp'' tools lasts (j := 2) (by omega) (leads_of p3) (.comp'' tools lasts (by omega) (leads_of pa) (.comp'' tools lasts
    (by omega) (Committees.Solvers.leads_coins (places G) k.base x) (.comp'' tools lasts (by omega) (Solvers.leads_boxing (places G) k.base x)
      (.comp'' tools lasts (by omega) (Solvers.leads_keeping (places G) x) (.comp'' tools lasts (by omega)
        (Solvers.leads_own (places G) x ho) one)))))) fun _ => by simp
  have u : Nonempty (above l k last idle name out x r).σ := (Layouts.Wide.some_result (fun
    | .inl (.ora z) => ⟨(Ora.law z).support_nonempty.some⟩ | .inl (.key _) | .inl (.under ..) => ⟨none⟩
    | .inr z => ⟨((above l k last idle name out x r).ν z).support_nonempty.some⟩) ((above l k last idle name out x r).first ())).map (·.2)
  have g := ((Owed.comp tools (leads_ahead hc hB) (Shaped.comp'' tools lasts (j := 2) (by omega)
    (leads_data (C := G.caps) m f.calls f.sends u.some (sort_above out x r)) hL).owed).read
    (data' := fun t => ((points t.2.1.1.1.2.2.1, (t.2.1.1.2.1, t.2.1.1.2.2.1), t.2.1.2),
      cells t.2.2))
    (fun d => ((), (((), (), d.1.1, (), (), (), ()), d.1.2), d.2)) (fun _ => rfl)
    (fits' := fun d => Sparse d.1.1 ∧ Chain.Written G.caps d.2) fun _ d => ⟨d.2.1.2.2.1, d.2.2⟩).mono (fun _ => le_rfl)
    (w' := 29561441658 + work k) (e' := 0) (by simp only [id, h1, max_self]; omega) le_rfl fun _ d => d
  have a := owed_bare g (F := fun A => L.run ((down l k last idle name out x r).run A)) (k := 1)
    (fun A => ((tools.composes ..).trans ((tools.composes ..).trans (congrArg L.run (tools.composes ..).symm))).symm) (by simp [h1])
  have top : Moulin.Proof.Unroll.Small (above l k last idle name out x r) (free l k last) Moulin.Proof.Box.Call.isOra (Room G) := small_flat.comp ((small_apart x).comp
    ((Solvers.small_coins (places G) k.base x).comp ((Solvers.small_boxing (places G) k.base x).comp
      ((Solvers.small_keeping (places G) x).comp ((Solvers.small_own (places G) x ho).comp
        (Moulin.Proof.Unroll.small_zero ((Chain.leads_one (j := 2) False _ r).profile tools) rfl))))))
  have b := g.unrolls (k := 2) ((small_ahead.comp ((small_planted (top.comp (small_all
    ((Chain.leads_core (j := 2) le_rfl False _).profile tools) fun z => kept_of (inOra z)))).comp
      (small_all (Owed.profile hL.owed) z))).within y) (by simp [h1]) le_rfl (by simp only [id, Nat.reduceAdd]; omega)
  exact ⟨a, b⟩

theorem solved (hl : ∀ a t, Law.Calls (fun _ => true) (last a t) (1024 + tally t)) : Solved l k last idle name :=
  ⟨seeded hc hB hl, links_hold hc hB hl, asked_holds hc hB hl, planters hc hB hl, engines hc hB hl⟩
open Moulin.Proof.Late (last_calls leak_calls verdict_calls leaked_calls) in
theorem signing_rows : Signing l k idle :=
  ⟨fun New => ⟨solved hc hB (verdict_calls New), fun x r =>
      ⟨signer hc hB x r last_calls (Chain.made_key le_rfl False lasts _) rfl (by decide) (fun _ => kept_of inOut) nofun,
        signer hc hB x r last_calls (Chain.made_sis le_rfl False lasts _) rfl le_rfl nofun fun _ _ => ⟨inOut⟩⟩⟩,
    solved hc hB leaked_calls, fun x r =>
      signer hc hB x r leak_calls (Chain.made_key le_rfl False lasts _) rfl (by decide) (fun _ => kept_of inOut) nofun⟩
omit hc hB
theorem rows : Rows := fun _ _ _ _ hc hB => signing_rows hc hB
end MoulinUnaided.Whole.Real.Solvers
