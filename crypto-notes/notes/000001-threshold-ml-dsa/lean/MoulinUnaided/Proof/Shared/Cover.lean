import MoulinUnaided.Proof.Shared.Low
open _root_.Common Moulin.Engine Moulin.Proof MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Cover
open Classical Finset
open _root_.Common (Two keeps)
open _root_.Common (Layer Nothing onBelow)
open MoulinUnaided.Whole.Parts.Layouts (Cnt serve_calls via_calls cnt_advance cnt_settle cnt_string gate_real)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.SeedLayer (lower)
open MoulinUnaided.Whole.KeyStore (Store Suits)
section
variable {I I' Q Q' Q₀ Z σ τ α α' β γ : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {V : Z → Type} {c : Q' → Bool}
  {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {ν : (z : Z) → PMF (V z)}

theorem none_bind {p : Prog Q' R' β} {f : β → Prog Q' R' γ} (hp : Law.Calls c p 0) (hf : ∀ b, Law.Calls c (f b) 0) :
    Law.Calls c (p >>= f) 0 := Hop.calls_add (n := 0) (m := 0) hp hf
theorem none_run (L : Layer I R α I' R' α') {A : I → Prog Q R α} (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0)
    (host : ∀ y s, Law.Calls (onBelow c) ((A y).serve L.host s) 0) (last : ∀ a s, Law.Calls (onBelow c) (L.last a s) 0) (i) :
    Law.Calls c (L.run A i) 0 :=
  none_bind (serve_calls (k := 1) (n := 0) (c := onBelow c) (fun
      | .inl _, _ => ⟨by simp, fun _ => trivial⟩
      | .inr z, T => by
        simp only [keeps]
        split
        exacts [trivial, fun _ _ => trivial])
    (none_bind (first i) fun y => none_bind (host y.1 y.2) fun r => last r.1 r.2) _) fun _ => trivial
variable (c h ν) in
def Quiet (p : Prog (Q ⊕ Z) (Two R V) β) : Prop := ∀ T s, Law.Calls c ((p.serve (keeps ν) T).serve h s) 0
theorem Quiet.pure (b : β) : Quiet c h ν (Pure.pure b) := fun _ _ => trivial
theorem Quiet.bind {p : Prog (Q ⊕ Z) (Two R V) β} {f : β → Prog (Q ⊕ Z) (Two R V) γ} (hp : Quiet c h ν p)
    (hf : ∀ b, Quiet c h ν (f b)) : Quiet c h ν (p >>= f) := fun T s => by
  rw [serve_seq, serve_seq]
  exact none_bind (hp T s) fun r => hf _ _ _
theorem Quiet.map {p : Prog (Q ⊕ Z) (Two R V) β} (f : β → γ) (hp : Quiet c h ν p) : Quiet c h ν (f <$> p) :=
  hp.bind fun _ => .pure _
theorem Quiet.sample (q : PMF β) : Quiet c h ν (Common.sample q) := fun _ _ _ _ => trivial
theorem Quiet.side (z : Z) : Quiet c h ν (Common.call (Sum.inr z)) := fun T s => by
  rw [serve_call]
  simp only [keeps]
  split
  exacts [trivial, fun _ _ => trivial]
theorem Quiet.call {x : Q} (hx : ∀ s, Law.Calls c (h x s) 0) : Quiet c h ν (Common.call (Sum.inl x)) := fun _ s =>
  none_bind (hx s) fun _ => trivial
theorem Quiet.serve {g : (x : Q₀) → τ → Prog (Q ⊕ Z) (Two R V) (R₀ x × τ)} (hg : ∀ x t, Quiet c h ν (g x t))
    (p : Prog Q₀ R₀ β) (t : τ) : Quiet c h ν (p.serve g t) := by
  induction p generalizing t with
  | ret b => exact .pure _
  | draw q k ih => exact fun T s b _ => ih b t T s
  | ask x k ih => exact (hg x t).bind fun r => ih r.1 r.2
theorem Quiet.aside {p : Prog (Q ⊕ Z) (Two R V) β} (hp : Quiet c h ν p) (s) :
    Law.Calls c ((Common.aside ν p).serve h s) 0 := by
  rw [Common.aside, Common.serve_map]
  exact none_bind (hp _ s) fun _ => trivial
end

variable {G : Setup} {F : Face G} {α β : Type} {c : F.Q → Bool} (ν : Naming G) (ρ : Rules G)
attribute [local irreducible] family elt crs trapdoors
def atBase (c : F.Q → Bool) : Moulin.Engine.Top F → Bool | .base y => c y | _ => false
theorem none_boxing {p : Mid F β} (h : Cnt (atBase c) p 0) : Law.Calls (onBelow c) (inIdeal p) 0 :=
  via_calls (k := 1) (n := 0) (fun
    | .base _ => ⟨by simp [atBase], fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
theorem none_first (i) : Law.Calls (onBelow c) ((Engine.Shared.simulator (α := α) ν ρ).first i) 0 :=
  none_boxing (cnt_string.bind (m := 0) fun _ => (Parts.Shapes.cnt_planting ν fun _ _ => rfl).bind (m := 0) fun _ => trivial)
section
variable (ho : ∀ y, F.outer y → c y = false) (hc : ∀ r v, Cnt (atBase c) (inTop F (F.box none (.toss r v))) 0)
include ho hc
theorem none_answer (s : Crs G) (μ : Mode F) (x : Move F) (hx : ∀ n v, x ≠ .pass n v) (w) :
    Cnt (atBase c) (Moulin.Engine.answer ρ s μ x w) 0 := by
  have hd (x l) : atBase c (.draw x l) = false := rfl
  have four (w : World G) (d) : Cnt (atBase c) (w.four μ d) 0 := by
    unfold World.four
    cases w.fours.lookup d.near
    exacts [.map _ (hc _ _), trivial]
  cases x
  case pass => exact (hx _ _ rfl).elim
  all_goals simp only [Moulin.Engine.answer]
  · split_ifs with o
    exacts [.map _ (.call (by simp [atBase, ho _ o])), trivial]
  · refine .ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (four _ _)) trivial) trivial
  · split
    · split
      · exact .ite (.ite ((four _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _) (cnt_settle hd _ _ _ _ _)) trivial
      · trivial
    · trivial
  · trivial
theorem none_move (x : Move F) (hx : ∀ n v, x ≠ .pass n v) (w) :
    Law.Calls (onBelow c) ((Engine.Shared.simulator (α := α) ν ρ).host x w) 0 := by
  refine none_boxing (.map _ ?_)
  cases x
  case coin => exact .ite trivial (none_answer ρ ho hc _ _ _ hx _)
  case start j t => exact none_answer ρ ho hc (ν.str w.1.1 t) (Engine.Shared.hybrid ρ _ _ _) _ hx _
  all_goals exact none_answer ρ ho hc noStr (Engine.Shared.hybrid ρ (ν.str w.1.1) (ν.keys w.1.2) ρ.nb) _ hx _
end
theorem none_gate (n v) (w : (Crs ν.N × Trapdoor ν.N) × World G) (hg : ∀ a ∈ w.2.runs[n]?, ∀ (b : Account G) u out, b.t = a.dg.1 →
    Cnt (atBase c) (inTop F (F.box (some v) (.final b u out))) 0) :
    Law.Calls (onBelow c) ((Engine.Shared.simulator (α := α) ν ρ).host (.pass n v) w) 0 := by
  refine none_boxing (.map _ ?_)
  show Cnt _ (Moulin.Engine.answer ρ noStr _ (.pass n v) w.2) 0
  simp only [Moulin.Engine.answer]
  split
  · next a e =>
    refine .ite (.map _ ?_) trivial
    simp only [Engine.Shared.hybrid]
    split
    · unfold World.finalCall
      split
      · split
        exacts [hg a e _ _ _ rfl, trivial]
      · trivial
    · exact gate_real (e := atBase c) (n := 0) (fun _ _ => le_rfl) ρ _ _ _ _ _
  · trivial

variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (nb : ℕ)
theorem none_plain {c : (coordinator (lower F (Slot G) (Store D G))).Q → Bool} (ρ : Rules G)
    (ho : ∀ y, (coordinator (lower F (Slot G) (Store D G))).outer y → c y = false)
    (hc : ∀ r v, Cnt (atBase c) (inTop _ ((coordinator (lower F (Slot G) (Store D G))).box none (.toss r v))) 0)
    (hg : ∀ v (b : Account G) u out, Suits b.t v.2 →
      Cnt (atBase c) (inTop _ ((coordinator (lower F (Slot G) (Store D G))).box (some v) (.final b u out))) 0)
    (A : F.I → Prog (Act (upper F)) Reply α) (i) :
    Law.Calls c ((Engine.Shared.simulator (naming D G) ρ).run ((plain D name gate nb).run A) i) 0 := by
  refine none_run (Engine.Shared.simulator (naming D G) ρ) (none_first _ ρ) (fun y w => Quiet.aside (.bind (.pure _) fun z =>
    .bind (.serve (fun x t => ?_) _ _) fun _ => .pure _) w) (fun _ _ => trivial) i
  have mv (x) (hx : ∀ n v, x ≠ Move.pass n v) := Quiet.call (ν := (plain (F := F) (α := α) D name gate nb).ν)
    (none_move (α := α) (naming D G) ρ ho hc x hx)
  refine .map _ (.serve (fun y T => ?_) _ _)
  rcases y with y | _ | p | _ | _ | s | _ | _
  · rcases y with _ | _ | _ | _ | ⟨n, v⟩ | _ | _
    all_goals first | exact .map _ (.bind (mv _ nofun) fun _ => .pure _) | skip
    intro T' w
    show Law.Calls _ (((if ∃ z ∈ (w.2.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[n]?, Suits z.2.1.1 v.2 then _
      else _ : Prog _ _ _).serve _ T').serve _ w) 0
    by_cases e : ∃ z ∈ (w.2.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))[n]?, Suits z.2.1.1 v.2
    · erw [if_pos e]
      obtain ⟨z, hz, e⟩ := e
      refine none_bind (none_gate (F := coordinator (lower F (Slot G) (Store D G))) (c := c) (α := α) _ ρ n v w
        fun a ha b u out hb => hg v b u out ?_) fun _ => trivial
      rw [List.getElem?_map, Option.mem_def.1 ha] at hz
      cases hz
      exact hb ▸ e
    · erw [if_neg e]; trivial
  · exact .map _ (mv _ nofun)
  · refine .map _ ?_
    cases T.1 p
    exacts [.side _, .pure _]
  · dsimp only
    split_ifs
    exacts [.map _ (mv _ nofun), .pure _]
  · exact .pure _
  · refine .map _ ?_
    cases T.2.1 s
    exacts [.side _, .pure _]
  · exact .pure _
  · refine .bind (mv _ nofun) fun _ => .bind (.sample _) fun _ => ?_
    split_ifs
    exacts [.bind (.sample _) fun _ => .pure _, .pure _]
end MoulinUnaided.Whole.CrsLayer.Cover

namespace MoulinUnaided.Whole.Parts
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.CrsLayer (naming)
open MoulinUnaided.Whole.CrsLayer.Cover (none_plain none_run)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store Suits)
variable {G : Box.Setup} {α : Type}
attribute [local irreducible] Layer.run
theorem suits_hide {rid} {b : Account (eng G)} {u out} {i : Names G} (e : Suits b.t i) :
    Half.bare Hides (.gate rid { b with t := b.t.back } u out, some i) = false := by
  refine decide_eq_false ?_
  rintro ⟨j, hj, n⟩
  have m : j ∈ b.t.back.old \ G.C := (mem_sort _).1 (List.mem_of_mem_head? hj)
  refine n ⟨(mem_sdiff.1 m).2, ?_⟩
  obtain i | i := i
  · obtain ⟨rfl, r, e⟩ := e
    have o : b.t.back.old = G.on r := by simp only [Task.old, Task.back, e]; rfl
    dsimp only at hj
    rw [o] at hj m
    rw [show G.home j = r from (mem_filter.1 (mem_sdiff.1 m).1).2]
    exact .inr ⟨rfl, hj⟩
  · exact .inl ⟨i, rfl⟩
theorem covers : Covers := fun G α D nb B y => by
  let c : (coordinator (Keyed G D)).Q → Bool := Sum.elim (Half.bare Hides) fun _ => false
  have h := @none_plain (eng G) (ProtocolLayer.face G) α D DigestLayer.sidOf (fun no => (recOf no).run) nb c (rules G nb) ?_ ?_ ?_ B
  · exact none_run (keeping (Keyed G D) α) (fun _ => trivial) (fun y s => Layouts.serve_calls (k := 1) (n := 0) (c := c)
      (c' := onBelow (Half.bare Hides)) (h := (keeping (Keyed G D) α).host)
      (fun | .inl _, _ => ⟨(one_mul _).ge, fun _ => trivial⟩ | .inr (some _), _ | .inr none, _ => trivial) (h y) s)
      (fun _ _ => trivial) y
  · exact fun | .inl (_, _), ⟨_, rfl⟩ => rfl | .inr _, _ => rfl
  · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  · intro v b u out e
    refine ⟨?_, fun _ => trivial⟩
    exact (congrArg Bool.toNat (suits_hide (rid := v.1) (u := u) (out := out) e)).le
end MoulinUnaided.Whole.Parts
