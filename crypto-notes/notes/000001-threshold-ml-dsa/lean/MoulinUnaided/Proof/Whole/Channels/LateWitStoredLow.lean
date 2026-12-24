import MoulinUnaided.Proof.Box.WitReveal
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPlan
open Common MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset Function MoulinUnaided.Join
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits Opens com sigma)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (mv Next Fresh step_opened step_coms step_opens step_echo)
variable {G : Setup} {OK : (y : (W G).K.Z) → (W G).K.V y} {r : ℕ} {j : Party G} {x : Item G} {u : Run G} {m : Msg}
  {K : ComKeys (E G)} {log : Log G} {n : Notes G} {p : MoulinUnaided.Whole.PadLayer.State G} {s' : MoulinUnaided.Box.State G} {L : Seen G}

def onto (p : MoulinUnaided.Whole.PadLayer.State G) (s : MoulinUnaided.Box.State G) : MoulinUnaided.Whole.PadLayer.State G := { p with w := (s, p.w.2) }
theorem walk_of {β : Type} {q : Box.X β} {a} (e : q = pure a) : Walk OK q a := e ▸ Walk.ret a
theorem pad_net (hu : p.w.1.runs[r]? = some u) (hx : request x = none) (h : Walk OK (p.w.1.step r j u x) (some (m, s'))) :
    Walk OK (MoulinUnaided.Whole.PadLayer.answer (MoulinUnaided.Whole.CheckLayer.net r j x) p) ((some m, none), onto p s') := by
  have a : Walk OK (MoulinUnaided.Box.answer (.net r j x) p.w.1) (some m, s') := by
    rw [MoulinUnaided.Box.answer, State.inRun, hu]
    exact h.map _
  refine Walk.bind (a.map fun y : Option Msg × MoulinUnaided.Box.State G => (y.1, y.2, p.w.2)) ?_
  have e : trip (.net r j x) (some m) s' = none := by cases x <;> first | rfl | cases hx
  show Walk OK ((trip (.net r j x) (some m) s').elim _ _) _
  rw [e]
  exact .ret _
abbrev Served (OK : (y : (W G).K.Z) → (W G).K.V y) (K : ComKeys (E G)) {β : Type} :=
  Under (β := β) OK (commits K true MoulinUnaided.Whole.CheckLayer.padded)
theorem served_go (hu : p.w.1.runs[r]? = some u) (hx : request x = none) (h : Walk OK (p.w.1.step r j u x) (some (m, s'))) :
    Served OK K (Common.call (Low.pass (MoulinUnaided.Whole.CheckLayer.net r j (up 0 x)))) (n, p) (some m, none) (n, onto p s') := by
  rw [up_none]
  exact Under.call ((pad_net hu hx h).map fun y : (Option Msg × Option Long) × MoulinUnaided.Whole.PadLayer.State G => (y.1, (n.1, n.2), y.2))
variable (OK r j x) in
def NetsAt (z : (W G).K.σ) (l : List ℕ) (z' : (W G).K.σ) : Prop :=
  ∃ a sh, Walk OK ((W G).K.answer (MoulinUnaided.Whole.BaseLayer.call (.net r j x)) z) (a, z') ∧ MoulinUnaided.Whole.BaseLayer.shown (.net r j x) a = some sh ∧ MoulinUnaided.Whole.BaseLayer.said sh = l
theorem nets_of (hj : j ∉ G.C) (hu : p.w.1.runs[r]? = some u) (hL : (p.w.1.place r j).seen = L) {l log' n' p'}
    (h : Served OK K (takes 0 K r j x L u.parties log) (n, p) (((some m, none), l), log') (n', p')) :
    NetsAt OK r j x (K, log, n, p) (MoulinUnaided.Whole.BaseLayer.said ((m, none), l)) (K, log', n', p') := by
  refine ⟨((some m, none), l), _, Walk.map (fun y : MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.net r j x) × Log G × Notes G × MoulinUnaided.Whole.PadLayer.State G =>
    (y.1, K, y.2)) (Walk.map (fun y : (MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.net r j x) × Log G) × Notes G × MoulinUnaided.Whole.PadLayer.State G =>
      (y.1.1, y.1.2, y.2)) (a := ((((some m, none), l), log'), n', p')) ?_), rfl, rfl⟩
  have e : layer 0 K (MoulinUnaided.Whole.CheckLayer.net r j x) log = (Common.call (Low.pass look) >>= fun v : MoulinUnaided.Whole.PadLayer.Reply (look (G := G)) =>
      Common.call (Low.seats r) >>= fun P => takes 0 K r j x (v.1.1 r j) P log) := if_neg hj
  show Walk OK ((layer 0 K (MoulinUnaided.Whole.CheckLayer.net r j x) log).serve (commits K true MoulinUnaided.Whole.CheckLayer.padded) (n, p)) _
  rw [e]
  show Walk OK ((takes 0 K r j x (p.w.1.place r j).seen (p.w.1.runs[r]?.elim ∅ (·.parties)) log).serve _ (n, p)) _
  rw [hu, hL]
  exact h
variable (hj : j ∉ G.C) (hu : p.w.1.runs[r]? = some u)
include hj hu
theorem nets_sums {d dw a v yq} (hL : (p.w.1.place r j).seen = L)
    (h : Walk OK (p.w.1.step r j u (.sums d dw a)) (some (.lines v yq, s'))) :
    NetsAt OK r j (.sums d dw a) (K, log, n, p) [] (K, log, n, onto p s') :=
  nets_of (m := .lines v yq) hj hu hL ((served_go hu rfl h).bind (by rw [if_neg nofun]; exact .pure _))
theorem nets_echo {key} (e : p.w.1.place r j = ⟨L, .stored key⟩) (t : p.w.1.Tagged (G.on u.home) r L) :
    NetsAt OK r j .echo (K, log, n, p) [] (K, log, n, onto p (mv p.w.1 r j ⟨.echo :: L, .done⟩ [] [] [(j, key)])) :=
  nets_of (m := .quiet) hj hu (congrArg _ e) ((served_go hu rfl (walk_of (step_echo e t))).map _)
def pledge (K : ComKeys (E G)) (σ : Party G → F) (j : Party G) : List ℕ := (com (K j) (sigma (coords (σ j))) 0).list
omit hj hu in
theorem pledge_opens (K : ComKeys (E G)) (σ : Party G → F) (i) : Opens (K i) (pledge K σ i) (sigma (coords (σ i))) (Bits.list 0) :=
  MoulinUnaided.Whole.LatticeCommit.opens_com (K i) (sigma (coords (σ i))) 0
theorem nets_opened {y yq ls σ₀ k} {σ : Party G → F} (e : p.w.1.place r j = ⟨L, .sums ls σ₀ k⟩) (hσ : σ j = σ₀ + ls.sigma y) :
    NetsAt OK r j (.opened y yq) (K, log, n, p) (pledge K σ j) (K, (j, r, .opened y yq :: L, pledge K σ j) :: log,
      (n.1, update n.2 r (update (n.2 r) j (σ j, 0))),
      onto p (mv p.w.1 r j ⟨.opened y yq :: L, .coms y (σ j) (k.took yq)⟩ [(j, r, .opened y yq :: L, none)] [] [])) := by
  refine nets_of (m := .quiet) hj hu (congrArg _ e) ((served_go hu rfl (walk_of (step_opened e))).bind ?_)
  rw [if_pos rfl, ← hσ]
  refine Under.map (a := com (K j) (sigma (coords (σ j))) 0) _ (Under.call ((Walk.sample (b := 0)
    ((PMF.mem_support_pure_iff _ _).2 rfl)).bind ((Walk.unif 0).bind ?_)))
  simp only [MoulinUnaided.Whole.CheckLayer.padded, onto, State.echo, State.put, update_self, held, add_zero]
  exact .ret _
attribute [local irreducible] pledge Bits.list Opens
theorem nets_coms {y k} {σ : F} {l : Listing G} (e : p.w.1.place r j = ⟨L, .coms y σ k⟩) (t : p.w.1.Tagged u.parties r L)
    (hn : n.2 r j = (σ, 0)) (sent : ∀ i ∈ u.parties \ G.C, (i, r, L, l.aux i) ∈ log) :
    NetsAt OK r j (.coms l) (K, log, n, p) (MoulinUnaided.Whole.BaseLayer.opening σ (Bits.list 0)) (K, (j, r, .coms l :: L, Bits.list 0) :: log, n,
      onto p (mv p.w.1 r j ⟨.coms l :: L, .opens y l k⟩ [(j, r, .coms l :: L, some σ)] [] [])) := by
  refine nets_of (m := .opening σ) hj hu (congrArg _ e) ?_
  simp only [takes]
  rw [if_pos sent]
  refine (served_go hu rfl (walk_of (step_coms l e t))).bind ?_
  rw [up_none]
  refine Under.map (a := (σ, 0)) _ (Under.call ?_)
  simp only [commits, hn]
  exact .ret _
theorem nets_opens {y k yq a T R} {σ : Party G → F} (e : p.w.1.place r j = ⟨.coms ⟨0, pledge K σ⟩ :: L, .opens y ⟨0, pledge K σ⟩ k⟩)
    (t : p.w.1.Tagged u.parties r (.coms ⟨0, pledge K σ⟩ :: L) (σ ·)) (sum : ∑ i ∈ u.parties, σ i = 0)
    (sent : ∀ i ∈ u.parties \ G.C, (i, r, .coms ⟨0, pledge K σ⟩ :: L, Bits.list 0) ∈ log)
    (h : ∀ s : MoulinUnaided.Box.State G, s.held = p.w.1.held → Walk OK (s.after r j u (.opens ⟨σ, fun _ => Bits.list 0⟩ yq :: .coms ⟨0, pledge K σ⟩ :: L) y yq k)
      (some (m, mv s r j a T R []))) :
    NetsAt OK r j (.opens ⟨σ, fun _ => Bits.list 0⟩ yq) (K, log, n, p) (MoulinUnaided.Whole.BaseLayer.said ((m, none), []))
      (K, log, n, onto p (mv p.w.1 r j a T R [])) := by
  refine nets_of hj hu (congrArg _ e) ?_
  simp only [takes]
  rw [if_pos ⟨sent, ⟨0, pledge K σ⟩, L, congrArg (· :: L) (up_none _).symm, rfl, fun i _ => pledge_opens K σ i⟩]
  let l : Listing G := ⟨σ, fun _ => Bits.list 0⟩
  let s := p.w.1.put r j ⟨.coms ⟨0, pledge K σ⟩ :: L, .opens y l k⟩
  have w : waived p.w.1 r j l = s := by rw [waived, e]
  have e' : s.place r j = ⟨.coms ⟨0, pledge K σ⟩ :: L, .opens y l k⟩ := by simp only [s, State.put, update_self]
  have q : onto (onto p s) (mv s r j a T R []) = onto p (mv p.w.1 r j a T R []) := by
    simp only [onto, mv, s, State.put, update_self, update_idem]
  refine Under.bind (a := ()) (s' := (n, onto p s)) (Under.call (w ▸ .ret _)) (Under.map (a := (some m, none)) _ ?_)
  rw [← q]
  refine served_go (p := onto p s) hu rfl ?_
  show Walk OK (s.step r j u (.opens l yq)) _
  rw [step_opens l e', if_pos ⟨t, fun _ _ => rfl, sum⟩]
  exact h s rfl
omit hj hu

variable {A : Party G → PartyRun G} {T : Party G → List (Tag G)} {R Q : Party G → List (Party G × StoredShare)}
  {lg : Party G → Log G} {nt : Party G → F × Bits} {D : Finset (Party G)} {z₀ z : (W G).K.σ}
variable (r A T R Q lg nt) in
structure Round (z₀ z : (W G).K.σ) (D : Finset (Party G)) : Prop where
  key : z.1 = z₀.1 ∧ z.2.2.2.pads = z₀.2.2.2.pads
  next : Next (inside z₀) (inside z) r D A T R Q
  log : ∀ e, e ∈ z₀.2.1 ∨ (∃ j ∈ D, e ∈ lg j) → e ∈ z.2.1
  notes : ∀ j, z.2.2.1.2 r j = if j ∈ D then nt j else z₀.2.2.1.2 r j
theorem Round.start : Round r A T R Q lg nt z₀ z₀ ∅ :=
  ⟨⟨rfl, rfl⟩, ⟨⟨_, _, _, _, rfl⟩, by simp, by simp, by simp, by simp⟩, by simp, by simp⟩
theorem Round.step (h : Round r A T R Q lg nt z₀ (K, log, n, p) D) {n' : Notes G}
    (hn : ∀ i, n'.2 r i = if i = j then nt j else n.2 r i) :
    Round r A T R Q lg nt z₀ (K, lg j ++ log, n', onto p (mv p.w.1 r j (A j) (T j) (R j) (Q j))) (insert j D) := by
  refine ⟨h.key, h.next.step j, fun e he => ?_, fun i => (hn i).trans ?_⟩
  · rw [exists_mem_insert] at he
    exact List.mem_append.2 (he.elim (fun a => .inr (h.log e (.inl a))) (·.imp id fun a => h.log e (.inr a)))
  · by_cases e : i = j
    · rw [if_pos e, e, if_pos (mem_insert_self _ _)]
    · rw [if_neg e]; simpa only [mem_insert, e, false_or] using h.notes i
theorem Round.still (h : Round r A T R Q lg (z₀.2.2.1.2 r) z₀ (K, log, n, p) D) :
    Round r A T R Q lg (z₀.2.2.1.2 r) z₀ (K, lg j ++ log, n, onto p (mv p.w.1 r j (A j) (T j) (R j) (Q j))) (insert j D) :=
  h.step fun i => by
    split
    · next e => exact e ▸ (h.notes i).trans (ite_self _)
    · rfl
theorem Round.fresh (h : Round r A T R Q lg nt z₀ z D) (hj : j ∉ D) : Fresh (inside z₀) (inside z) r D j :=
  ⟨h.next.same, h.next.off hj, fun _ => h.next.off, fun x hx => (h.next.tags x).2 (.inl hx)⟩
end Moulin.Proof.Late.Wit
