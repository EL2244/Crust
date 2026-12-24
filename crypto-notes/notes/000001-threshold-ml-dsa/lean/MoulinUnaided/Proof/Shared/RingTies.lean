import MoulinUnaided.Proof.Shared.FullHost
import MoulinUnaided.Proof.Whole.Channels.LateRingBook
import MoulinUnaided.Proof.Whole.Channels.LateRingPost
import MoulinUnaided.Proof.Whole.Crs.Count
import MoulinUnaided.Whole.Parts.Rules
open _root_.Common Common.Hop Moulin.Engine Moulin.Proof.Ring MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView.Rings
open Classical MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Leaves lazyT)
open MoulinUnaided.Whole.BaseView (Can Side calls_answer calls_inTop)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks gates)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} {D : Finset (Fin 256)} {V : Taking F α} {name : Digest G → Piece}
  {gate : ℕ → ℕ} {ρ : Rules G} {quiet : (Low F).Q → Bool} {P : V.σ → Prop}

theorem can_keeps {Q Z σ : Type} {R : Q → Type} {W : Z → Type} {ν : (z : Z) → PMF (W z)} {c : Q → Bool}
    {h : (x : Q) → σ → Prog Z W (R x × σ)} {I : σ → Prop} (hh : ∀ x s r, c x = false → I s → Can ν (h x s) r → I r.2)
    {p : Prog Q R β} (hp : Law.Calls c p 0) {s a} (hs : I s) (ha : Can ν (p.serve h s) a) : I a.2 := by
  induction p generalizing s with
  | ret b => exact ha.pure ▸ hs
  | draw q k ih =>
    obtain ⟨T, T', ha⟩ := ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b (hp b hb) hs ⟨T, T', ha⟩
  | ask x k ih =>
    obtain ⟨r, h1, h2⟩ := Can.bind (p := h x s) (f := fun r => (k r.1).serve h r.2) ha
    exact ih r.1 (Nat.zero_sub _ ▸ hp.2 r.1) (hh x s r (by simpa using hp.1) hs h1) h2
attribute [local irreducible] Moulin.Engine.answer Engine.Shared.answer CrsLayer.layer
theorem calls_move {c : Moulin.Engine.Top (Low F) → Bool} (hd : ∀ e l, c (.draw e l) = false) (h : ∀ y, c (.base y) = !quiet y)
    (out : ∀ y, (Low F).outer y → quiet y) (box : ∀ n v, ((Low F).box none (.toss n v)).Calls (!quiet ·) 0) (s)
    {y : Move (Low F)} (hy : ∀ i v, y ≠ .pass i v) (w : World G) : (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w).Calls c 0 := by
  cases y with
  | pass i v => exact absurd rfl (hy i v)
  | base x =>
    rw [answer_plain _ (by trivial), Moulin.Engine.answer]
    split_ifs with ho
    exacts [⟨by simp [h, out x ho], fun _ => trivial⟩, trivial]
  | coin e d =>
    rw [Engine.Shared.answer, Moulin.Engine.answer]
    split_ifs
    any_goals trivial
    refine Toss.calls_bind' (n := 0) (m := 0) ?_ fun _ => trivial
    unfold World.four
    split
    exacts [trivial, Toss.calls_bind' (n := 0) (m := 0) (calls_inTop h (box _ _)) fun _ => trivial]
  | _ => rw [answer_plain _ (by trivial)]; exact calls_answer hd h box s _ (by trivial) w
section
variable (hq : ∀ y k, quiet y → P k → Leaves (P ·.2) (V.answer y k))
include hq
theorem mild_keeps {p : Mid (Low F) β} (hp : p.Calls (fun | .base y => !quiet y | .draw .. => false | .enter .. => true) 0)
    {k r} (hk : P k) (h : Can V.ν ((ofCoins p).serve V.around k) r) : P r.2 := by
  induction p generalizing k with
  | ret a => cases h.pure; exact hk
  | coin n f ih =>
    obtain ⟨T, T', h⟩ := h
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ih b (hp b) hk ⟨T, T', h⟩
  | ask x f ih =>
    obtain ⟨o, h1, h2⟩ := Can.bind (p := V.around x k) (f := fun o => (ofCoins (f o.1)).serve _ o.2) h
    refine ih o.1 (by simpa using hp.2 o.1) ?_ h2
    cases x with
    | base y => exact h1.leaves (hq y k (by simpa using hp.1) hk)
    | draw e l => obtain ⟨_, -, rfl⟩ := h1.map; exact hk
    | enter => cases hp.1
theorem host_keeps (out : ∀ y, (Low F).outer y → quiet y) (box : ∀ n v, ((Low F).box none (.toss n v)).Calls (!quiet ·) 0)
    {x : Act (upper F)} (hx : ¬ marks (fun _ => false) x) (hg : ∀ i v, x ≠ .move (.pass i v)) {z r}
    (hz : P (post D V z)) (h : Can (ν V) (host D V name gate ρ x z) r) : P (post D V r.2) := by
  have step {s y} (hy : ∀ i v, y ≠ .pass i v) {w o} (hw : P w.2.1) (ho : Can (ν V) (step D V ρ s y w) o) : P o.2.2.1 := by
    obtain ⟨b, hb, e⟩ := (of_step ho).1.map
    rw [← show b.2 = o.2.2.1 from congrArg (·.2.2) e]
    exact mild_keeps hq (calls_move (fun _ _ => rfl) (fun _ => rfl) out box s hy w.1) hw hb
  obtain ⟨a, ha, rfl⟩ := h.map
  refine can_keeps (c := gates) (I := fun w : Ground D V => P w.2.1) (fun y w o hy hw ho => ?_)
    (layer_calls (a := false) (l := false) (b := false) (g := true) (z := false) (f := false) (fun _ => rfl) rfl
      (fun y _ _ e => by cases y <;> first | rfl | exact absurd rfl (e _ _)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ => rfl) hx _ (fun ⟨i, v, e⟩ => absurd e (hg i v))
      fun _ => le_rfl) hz ha
  cases y with
  | move y => exact step (by rintro _ _ rfl; cases hy) hw ho
  | start j t s => obtain ⟨_, ho⟩ := of_start ho; exact step (fun _ _ e => by cases e) hw ho
  | fix | last | lead => cases ho.pure; exact hw
  | ask | block => obtain ⟨_, -, rfl⟩ := ho.map; exact hw
  | ring s => cases s <;> obtain ⟨_, -, rfl⟩ := ho.map <;> exact hw
end
theorem gate_cases {c v} (z : St D V) : host D V name gate ρ (.move (.pass c v)) z = pure ((none, []), z) ∨
    ∃ k, ∃ f : Bool → CrsLayer.Book G (LatticeCommit.ComKeys G), host D V name gate ρ (.move (.pass c v)) z =
      (fun r => ((r.1, []), (f r.1.isSome, r.2), ())) <$> server D V ρ (.move (.pass c (v, k))) z.1.2 := by
  rw [host, steps, CrsLayer.layer, serve_look]
  split
  · split
    · rename_i k _
      exact .inr ⟨k.name, fun b => if b then _ else _, (Law.bind_assoc ..).trans rfl⟩
    · exact .inl rfl
  · exact .inl rfl
theorem can_move {γ : Type} {y : Move (upper F)} {f : y.Reply × List ℕ → γ} {z : St D V × Tb V} {r : _ × St D V × Tb V}
    (h : r ∈ (run (game D V name gate ρ) (f <$> move y) z).support) :
    ∃ o, Can (ν V) (host D V name gate ρ (.move y) z.1) o ∧ r.1 = f o.1 ∧ r.2.1 = o.2 := by
  rw [run_map, move, run_call] at h
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨_, can_of_law hb, rfl, rfl⟩
theorem view_runs [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
    {S : BaseView.Side F It Pad Share Long V.σ} {Good view Has} (hB : (stack D V S).Lawful (game D V name gate ρ) Good view Has) (z : St D V) :
    (view z).runs = (world D V z).runs.map fun a => (a.party, a.dg.back, a.wait.bind (·.1)) := by
  have h : (view z, z, fun _ => none) ∈ (run (game D V name gate ρ) (stack D V S).look (z, fun _ => none)).support :=
    hB.look (z, fun _ => none) ▸ (PMF.mem_support_pure_iff _ _).2 rfl
  rw [show (stack D V S).look = move .look >>= _ from rfl, run_bind] at h
  obtain ⟨l, hl, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  rw [run_bind] at h
  obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  rw [move, run_call] at hl
  have hl := can_of_law hl
  rw [host_pass (by rw [steps, CrsLayer.layer]; rfl), server_look] at hl
  rw [show (view z).runs = l.1.1 from congrArg (·.1.runs) ((PMF.mem_support_pure_iff _ _).1 h),
    show l.1.1 = _ from congrArg (·.1.1) hl.pure]
  exact List.map_map ..
end MoulinUnaided.Whole.ProtocolView.Rings

namespace MoulinUnaided.Whole.Parts.Ring
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Task)
open MoulinUnaided.Whole.BaseView (Can Later Weighs)
open MoulinUnaided.Whole.ProtocolView (post of_step engine_gate)
open MoulinUnaided.Whole.ProtocolView.Rings (host_keeps gate_cases can_move view_runs)
open MoulinUnaided.Whole.DigestLayer.Ring (Ties)
open MoulinUnaided.Whole.BaseLayer (leaves_to leaves_serve leaves_if)
open Moulin.Proof.Ring (weight tied_inRun lasts_step lasts_follow tied_stepped tied_turn tied_enter)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {ts : List (Moulin.Engine.Task (eng G))}

abbrev Kept (ts : List (Moulin.Engine.Task (eng G))) (s : State G) : Prop := Moulin.Proof.Ring.Tied ts s
theorem weighs {x : Join.Ask G} (hx : (x matches .gate ..) = false) (K log) : Weighs Moulin.Proof.Ring.weight (CheckKeys.layer 0 K x log) 0 := by
  rcases x with ⟨_ | _ | _ | _ | _ | ⟨r, j, x⟩ | _ | _ | _ | _, hx'⟩ | _ | _ <;> first | exact False.elim hx' | cases hx
  rotate_left 2
  iterate 6 exact ⟨le_rfl, fun _ => trivial⟩
  simp only [CheckKeys.layer]
  split_ifs
  · trivial
  refine ⟨le_rfl, fun v => ⟨le_rfl, fun P => ?_⟩⟩
  change Weighs Moulin.Proof.Ring.weight (takes 0 (K r) r j x (v.1.1 r j) P log) 0
  cases x
  all_goals
    simp only [takes]
    try split_ifs
  all_goals first
    | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | exact Weighs.bind ⟨le_rfl, fun _ => trivial⟩ fun m => by split <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
variable (last : α → State G → X Bool)
theorem tied_answer {x : Join.Ask G} (hx : (x matches .gate ..) = false) (i) {z : Post G} (h : Kept ts z.2.2.2.w.1) :
    Leaves (Kept ts ·.2.2.2.2.w.1) ((CheckKeys.bound true last).answer (x, i) z) := by
  rw [show (CheckKeys.bound true last).answer (x, i) z = (fun r => (r.1, z.1, r.2)) <$>
    CheckKeys.host 0 (z.1.keys id) true padded x z.2 by cases x <;> first | rfl | cases hx]
  refine leaves_to (leaves_to (leaves_serve (fun w : Notes G × PadLayer.State G => Kept ts w.2.w.1) ?_ (weighs hx _ _) h))
  rintro (⟨⟨_ | _ | _ | _ | _ | ⟨r, j, x⟩ | ⟨r, j, L⟩ | ⟨c, x⟩ | _ | _, hy⟩ | _ | _⟩ | _ | _ | _ | ⟨r, j, l⟩) w h0 hw <;>
    first | exact False.elim hy | cases h0
  · exact fun _ => hw
  · exact leaves_to (leaves_bind (P := (Kept ts ·.2.1)) (leaves_to (tied_inRun hw fun _ hu => lasts_step hw hu x)) fun _ => tied_stepped)
  · exact leaves_to (leaves_to (leaves_to (tied_inRun hw fun _ hu => lasts_follow hw hu L)))
  · exact leaves_to (leaves_bind (P := (Kept ts ·.2.1)) (leaves_to (tied_turn hw c x)) fun _ => tied_stepped)
  · exact hw
  · exact hw
  · exact leaves_to (leaves_to (leaves_if (fun _ _ => hw) hw))
  · exact hw
  · exact fun _ _ => hw
  · exact hw
  · show Kept ts (waived _ r j l)
    unfold waived
    split
    · next e => exact hw.put fun hm => e ▸ hm
    · exact hw
theorem tied_gate (v e) {z : Post G} (h : Kept ts z.2.2.2.w.1) :
    Leaves (fun o => Kept (if o.1.isSome then ts ++ [e.t] else ts) o.2.2.2.2.w.1) ((CheckKeys.bound true last).enter v e z) := by
  refine leaves_to (leaves_bind (tied_enter h v.1 e) fun ⟨f, s⟩ h => ?_)
  cases f
  exacts [h, fun _ => h.shared _]

variable (k : Kit G)
abbrev tied (ts : List (Moulin.Engine.Task (eng G))) (z : St k.D (ProtocolLayer.bound true last)) : Prop :=
  Kept ts (post _ _ z).2.2.2.w.1
abbrev under := ProtocolView.game k.D (ProtocolLayer.bound true last) sidOf
  (fun no => (recOf no).run) (rules G k.nb)
theorem ties {Good view Has} (hB : (stack k last).Lawful (under last k) Good view Has) :
    Ties (Λ := under last k) (stack k last) view (tied last k) := by
  refine ⟨fun y z ts hy hz r hr => ?_, fun c rid z ts hz y hy r hr => ?_, fun _ _ _ _ h => h.shared _, fun _ _ _ _ _ _ => id⟩
  · have keeps {γ : Type} {y f} {r : γ × _} (hr : r ∈ (run (under last k)
        (f <$> move y) z).support) (h1 : ¬ marks (fun _ => false) (.move y))
        (h2 : ∀ i v, y ≠ .pass i v) : tied last k ts r.2.1 := by
      obtain ⟨o, ho, -, e⟩ := can_move hr
      exact e ▸ host_keeps (V := ProtocolLayer.bound true last) (P := fun z : Post G => Kept ts z.2.2.2.w.1)
        (quiet := fun y => !(y.1 matches .gate ..)) (fun y _ hy => tied_answer last (x := y.1) (by rcases y with ⟨_ | _ | _, _⟩ <;> first | rfl | cases hy) y.2)
        (fun ⟨_, _⟩ ⟨_, e⟩ => by cases e; rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) h1
        (fun i v e => h2 i v (Act.move.inj e)) hz ho
    cases y with
    | gate c rid => exact (hy c rid rfl).elim
    | other e => exact e.elim
    | _ => exact keeps hr nofun nofun
  · obtain ⟨o, ho, e1, e2⟩ := can_move hr
    rw [e1, e2, Option.isSome_map]
    rcases gate_cases (c := c) z.1 with e | ⟨n, f, e⟩ <;> have ho := e ▸ ho
    · cases ho.pure; exact hz
    obtain ⟨b, hb, rfl⟩ := ho.map
    replace hb := (of_step hb).1
    show Kept (if b.1.isSome then _ else _) b.2.2.1.2.2.2.w.1
    rcases engine_gate (c := c) (z.1.1.2.1, z.1.1.2.2.1) with e | ⟨a, ha, e', ⟨-, ht⟩, -, e⟩ <;> have hb := e ▸ hb
    · rw [show b.1 = none from congrArg (·.1) hb.pure, show b.2.2.1 = _ from congrArg (·.2.2) hb.pure]; exact hz
    · obtain ⟨o, ho', e⟩ := hb.map
      obtain rfl : (a.party, a.dg.back, a.wait.bind (·.1)) = y := by
        simpa [view_runs hB, show (world _ _ z.1).runs[c]? = some a from ha] using hy
      rw [← show o.1 = b.1 from congrArg (·.1) e, ← show o.2 = b.2.2.1 from congrArg (·.2.2) e]
      have := ho'.leaves (tied_gate last _ { e' with t := e'.t.back } hz)
      rwa [ht] at this
end MoulinUnaided.Whole.Parts.Ring
