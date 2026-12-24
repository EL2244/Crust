import Moulin.Proof.Majority.Roster.FlatSimTop
import MoulinUnaided.Proof.Whole.Flat.KeyByKeep
import MoulinUnaided.Proof.Whole.Flat.KeyByNote
import MoulinUnaided.Proof.Whole.Flat.KeyBySum
open Common.Hop MoulinUnaided.Whole.Lines.KeyPairs
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (Task)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Engine.Shared.Sides (heads)
open MoulinUnaided.Whole.CrsLayer (Watched watch shut)
open MoulinUnaided.Whole.Parts (rules)
open MoulinUnaided.Whole.Lines.Key (pattern)
open MoulinUnaided.Whole.Lines.KeyPairs (Takes spare)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open MeasureTheory
variable {G : Setup} {l : Places} {g : Table G} {nb : ℕ} {idle : Party G × Moulin.Engine.Task (eng G)} {x z : Fin 128}

theorem rel_init (x : Lanes) : Rel l x (.init : St G) (⟨[], [], [], [], [], 0⟩, fun _ => .init) := by
  refine ⟨⟨⟨⟨.nil, nofun, nofun, ⟨nofun, nofun, .nil⟩, nofun, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, rfl, rfl, rfl⟩,
    fun s => ⟨rfl, nofun, fun _ _ => rfl, nofun, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, nofun, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, nofun, fun _ _ _ => rfl, nofun, fun _ _ _ _ _ => rfl⟩,
    ⟨nofun, nofun, nofun, nofun, fun _ => ⟨.nil, rfl, fun _ => ⟨nofun, fun h => nomatch h.1⟩⟩⟩, rfl, rfl, nofun, rfl, nofun,
    fun _ => ⟨rfl, le_rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩⟩⟩
variable (l x z) in
def Follows (u : St G × Ghost G) (w : Marks G × (Bool → St G) × Watched (eng G)) : Prop :=
  Rel l (Lines.KeyPairs.Takes G x z) u.1 (w.1, w.2.1) ∧ Notes x z w.1.gates u.2 w.2.2
theorem ghost_plain {y : Ask G} (h : Plain y) (o s s' γ) : ghost y o s s' γ = γ := by
  rcases y with (_ | _ | _ | _ | _ | _ | _) | _
  case move.pass => exact absurd rfl (h.2 _ _)
  case move.reply => exact absurd rfl (h.1 _ _ _ _)
  all_goals rfl
theorem follows (keeps : ∀ y, Stays l (Lines.KeyPairs.Takes G x z) g nb idle y) (y u w) (h : Follows l x z u w) :
    Couples (haunted l g nb y u) (paired l g nb x z idle y w) fun o o' => o.1 = o'.1 ∧ Follows l x z o.2 o'.2 := fun F F' le => by
  obtain ⟨s, γ⟩ := u
  obtain ⟨m, t, τ⟩ := w
  obtain ⟨h, n⟩ := h
  have C := keeps y s (m, t) h
  rw [avg_paired, haunted, avg_map']
  by_cases p : Plain y
  · refine couples_yields C (yields_plain p m) _ _ fun a b ⟨⟨e, r⟩, k⟩ => le _ _ ⟨e, r, ?_⟩
    simp only [noted_plain p, ghost_plain p, ite_self]
    exact (show b.2.1.gates = m.gates from k) ▸ n
  rcases y with (_ | _ | _ | _ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | _
  case move.reply =>
    refine couples_yields C (yields_reply c r held off m) _ _ fun ⟨o, s'⟩ ⟨_, m', t'⟩ ⟨⟨e, r⟩, k⟩ => le _ _ ⟨e, r, ?_⟩
    cases e; cases k
    exact n.reply r c o.2
  case move.pass =>
    refine couples_yields C (yields_gate c v m) _ _ fun ⟨o, s'⟩ ⟨_, m', t'⟩ ⟨⟨e, r⟩, k⟩ => le _ _ ⟨e, r, ?_⟩
    cases e
    by_cases q : o.1.isSome
    · obtain ⟨y, e, rfl⟩ := k.1 q
      simp only [ghost, noted, sideOf, if_pos q, Option.mem_def.1 e, Option.elim_some]
      exact n.gate h e
    · cases k.2 q
      simp only [ghost, noted, if_neg q, ite_self]
      exact n
  all_goals exact absurd ⟨nofun, nofun⟩ p
theorem Lined.unique {gs : Gates G} {X} (h : Lined gs X) {r r' : ℕ} {y y'} (a : gs[r]? = some y) (a' : gs[r']? = some y') (k : y.makes)
    (k' : y'.makes) (e : y.key = y'.key) : r = r' := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 a'
  have p := List.pairwise_iff_getElem.1 h.2.2
  rcases lt_trichotomy r r' with q | q | q
  exacts [absurd e (p r r' lt lt' q k'), q, absurd e.symm (p r' r lt' lt q k)]
theorem makes_kind {y : Passed G} (k : y.makes) : ∃ ρ, y.task.kind = .make ρ := by
  obtain ⟨_, ⟨_ | _ | _⟩, _, _⟩ := y
  exacts [⟨_, rfl⟩, (nomatch k), nomatch k]
theorem costs {last : Unit → State G → X Bool} {idle : Fin 128 → Party G × Moulin.Engine.Task (eng G)} (ok : G.Ok)
    (hi : ∀ x ∈ lines l, Lines.Idle x (idle x)) (keeps : ∀ x ∈ lines l, ∀ z g y, Stays l (Lines.KeyPairs.Takes G x z) g nb (idle x) y)
    (ends : Ends last) : Lines.KeyPairs.Costs l nb last idle := fun B => by
  have : ∀ z, Countable ((flat l nb last true).V z) := fun
    | .inl z => (by cases z <;> infer_instance : Countable (Ora.Ans z))
    | .inr (.inl _) => (inferInstance : Countable (Moulin.Engine.Val (eng G)))
    | .inr (.inr _) => (inferInstance : Countable CrsLayer.Block)
  let q (c : lines l × Fin 128) : Prog (flat l nb last true).Z (flat l nb last true).V Bool := (line nb (spare last) c.1).play
    ((watch (ProtocolLayer.face G) c.2).run ((Lines.KeyPairs.apart l nb last (idle c.1) c.1 c.2).run B))
  have top := lazy_le_sum (flat l nb last true).ν ((flat l nb last true).play B) q fun g => ?_
  · have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) top
    rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, Fintype.sum_prod_type] at this
    rw [← sum_coe_sort]
    simp only [chance_eq]
    exact this
  choose key hp using ends (Table.ora g)
  let good (u : St G × Ghost G) (c : lines l × Fin 128) := ∃ (r : ℕ), ∃ v ∈ (seven u.1.2.2).runs[r]?, v matches .keygen .. ∧
    v.of = key (seven u.1.2.2) ∧ u.2.2[r]? = some (c.1.1, c.2)
  let f : Option (lines l × Fin 128) → Unit → St G × Ghost G → ℝ≥0∞ := fun
    | none => fun a u => if ¬ ∃ c, good u c then win g last a u.1 else 0
    | some c => fun a u => if good u c then win g last a u.1 else 0
  have part (x : lines l) (z) {F : Unit → St G × Ghost G → ℝ≥0∞} {F'} (h : ∀ a u w, Follows l x z u w → F a u ≤ F' a w) :
      Hop.val (haunted l g nb) F (B ()) (.init, [], []) ≤
        Hop.val (paired l g nb x z (idle x)) F' (B ()) (⟨[], [], [], [], [], 0⟩, fun _ => .init, [], 0, []) :=
    val_le_rel (Follows l x z) h (fun y u w F F' h le => follows (keeps x x.2 z g) y u w h F F' fun a b ⟨e, r⟩ => by
      obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; cases e; exact le _ _ _ r) _ _ _ ⟨rel_init _, rfl, rfl, rfl, nofun, nofun⟩
  refine ((two G Unit l g nb last (fun _ => id) B).1).trans_le ((val_le_rel (h' := haunted l g nb) (fin' := fun a u => win g last a u.1)
    (fun s u => s = u.1) (fun _ _ _ e => e ▸ le_rfl) (fun y s u F F' e le => ?_) _ _ (.init, [], []) rfl).trans
      ((val_le_sum _ (f' := f) (fun a u => ?_) ..).trans ?_))
  · subst e
    exact (Hyb.avg_mono _ fun r => le _ _ (r.2, _) rfl).trans (avg_map' (step l g nb true y u.1) _ F').ge
  · have one (c) (e : win g last a u.1 ≤ f c a u) : win g last a u.1 ≤ ∑ c, f c a u :=
      e.trans (single_le_sum (f := fun c => f c a u) (fun _ _ => zero_le) (mem_univ c))
    by_cases e : ∃ c, good u c
    · exact e.elim fun c k => one (some c) (if_pos k).ge
    · exact one none (if_pos e).ge
  rw [Fintype.sum_option]
  refine (add_le_add (b := 0) ?_ (sum_le_sum fun ⟨x, z⟩ _ => ?_)).trans_eq (zero_add _)
  · refine (part ⟨_, l.any_mem⟩ 0 (F' := fun _ _ => 0) fun a u w ⟨h, n⟩ => ?_).trans_eq (avg_const' ..)
    simp only [f]
    split_ifs with e
    · rfl
    have M := h.later.1.1
    obtain k | ⟨y, hy, k⟩ := (hp _ _ _ _ [] h.later.1).1
    · exact k.le
    obtain ⟨y₀, hy₀, mk, k₀⟩ := M.line.1 y hy
    obtain ⟨r, a₀⟩ := List.getElem?_of_mem hy₀
    obtain ⟨v, a₁, ran⟩ := M.ran a₀
    obtain ⟨ρ, a₂⟩ := makes_kind mk
    obtain ⟨c, a₃, -⟩ := n.placed r y₀ ρ a₀ a₂
    refine absurd ⟨(⟨spot G ρ, h.early y₀ hy₀ ρ a₂⟩, c), r, v, a₁, ?_, ran.1.trans (k₀.trans k), a₃⟩ e
    cases v
    exacts [rfl, absurd mk ran.2.2.1, absurd mk ran.2.2.1]
  refine (part x z fun a u w ⟨h, n⟩ => ?_).trans (two_line l g nb last z ok (hi x x.2) B)
  simp only [f]
  split_ifs with e
  swap
  · exact zero_le
  have M := h.later.1.1
  obtain ⟨r, v, a₁, gen, key', a₃⟩ := e
  have lt : r < w.1.gates.length := M.length ▸ (List.getElem?_eq_some_iff.1 a₁).1
  have a₀ := List.getElem?_eq_getElem lt
  obtain ⟨v', a₁', ran⟩ := M.ran a₀
  cases a₁'.symm.trans a₁
  have mk : w.1.gates[r].makes := by
    cases v
    exacts [ran.2.2, (nomatch gen), nomatch gen]
  obtain ⟨ρ, a₂⟩ := makes_kind mk
  obtain ⟨c, a₄, free⟩ := n.placed r _ ρ a₀ a₂
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj (Option.some.inj (a₃.symm.trans a₄))
  have mem := List.getElem_mem lt
  have side : w.1.gates[r].side = true := (M.line.2.1 _ mem ρ a₂).trans (decide_eq_true ⟨e₁.symm, free.imp_left (·.trans e₁.symm)⟩)
  have k₀ := ran.1.symm.trans key'
  refine (hp _ _ _ _ w.2.2.2.2 h.later.1).2 ⟨_, mem, k₀, side⟩ fun r₁ y₁ b₁ b₂ b₃ => ?_
  obtain ⟨r₂, y₂, c₁, c₂, c₃, c₄⟩ := n.listed _ b₃
  have s₁ : y₁.side = true := ((M.keys y₁ (List.mem_of_getElem? b₁) _ mem).1 (b₂.trans k₀.symm)).1.trans side
  obtain rfl : r₂ = r₁ := Gates.pick_inj c₁ (Gates.pick_iff.2 ⟨(List.getElem?_eq_some_iff.1 b₁).1, (Gates.side_of b₁).trans s₁, rfl⟩)
  cases b₁.symm.trans c₂
  obtain rfl := M.line.unique b₁ a₀ c₃ mk (b₂.trans k₀.symm)
  exact c₄ _ a₃ rfl
theorem splits_of (start : SimStart) (reply : SimReply) (gate : SimGate) (audit : SimAudit) (base : SimBase) :
    Lines.KeyPairs.Splits := fun G l nb idle ok hi => by
  have keeps (x) (hx : x ∈ lines l) (z g) : ∀ y, Stays l (Lines.KeyPairs.Takes G x z) g nb (idle x) y :=
    have h : Idle (Lines.KeyPairs.Takes G x z) (idle x) := let ⟨a, ρ, b, _, c⟩ := hi x hx; ⟨a, ρ, b, trivial, c⟩
    fun | .move (.base y) => (base G l _ g nb _ h).1 y
        | .move (.start j t) => start G l _ g nb _ h j t
        | .move (.audit c) => (audit G l _ g nb _ h).1 c
        | .move (.coin e d) => (base G l _ g nb _ h).2.1 e d
        | .move (.pass c v) => gate G l _ g nb _ h c v
        | .move (.reply c r held off) => reply G l _ g nb _ h c r held off
        | .move .look => (audit G l _ g nb _ h).2
        | .oracle p => (base G l _ g nb _ h).2.2 p
  exact ⟨costs ok hi keeps (sum G).1, costs ok hi keeps (sum G).2⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
