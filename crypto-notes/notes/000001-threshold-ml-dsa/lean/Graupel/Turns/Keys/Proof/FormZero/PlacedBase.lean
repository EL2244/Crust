import Common.Hops.Proof.Eval
import Graupel.Turns.Crew.Proof.PlacedCells
import Graupel.Turns.Keys.Proof.FormZero.Plan
/-! # After key generation, form 0 by turns: first states, and strings read at listed points -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Sizes Mask Cells Here Conf Only Plain only_call only_true ownCell mem_fixed)
open Graupel.Turns.Crew.Pass (Host)
open Graupel.Proof.Text (map_twice leaves_then leaves_via)
open scoped ENNReal
variable {Q Q' Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z' → Type}

/-- A host on the images of good states gives no less. -/
theorem val_along {g : (z : Z') → V z} {h : (x : Q) → σ → Prog Z' V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (φ : σ → τ) (P : σ → Prop) (keep : ∀ x s, P s → Leaves (P ·.2) (h x s))
    (e : ∀ x s, P s → h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (last : ∀ a s, P s → fin a s ≤ fin' a (φ s)) (p s) (u : P s) :
    val (fun x s => fixed g (h x s)) fin p s ≤ val (fun x s => fixed g (h' x s)) fin' p (φ s) := by
  refine val_le_rel (fun s t => P s ∧ t = φ s) (fun a s t r => r.2 ▸ last a s r.1) ?_ p s _ ⟨u, rfl⟩
  rintro x s _ G G' ⟨r, rfl⟩ le
  rw [e x s r, fixed_map, avg_map]
  exact avg_le_avg fun y m => le _ _ _ ⟨mem_fixed (keep x s r) g y m, rfl⟩

variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (C : Finset Party)
/-- A handle, a share and keys for each party. -/
abbrev Holds := Party → Digest × RQ × (Party → Key)
/-- The parties' states before their first step. -/
def idle (table : Table) (p : Holds) (i : Party) : State E :=
  ⟨⟨i, Z.f + 1, Z.N, table, (p i).1, (p i).2.1, (p i).2.2⟩, fun _ => .idle, fun _ => none⟩
def early (table : Table) (p : Holds) : Conf F Z := ⟨⟨table, C.toList.map .corrupt⟩, idle Z table p, ()⟩
theorem leaves_dealer (ora : (z : Oracle) → Prog Q R z.Ans) : Leaves (fun y : Keys × (Party → State E) => ∃ p, y.2 = idle Z y.1.table p)
    ((Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via ora) :=
  leaves_via (leaves_bind (leaves_true _) fun _ _ _ _ => ⟨fun _ => (_, _, _), rfl⟩) _
theorem begun_eq (ora : (z : Crew.Oracle) → Prog Q R z.Ans) (u : σ) : (dealt F Z C).begun (N := β) C ora u =
    (fun y => ((dealt F Z C).hide (y.1.table, fun i => if i ∈ C then some (y.2 i) else none), some (), none,
      (y.1, ⟨⟨y.1.table, C.toList.map .corrupt⟩, y.2, ()⟩, u), [])) <$>
      (Tamper.dealer F.toPrimitives (Z.f + 1) Z.N).via fun z => ora (.inl z) := by
  simp only [Dealt.begun, Dealt.opening, dealt, Hop.via_map, map_twice, Proof.Text.via_twice, via_call]
theorem early_corrupt (table p) (i : Party) : (early F Z C table p).log.Corrupt i ↔ i ∈ C :=
  ⟨fun m => let ⟨j, a, e⟩ := List.mem_map.1 m; by cases e; exact Finset.mem_toList.1 a,
    fun m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩⟩
/-- The handle after the change. -/
def handleAt (d : Tamper.Change) (table : Table) : Digest := d.handle.getD (F.hash (.sharing (d.table table).toPublished (Z.f + 1) Z.N))
/-- The first states after the change are sound: a listed session needs no piece, so it is open. -/
theorem sound_early (d : Tamper.Change) (k table p) (l : List Mask) :
    let s := ((dealt F Z C).changed d k (early F Z C table p)).state
    Crew.Sound F Z C (handleAt F Z d table) s { Crew.Late.start with
      touched := (l.filter fun q => decide (Hits F C s q)).map fun q => (q.session, q.attempt) } Crew.Ghost.start := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => trivial, nofun, nofun, nofun, nofun, fun x a m => .inl fun c u => ?_, fun _ _ => .inl rfl⟩
  obtain ⟨q, m', e⟩ := List.mem_map.1 m
  cases e
  exact ((of_decide_eq_true (List.mem_filter.1 m').2).2.1 ▸ u : c ∈ (∅ : Set _)).elim

/-! ## Strings read at listed points -/
theorem only_routed {P : Cells → Prop} (own : ∀ z, P (.inr (.inl z))) (l) {c} (h : P c) : Only P (routed l c) := by
  rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> try exact only_call h
  simp only [routed, moved]
  cases l.find? _ <;> exact only_call (own _)
/-- The table that code reads through routed l. -/
def shifted (l : List Mask) (g : (c : Cells) → c.Ans) (c : Cells) : c.Ans := eval g (routed l c)
theorem fixed_routed (l g) (p : Here α) : fixed g (p.via (routed l)) = fixed (shifted l g) p := by
  refine Crew.Masks.fixed_via g (fun c => fixed_eval g ?_) p
  rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> try exact noDraw_call _
  simp only [routed, moved]
  cases l.find? _ <;> exact noDraw_call _
variable {F Z}
/-- The host aware, on any cells. -/
def listed (base : Mask → Prog Q R Opener) (h : List Mask → Host F Z R σ) : Host F Z R (σ × Bool × List Mask)
  | .oracle (.inr q), (g, u, false, l) => (·, g, u, false, q :: l) <$> base q
  | x, (g, u, b, l) => (fun r => (r.1, r.2.1, r.2.2, b, l)) <$> h l x (g, u)
theorem aware_eq (h : Host F Z Crew.Cells.Ans σ) :
    aware h = listed (fun q => ownCell (.base q)) fun l x s => (h x s).via (routed l) := by
  funext x ⟨g, u, b, l⟩
  rcases x with (_ | _) | _ | _ | _ <;> cases b <;> rfl
variable {base : Mask → Prog Q R Opener} {h : List Mask → Host F Z R σ}
theorem listed_via (f : (x : Q) → Prog Q' R' (R x)) (x s) :
    (listed base h x s).via f = listed (fun q => (base q).via f) (fun l x s => (h l x s).via f) x s := by
  obtain ⟨g, u, b, l⟩ := s
  rcases x with (_ | _) | _ | _ | _ <;> cases b <;> exact Hop.via_map ..
theorem listed_late (x g u l) : listed base h x (g, u, true, l) = (fun r => (r.1, r.2.1, r.2.2, true, l)) <$> h l x (g, u) := by
  rcases x with (_ | _) | _ | _ | _ <;> rfl
end Graupel.Turns.Keys.FormZero.Wrap
