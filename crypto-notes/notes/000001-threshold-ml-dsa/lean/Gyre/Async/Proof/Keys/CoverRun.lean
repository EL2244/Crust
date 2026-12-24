import Gyre.Async.Proof.Fallback.CoverRun
import Gyre.Async.Proof.Keys.CoverText
import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.CoverRun
import Gyre.Async.Proof.Signing.CoverRunNodes
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Classical Filter
open Gyre.Async.Base.CoverRun (nodes_loc nodes_finite stage_mem stage_agree bind_loc' serve_bind joins mem_joins allV mem_allV)
open Gyre.Async.Fallback.Cover (heads mem_heads aimS aimR)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

inductive Ix (L : Type) | h (x : Place (V L)) | m (x : MulCall (V L)) | r (x : SaltName (V L)) | p (x : PadName L)
abbrev Ans (L : Type) : Ix L → Type | .h _ => V L | .m _ => V L | .r _ => Fin (2 ^ 256) | .p _ => V L
instance (i : Ix L) : Finite (Ans L i) := by cases i <;> infer_instance
def pack (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → Fin (2 ^ 256)) (π : PadName L → V L) :
    (i : Ix L) → Ans L i
  | .h x => τ x | .m x => υ x | .r x => ς x | .p x => π x
variable (E : Env L) (H : Bytes → Common.Out)
def cz (z : (i : Ix L) → Ans L i) : Ctx Fq (V L) ℕ :=
  E.p.game E.u H (fun x => z (.h x)) (fun x => z (.m x)) (fun x => z (.p x))
def hz (z : (i : Ix L) → Ans L i) : (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L) :=
  E.p.reply H (fun x => z (.h x)) (fun x => z (.m x)) (fun x => (z (.r x)).val) ((cz E H z).step .none)
theorem cz_pack (τ υ ς π) : cz E H (pack τ υ ς π) = E.p.game E.u H τ υ π := rfl
theorem hz_pack (τ υ ς π) : hz E H (pack τ υ ς π) =
    E.p.reply H τ υ (fun x => (ς x).val) ((E.p.game E.u H τ υ π).step .none) := by
  rw [hz, cz_pack]; rfl
theorem hz_loc (z₀ : (i : Ix L) → Ans L i) (x : Call₂ (V L)) (σ : State ℕ (V L)) : Loc (near z₀) z₀ fun z => hz E H z x σ :=
  reply_loc E.p E.u (fun x => read_near z₀ (.h x)) (fun x => read_near z₀ (.m x)) (fun x => (read_near z₀ (.r x)).comp Fin.val)
    (fun x => read_near z₀ (.p x)) (fun _ => rfl) x σ
theorem noLuckz_loc (z₀ : (i : Ix L) → Ans L i) (σ : State ℕ (V L)) : Loc (near z₀) z₀ fun z => (cz E H z).NoLuck σ :=
  noLuck_loc E.p E.u (fun x => read_near z₀ (.h x)) (fun x => read_near z₀ (.m x)) (fun x => read_near z₀ (.p x))
    (fun _ => rfl) σ
def atNode (v : Option (Call₂ (V L)) × State ℕ (V L)) (z : (i : Ix L) → Ans L i) :
    Option (Σ x : Call₂ (V L), x.Reply × State ℕ (V L)) × Prop :=
  (v.1.map fun x => ⟨x, hz E H z x v.2⟩, (cz E H z).NoLuck v.2)
theorem atNode_loc (v : Option (Call₂ (V L)) × State ℕ (V L)) (z₀ : (i : Ix L) → Ans L i) :
    Loc (near z₀) z₀ (atNode E H v) := by
  refine Loc.comp₂ Prod.mk ?_ (noLuckz_loc E H z₀ v.2)
  cases v.1 with
  | none => exact .const _
  | some x => exact (hz_loc E H z₀ x v.2).comp fun r => some (⟨x, r⟩ : Σ x : Call₂ (V L), x.Reply × State ℕ (V L))
theorem layout_orc (c d : Ctx Fq (V L) ℕ) : (orc c d).layout = c.layout := rfl
def lay : Sid ℕ (V L) → List Shape → List Val := (calm E.p E.u (E.p.circuit E.u 0)).layout
theorem layout_eq (τ υ π H) : (E.p.game E.u H τ υ π).layout = lay E := by
  rw [game_orc, layout_orc, lay]
def uses (s : Sid ℕ (V L)) (H : Header ℕ (V L)) : List Use := (lay E s H.prev).map .point ++
  (List.range 11).flatMap fun k => (List.range (64 * 88901)).map (.part (.pre k))
theorem mem_uses {I : Idx L} {ω : Ω I} {s H u} (h : Usable (E.c ω) s H u) : u ∈ uses E s H := by
  unfold uses
  cases u with
  | point v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, by rw [← layout_eq E ω.τ ω.υ ω.π ω.H]; exact h, rfl⟩)
  | part st v =>
    obtain ⟨-, ⟨k, hk, rfl⟩, hv⟩ := h
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩⟩)
theorem aimed {I : Idx L} {x : Call₂ (V L)} (h1 : ∀ y ∈ aimS (some x), y ∈ I.S) (h2 : ∀ y ∈ aimR (some x), y ∈ I.R) :
    Aimed I x := by
  cases x with
  | old x => exact fun w hw => h1 _ (List.mem_map.2 ⟨w, Option.mem_toList.2 hw, rfl⟩)
  | mul => trivial
  | salt x => exact h2 x (List.mem_singleton_self x)
def cellsS (σ : State ℕ (V L)) : List (Place (V L)) := (joins σ).flatMap fun y => (heads σ).flatMap fun H =>
  y.1.positions.flatMap fun l => (uses E y.1 H).flatMap fun u => allV.map fun κ => Place.stream y.1 H.b y.2 l κ u
def cellsT (σ : State ℕ (V L)) : List (ℕ × ℕ) := (joins σ).flatMap fun y => (List.range 64).map fun r => (origin y.1, attemptNo y.1 r)
def cellsK (σ : State ℕ (V L)) : List ℕ := (joins σ).map fun y => origin y.1
def cellsP (σ : State ℕ (V L)) : List (PadName L) := σ.sigs.flatMap fun y => match y.x with
  | .ack s r _ => (List.range (s.n' + 1)).flatMap fun j => (List.range 3).flatMap fun k =>
      [(y.p, s, j, r, k, false), (y.p, s, j, r, k, true)]
  | _ => []
theorem mem_cells {σ : State ℕ (V L)} {s : Sd L} (hs : σ.Joined s) :
    origin s ∈ cellsK σ ∧ ∀ r < 64, (origin s, attemptNo s r) ∈ cellsT σ := by
  obtain ⟨j, sh, x, hx, hj⟩ := hs
  unfold cellsK cellsT
  exact ⟨List.mem_map.2 ⟨(s, j), mem_joins hx hj, rfl⟩, fun r hr =>
    List.mem_flatMap.2 ⟨(s, j), mem_joins hx hj, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩⟩
theorem mem_cellsP {σ : State ℕ (V L)} {q s r v} (h : σ.SignedBy q (.ack s r v)) {j k} (hj : j ≤ s.n') (hk : k < 3) (b) :
    (q, s, j, r, k, b) ∈ cellsP σ := by
  obtain ⟨y, hy, rfl, e⟩ := h
  refine List.mem_flatMap.2 ⟨y, hy, ?_⟩
  rw [e]
  exact List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by cases b <;> simp⟩⟩
theorem inj_p : Function.Injective (Ix.p : _ → Ix L) := fun _ _ e => by cases e; rfl
theorem inj_h : Function.Injective (Ix.h : _ → Ix L) := fun _ _ e => by cases e; rfl
theorem inj_m : Function.Injective (Ix.m : _ → Ix L) := fun _ _ e => by cases e; rfl
theorem inj_r : Function.Injective (Ix.r : _ → Ix L) := fun _ _ e => by cases e; rfl

theorem long_real (a : Foe L) : ∃ I₀ : Idx L, ∀ I : Idx L, I.H = H → I₀.S ⊆ I.S → I₀.M ⊆ I.M →
    I₀.R ⊆ I.R → I₀.P ⊆ I.P → I₀.T ⊆ I.T → I₀.K ⊆ I.K → I₀.C ⊆ I.C → ∀ a', Resolves a a' → Enough E I a' ∧ Covers E I a' := by
  obtain ⟨V₀, hV₀⟩ := named (fun z₀ => nodes_loc (fun x s => hz_loc E H z₀ x s) a .init)
    fun z => nodes_finite (hz E H z) a .init
  choose Sv hSv using fun v => uniform (atNode_loc E H v)
  let S₀ := V₀.biUnion Sv
  refine ⟨⟨S₀.preimage .h inj_h.injOn ∪ V₀.biUnion (fun v => (cellsS E v.2 ++ aimS v.1).toFinset),
    ∅, S₀.preimage .m inj_m.injOn,
    S₀.preimage .r inj_r.injOn ∪ V₀.biUnion fun v => (aimR v.1).toFinset,
    S₀.preimage .p inj_p.injOn ∪ V₀.biUnion fun v => (cellsP v.2).toFinset, V₀.biUnion fun v => (cellsT v.2).toFinset,
    V₀.biUnion fun v => (cellsK v.2).toFinset, Finset.range E.p.NC, H⟩,
    fun I hH hS hM hR hP hT hK hC a' ha' => ⟨⟨fun k hk => hC (Finset.mem_range.2 hk), fun ω n => ?_⟩,
      fun τ τ₁ υ υ₁ ς ς₁ π π₁ e1 e2 e3 e5 b b₁ n => ?_⟩⟩
  · have hv : ((realAt E ω a' n).head, (realAt E ω a' n).st) ∈ V₀ :=
      hV₀ (pack ω.τ ω.υ (table I.R ω.1.2.2.2.2.1) ω.π) _ (by rw [hz_pack, ← hH]; exact stage_mem (realH E ω) a a' _ ha' n)
    have cs : ∀ x ∈ cellsS E (realAt E ω a' n).st ++ aimS (realAt E ω a' n).head, x ∈ I.S := fun x hx =>
      hS (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hv, List.mem_toFinset.2 hx⟩))
    have cr : ∀ x ∈ aimR (realAt E ω a' n).head, x ∈ I.R := fun x hx =>
      hR (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hv, List.mem_toFinset.2 hx⟩))
    refine ⟨fun s i keys H ⟨x, hx, ⟨sh, hj⟩, hd⟩ l hl κ u hu => cs _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, mem_joins hx hj, List.mem_flatMap.2 ⟨H, mem_heads hx hd, List.mem_flatMap.2 ⟨l, hl, List.mem_flatMap.2
        ⟨u, mem_uses E hu, List.mem_map.2 ⟨κ, mem_allV κ, rfl⟩⟩⟩⟩⟩)),
      fun s hs => ⟨hK (Finset.mem_biUnion.2 ⟨_, hv, List.mem_toFinset.2 (mem_cells hs).1⟩),
        fun r hr => hT (Finset.mem_biUnion.2 ⟨_, hv, List.mem_toFinset.2 ((mem_cells hs).2 r hr)⟩)⟩,
      fun q s r v h j hj k hk b => hP (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, hv, List.mem_toFinset.2 (mem_cellsP h hj hk b)⟩)), fun x hx => ?_⟩
    rw [Option.mem_def] at hx
    rw [hx] at cs cr
    exact aimed (fun y hy => cs y (List.mem_append_right _ hy)) cr
  · let z := pack τ υ (fun x => ⟨ς x, b x⟩) π; let z₁ := pack τ₁ υ₁ (fun x => ⟨ς₁ x, b₁ x⟩) π₁
    have agree : ∀ v ∈ V₀, atNode E H v z₁ = atNode E H v z := fun v hv => hSv v z₁ z fun i hi => by
      have hi' : i ∈ S₀ := Finset.mem_biUnion.2 ⟨v, hv, hi⟩
      cases i with
      | h x => exact e1 x (hS (Finset.mem_union_left _ (Finset.mem_preimage.2 hi')))
      | m x => exact e2 x (hM ((Finset.mem_preimage (hf := inj_m.injOn)).2 hi'))
      | r x => exact Fin.ext (e3 x (hR (Finset.mem_union_left _ (Finset.mem_preimage.2 hi'))))
      | p x => exact e5 x (hP (Finset.mem_union_left _ (Finset.mem_preimage.2 hi')))
    have hstage : stage (hz E H z₁) a' .init n = stage (hz E H z) a' .init n :=
      stage_agree a a' _ (fun v hv x hx => by
        have e := congrArg Prod.fst (agree v (hV₀ z v hv))
        rw [Option.mem_def] at hx
        simp only [atNode, hx, Option.map_some] at e
        exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj e)).2) ha' n
    have e := congrArg Prod.snd (agree _ (hV₀ z _ (stage_mem (hz E H z) a a' _ ha' n)))
    simp only [atNode, z, z₁, hz_pack, cz_pack] at e hstage
    rw [hH]
    exact ⟨hstage, iff_of_eq e⟩

end Gyre.Async.Coupling.Cover
