import Block.Active.Proof.Game.Top
/-! # The side of a stream is that of its reader -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
variable [p : Params]
variable {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)}

theorem owns_early {i : Option (Fin Z.n)} {x : EngineWire.Plain (Z.setup C R)} (h : i = some x.handle.2.1 ∨ i = some x.handle.2.2) :
    Owns T i (i = some x.handle.2.2) (.inl x) := fun k hk => by
  have e : k.1.2 = x.handle.2 := by
    replace hk : (sessions T).root (.inl x.handle) = some k := hk
    generalize x.handle = y at hk
    rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> (cases hk; rfl)
  show i = some (if decide (i = some x.handle.2.2) then k.1.2.2 else k.1.2.1)
  rw [e]
  split_ifs with c
  exacts [of_decide_eq_true c, h.resolve_right fun q => c (decide_eq_true q)]
theorem owns_later {h : T.suite.Handle} {i : ℕ} (hi : i = h.2.1 ∨ i = h.2.2) {k} (hk : (sessions T).root (keyFor T h) = some k) :
    seat (Z := Z) (C := C) (R := R) h.1.2 i = some (MoulinUnaided.Crossed.Side.owner (π := plan T) (k.1, second T (some i) h)) := by
  unfold second MoulinUnaided.Crossed.Side.owner
  rcases e₁ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.1 with _ | a
  · exact absurd hk (by simp only [keyFor, e₁]; nofun)
  rcases e₂ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.2 with _ | b
  · exact absurd hk (by simp only [keyFor, e₁, e₂]; nofun)
  obtain ⟨nm, e⟩ : ∃ nm, keyFor T h = .inl (nm, min a b, max a b) := ⟨_, by simp only [keyFor, e₁, e₂]; rfl⟩
  have ek : k.1.2 = (min a b, max a b) := by
    rw [e] at hk
    rcases nm with ⟨_, _⟩ | _ <;> (cases hk; rfl)
  have si : seat (Z := Z) (C := C) (R := R) h.1.2 i = some a ∨ seat (Z := Z) (C := C) (R := R) h.1.2 i = some b := by
    rcases hi with rfl | rfl; exacts [.inl e₁, .inr e₂]
  rw [e]
  simp only [Sum.elim_inl, Option.bind_some, ek]
  rcases si with s | s <;> rw [s] <;> rcases le_total a b with l | l <;> simp [l] <;> split_ifs with q <;> simp_all
attribute [local irreducible] readGame in
theorem sides_fit (hR : Readers) (hF : EngineWire.Forgets) : OwnSide := fun Q Z C R T L n K₀ X κ σ A => by
  refine (Prog.Calls.or (read_fits hF (upward A) fun w => Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0))
    ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le ?_
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
  rintro (((z | y | ⟨i, x⟩) | y) | ⟨i, h, x⟩) m
  · cases m
  · cases m
  · exact Bool.or_eq_true_iff.2 (.inl (decide_eq_true fun c => of_decide_eq_true m (owns_early c.2)))
  · cases m
  · refine Bool.or_eq_true_iff.2 (.inr (decide_eq_true fun ⟨eh, _, c⟩ => of_decide_eq_true m fun k hk => ?_))
    obtain rfl : h = T.suite.handle x.2.1 x.2.2.1 x := eh
    obtain rfl | rfl : i = some x.2.1 ∨ i = some x.2.2.1 := c <;> refine owns_later ?_ hk
    · exact (le_total x.2.1 x.2.2.1).imp (min_eq_left · |>.symm) (max_eq_left · |>.symm)
    · exact (le_total x.2.2.1 x.2.1).imp (min_eq_right · |>.symm) (max_eq_right · |>.symm)
open Finset in
theorem keyFor_of {sid t a b i j} (hi : seat (C := C) (R := R) t a = some i) (hj : seat (C := C) (R := R) t b = some j) :
    keyFor T ((sid, t), min a b, max a b) = .inl (match t with
      | .keygen _ => .inr (T.name sid)
      | .batch old k .. => .inl (k.com.label, old)
      | .reshare old k S _ => if a ∈ S ∧ b ∈ S then .inl (k.com.label, old) else .inr (T.name sid), min i j, max i j) := by
  rcases le_total a b with c | c
  · simp only [keyFor, min_eq_left c, max_eq_right c, hi, hj]; cases t <;> rfl
  · simp only [keyFor, min_eq_right c, max_eq_left c, hi, hj, min_comm j i, max_comm j i, and_comm]; cases t <;> rfl
open Finset in
theorem sameKey : SameKey := fun Z C R T sid key coin s i j ok hs => by
  have inS {ρ k} (h : k ∈ (Z.setup C R).on ρ) : Z.member ((Z.setup C R).on ρ) (Z.card k) = some k := member_card ok (subset_refl _) h
  intro ht hi hj
  obtain ⟨⟨ρ | ⟨P, home, no, K⟩ | ⟨P, home, no, ρ⟩⟩, ns⟩ := s
  · have e := (hs.resolve_left nofun).symm
    rw [keyFor_of (inS hi) (inS (hj.elim id (·.1))), e]; rfl
  · exact keyFor_of (inS (ht.2.1 hi)) (inS (ht.2.1 (hj.resolve_right fun q => notMem_empty _ q.1)))
  · have e := (hs.resolve_left nofun).symm
    have a : Z.card i ∈ P.image Z.card := mem_image_of_mem _ hi
    have si : seat (C := C) (R := R) (taskOf key coin ⟨.hand P home no ρ⟩) (Z.card i) = some i := by
      simp only [seat, taskOf, if_pos a]; exact inS (ht.2.1 hi)
    rcases hj with hj | ⟨hj, no'⟩
    · have b : Z.card j ∈ P.image Z.card := mem_image_of_mem _ hj
      rw [keyFor_of si (by simp only [seat, taskOf, if_pos b]; exact inS (ht.2.1 hj))]
      simp only [taskOf, EngineWire.keyOf, if_pos (And.intro a b), if_pos (show i ∈ P ∧ j ∈ P from ⟨hi, hj⟩)]; rfl
    · have b : Z.card j ∉ P.image Z.card := no'
      rw [keyFor_of si (by simp only [seat, taskOf, if_neg b]; exact inS hj), e]
      simp only [taskOf, EngineWire.keyOf, if_neg fun q : _ ∧ _ => b q.2, if_neg fun q : i ∈ P ∧ j ∈ P => b (mem_image_of_mem _ q.2)]
variable {Q : Caps} {L : Limits} {n : ℕ} {K₀ X α : Type} {κ : Capsule K₀} {σ : Slots}
theorem ruled_keeps (q : Prog (Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) _ α) (u : Set ℕ × ℕ) :
    Orderly onWire (q.serve ruling u) u.1 ∧ (q.serve ruling u).Calls (fun y => (onWire y).isJoin) (Q.blocks - u.2) := by
  induction q generalizing u with
  | ret a => exact ⟨trivial, trivial⟩
  | draw d k ih => exact ⟨fun b => (ih b u).1, fun b => (ih b u).2⟩
  | ask y k ih =>
    show Orderly _ ((ruling y u).bind _) _ ∧ Prog.Calls _ ((ruling y u).bind _) _
    unfold ruling
    split
    · split_ifs with h
      swap; · exact ih _ _
      exact ⟨⟨nofun, fun c hc e => h.1 (by cases e; exact hc), fun r => (ih r _).1.mono fun c hc => hc.elim id nofun⟩,
        Nat.sub_pos_of_lt h.2, fun r => (ih r (_, _ + 1)).2⟩
    · exact ⟨⟨nofun, fun _ _ => nofun, fun r => (ih r _).1.mono fun c hc => hc.elim .inr fun e => .inl (by cases e; rfl)⟩, Nat.zero_le _, fun r => (ih r (_, _)).2⟩
    · rename_i e c v t
      have m : onWire (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) = .other := if_pos rfl
      refine ⟨⟨by rw [m]; nofun, fun _ _ => by rw [m]; nofun, fun r => (ih r _).1.mono fun c hc => hc.elim id fun q => ?_⟩, by dsimp only; rw [m]; exact Nat.zero_le _,
        fun r => by dsimp only; rw [m]; exact (ih r _).2⟩
      cases m.symm.trans q
    · rename_i h1 h2 h3
      have m : onWire y = .other := by
        unfold onWire; split
        exacts [absurd rfl (h1 _ _ _ _), absurd rfl (h2 _ _ _ _ _ _), absurd rfl (h3 _ _ _ _), rfl]
      refine ⟨⟨by rw [m]; nofun, fun _ _ => by rw [m]; nofun, fun r => (ih r _).1.mono fun c hc => hc.elim id fun q => ?_⟩, by dsimp only; rw [m]; exact Nat.zero_le _,
        fun r => by dsimp only; rw [m]; exact (ih r _).2⟩
      cases m.symm.trans q
omit p in
theorem keeps_rules : Refusals := fun Q Z C R T L n K₀ X α κ σ A x => by
  refine ⟨(ruled_keeps (A x) (∅, 0)).1.map, (ruled_keeps (A x) (∅, 0)).2.map, fun o m ho h =>
    ((Prog.Calls.serve (k := 1) (fun y u => ?_) h _).mono (one_mul m).le).map⟩
  rw [one_mul]
  unfold ruling
  split
  exacts [.ite ⟨le_rfl, fun _ => trivial⟩ trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨by rw [ho], fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
end MoulinBlock.Active
