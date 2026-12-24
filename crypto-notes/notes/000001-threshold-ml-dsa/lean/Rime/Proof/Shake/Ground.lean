import Rime.Proof.HashBytes.Read
import Rime.Proof.Shake.GroundFixed
import Rime.Proof.Shake.GroundFlat
import Rime.Proof.Shake.GroundOpen
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Grounding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
abbrev matrices := Wide.byMatrix (VO := Rest C (Cell.Ans (G := setting ρ (marked W₀ lab σ)))) fun _ => False
abbrev high (c) := (stamped σ lab (layers C use) c).via fun z => ofCells C use z <$> call (toCells C use z)
abbrev low (c) := ((plain C use c).via (parted C Cell.Ans)).via (matrices C)
open Rime.Shake.Swing in
theorem shifts : shift (shift (shift (shift (shift (shift (high C use)))))) = shift (shift (shift (shift (low C use)))) := by
  funext c
  rcases c with ⟨j, y, r⟩ | (z | z | z | z) | c <;> rfl
theorem spots_pos {y : Bytes} (h : ∃ p, spot p = y) (s) :
    (toSpots C).host (.inl (.inl y)) s = .ask (.inl (.x h.choose)) fun r => .ret (r, s) := by
  simp only [toSpots]; exact dif_pos h
theorem spots_neg {y : Bytes} (h : ¬ ∃ p, spot p = y) (s) :
    (toSpots C).host (.inl (.inl y)) s = .ask (.inr y) fun r => .ret (r, s) := by
  simp only [toSpots]; exact dif_neg h
theorem parted_pos {y : Bytes} {p} (h : place y = .inl p) :
    parted C (Cell.Ans (G := setting ρ (marked W₀ lab σ))) (.inl (.inl y)) = .ask (.inl p) .ret := by simp only [parted, h]
theorem parted_neg {y y' : Bytes} (h : place y = .inr y') :
    parted C (Cell.Ans (G := setting ρ (marked W₀ lab σ))) (.inl (.inl y)) = .ask (.inr (.inr (.inl y'))) .ret := by simp only [parted, h]
theorem matrices_spot (p : Wide.Spot) : matrices C (.inl p) =
    .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1) := by
  rw [matrices, Wide.byMatrix, if_neg id]
theorem chain_matrix (rho : Key) (s : (chain C use).σ) : (chain C use).host (.inl (.a rho)) s =
    .ask (.inr (.inr (.inr (.inr (.inr (.inl (.a rho))))))) fun A => .ret (A, s) := rfl
theorem mat_host (p : Wide.Spot) (s : (chain C use).σ) (f : Mat → Wide.Full → Wide.Stream) : Prog.via (Swing.shift (high C use))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((chain C use).inner fun _ : Wide.Spot => Wide.Full)
      (.ask (.inl (.inl (.a p.1))) fun A => .ask (.inr p) fun u => .ret (f A u, ())) s) =
    .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (f A u, (), s) :=
  (congrArg (fun u => Prog.via (Swing.shift (high C use)) (_ <$> Prog.bind (right u) _)) (chain_matrix C use p.1 s)).trans rfl
theorem mat_eq (p : Wide.Spot) (s : (chain C use).σ) : ((toMat C).comp (chain C use)).host (.x p) ((), s) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((chain C use).inner fun _ : Wide.Spot => Wide.Full)
      (.ask (.inl (.inl (.a p.1))) fun A : Mat => .ask (.inr p) fun u => .ret (Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1, ())) s := rfl
theorem mat_via (p : Wide.Spot) (s : (chain C use).σ) :
    (((toMat C).comp (chain C use)).host (.x p) ((), s)).via (Swing.shift (high C use)) =
    .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1, (), s) :=
  (congrArg (Prog.via _) (mat_eq C use p s)).trans (mat_host C use p s fun A u => Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1)
theorem chain_string (y : Bytes) (s : (chain C use).σ) : (chain C use).host (.inl (.o y)) s =
    .ask (.inr (.inr (.inr (.inr (.inr (.inl (C.sort y))))))) fun a => .ask (.inr (.inr (.inr (.inl y)))) fun r =>
      .ret (C.fill _ a r, s) := rfl
theorem high_cell (z : Ora (signer ρ (marked W₀ lab σ))) (n : ∀ rho, z ≠ .a rho) :
    high C use (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl z)))))))) = .ask (.inr (.inr (.inr (.inr (.inl z))))) .ret := by
  cases z with
  | a rho => exact (n rho rfl).elim
  | _ => rfl
theorem host_string (y : Bytes) (s : (chain C use).σ) : ((layers C use).host (.inl (.inr y)) ((), (), s)).via (high C use) =
    .ask (.inr (.inr (.inr (.inr (.inl (C.sort y)))))) fun a => .ask (.inr (.inr (.inr (.inl y)))) fun r =>
      .ret (C.fill _ a r, (), (), s) := by
  refine (Swing.via_forward _ _ _ _ _ _ _ rfl).trans ((congrArg _ (Swing.via_forward _ _ _ _ _ _ _ rfl)).trans ?_)
  refine (Functor.map_map ..).trans ((congrArg (fun u => _ <$> Prog.via _ u) (chain_string C use y s)).trans ?_)
  exact congrArg (fun u => _ <$> Prog.bind u _) (high_cell C use _ (Whole.sort_ne C y))
theorem via_side {I Q I' Q' α' I'' Q'' α'' Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (g : (c : Q'' ⊕ L.Z ⊕ L'.Z) → Prog Z V (Two R'' (Two L.V L'.V) c))
    (x : Q) (s : L.σ × L'.σ) (z : L.Z) (back : L.V z → R x × L.σ) (h : L.host x s.1 = .ask (.inr z) fun r => .ret (back r)) :
    ((L.comp L').host x s).via g = (fun r => ((back r).1, (back r).2, s.2)) <$> g (.inr (.inl z)) := by
  refine (Hop.via_map ..).trans ?_
  rw [h]
  exact Law.bind_assoc ..
theorem host_spot (y : Bytes) (p : Wide.Spot) (s : (chain C use).σ)
    (h : (toSpots C).host (.inl (.inl y)) () = .ask (.inl (.x p)) fun r => .ret (r, ())) :
    ((layers C use).host (.inl (.inl y)) ((), (), s)).via (high C use) =
      (fun r => (r, (), (), s)) <$> matrices C (.inl p) := by
  refine (Swing.via_forward (toSpots C) ((toMat C).comp (chain C use)) (high C use) (.inl (.inl y)) ((), (), s) (.x p)
    (fun r => (r, ())) h).trans ((congrArg (Functor.map _) (mat_via C use p s)).trans ?_)
  rw [matrices_spot]
  exact congrArg (Prog.ask _) (funext fun A => congrArg (Prog.ask _) (funext fun u => by generalize Wide.fill _ _ = v; rfl))
theorem via_one {Q Q' Q'' β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (a : (x : Q) → Prog Q' R' (R x))
    (b : (x : Q') → Prog Q'' R'' (R' x)) (x : Q) (f : R x → α) (g : α → β) :
    g <$> Prog.via b (Prog.via a (.ask x fun r => .ret (f r))) = (fun r => g (f r)) <$> (a x).via b :=
  (congrArg _ (Hop.via_map b (a x) f)).trans (Functor.map_map ..)
theorem host_hash (z : Hash) (s : (chain C use).σ) : ((layers C use).host (.inl z) ((), (), s)).via (high C use) =
    (fun r => (r.1, (), (), r.2)) <$> Prog.via (matrices C) (Prog.via (parted C Cell.Ans) (.ask (.inl z) fun r => .ret (r, s))) := by
  rcases z with y | y
  · refine Eq.trans ?_ (via_one ..).symm
    by_cases h : ∃ p, spot p = y
    · rw [parted_pos C (placeBy_pos h)]
      exact (host_spot C use y _ s (spots_pos C h ())).trans (congrArg _ (bind_pure _).symm)
    · rw [parted_neg C (placeBy_neg h)]
      exact via_side _ _ _ _ _ _ _ (spots_neg C h ())
  · exact host_string C use y s
theorem low_eq' {p : Prog (Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V) α} :
    p.via (low C use) = ((p.via (plain C use)).via (parted C Cell.Ans)).via (matrices C) :=
  ((congrArg _ (Whole.via_twice ..)).trans (Whole.via_twice ..)).symm
theorem host_move (y) (s : (chain C use).σ) : ((layers C use).host (.inr y) ((), (), s)).via (high C use) =
    (fun r => (r.1, (), (), r.2)) <$> ((chain C use).host (.inr y) s).via (low C use) := by
  refine (Swing.via_forward _ _ _ _ _ _ _ rfl).trans ((congrArg _ (Swing.via_forward _ _ _ _ _ _ _ rfl)).trans ?_)
  exact (Functor.map_map ..).trans (congrArg₂ _ rfl ((chain_congr C use (shifts C use)).1 y s))
theorem last_eq (f) (s : (chain C use).σ) : ((layers C use).last f ((), (), s)).via (high C use) =
    ((chain C use).last f s).via (low C use) :=
  (Swing.via_right ..).trans ((Swing.via_right ..).trans ((chain_congr C use (shifts C use)).2 f s))
theorem high_le (S : C.Sound) (A) : (marking σ lab i).chance ((layers C use).run A) ≤ (lowProbe C use i).chance A := by
  have : ∀ z : Ora (signer ρ (marked W₀ lab σ)), Countable z.Ans := by
    rintro (x | _ | x | _)
    · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
    all_goals first | exact S.count x | infer_instance
  have : ∀ c : Cell (setting ρ (marked W₀ lab σ)), Countable c.Ans := by
    intro c; cases c <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  rw [marking_run, low_eq, ← cells_law]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_eq_of_le ?_ (parted_le C Cell.Ans Cell.law S _))
  rw [via_play, opened, via_play, via_play]
  refine congrArg (fun p => lazy _ p (fun _ => none) true) (Wide.Swap.play_sim
    (fun s : (chain C use).σ => (((), (), s) : (layers C use).σ)) (fun _ => True) ?_
    (leaves_true _) (fun x s _ => ?_) (fun _ _ _ => leaves_true _) (fun f s _ => ?_) A)
  · rfl
  · refine (Whole.via_twice ..).trans ?_
    rcases x with z | y
    · exact host_hash C use z s
    · exact (host_move C use y s).trans (congrArg _ (low_eq' C use))
  · refine (Hop.via_map ..).trans (Eq.trans (congrArg _ ((Whole.via_twice ..).trans ((last_eq C use f s).trans (low_eq' C use)))) ?_)
    exact ((congrArg _ (Hop.via_map ..)).trans (Hop.via_map ..)).symm
theorem recs_false {G : Setting} (T : Signer G) (B : Rime.Attacker T) : (recs T false).run B = B := by
  funext vk
  have (p : Prog (Call T) Call.Reply (Forgery G)) : ∀ s t, Prod.fst <$> (p.serve (recs T false).host s >>= fun r =>
      (recs T false).last r.1 r.2).serve (keeps (recs T false).ν) t = p := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun s t => congrArg (Prog.draw q) (funext fun b => ih b s t)
    | ask x k ih => exact fun s t => by cases x <;> exact congrArg (Prog.ask _) (funext fun r => ih r _ t)
  exact this _ _ _
end Rime.Shake.Grounding
namespace Rime.Shake
open Classical Rime.Shake.Grounding Rime.Tool
theorem grounds : Plan.Grounds := fun ρ hρ W₀ VK σ lab w _ _ hw _ A i => by
  have S : (code w).Sound := Whole.sounds.2 ρ hρ _ w hw.1 hw.2.2
  have e (use : Bool) : (layers (code w) use).run A =
      (Keygen.Shell.toEuf _).run ((recs _ use).run (typedOf (w := w) A)) := by
    simp only [layers, chain]
    rw [composes, composes, composes, composes, composes, composes]; rfl
  refine ⟨?_, ?_⟩
  · have := (euf_le σ lab i _).trans (high_le (code w) false i S A)
    rwa [e, recs_false] at this
  · have := (euf_le σ lab i _).trans (high_le (code w) true i S A)
    rwa [e] at this
end Rime.Shake
