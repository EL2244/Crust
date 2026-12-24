import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.ExpandA.Exact
import Rime.Proof.Figures.Bridge
import Rime.Proof.Game.Face
import Rime.Proof.Game.RareUntil
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Shake.Down
import Rime.Proof.Tools.All
import Rime.Witness.Live.KeyEval
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Bound
namespace Fully
variable {ρ : Row} {W : World ρ.n} {β : Type} (C : Whole.Coding (signer ρ W)) (x : Tests) (k : Model.Counts) (least : Prop) (weak : Bool)

theorem spot_inj : Injective spot := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ e
  obtain ⟨u, v⟩ := List.append_inj e (by simp [B.bytes])
  have h : a = a' := List.ofFn_injective u
  simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at v
  have := r.2; have := r'.2; have := s.2; have := s'.2
  subst h
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
theorem choose_spot (p : Wide.Spot) (h : ∃ q, spot q = spot p) : h.choose = p := spot_inj h.choose_spec

def plain (Φ : Face (signer ρ W)) : Game (Model.Keys ρ W) (Model.Replies Φ) (Model.Output ρ W) :=
  .on Φ.ν (setup.via Φ.text) (Model.host x Φ) fun f s => (Model.final k least weak (f, 0) s).via Φ.text
theorem chance_plain (Φ : Face (signer ρ W)) (A) : chance x Φ k least weak A = (plain x k least weak Φ).chance A := by
  unfold chance Model.game plain
  exact Rarely.chance_map ..

abbrev Three (L : ℕ) : Bytes ⊕ Wide.Spot ⊕ Whole.Hash → Type := Two (fun _ => Wide.Stream) (Wide.With (Whole.Hash.Ans L))
def split (L : ℕ) : (z : Hash) → Prog (Bytes ⊕ Wide.Spot ⊕ Whole.Hash) (Three L) (Ans L z)
  | .inl y => if h : ∃ p, spot p = y then .ask (.inr (.inl h.choose)) .ret else .ask (.inl y) .ret
  | .inr y => .ask (.inr (.inr (.o y))) .ret
theorem split_pos (L : ℕ) {y : Bytes} (h : ∃ p, spot p = y) : split L (.inl y) = .ask (.inr (.inl h.choose)) .ret := by
  rw [split, dif_pos h]
theorem split_neg (L : ℕ) {y : Bytes} (h : ¬ ∃ p, spot p = y) : split L (.inl y) = .ask (.inl y) .ret := by
  rw [split, dif_neg h]
theorem via_ask {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (x : Q) (k : R x → Prog Q R β) :
    (Prog.ask x k).via g = g x >>= fun r => (k r).via g := rfl
theorem split_law (L : ℕ) (p : Code L Bool) :
    lazy (laws (fun _ => unif Wide.Stream) (laws (fun _ => unif Wide.Stream) (Whole.Hash.law L))) (p.via (split L)) (fun _ => none) =
    lazy (law L) p fun _ => none := by
  let V' : (Bytes ⊕ Wide.Spot) ⊕ Bytes → Type := Two (fun _ => Wide.Stream) fun _ => B L
  let ν' : (z : (Bytes ⊕ Wide.Spot) ⊕ Bytes) → PMF (V' z) := laws (fun _ => unif Wide.Stream) fun _ => unif (B L)
  let e : Hash → (Bytes ⊕ Wide.Spot) ⊕ Bytes := fun
    | .inl y => .inl (if h : ∃ p, spot p = y then .inr h.choose else .inl y) | .inr y => .inr y
  let m : (z : Hash) → V' (e z) → Ans L z := fun | .inl _ => id | .inr _ => id
  let e' : (Bytes ⊕ Wide.Spot) ⊕ Bytes → Bytes ⊕ Wide.Spot ⊕ Whole.Hash := fun
    | .inl (.inl y) => .inl y | .inl (.inr p) => .inr (.inl p) | .inr y => .inr (.inr (.o y))
  let m' : (z : (Bytes ⊕ Wide.Spot) ⊕ Bytes) → Three L (e' z) → V' z := fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
  have i : Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · split_ifs at h with u v
      · rw [← u.choose_spec, ← v.choose_spec, Sum.inr.inj h]
      · exact Sum.inl.inj h
    · exact h
  have i' : Injective e' := by rintro ((a | a) | a) ((b | b) | b) h <;> simp_all [e']
  rw [← tools.tables.1 _ _ _ _ V' (law L) ν' e m p i (by rintro (_ | _) <;> exact PMF.map_id _),
    ← tools.tables.1 _ _ _ V' (Three L) ν' (laws (fun _ => unif Wide.Stream) (laws (fun _ => unif Wide.Stream) (Whole.Hash.law L))) e' m' _ i'
      (by rintro ((_ | _) | _) <;> exact PMF.map_id _), Small.via_via]
  congr 2
  funext z
  rcases z with y | y
  · have u (b) (hb : e (.inl y) = .inl b) : (m (.inl y) <$> call (e (.inl y)) : Prog _ V' _) = .ask (.inl b) .ret :=
      congrArg (fun b => (.ask (.inl b) .ret : Prog _ V' Wide.Stream)) (Sum.inl.inj hb)
    by_cases h : ∃ p, spot p = y
    · rw [split_pos L h, u _ (congrArg Sum.inl (dif_pos h))]; rfl
    · rw [split_neg L h, u _ (congrArg Sum.inl (dif_neg h))]; rfl
  · rfl
theorem via_each {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via g = each n fun i => (p i).via g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih]; rfl
theorem bind_ret {Q γ : Type} {R : Q → Type} (p : Prog Q R β) (f : β → γ) {δ : Type} (g : γ → δ) :
    g <$> (p >>= fun r => .ret (f r)) = (fun r => g (f r)) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem text_split (z : Ora (signer ρ W)) :
    (text C z).via (split C.L) = second (V₀ := fun _ : Bytes => Wide.Stream) ((C.text z).via (Wide.bytes C)) := by
  unfold text second
  rw [Small.via_via, Small.via_via]
  congr 1
  funext z
  rcases z with y | rho
  · rfl
  · simp only [reads, Wide.bytes, Wide.expandA, via_each, Hop.via_map]
    refine congrArg (each 6) (funext fun r => congrArg (each 5) (funext fun s => congrArg (_ <$> ·) ?_))
    rw [via_ask, split_pos _ ⟨_, rfl⟩, choose_spot]; rfl
theorem code_split (p : X (signer ρ W) β) : (p.via (text C)).via (split C.L) =
    second (V₀ := fun _ : Bytes => Wide.Stream) ((raise (lower (p.via C.text))).via (Wide.bytes C)) := by
  rw [raise_lower, Small.via_via, funext (text_split C)]
  unfold second
  simp only [Small.via_via]
theorem spots_pos {y : Bytes} (h : ∃ p, spot p = y) (s) :
    (toSpots C).host (.inl (.inl y)) s = .ask (.inl (.x h.choose)) fun r => .ret (r, s) := by
  unfold toSpots; dsimp only; rw [dif_pos h]
theorem spots_neg {y : Bytes} (h : ¬ ∃ p, spot p = y) (s) :
    (toSpots C).host (.inl (.inl y)) s = .ask (.inr y) fun r => .ret (r, s) := by
  unfold toSpots; dsimp only; rw [dif_neg h]
abbrev wide := Wide.widen (plain x k least weak (bytes C true)) Plain (Wide.bytes C)
theorem spots_eq (A) : (plain x k least weak (full C)).chance A = (wide C x k least weak).chance ((toSpots C).run A) := by
  unfold wide Wide.widen
  rw [comp_on]
  refine (on_via (split C.L) (split_law C.L) _ _ _ A).symm.trans ?_
  rw [chance_on, chance_on]
  congr 3
  refine (Wide.Swap.play_sim (fun s => ((), s)) (fun _ => True) ?_ (leaves_true _) (fun y s _ => ?_) (fun _ _ _ => leaves_true _)
    (fun a s _ => ?_) A).symm
  · exact congrArg (Prog.bind · _) (code_split C _).symm
  · rcases y with (y | y) | y
    · unfold Law.nest
      refine Eq.trans ?_ (congrArg _ (via_ask (split C.L) (.inl y) fun r => .ret (r, s)).symm)
      by_cases h : ∃ p, spot p = y
      · rw [split_pos _ h, spots_pos C h]; rfl
      · rw [split_neg _ h, spots_neg C h]; rfl
    · rfl
    · exact (bind_ret _ _ _).trans (congrArg _ (code_split C _).symm)
  · exact (code_split C _).symm
end Fully
end Rime.Shake
