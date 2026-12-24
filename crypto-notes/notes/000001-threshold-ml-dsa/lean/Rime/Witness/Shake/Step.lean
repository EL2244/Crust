import Rime.Proof.Join.Carry
import Rime.Proof.Shake.MarkStep
import Rime.Witness.Game.CarryKey
import Rime.Witness.Game.Steer
import Rime.Witness.Shake.Key
open Rime.Model Rime.Shake Rime.Shake.Mk
noncomputable section
namespace Rime.Witness.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Whole Rime.Shake.Mk
open Rime.Witness (tidy_round tidy_round1 plain_hash plain_zero ev_point)
attribute [local irreducible] keyCheck gaussianSample
theorem ev_carry {Z α : Type} {V : Z → Type} {good : Z → Prop} {rare : (z : Z) → V z → Prop} {t τ : (z : Z) → V z}
    (h : ∀ z, good z → t z = τ z) (n : ∀ z, ¬ rare z (τ z)) {p : Prog Z V α} {P} (u : Proper good rare p P) : ev t p = ev τ p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (u _ q.support_nonempty.some_mem)
  | ask z k ih =>
    show ev t (k (t z)) = ev τ (k (τ z))
    rw [h z u.1]; exact ih _ ((u.2 (τ z)).resolve_left (n z))
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {F : Prf} (w : Encoding.Wire (Gm C h F))
def table : (z : Shake.Hash) → Ans (code w).L z
  | .inl _ => (0 : Wide.Stream) | .inr y => (code w).fill ((code w).sort y) (tau C h F ((code w).sort y)) 0
def tag0 (c : String) (j : Fin ρ.n) : Tag := (toySeed ρ.n j, context c, (0 : Dig).bytes,
  Whole.stream (table w (.inr ((toySeed ρ.n j).bytes ++ context c ++ (0 : Dig).bytes))) 0)
def e2 (j : Party (Gm C h F)) : SecondEntry (Gm C h F) × Tag := (m2 C h F, tag0 w "round" j)
def record : Rec ρ (Wm C h F) Tag := ⟨0, pub0 C h F, fun j => (box0 C h F j, tag0 w "certify" j)⟩
theorem ev_key (xi : Key) : ev (table w) (toyKey _ xi) = xi := funext fun _ => add_zero _
theorem vf_tag (c : String) (j) {d : Dig} (e : d.bytes = (0 : Dig).bytes) :
    vf (code w) (table w) (toy _) (toySeed ρ.n j) c d (tag0 w c j) := by
  unfold vf; rw [e]; exact decide_eq_true rfl
variable {w} (S : (code w).Sound) (z : Sizes w)
include S
theorem tab_good (y) (g : Good (code w) y) : Mk.tab (code w) (table w) y = tau C h F y := by
  have k (y : Ora (signer ρ (Wm C h F))) (n : ∀ rho, y ≠ .a rho) (g : Good (code w) y) :
      (code w).reading (stream (table w (.inr ((code w).code y)))) y = tau C h F y := by
    obtain ⟨rho, e⟩ | e := g
    · exact (n rho e).elim
    · show (code w).reading (stream ((code w).fill ((code w).sort ((code w).code y)) (tau C h F ((code w).sort ((code w).code y))) 0)) y = _
      rw [e]; exact S.fill y _ _ n
  cases y with
  | a rho =>
    have a : ∀ (n : ℕ) {β : Type} (f : Fin n → Code (code w).L β), ev (table w) (each n f) = fun i => ev (table w) (f i) := by
      intro n; induction n with
      | zero => intro _ f; funext i; exact i.elim0
      | succ n ih => intro _ f; simp only [each, ev_bind, ev_pure, ih]; funext i; refine i.cases rfl fun _ => rfl
    have e : text (code w) (.a rho) = Wide.expandA (fun p => .ask (.inl (spot p)) .ret) rho := via_call (reads _) (.a rho)
    have o (p : Wide.Spot) : ev (table w) ((fun x => Wide.intt (Wide.rej x)) <$> (Prog.ask (.inl (spot p)) .ret : Code (code w).L Wide.Stream)) = 0 :=
      (ev_map ..).trans Join.rej_zero
    rw [Mk.tab, e, tau_a, Wide.expandA, a]
    exact funext fun r => (a _ _).trans (funext fun s => o _)
  | h x => exact k (.h x) nofun g
  | s x => exact k (.s x) nofun g
  | f y => exact k (.f y) nofun g
theorem not_rare : ∀ y, ¬ Whole.Rare y (tau C h F y) := fun | .f y => plain_hash y | .h _ | .a _ | .s _ => id
theorem carry {α : Type} {u : Y (signer ρ (Wm C h F)) α} {P} (t : Tidy (code w) u P) :
    Live.val (Mk.tab (code w) (table w)) u = Live.val (tau C h F) u := ev_carry (tab_good S) (not_rare S) t
include z
theorem tab_host (s : Key) : Mk.tab (code w) (table w) (.h (.identity s)) = s := Option.some.inj (carry S (tidy_H S z (x := .identity s) trivial))
theorem sg_tag (c : String) (j rnd) {d : Dig} (e : d.bytes = (0 : Dig).bytes) :
    sg (code w) (table w) (toy _) (toySeed ρ.n j) (context c) d.bytes rnd = some (tag0 w c j) := by
  rw [sg, tab_host S z, e]
  refine (ev_bind (table w) (toyKey _ _) _).trans ?_
  rw [ev_key]; rfl
omit S z in
theorem val_mark (g s c m r) : Live.val (α := no_index _) g (Model.identitySign (W := Wm C h F) s c m r) = some (((context c, m.bytes), r), none) := by
  simp [Model.identitySign]
variable (x : Tests)
theorem step1 (i) : sval (code w) (table w) (Shake.round1 (σ := Tag) (code w) (p0 C h F) (toySeed ρ.n i) i) =
    some (.one (e1 C h F i), .other (in1 C h F i)) := by
  simp only [Shake.round1, sval_bind, sval_up, carry S (tidy_round1 S z (p := p0 C h F) (Nat.zero_lt_succ _) _ i), val_round1, Option.bind_some,
    val_need, bare, sval_pure]
theorem step2 (i) : sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (.other (in1 C h F i)) (.one (e1 C h F))) =
    some (.two (e2 w i), some (.two 0 0 0 (e1 C h F) (e2 w i))) := by
  have a := (carry S (tidy_round S z (p := p0 C h F) (Nat.zero_lt_succ _) x (toySeed ρ.n i) i (a := in1 C h F i) trivial _)).trans (val_one x _ i)
  rw [in1, Mk.round_one] at a
  obtain ⟨⟨v, m, d, rnd⟩, b, a⟩ := Option.bind_eq_some_iff.1 a
  simp only [val_mark, Option.map_some, Option.some.injEq, Prod.mk.injEq, in2, Run.two.injEq, mark0, true_and, and_true] at a
  obtain ⟨-, rfl, rfl, e, -⟩ := a
  rw [in1, sround_one, b, Option.bind_some, sg_tag S z _ _ _ e]; rfl
theorem step4 (i) : sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (.other (in3 C h F i))
    (.three (e3 C h F) (parcel0 C h F i))) = some (.four (e4 C h F i), some (.other (in4 C h F i))) := by
  rw [sround_three, carry S (tidy_round S z (p := p0 C h F) (Nat.zero_lt_succ _) x (toySeed ρ.n i) i (a := in3 C h F i) trivial _), val_three]
  rfl
theorem checked : sval (code w) (table w) (Shake.check (code w) (toy _) (p0 C h F) (record w)) = some (group0 C h F) := by
  have a := (carry S (tidy_check S z (p := p0 C h F) (Nat.zero_lt_succ _) (rec0 C h F))).trans check'
  rw [Mk.val_check] at a
  split_ifs at a with c
  refine (sval_check ..).trans ((if_pos ⟨c.1, fun j => vf_tag w "certify" j ?_⟩).trans a)
  exact (Prod.mk.inj (of_decide_eq_true (c.2 j))).2.symm
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem step3 (i) : sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (.two 0 0 0 (e1 C h F) (e2 w i)) (.two (e2 w))) =
    some (.three (e3 C h F i) (parcels0 C h F i), some (.other (in3 C h F i))) := by
  have a := (carry S (tidy_round S z (p := p0 C h F) (Nat.zero_lt_succ _) x (toySeed ρ.n i) i (a := in2 C h F) trivial _)).trans (val_two x hy _ i)
  rw [in2, round_two] at a
  split_ifs at a with c
  obtain ⟨⟨m, l, b⟩, d, a⟩ := Option.map_eq_some_iff.1 a
  simp only [Prod.mk.injEq, Model.Message.three.injEq, Option.some.injEq] at a
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a
  refine (sround_two ..).trans ((if_pos ⟨rfl, fun j => vf_tag w "round" j ?_⟩).trans (congrArg (Option.map _) d))
  exact (Prod.mk.inj (of_decide_eq_true (c.2 j))).2.symm
theorem step5 (i) : sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (.other (in4 C h F i)) (.four (e4 C h F))) =
    some (.sealed 0 (pub0 C h F) ((record w).seals i), none) := by
  have a := (carry S (tidy_round S z (p := p0 C h F) (Nat.zero_lt_succ _) x (toySeed ρ.n i) i (a := in4 C h F i)
    (fun j => by simp [Listed, e3]) _)).trans (val_four x hy _ i)
  rw [in4, round_four] at a
  obtain ⟨⟨v, pub, b, d, rnd⟩, u, a⟩ := Option.bind_eq_some_iff.1 a
  simp only [val_mark, Option.map_some, Option.some.injEq, Prod.mk.injEq, Model.Message.certification.injEq, mark0, true_and, and_true] at a
  obtain ⟨rfl, rfl, rfl, e, -⟩ := a
  rw [in4, sround_four, u, Option.bind_some, sg_tag S z _ _ _ e]; rfl
theorem recovered (i) : sval (code w) (table w) (Shake.recover (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (record w)) =
    some (group0 C h F, held0 C h F i) := by
  have a := (carry S (tidy_recover S z (p := p0 C h F) (Nat.zero_lt_succ _) (toySeed ρ.n i) i (rec0 C h F))).trans (recover' hy _ i)
  rw [Mk.val_recover, (carry S (tidy_check S z (p := p0 C h F) (Nat.zero_lt_succ _) (rec0 C h F))).trans check'] at a
  rw [sval_recover, checked S z]; exact a
end Rime.Witness.Shake
