import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.PlantsTools
import Graupel.Adaptive.Keygen.Proof.Wire.Plants
/-! # Part (b) on real messages: values that are drawn before the run, and an ideal commitment of h -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Common.Hop (leaves_bind leaves_map leaves_true)
open Graupel.Keygen.Whole (Names Stream Point Padded Halves Public)
open Graupel.Keygen.Links (Tools Lines Coins Gap Mix prune)
open Graupel.Keygen.Links.Counts (Weighs Rates weighs_among weighs_plus)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_ite costs_via costs_serve costs_of_calls costs_elim costs_each)
open Wire (Spare Vault Note vowRates)
open Back.Gather (Low low inCell)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes}
namespace Planting

/-! ## The calls of the part for G -/
def hashes : Piece Λ T N F → ℕ | .inr (.inl _) => 1 | _ => 0
/-- The reads of G among the calls over the tables. -/
def reads : Deep T N F ⊕ Note Λ → ℕ | .inr (.read (.inl _)) => 1 | _ => 0
theorem down_weighs {α : Type} {p : Lower Λ T N F α} {n : ℕ} (u : Weighs reads p n) : Weighs hashes (p.via down) n := by
  refine costs_via (fun x => ?_) u
  rcases x with x | ((z | z) | ⟨z | z, _⟩ | _ | _) <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
theorem lower_weighs {α : Type} (p : Below T N F α) (n) : Weighs reads (lower N p : Lower Λ T N F α) n := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨Nat.zero_le _, ih⟩
theorem real_weighs (C : Finset Party) (x) (w : Vault Λ) : Weighs reads (w.real N (relay T N F P) C x) (vowRates.weight x) := by
  refine costs_map ?_
  rw [Wire.running, serve_call]
  rcases x with (z | z) | x
  · exact costs_map (lower_weighs ..)
  · exact costs_map (lower_weighs ..)
  · refine costs_map (costs_via ?_ (Wire.answer_weighs ..))
    rintro (((z | z) | z) | z | z)
    exacts [lower_weighs .., lower_weighs .., ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem keeping_weighs (C : Finset Party) (l x) (w : Vault Λ) : Weighs reads (keeping N P o e C l x w : Lower Λ T N F _) (vowRates.weight x) := by
  rcases x with z | x
  · exact real_weighs ..
  cases x with
  | pad i ι s x => exact real_weighs C (.inr (.pad i ι s _)) w
  | stored => exact costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) trivial
  | coinKey => trivial
  | _ => exact real_weighs ..
theorem laying_weighs (C : Finset Party) (x) (w : Wire.Store Λ) : Weighs hashes (laying (T := T) (N := N) (F := F) h P o e C x w) (vowRates.weight x) := by
  have real (x) : Weighs hashes ((fun r => (r.1, r.2.store)) <$> (keeping N P o e C h x ⟨w, 0, 0, 0⟩ : Lower Λ T N F _).via down)
      (vowRates.weight x) := costs_map (down_weighs (keeping_weighs ..))
  rcases x with z | x
  · exact real _
  cases x with
  | point | encrypt => exact costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) (real _)
  | vow i z u =>
    refine costs_ite (fun _ => real _) (costs_le (m := 1) (real (.inr (.pad i 31 z 0))) (fun _ => ?_) le_rfl)
    exact ⟨le_rfl, fun _ => trivial⟩
  | reveal => exact costs_ite (fun _ => real _) ⟨le_rfl, fun _ => trivial⟩
  | _ => exact real _
theorem keys_weigh (k : Wire.Desk Λ) : Weighs reads (k.keys N 0 e (relay T N F P)) 0 :=
  costs_map (costs_each (n := 0) fun _ => weighs_among (n := 0) fun _ _ => costs_map (costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) trivial))
theorem spread_weighs (k : Wire.Desk Λ) (S x) : Weighs reads (spread T N (relay T N F P) k S x) 0 :=
  costs_map (weighs_among (n := 0) fun _ _ => costs_map (weighs_among (n := 0) fun _ _ => costs_map (real_weighs ..)))
theorem primed_weighs (k : Wire.Desk Λ) (i a) : Weighs reads (primed y k i a : Lower Λ T N F Unit) 0 := by
  unfold primed
  split <;> first | exact costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) trivial | trivial
theorem end_weighs (B) (k : Wire.Desk Λ) (i a r w) : Weighs hashes (endL (T := T) (N := N) (F := F) P d b e y B k i a r w) 0 := by
  unfold endL
  refine costs_ite (fun _ => trivial) ?_
  split
  · exact costs_ite (fun _ => trivial) (costs_map (down_weighs (costs_add (m := 0) (keys_weigh k) fun _ =>
      costs_add (m := 0) (spread_weighs ..) fun _ => lower_weighs ..)))
  all_goals trivial
theorem handing_none (k : Wire.Desk Λ) (m j) : (Stage.handing N o ⟨k, fun _ _ => none, m⟩ j : Lower Λ T N F Unit) = pure () := by
  unfold Stage.handing
  dsimp only
  split_ifs <;> rfl
theorem shows_weigh (k : Wire.Desk Λ) (j x s K) : Weighs reads (k.shows T N 0 e j x s K : Lower Λ T N F Unit) 0 := by
  have one (z : Wire.Secret Λ) (u) : Weighs reads (Wire.note (.write (.inr z) u) : Lower Λ T N F Unit) 0 := ⟨le_rfl, fun _ => trivial⟩
  unfold Wire.Desk.shows
  dsimp only
  split_ifs <;> repeat first
    | trivial | exact one .. | refine costs_add (n := 0) (m := 0) (one ..) fun _ => ?_
    | refine costs_add (n := 0) (m := 0) (costs_each (n := 0) fun _ => costs_ite (fun _ => one ..) trivial) fun _ => ?_
theorem laid_weighs {α : Type} {Y : Prog (Asked Λ T N F) Asked.Ans α} {q M : ℕ} (u : Law.Calls (Wire.isHash Λ T N F) Y q)
    (u' : Law.Calls (Wire.isMessage Λ T N F) Y M) (s) : Weighs hashes (Y.serve (laid h loads P d b o e y) s) (q + 256 * M) := by
  have a := weighs_plus (costs_of_calls (d := 1) u fun _ => le_rfl) (costs_of_calls (d := 256) u' fun _ => le_rfl)
  rw [one_mul] at a
  refine costs_serve (fun x ⟨B, k⟩ => ?_) a _
  rcases x with (x | z | x | ⟨i, a⟩ | i | z | _) | σ
  · exact costs_map (down_weighs (costs_map (costs_ite (fun _ => lower_weighs ..) trivial)))
  · exact costs_map (down_weighs (costs_map (lower_weighs ..)))
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine costs_ite (fun _ => trivial) (costs_le (m := 256) (down_weighs (primed_weighs ..)) (fun _ => ?_) le_rfl)
    exact costs_add (m := 0) (costs_serve (laying_weighs _)
      ((vowRates.rated ..).step (k := 1) (n := 256) (by simp [Rates.Fits, vowRates]) a) _) fun _ => end_weighs ..
  · refine costs_map (down_weighs (costs_ite (fun _ => trivial) (costs_map (costs_ite (fun _ => trivial)
      (costs_le (n := 0) (m := 0) (lower_weighs ..) (fun _ => costs_elim trivial fun _ => ?_) (Nat.zero_le _))))))
    dsimp only
    rw [handing_none]
    exact costs_add (n := 0) (m := 0) trivial fun _ => costs_add (n := 0) (m := 0) (shows_weigh ..) fun _ => trivial
  · exact costs_map (down_weighs (costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) trivial))
  · trivial
  · trivial

/-! ## The game does not read the sealed points and the dealt values of the layer -/
theorem laid_dealt (x : Asked Λ T N F) (u : Laid Λ) : Leaves (fun r => r.2.2.dealt = u.2.dealt) (laid h loads P d b o e y x u) := by
  obtain ⟨B, k⟩ := u
  have keep {β : Type} {p : Lower Λ T N F (β × Stage Λ)} (l : Leaves (fun r => r.2.desk.dealt = k.dealt) p) :
      Leaves (fun r : β × Laid Λ => r.2.2.dealt = k.dealt) ((fun r => (r.1, B, r.2.desk)) <$> p.via down) :=
    leaves_bind (Plays.leaves_via _ l) fun _ e => by exact e
  rcases x with (x | z | x | ⟨i, a⟩ | i | z | _) | σ
  · exact keep (leaves_map _ fun _ => rfl)
  · exact keep (leaves_map _ fun _ => rfl)
  · exact keep (leaves_map _ fun _ => rfl)
  · rw [laid]
    split_ifs
    swap; · rfl
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun r _ => ?_
    unfold endL
    dsimp only
    split_ifs
    · rfl
    all_goals split <;> first | rfl | exact leaves_map _ fun _ => rfl
  · refine keep ?_
    rw [owned]
    split_ifs
    · rfl
    refine leaves_bind (P := fun r => r.2.desk.dealt = k.dealt) ?_ fun _ e => by exact e
    rw [acting]
    split_ifs
    · rfl
    all_goals
      refine leaves_bind (leaves_true _) fun g _ => ?_
      cases g
      exacts [rfl, leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl]
  · refine keep ?_
    show Leaves _ (ite _ _ _)
    split_ifs
    exacts [leaves_map _ fun _ => rfl, rfl]
  · rfl
  · refine keep ?_
    show (ite _ _ _ : Stage Λ).desk.dealt = _
    split_ifs <;> rfl
section
variable {s s' : Party → Point} {t t' : Party → Lines} {x₁ x₂ : Party × Party → Lines} {c : Party → Coins}
theorem laying_same (C : Finset Party) : laying (Λ := Λ) (T := T) (N := N) (F := F) h P o ⟨s, t, x₁, x₂, c⟩ C = laying h P o ⟨s', t', x₁, x₂, c⟩ C := by
  funext x w
  rcases x with z | x
  · rfl
  cases x <;> rfl
theorem laid_same (x : Asked Λ T N F) {u : Laid Λ} (l : u.2.dealt = false) :
    laid h loads P d b o ⟨s, t, x₁, x₂, c⟩ y x u = laid h loads P d b o ⟨s', t', x₁, x₂, c⟩ y x u := by
  obtain ⟨B, k⟩ := u
  rcases x with (x | z | x | ⟨i, a⟩ | i | z | _) | σ <;> try rfl
  · have same (j x r K) : (k.shows T N 0 ⟨s, t, x₁, x₂, c⟩ j x r K : Lower Λ T N F Unit) = k.shows T N 0 ⟨s', t', x₁, x₂, c⟩ j x r K := by
      simp only [Wire.Desk.shows, show k.dealt = false from l, Bool.false_eq_true, if_false]
    simp only [laid, owned, acting, same]
theorem win_same (vows v) (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) (l : Low U) :
    laidWin h loads U P d b o ⟨s, t, x₁, x₂, c⟩ y vows v Y l = laidWin h loads U P d b o ⟨s', t', x₁, x₂, c⟩ y vows v Y l := by
  refine congrArg (mean · _) (lawWith_congr (Inv := fun u : Laid Λ × Ground Λ U => u.1.2.dealt = false) (fun x u m => ?_)
    (fun x u m r hr => ?_) Y rfl)
  · rw [under, under, laid_same x m]
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (lawWith_leaves (laid_dealt x u.1) _ z hz).trans m
end

/-! ## The step -/
/-- For fixed values of the layer. -/
theorem fixed_le {Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)} {q M : ℕ} (u : Law.Calls (Wire.isHash Λ T N F) Y q)
    (u' : Law.Calls (Wire.isMessage Λ T N F) Y M) (l : Low U) :
    (mean (unif _) fun v => laidWin h loads U P d b o e y false (some v) Y l) ≤
      laidWin h loads U P d b o e y true none Y l + 2 * (q + 256 * M) ^ 2 / 2 ^ 512 := by
  let ψ (r : Forgery types × Laid Λ) (z : Low U) := inCell h U r.1 r.2.2.fallen z.2
  let A := judged (low U) ψ (Y.serve (laid h loads P d b o e y) (none, .start Λ)) l
  have eq (vows v) : laidWin h loads U P d b o e y vows v Y l = win (Keygen.Links.both (Keygen.Links.Vows.host vows) (shelf v)) A
      ((fun _ => none, fun _ => none), fun _ => none, fun _ => False) :=
    (mean_lawWith_serve (parts U vows v) _ Y _ _ fun r => ψ r.1 r.2.1).symm.trans
      (mean_judged (low U) _ (ψ := ψ) (fun _ _ => mul_le_one' (ind_le_one _) (U.le_one ..)) _ l _)
  obtain ⟨A', few, same⟩ := prune (calls_judged (low U) ψ (o := fun x => hashes x = 1)
    ((laid_weighs (h := h) (loads := loads) (P := P) (d := d) (b := b) (o := o) (e := e) (y := y) u u' (none, .start Λ)).calls fun x => by
      rcases x with _ | _ | _ <;> simp [hashes]) l)
  have alike {σ : Type} (H : Keygen.Links.Hosting _ σ) (z : σ) : win H A z = win H A' z := by rw [Channels.win, same]; rfl
  simp only [eq, alike]
  rw [← Mix.right _ _ mixed A']
  refine (Gap.left _ _ (flipped fun B hB => Keygen.Links.Vows.claim _ _ _ _ _ B _ (hB.of_le fun _ _ => by simp [hashes])) A' few).trans ?_
  rw [card_Dig]
  push_cast
  rfl
end Planting
open Planting
theorem plants : Plants := fun Λ T N h loads E F U P d b o y l _ _ _ _ Y q M u u' => by
  rw [← mean_add_const]
  simp only [Wire.Spare.law, mean_bind', mean_pure']
  let L (x₁ x₂ c vows v) := laidWin h loads U P d b o ⟨0, 0, x₁, x₂, c⟩ y vows v Y l
  have same (s t x₁ x₂ c vows v) : laidWin h loads U P d b o ⟨s, t, x₁, x₂, c⟩ y vows v Y l = L x₁ x₂ c vows v := win_same ..
  simp only [same, mean_const]
  rw [mean_comm]
  simp only [mean_comm (unif (Party → Keygen.Whole.Point)) (unif (Party × Party → Keygen.Links.Lines)),
    mean_comm (unif (Party → Keygen.Links.Lines)) (unif (Party × Party → Keygen.Links.Lines))]
  refine mean_mono _ fun x₁ _ => mean_mono _ fun x₂ _ => ?_
  simp only [mean_comm (unif (Party → Keygen.Whole.Point)) (unif (Party → Keygen.Links.Coins)),
    mean_comm (unif (Party → Keygen.Links.Lines)) (unif (Party → Keygen.Links.Coins))]
  refine mean_mono _ fun c _ => ?_
  exact (early (Keygen.Whole.follows T N h) fun v => L x₁ x₂ c false (some v)).symm.trans_le (fixed_le u u' l)
end Graupel.Adaptive.Keygen.RoundsBack.Guard
