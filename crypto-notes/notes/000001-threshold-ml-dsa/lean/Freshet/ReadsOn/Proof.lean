import Freshet.ReadsOn.Statement
import Freshet.Dealing.Proof.UnnumberedQuiet
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace Freshet.ReadsOn
open Common ShortLived Classical Dealing _root_.ReadsOn
variable {G : Setting} {α β : Type} {w n : ℕ}

section
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem after0 {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls o 0) (k : ∀ x, (f x).Calls o n) : (p >>= f).Calls o n :=
  h.bind_le k (Nat.zero_add _).le
theorem each0 {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each k f).Calls o 0 := Prog.Calls.each h
end
def isH : Point G → Bool | .h _ => true | _ => false
theorem quiet {z : Point G} (h : isH z = false) : (read z : O G z.Ans).Calls isH 0 := .call_zero h 0
theorem one (x : Bytes) : (read (.h x) : O G Out).Calls isH 1 := .call_one _
theorem onH {p : P α} (h : p.Calls (fun _ => true) n) : (p.via fun x => (read (.h x) : O G Out)).Calls isH n :=
  (Prog.Calls.via (k := 1) one h).mono (one_mul _).le
theorem up {p : O G α} (h : p.Calls isH n) : (Showing.up p).Calls (hash G).isH n :=
  (Prog.Calls.via (k := 1) (fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
section
variable (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G)
theorem lot0 (a : Lot G) : (lot s i c a).Calls isH 0 := after0 (quiet rfl) fun _ => trivial
theorem sealed0 (a : Lot G) : (sealed A s i c a).Calls isH 0 := after0 (lot0 s i c a) fun _ => after0 (quiet rfl) fun _ => trivial
theorem listed0 (a : Lot G) : (listed s i c a).Calls isH 0 := .ite trivial (after0 (lot0 s i c a) fun _ => after0 (quiet rfl) fun _ => trivial)
theorem holding0 (l : Party G) : (holding s i c l).Calls isH 0 := after0 (each0 fun a => lot0 s i c a) fun _ => trivial
theorem rootOf0 (h : Holding G) (l : Party G) (m) : (rootOf s i h l m).Calls isH 0 := after0 (quiet (z := .salt s i l) rfl) fun _ => quiet rfl
end
theorem ownRow0 (s : State G) (κ l d v k) : (ownRow s κ l d v k).Calls isH 0 := .ite (quiet rfl).map trivial
theorem challenged {pk m w1} {f : Bytes → Bytes × (Fin 256 → ℤ) → O G α} (h : ∀ x y, (f x y).Calls isH 0) :
    (digest (fun x => (read (.h x) : O G Out)) pk m >>= fun mu => challengeOf (fun x => read (.h x)) mu w1 >>= f mu).Calls isH 4 :=
  (Prog.Calls.digest one pk m).bind fun _ => (Prog.Calls.challengeOf one _ _).bind (h _)
theorem calls_act (s : State G) (κ l a) (x : Ask G) : (act s κ l a x).Calls isH 4 := by
  cases x <;> simp only [act] <;> repeat' first
    | exact Prog.Calls.pure _ _
    | exact quiet rfl
    | exact lot0 ..
    | exact sealed0 ..
    | exact listed0 ..
    | exact holding0 ..
    | exact rootOf0 ..
    | exact ownRow0 ..
    | (with_reducible refine challenged fun _ _ => ?_)
    | (with_reducible refine Prog.Calls.ite ?_ ?_)
    | (with_reducible refine each0 fun _ => ?_)
    | (with_reducible refine after0 ?_ fun _ => ?_)
    | exact each0 fun _ => by exact quiet rfl
    | split
theorem calls_showing (h : G.SchemeCalls w) (a sk) (x : Showing.Move G) (s) :
    (Showing.host a sk x s).Calls (hash G).isH (if x.isHash then 1 else w + 4) := by
  have z {y : Showing.Point G} (e : (hash G).isH y = false) : (Showing.read y).Calls (hash G).isH 0 := .call_zero e 0
  cases x with
  | base x =>
    cases x with
    | call y =>
      refine (?_ : Prog.Calls _ _ 1).mono (by split <;> omega)
      cases y with
      | coins => trivial
      | salt => rw [Showing.host, Dealing.host, via_ite]; exact up (.ite ⟨Bool.toNat_le _, fun _ => trivial⟩ trivial)
      | _ => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    | submit => trivial
    | ask κ l y => rw [Unnumbered.host_ask]; exact up (.ite trivial ((calls_act ..).mono (Nat.le_add_left ..)))
    | sign i m =>
      rw [Showing.host, Dealing.host, via_ite, via_map, via_call]
      exact up (.ite (.map ((onH (h.2 ..)).mono (Nat.le_add_right ..))) trivial)
  | salt p => exact .ite (.map (.call_one _)) trivial
  | leaf => exact .map (.call_one _)
  | leaves κ i =>
    exact .ite (after0 (up (quiet rfl)) fun _ => after0 (up (each0 fun _ => holding0 ..)) fun _ =>
      after0 (each0 fun _ => each0 fun _ => after0 (z rfl) fun _ => z rfl) fun _ => trivial) trivial
  | «show» κ l =>
    simp only [Showing.host]; split
    · exact .ite (after0 (each0 fun _ => each0 fun _ => .ite (z rfl).map trivial) fun _ => trivial) trivial
    · trivial
theorem calls_host (h : G.SchemeCalls w) (a sk) (x : Showing.Move G) (s) :
    (Unnumbered.host a sk x s).Calls (hash G).isH (if x.isHash then 1 else w + 4) := by
  unfold Unnumbered.host
  split
  · refine .ite trivial (up ?_)
    simp only [Unnumbered.table]; split
    · exact .ite (after0 (quiet rfl) fun _ => after0 (quiet rfl) fun _ => trivial) trivial
    · trivial
  · exact calls_showing h ..
theorem calls_game (h : G.SchemeCalls w) (v : Verifies G w) {𝒜 : Showing.Adversary G} {qh qm : ℕ} (hh : ∀ i, (𝒜 i).Calls Showing.Move.isHash qh)
    (hm : ∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) (E : Ending G → Prop) :
    Law.Calls (hash G).isH (E <$> Unnumbered.game 𝒜) (qh + (G.N + qm + G.D) * w + 4 * qm + 4) := by
  refine (Prog.Calls.law (.map (.sample_bind fun a => .bind_le (up (.each fun _ => onH h.1)) (fun k =>
    .bind (.serve_two (calls_host h a _) (hh _) (hm _) _) fun r => .bind (b := 0) (up (.bind (.each fun _ => onH (v ..)) fun _ =>
      .bind (b := 0) (.accepts one 55 _ _ _) fun _ => trivial)) fun _ => trivial) (le_of_eq (by ring)))))
theorem step : Step := fun _ _ h v _ _ _ hh hm E => within_lazy _ (calls_game h v hh hm E) le_rfl
theorem lead_of (h : Unnumbered.UnforgeableOpened) : Lead := fun G w fit c v W eS μ e δ a₁ a₂ a₃ a₄ 𝒜 m qh qm n hh hm =>
  (step G w c v 𝒜 qh qm hh hm _).mono (add_le_add (h G w fit c W eS μ e δ a₁ a₂ a₃ a₄ 𝒜 m qh qm n hh hm) le_rfl)
end Freshet.ReadsOn
