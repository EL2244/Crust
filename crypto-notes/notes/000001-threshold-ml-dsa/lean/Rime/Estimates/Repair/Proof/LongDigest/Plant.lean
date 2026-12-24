import Rime.Estimates.Repair.Proof.LongDigest.Frame
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Win) (B : Caller T) (f : (z : Masks G) → z.Ans)
  {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
def played (R : Option (Tossed G) → (z : Low₀ T) → Prog Z V (Below T z)) (s : Box' T) : Prog Z V Bool :=
  (B ()).serve (fun x s => (answer C' ld 10 x s).via (R s.toss)) s >>= fun r => (ending c r.1 r.2).via (R r.2.toss)
theorem played_via (R : Option (Tossed G) → (z : Low₀ T) → Prog Z V (Below T z)) (r : (z : Z) → Prog Z' V' (V z)) (s : Box' T) :
    (played C' ld c B R s).via r = played C' ld c B (fun t z => (R t z).via r) s := by
  simp only [played, Common.via_bind, Hop.via_serve, via_via]
theorem run_via (r : (z : Low₀ T) → Prog Z V (Below T z)) (s : Box' T) :
    (run C' ld c B 10 s).via r = played C' ld c B (fun _ => r) s := by
  simp only [run, played, Common.via_bind, Hop.via_serve]
theorem played_congr {R R' : Option (Tossed G) → (z : Low₀ T) → Prog Z V (Below T z)} (e : ∀ t z, ok t z → R t z = R' t z) (s : Box' T) :
    played C' ld c B R s = played C' ld c B R' s := by
  unfold played; congr 2
  · funext x s; exact via_congr (answer_ok C' ld s x).1 (e _)
  · funext r; exact via_congr (uses_mono (ending_quiet c r.2 r.1) (ok_quiet _)) (e _)
abbrev Marked (T : Signer G) := Tagged (Below T) (Tossed G) (Place G) (Key × Dig)
def mark (t : Option (Tossed G)) : (z : Low₀ T) → Prog _ (Marked T) (Below T z)
  | .inl (.h (.coin p j k)) => if Honest j then call (Sum.inl (Sum.inl (Ora.h (.coin p j k)))) else pure (formOf f (p, j, k))
  | .inr (.rho V k) => match t with | some d => call (Sum.inr (d, V, k)) | none => call (Sum.inl (Sum.inr (Cell.rho V k)))
  | z => call (Sum.inl z)
def still : Low₀ T → Prop | .inl (.a _) | .inl (.h (.coin ..)) | .inl (.h (.rho ..)) | .inr (.rho ..) => False | _ => True
theorem cases_still {P : Low₀ T → Prop} (a : ∀ r, P (.inl (.a r))) (b : ∀ p j k, P (.inl (.h (.coin p j k))))
    (d : ∀ V k, P (.inl (.h (.rho V k)))) (e : ∀ V k, P (.inr (.rho V k))) (o : ∀ z, still z → P z) (z : Low₀ T) : P z := by
  rcases z with (x | _ | _ | _) | x
  · cases x <;> first | exact b .. | exact d .. | exact o _ trivial
  · exact a _
  · exact o _ trivial
  · exact o _ trivial
  · cases x <;> first | exact e .. | exact o _ trivial
def aloof : (z : Low₀ T) → (z' : Low₀ T ⊕ Place G) × (Two (Below T) (fun _ => Key × Dig) z' → Below T z)
  | .inr (.rho V k) => ⟨.inr (V, k), id⟩ | z => ⟨.inl z, id⟩
def home : (z : Low₀ T ⊕ Place G) → (z' : (Bool × Place G) ⊕ Low₀ T) × (Far T z' → Two (Below T) (fun _ => Key × Dig) z)
  | .inl (.inl (.h (.rho V k))) => ⟨.inl (false, V, k), id⟩ | .inl z => ⟨.inr z, id⟩ | .inr a => ⟨.inl (true, a), id⟩
theorem still_eq {z : Low₀ T} (h : still z) : (∀ t, mark f t z = call (Sum.inl z)) ∧ held f z = call z ∧ aloof z = ⟨.inl z, id⟩ ∧
    home (.inl z) = ⟨.inr z, id⟩ ∧ (∀ y t, route f y t z = call (Sum.inr z)) ∧ ∀ r, Sum.inl (Ora.a r) ≠ z := by
  rcases z with (x | _ | _ | _) | x <;> (try cases x) <;>
    first | exact h.elim | exact ⟨fun _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, nofun⟩
theorem keeps_aloof (tl : Tools) : Keeps (low T) (laws (low T) fun _ => unif (Key × Dig)) fun z => (aloof z).2 <$> call (aloof z).1 := by
  let back : Low₀ T ⊕ Place G → Low₀ T := fun | .inl z => z | .inr a => .inr (.rho a.1 a.2)
  refine keeps_of tl aloof (LeftInverse.injective (g := back) fun z => ?_) fun z => ?_
  · unfold aloof; split <;> rfl
  · induction z using cases_still with
    | o z n => rw [(still_eq (fun m => m.law.support_nonempty.some) n).2.2.1]; exact PMF.map_id _
    | _ => exact PMF.map_id _
theorem keeps_home (tl : Tools) : Keeps (laws (low T) fun _ => unif (Key × Dig)) (far T) fun z => (home z).2 <$> call (home z).1 := by
  let back : (Bool × Place G) ⊕ Low₀ T → Low₀ T ⊕ Place G := fun
    | .inl (false, a) => .inl (.inl (.h (.rho a.1 a.2))) | .inl (true, a) => .inr a | .inr z => .inl z
  refine keeps_of tl home (LeftInverse.injective (g := back) fun z => ?_) fun z => ?_
  · unfold home; split <;> rfl
  · rcases z with z | z
    · induction z using cases_still with
      | o z n => rw [(still_eq (fun m => m.law.support_nonempty.some) n).2.2.2.1]; exact PMF.map_id _
      | _ => exact PMF.map_id _
    · exact PMF.map_id _
theorem mark_at (t : Option (Tossed G)) (z : Low₀ T) : Uses (At t) (mark f t z) := by
  induction z using cases_still with
  | b => simp only [mark]; split; exacts [uses_call trivial, trivial]
  | e => cases t; exacts [uses_call trivial, uses_call rfl]
  | o z h => rw [(still_eq f h).1]; exact uses_call trivial
  | _ => exact uses_call trivial
theorem marked_steady (s : Box' T) : Steady (played C' ld c B (mark f) s) none :=
  steady_play Box'.toss (fun _ => True) (fun _ _ => uses_via (uses_true _) fun z _ => mark_at f _ z)
    (fun x s => leaves_via _ (by simpa only [true_and, forall_const] using (answer_ok C' ld s x).2))
    (fun _ _ => uses_via (uses_true _) fun z _ => mark_at f _ z) _ _ _ trivial (by simp)
theorem mark_erase (t : Option (Tossed G)) (z : Low₀ T) (h : ok t z) :
    (held f z).via (fun z => (aloof z).2 <$> call (aloof z).1) = (mark f t z).via erase := by
  induction z using cases_still with
  | b => simp only [mark, held]; split <;> rfl
  | e => cases t; exacts [(Bool.false_ne_true h).elim, rfl]
  | o z n => rw [(still_eq f n).1, (still_eq f n).2.1, via_call, (still_eq f n).2.2.1]; rfl
  | _ => rfl
theorem mark_route (y : Key × Dig × Mat) (t : Option (Tossed G)) (z : Low₀ T) (h : ok t z) :
    (((mark f t z).via (sown (listed f) (y.1, y.2.1))).via
      (put (V := Two (Below T) fun _ : Place G => Key × Dig) (.inl (.inl (.a y.1))) y.2.2)).via
      (fun z => (home z).2 <$> call (home z).1) = route f y t z := by
  have p {z : Low₀ T ⊕ Place G} (n : .inl (.inl (.a y.1)) ≠ z) :
      put (V := Two (Below T) fun _ : Place G => Key × Dig) (.inl (.inl (.a y.1))) y.2.2 z = call z := dif_neg n
  induction z using cases_still with
  | a r =>
    simp only [mark, route, sown, via_call]; split
    · subst_vars; rw [put, dif_pos rfl]; rfl
    · rw [p (by simpa using Ne.symm ‹_›)]; rfl
  | b =>
    simp only [mark, route]; split
    · simp only [sown, via_call]; rw [p (by simp)]; rfl
    · rfl
  | d => simp only [mark, sown, via_call]; rw [p (by simp)]; rfl
  | e V k =>
    rcases t with _ | d
    · exact (Bool.false_ne_true h).elim
    simp only [mark, route, sown, via_call, Option.map_some, Option.some.injEq, @eq_comm _ (listed f d)]; split
    · rfl
    · rw [via_call, p (by simp)]; rfl
  | o z n =>
    obtain ⟨a, -, -, b, d, e⟩ := still_eq f n
    simp only [a, d, sown, via_call]; rw [p (by simpa using e y.1), via_call, b]; rfl
theorem plant (tl : Tools) (s : Box' T) : pr (low T) ((run C' ld c B 10 s).via (held f)) =
    avg (unif (Key × Dig × Mat)) fun y => pr (far T) (routed C' ld c B f y s) := by
  rw [← keeps_aloof tl, run_via, played_via, played_congr C' ld c B (mark_erase f), ← played_via,
    pr_sown tl _ _ (listed f) (marked_steady C' ld c B f s), avg_prod, avg_prod]
  refine congrArg _ (funext fun rho => ?_)
  rw [avg_prod]
  refine congrArg _ (funext fun sid => (pr_put _ (.inl (.inl (.a rho))) _).trans (congrArg _ (funext fun A => ?_)))
  rw [← keeps_home tl, played_via, played_via, played_via]
  exact congrArg _ (played_congr C' ld c B (mark_route f (rho, sid, A)) s)
end Rime.Estimates.Repair.Still.Keygen.Cd
