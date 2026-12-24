import RimeCapped.Keygen.Join.Search
import RimeEarned.Keygen.Proof.Sim
import Common.Hops.Proof.Table
/-! # The game after key generation is bounded by the game with an ideal key -/
noncomputable section
namespace RimeEarned.Keys
open Classical Function Common Common.Hop Finset RimeCapped RimeCapped.Keygen Shared.Games
open scoped ENNReal
variable {ρ : Row} {pr : Price} {cp : ℕ} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T}
namespace Layer

/-- Where each oracle of the game after key generation lies among the layer's oracles and those below. -/
def spot (i : Fin ρ.T) : (z : Dealt.Ora (form pr S W D)) → (c : _) × (Both pr S W D c → z.Ans)
  | .s c => ⟨.inr (.inr (.inl c)), id⟩ | .f y => ⟨.inr (.inl y), id⟩
  | .own j (.token x) => if j = i then ⟨.inr (.inr (.inr x)), id⟩ else ⟨.inl (.own j (.token x)), id⟩
  | z => ⟨.inl z, id⟩
def back (i : Fin ρ.T) : Dealt.Ora (form pr S W D) ⊕ Bytes ⊕ Cell ρ ⊕ Common.Dig → Dealt.Ora (form pr S W D)
  | .inl z => z | .inr (.inl y) => .f y | .inr (.inr (.inl c)) => .s c | .inr (.inr (.inr x)) => .own i (.token x)
def moved (i : Fin ρ.T) (z : Dealt.Ora (form pr S W D)) : Prog _ (Both pr S W D) z.Ans := (spot i z).2 <$> call (spot i z).1
theorem spot_cases {P : Dealt.Ora (form pr S W D) → Prop} (a : ∀ c, P (.s c)) (b : ∀ y, P (.f y)) (c : ∀ j x, P (.own j (.token x)))
    (d : ∀ z, spot i z = ⟨.inl z, id⟩ → (∀ g, inner g i z = g (.inl z)) → P z) (z) : P z := by
  rcases z with _ | _ | ⟨j, u⟩ | _
  exacts [a _, b _, by cases u <;> first | exact c .. | exact d _ rfl fun _ => rfl, d _ rfl fun _ => rfl]
theorem moved_keeps (p : Prog _ Dealt.Ora.Ans Bool) :
    lazy (laws Dealt.Ora.law (Keygen.Seat.law D)) (p.via (moved (pr := pr) (S := S) (W := W) i)) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none := by
  refine Moment.tables.1 _ _ _ _ _ _ _ (fun z => (spot i z).1) (fun z => (spot i z).2) p (LeftInverse.injective (g := back i) fun z => ?_) fun z => ?_
  · induction z using spot_cases (i := i) with
    | c j x => simp only [spot]; split_ifs with h; exacts [h ▸ rfl, rfl]
    | d z h => rw [h]; rfl
    | _ => rfl
  · have key (y : (c : _) × (Both pr S W D c → z.Ans)) (h : spot i z = y) (h' : (laws Dealt.Ora.law (Keygen.Seat.law D) y.1).map y.2 = z.law) :
        (laws Dealt.Ora.law (Keygen.Seat.law D) (spot i z).1).map (spot i z).2 = z.law := h ▸ h'
    induction z using spot_cases (i := i) with
    | c j x => by_cases h : j = i; exacts [key _ (if_pos h) (PMF.map_id _), key _ (if_neg h) (PMF.map_id _)]
    | d z h => exact key _ h (PMF.map_id _)
    | _ => exact PMF.map_id _
theorem fixed_moved {α : Type} (g : (z : _) → Both pr S W D z) (p : Prog _ Dealt.Ora.Ans α) : fixed g (p.via (moved i)) = fixed (inner g i) p := by
  rw [Mix.fixed_via g (r := moved i) fun _ _ => trivial]
  congr 1; funext z
  show (spot i z).2 (g (spot i z).1) = _
  have key (y : (c : _) × (Both pr S W D c → z.Ans)) (h : spot i z = y) : (spot i z).2 (g (spot i z).1) = y.2 (g y.1) := h ▸ rfl
  induction z using spot_cases (i := i) with
  | c j x => by_cases h : j = i; exacts [(key _ (if_pos h)).trans (if_pos h).symm, (key _ (if_neg h)).trans (if_neg h).symm]
  | d z h h' => exact (key _ h).trans (h' g).symm
  | _ => rfl

def close (cp : ℕ) (w : RimeCapped.Win) (i : Fin ρ.T) (o : Dealt.Output) (s : Dealt.State (form pr S W D)) : Prog _ (Dealt.Ora.Ans (T := form pr S W D)) Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict (form pr S W D) (wonAt pr S W D cp w i) (fun y => call (Dealt.Ora.f y)) g.pk s.records o.1 o.2.1 o.2.2
def fresh (a : Rho × Mat) (ks : Fin ρ.T → Key) : Dealt.State (form pr S W D) :=
  ⟨a.1, a.2, ks, none, none, fun _ => none, false, none, fun _ => (form pr S W D).empty⟩
theorem pure_le {a b : Bool} (h : a → b) : PMF.pure a true ≤ PMF.pure b true := by cases a <;> simp_all
theorem close_le (g : (z : _) → Both pr S W D z) (w o d t) (r : Rel i d t) : fixed (inner g i) (close cp w i o d) true ≤
    fixed (fun z => g (.inr z)) (Seat.last D cp w (format o.1 o.2.1, (Strong.sigDecode o.2.2).getD ⟨[], 0, fun _ => false⟩) t.2) true := by
  obtain ⟨tr, x, sh, rc, rfl, -, f⟩ := r
  unfold close
  split_ifs
  · simp [fixed_pure]
  rcases n : d.group with _ | y
  · simp [fixed_pure]
  obtain ⟨a₁, a₂, a₃, -⟩ := f.group y n
  simp only [Option.elim_some, verdict, pointOf, Seat.last, seat, reduceCtorEq, if_false, Seat.ends, a₃, Option.map_some]
  rcases Strong.sigDecode o.2.2 with _ | s
  · simp [fixed_pure]
  rw [fixed_eval _ (by exact fun _ _ _ _ _ _ _ => trivial), fixed_eval _ (by exact fun _ _ _ _ _ _ _ => trivial)]
  have k : PK.of (d.rho, d.A) (∑ C, y.img C) = y.pk := by rw [← a₁, ← a₂]; rfl
  have v (m) : eval (inner g i) (verify (fun y => call (Dealt.Ora.f y)) y.pk m s) = eval (fun z => g (.inr z)) (verify (Code.hash D) y.pk m s) := rfl
  have r (m) : eval (inner g i) (recompute (fun y => call (Dealt.Ora.f y)) y.pk m s) = eval (fun z => g (.inr z)) (recompute (Code.hash D) y.pk m s) := rfl
  simp only [Option.elim_some, Option.getD_some, forged, eval_bind, eval_map, eval_pure, k, v, r]
  refine pure_le fun a => decide_eq_true ?_
  obtain ⟨-, z, c, e⟩ := of_decide_eq_true a
  split_ifs at c with u
  · cases c; exact ⟨e.1, u, e.2⟩
  · cases c
theorem first_le (h : Premises S W D) (g : (z : _) → Both pr S W D z) (a ks) (c : Dealt.Call (form pr S W D)) (F F' : c.Reply × _ → ℝ≥0∞)
    (t₀ : Option (Pair × List ρ.Samples) → State pr S W D × Seat.Chair ρ)
    (ht : t₀ = fun r => ((fresh a ks, .ofNat _ (((r.map (·.2)).getD []).length - 1), (r.map (·.2)).getD []), Seat.start a r))
    (p : ∀ r, F (r, fresh a ks) ≤ avg (D.search 64) fun y => F' (r, t₀ y)) (z : ∀ r s', Bad s' → F (r, s') = 0)
    (le : ∀ r s' t', Rel i s' t' → F (r, s') ≤ F' (r, t')) : avg (fixed (inner g i) (Dealt.answer (rest S W i) c (fresh a ks))) F ≤
      avg (D.search 64) fun y => avg (ran g i (host pr S W D i c (t₀ y).1) (t₀ y).2) fun r => F' (r.1.1, r.1.2, r.2) := by
  have quiet {r} (e : fixed (inner g i) (Dealt.answer (rest S W i) c (fresh a ks)) = .pure (r, fresh a ks))
      (e' : ∀ y, ran g i (host pr S W D i c (t₀ y).1) (t₀ y).2 = .pure ((r, (t₀ y).1), (t₀ y).2)) :
      avg (fixed (inner g i) (Dealt.answer (rest S W i) c (fresh a ks))) F ≤
        avg (D.search 64) fun y => avg (ran g i (host pr S W D i c (t₀ y).1) (t₀ y).2) fun r => F' (r.1.1, r.1.2, r.2) := by
    simp only [e, e', avg_pure]; exact p r
  subst ht
  cases c with
  | tries =>
    simp only [Dealt.answer, fresh, if_true, fixed_map, avg_map, pieceLaw_eq h]
    rw [show ∀ q : PMF _, fixed (inner g i) (sample q) = q from PMF.bind_pure, avg_map]
    refine avg_le_avg fun y _ => ?_
    rcases y with _ | ⟨x, l⟩
    · exact (z _ _ (.inr ⟨rfl, rfl, rfl⟩)).trans_le zero_le
    · refine (le _ _ _ ⟨_, x, none, (form pr S W D).empty, rfl, by simp, rfl, by simp, by simp, by simp⟩).trans (le_of_eq ?_)
      simp only [host, if_true, ran_pure, avg_pure, copy, update_eq_self]; rfl
  | load j E k =>
    refine quiet (r := false) rfl fun y => ?_
    simp only [host]; split_ifs with b c; exacts [(nomatch c.1), rfl, rfl]
  | request j m =>
    refine quiet (r := none) rfl fun y => ?_
    simp only [host]; split_ifs with b c; exacts [(nomatch c), rfl, rfl]
  | deal y => exact quiet (r := none) rfl fun _ => by simp only [host]; rw [if_neg fun c => nomatch c.1]; rfl
  | name gid vs => exact quiet rfl fun _ => rfl
  | s c => exact quiet rfl fun _ => rfl
  | f y => exact quiet rfl fun _ => rfl
end Layer

open Layer in
theorem dealt_le (h : Premises S W D) (hi : i ∉ W.C) (w) (B) :
    (dealtGame (form pr S W D) (wonAt pr S W D cp w i) (rest S W i)).chance B ≤ RimeEarned.chance pr D i cp w ((toIdeal pr S W D i).run B) := by
  have := h.coins
  have : ∀ z, Countable (Both pr S W D z) := by
    rintro ((c | _ | ⟨_, u⟩ | ⟨_, _, u⟩) | _ | c | _) <;> first | infer_instance | (cases c <;> infer_instance) | (cases u <;> infer_instance)
  refine le_trans ?_ (Seat.on_le pr D i cp w _)
  have e : dealtGame (form pr S W D) (wonAt pr S W D cp w i) (rest S W i) = Game.on Dealt.Ora.law (V := Dealt.Ora.Ans) (.draw (unif Key) fun rho =>
      .draw (unif Mat) fun A => .draw (unif (Fin ρ.T → Key)) fun ks => .ret ((rho, A, fun j => (W.identity.gen (ks j)).1), fresh (rho, A) ks))
      (Dealt.answer (rest S W i)) (close cp w i) := rfl
  rw [e, ← on_via (moved i) moved_keeps, comp_on]
  refine Mix.on_le_fixed _ B fun g => ?_
  simp only [fixed_moved]
  let t₀ (a : Rho × Mat) (ks : Fin ρ.T → Key) (r : Option (Pair × List ρ.Samples)) : Layer.State pr S W D × Seat.Chair ρ :=
    ((fresh a ks, .ofNat _ (((r.map (·.2)).getD []).length - 1), (r.map (·.2)).getD []), Seat.start a r)
  refine le_trans (b := avg (unif (Rho × Mat)) fun a => avg (unif (Fin ρ.T → Key)) fun ks => avg (D.search 64) fun r =>
    val (fun x s => fixed g (Law.nest (toIdeal pr S W D i).host (beneath pr S W D i) x s)) (fun a s => fixed g (((toIdeal pr S W D i).last a s.1).serve
      (beneath pr S W D i) s.2 >>= fun r => second (Seat.last D cp w r.1 r.2)) true) (B (a.1, a.2, fun j => (W.identity.gen (ks j)).1)) (t₀ a ks r)) ?_ ?_
  · simp only [fixed, avg_bind, avg_pure, unif_prod, avg_map]
    refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun ks _ => ?_
    refine Mix.val_le_mix _ _ _ Bad (Rel i) (bad_stays _) (fun o d b => ?_) (fun o => by simp [close, fresh, fixed_pure]) (fun o d t r => ?_)
      (fun x d t F F' r z le => ?_) (fun x F F' p z le => ?_) _
    · rcases b with b | ⟨-, -, b⟩ <;> simp [close, b, fixed_pure]
    · exact (close_le g w o d t r).trans_eq (congrArg (· true) (Mix.fixed_via g (r := fun z => call (Sum.inr z)) (fun _ _ => trivial) _).symm)
    · obtain ⟨tr, y, sh, rc, rfl, e, f⟩ := r
      exact (sim (rc := rc) e f hi x F F' z le).trans_eq (by unfold Law.nest; erw [fixed_map, avg_map]; rfl)
    · refine (first_le h g _ ks x F F' _ rfl p z le).trans_eq (congrArg _ (funext fun y => ?_))
      unfold Law.nest; erw [fixed_map, avg_map]; rfl
  · refine le_trans (avg_le_avg fun a _ => (Key.avg_comm ..).le) (le_of_eq ?_)
    refine Eq.trans (congrArg _ (funext fun a => ?_)) (avg_bind ..).symm
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (avg_bind ..).symm
    refine Eq.trans (congrArg _ (funext fun ks => ?_)) (avg_bind ..).symm
    refine Eq.symm ((congrArg₂ avg (show _ = PMF.pure (_, t₀ a ks r) from rfl) rfl).trans (avg_pure ..))
end RimeEarned.Keys
