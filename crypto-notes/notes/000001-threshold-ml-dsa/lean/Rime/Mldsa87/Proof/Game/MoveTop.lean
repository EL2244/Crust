import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.Game.MoveCode
import Rime.Mldsa87.Proof.Game.MovePass
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

section
variable {Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem serve_named {e : Q → Q'} {back : (x : Q) → R' (e x) → R x} (f : α → β) (φ : σ → τ)
    {H : (x : Q) → σ → Prog Z V (R x × σ)} {H' : (x : Q') → τ → Prog Z V (R' x × τ)}
    (same : ∀ x s, (fun r => (back x r.1, r.2)) <$> H' (e x) (φ s) = (fun r => (r.1, φ r.2)) <$> H x s) (p : Prog Q R α) (s : σ) :
    (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)).serve H' (φ s) = (fun r => (f r.1, φ r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    let K (r : R x × τ) := (f <$> (k r.1).via fun x => .ask (e x) fun r => .ret (back x r)).serve H' r.2
    have a : ((fun r => (back x r.1, r.2)) <$> H' (e x) (φ s)) >>= K = H' (e x) (φ s) >>= fun r => K (back x r.1, r.2) :=
      bind_map_left ..
    refine a.symm.trans ?_
    rw [same, bind_map_left]
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (_root_.map_bind _ (H x s) _).symm
theorem serve_map (f : α → β) (H : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve H s = (fun r => (f r.1, r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (_root_.map_bind _ (H x s) _).symm
theorem map_then (f : α → β) (p : Prog Q R σ) (g : σ → Prog Q R α) : f <$> (p >>= g) = p >>= fun a => f <$> g a :=
  Law.bind_assoc ..
theorem lazy_test (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) [DecidablePred E] :
    lazy ν ((fun b => decide (E b)) <$> q) T true = avg (lazyT ν q T) fun r => if E r.1 then 1 else 0 := by
  refine (congrArg (· true) (lazy_bind q _ T)).trans ((bind_true _ _).trans (congrArg _ (funext fun r => ?_)))
  show PMF.pure (decide (E r.1)) true = _
  by_cases e : E r.1 <;> simp [e]
theorem lazy_union {ι : Type} (ν : (z : Z) → PMF (V z)) (q : Prog Z V β) (T : Tab V) (E : β → Prop) (l : Finset ι)
    (F : ι → β → Prop) [DecidablePred E] [∀ i, DecidablePred (F i)] (c : ∀ b, E b → ∃ i ∈ l, F i b) :
    (lazy ν ((fun b => decide (E b)) <$> q) T true).toReal ≤
      ∑ i ∈ l, (lazy ν ((fun b => decide (F i b)) <$> q) T true).toReal := by
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => PMF.apply_ne_top _ _) ?_
  simp only [lazy_test]
  refine (avg_le_avg (F' := fun r => ∑ i ∈ l, if F i r.1 then 1 else 0) fun r _ => ?_).trans (le_of_eq ?_)
  · split
    · obtain ⟨i, hi, e⟩ := c _ ‹_›
      exact le_of_eq_of_le (if_pos e).symm
        (single_le_sum (f := fun i => if F i r.1 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi)
    · exact zero_le
  · unfold avg
    simp only [mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
end

theorem final_core (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (s : State ρ W) :
    final k least weak (f, 0) s = (fun b => decide (b ∧ Within k least s)) <$> core weak f s := by
  unfold final core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => simp only [Option.elim_some, map_then, map_pure, and_assoc, Nat.zero_le, and_true]
def run (x : Tests) (Φ : Face (signer ρ W)) (weak : Bool) (A : Player Φ (Output ρ W)) : Prog Φ.Z Φ.V (Prop × State ρ W) :=
  play (setup.via Φ.text) (host x Φ) (fun f s => (·, s) <$> (core weak f s).via Φ.text) A
theorem chance_run (x : Tests) (Φ : Face (signer ρ W)) (k least weak) (A : Player Φ (Output ρ W)) : chance x Φ k least weak A =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k least r.2)) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, serve_map, map_then, bind_map_left, final_core, Hop.via_map, Functor.map_map]
abbrev twin (Φ : Face (signer ρ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ρ (counting W h))) → Prog Φ.Z Φ.V z.Ans) : Face (signer ρ (counting W h)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem run_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (x weak) (A : Player Φ (Output ρ W)) :
    run x (twin h Φ sh t) weak (move h A) = (fun r => (r.1, mvState h r.2)) <$> run x Φ weak A := by
  have via_face {β : Type} (p : X (signer ρ W) β) : (p.via (ren h)).via t = p.via Φ.text :=
    (via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (setup (W := counting W h)).via t = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via Φ.text := by
    rw [a.1, Hop.via_map, via_face]
  have two (y s) : (fun r => (backCall h y r.1, r.2)) <$> host x (twin h Φ sh t) (mvCall h y) (mvState h s) =
      (fun r => (r.1, mvState h r.2)) <$> host x Φ y s := by
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (a.2.1 x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (via_face _)
  rw [move_named]
  refine (congrArg (· >>= _) one).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut h) (mvState h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  show _ <$> (core weak (mvOut h r.1) (mvState h r.2)).via t = _
  rw [a.2.2, via_face, Functor.map_map]
theorem chance_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (x k weak) (A : Player Φ (Output ρ W)) : chance x (twin h Φ sh t) k False weak (move h A) =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k False (mvState h r.2))) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  rw [chance_run, run_over h Φ sh t hs ht a, Functor.map_map]

theorem under_mv (l : Log ρ W) (gid : Dig) : under (G := setting ρ (counting W h)) (mvLog h l) gid =
    (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem within_mv {k : Counts} {s : State ρ W} (c : Within k True s) :
    ∃ j ∈ univ \ W.C, Within k False (mvState j s) := by
  obtain ⟨a, ⟨j, hj, -, b⟩, c, d⟩ := c
  refine ⟨j, by simpa using hj, by simpa [mvState] using a, ⟨j, hj, .inr rfl, ?_⟩, ?_, fun gid => ?_⟩
  · simpa only [mvState, List.countP_map, Function.comp_def] using b
  · refine le_of_eq_of_le ?_ c
    simp only [mvState, mvLog, List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, _, n⟩ => by cases n <;> rfl)
  · show (under (G := setting ρ (counting W j)) (mvLog j s.log) gid).countP _ ≤ _ ∧
      #(sessionIds (under (G := setting ρ (counting W j)) (mvLog j s.log) gid)) ≤ _
    rw [under_mv]
    refine ⟨le_of_eq_of_le ?_ (d gid).1, le_of_eq_of_le (congrArg _ ?_) (d gid).2⟩
    · rw [List.countP_map]
      exact congrArg (List.countP · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
    · unfold sessionIds
      rw [List.filterMap_map]
      exact congrArg (fun g => (List.filterMap g _).toFinset) (funext fun ⟨_, n⟩ => by cases n <;> rfl)

theorem least_of (hA : ∀ (ρ : Row) (W : World ρ.n) h, Agrees W h) : Least := fun ρ hρ W w whole A hw =>
  ⟨fun x k weak => by
    have e (h) : chance x _ k False weak (moved h A) = (lazy (both (code w) whole).ν ((fun r => decide (r.1 ∧
        Within k False (mvState h r.2))) <$> run x _ weak A) (fun _ => none) true).toReal :=
      chance_over h (both (code w) whole) (both (code (wire h w)) whole).shown (both (code (wire h w)) whole).text
        (face_shown h hρ hw whole) (face_text h whole) (hA ..) x k weak A
    simp only [e]
    rw [chance_run]
    exact lazy_union _ _ _ (fun r : Prop × State ρ W => r.1 ∧ Within k True r.2) _
      (fun h r => r.1 ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w hw, move_bounds h A, move_sends h A⟩⟩
end Rime.Mldsa87.MaskedForm.Model.Moves
