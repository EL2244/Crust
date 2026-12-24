import Rime.Estimates.Repair.Proof.Forgery.MoveCode
import Rime.Proof.Game.MoveTop
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Moves (named named_bounds named_sends serve_named serve_map map_then lazy_union)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} (h : Fin ρ.n)

theorem named_calls {I Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (back : (x : Q) → R' (e x) → R x)
    (f : α → β) {o : Q → Bool} {o' : Q' → Bool} (same : ∀ x, o' (e x) = o x) (A : I → Prog Q R α) (q : ℕ)
    (hq : ∀ i, Law.Calls o (A i) q) (i : I) : Law.Calls o' (named e back f A i) q := by
  have g (p : Prog Q R α) : ∀ n, Law.Calls o p n →
      Law.Calls o' (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)) n := by
    induction p with
    | ret x => exact fun _ _ => trivial
    | draw l k ih => exact fun n c y hy => ih y n (c y hy)
    | ask x k ih =>
      intro n c
      show (o' (e x)).toNat ≤ n ∧ ∀ r, Law.Calls _ _ (n - (o' (e x)).toNat)
      rw [same]; exact ⟨c.1, fun r => ih _ _ (c.2 _)⟩
  exact g _ _ (hq i)
def mvCall : O ⊕ Move ρ W → O ⊕ Move ρ (counting W h) := Sum.map id (moveMove h)
def backCall : (y : O ⊕ Move ρ W) → Upper ρ (counting W h) Rep (mvCall h y) → Upper ρ W Rep y
  | .inl _, r => r | .inr y, r => backReply h y r
theorem move_named (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Forgery (setting ρ W))) :
    move h A = named (mvCall h) (backCall h) (moveOut h) A := funext fun vk =>
  congrArg (fun g => moveOut h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem left_mv (y : O ⊕ Move ρ W) : (mvCall h y).isLeft = y.isLeft := by cases y <;> rfl
section
variable (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Forgery (setting ρ W)))
theorem move_bounds (v : Gains) (hv : v.Bounds Sum.isLeft A) : v.Bounds Sum.isLeft (move h A) :=
  move_named h A ▸ named_bounds _ _ _ (left_mv h) A v hv
theorem move_sends (N : ℕ) (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (move h A) N :=
  move_named h A ▸ named_sends _ _ _ (left_mv h) A N hN
theorem move_calls (q : ℕ) (hq : ∀ i, Law.Calls Sum.isLeft (A i) q) : ∀ i, Law.Calls Sum.isLeft (move h A i) q :=
  move_named h A ▸ named_calls _ _ _ (left_mv h) A q hq
end

theorem final_core (k : Counts) (least : Prop) (c : Win) (f : Forgery (setting ρ W)) (s : State ρ W) :
    final k least c f s = (fun b => decide (b ∧ Within k least s)) <$> core c f s := by
  unfold final core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => simp only [Option.elim_some, map_then, map_pure, and_assoc]
def run (d : ℕ) (Φ : Face (signer ρ W)) (c : Win) (A : Player Φ) : Prog Φ.Z Φ.V (Prop × State ρ W) :=
  play ((setup d).via Φ.text) (host d Φ) (fun f s => (·, s) <$> (core c f s).via Φ.text) A
theorem chance_run (Φ : Face (signer ρ W)) (k least c) (A : Player Φ) : chance Φ k least c A =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k least r.2)) <$> run k.devices Φ c A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, map_then, final_core, Hop.via_map, Functor.map_map]
abbrev twin (Φ : Face (signer ρ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ρ (counting W h))) → Prog Φ.Z Φ.V z.Ans) : Face (signer ρ (counting W h)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem run_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (d c) (A : Player Φ) :
    run d (twin h Φ sh t) c (move h A) = (fun r => (r.1, mvState h r.2)) <$> run d Φ c A := by
  have via_face {β : Type} (p : X (signer ρ W) β) : (p.via (ren h)).via t = p.via Φ.text :=
    (Model.Moves.via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (setup (W := counting W h) d).via t = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W) d).via Φ.text := by
    rw [a.1, Hop.via_map, via_face]
  have two (y s) : (fun r => (backCall h y r.1, r.2)) <$> host d (twin h Φ sh t) (mvCall h y) (mvState h s) =
      (fun r => (r.1, mvState h r.2)) <$> host d Φ y s := by
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (a.2.1 d y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (via_face _)
  rw [move_named]
  refine (congrArg (· >>= _) one).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (moveOut h) (mvState h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  show _ <$> (core c (moveOut h r.1) (mvState h r.2)).via t = _
  rw [a.2.2, via_face, Functor.map_map]
theorem chance_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (k c) (A : Player Φ) : chance (twin h Φ sh t) k False c (move h A) =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k False (mvState h r.2))) <$> run k.devices Φ c A) (fun _ => none) true).toReal := by
  rw [chance_run, run_over h Φ sh t hs ht a, Functor.map_map]

theorem under_mv (l : Log ρ W) (gid : Dig) : under (G := setting ρ (counting W h)) (mvLog h l) gid =
    (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote h y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem within_mv {k : Counts} {s : State ρ W} (c : Within k True s) :
    ∃ j ∈ univ \ W.C, Within k False (mvState j s) := by
  obtain ⟨a, ⟨j, hj, -, b⟩, ⟨c, d⟩, e⟩ := c
  refine ⟨j, by simpa using hj, by simpa [mvState] using a, ⟨j, hj, .inr rfl, ?_⟩, ⟨?_, fun gid => ?_⟩, e⟩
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

theorem least_of (hA : ∀ (ρ : Row) (W : World ρ.n) h, Agrees W h) : Least := fun ρ hρ W w A hw =>
  ⟨fun k c => by
    have e (h) : chance _ k False c (moved h A) = (lazy (both (code w)).ν ((fun r => decide (r.1 ∧
        Within k False (mvState h r.2))) <$> run k.devices _ c A) (fun _ => none) true).toReal :=
      chance_over h (both (code w)) (both (code (wire h w))).shown (both (code (wire h w))).text (face_shown h hρ hw)
        (face_text h) (hA ..) k c A
    simp only [e]
    rw [chance_run]
    exact lazy_union _ _ _ (fun r : Prop × State ρ W => r.1 ∧ Within k True r.2) _
      (fun h r => r.1 ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w hw, move_bounds h A, move_sends h A, move_calls h A⟩⟩
end Rime.Estimates.Repair.Model.Shift
