import Graupel.Proof.Strong.MirLog
import Graupel.Proof.Strong.Release.Plan
import Graupel.Proof.OneMore.UpSplit
import Graupel.Proof.Strong.UpCount
import Graupel.Proof.Strong.UpSplit
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: the picked points at a fixed table, and the calls that read them -/
noncomputable section
namespace Graupel.Release.Marks.Up
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.OneMore.Up
open Graupel.Marked.Up (take_head48 steps isStep calls_mapM')
open Graupel.Mirror (openVal pickVal yields_open requestOf_eq)
open Graupel.OneMore (unpack)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {δ X : Type} (g : (z : Oracle) → z.Ans)

def pointVal (A : Mat) (μ : Bytes) (S : Finset Party) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Option Bytes := (openVal S (fun j o => g (.wCommit rid a j o)) (x a).2 (o a)).bind fun streams =>
  let y := rankedPoints A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)
  (firstGood fun j => sampleInBall (g (.H (take 48 (g (.H (y j))))))).map y
variable (w : Log (scheme F T N)) (msg : Bytes) (P : Party → Request types → (Attempt → ByParty Opener) → Attempt → Prop)
def eventPoints (μ : Bytes) : Event (scheme F T N) → List Bytes
  | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim [] fun (r, rid) =>
      (bodiesOf F T N w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if P c r o a then pointVal g w.pub.A μ r.signers rid x o a else none
  | _ => []
def pointsVal : List Bytes := (w.events.map (eventPoints F T N g w P (muOf (fun y => g (.H y)) w.pub.pk msg))).flatten
section
variable {g} {ev : Code E δ → X} (u : ∀ z, Yields ev (oracle z) (g z))
include u
theorem yields_point (A μ S rid x o a) : Yields ev (pointOf A μ S rid x o a) (pointVal g A μ S rid x o a) := by
  refine (yields_open u S rid a _ _).bind ?_
  unfold pointVal
  cases openVal S (fun j o => g (.wCommit rid a j o)) (x a).2 (o a)
  · exact .pure _
  · next s =>
    let y := rankedPoints A μ ((x a).1 - ∑ j ∈ S, (s j).getD 0)
    exact (Yields.each fun j => u (.H (y j))).bind ((Yields.each fun j =>
      (u (.H (take 48 (g (.H (y j)))))).map sampleInBall).bind (.pure _))
theorem yields_points : Yields ev (points F T N w msg P) (pointsVal F T N g w msg P) := by
  refine (Sign.yields_digest (v := fun y => g (.H y)) (fun y => u (.H y)) _ _).bind (Yields.map _ (yields_mapM (fun e => ?_) _))
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  cases requestOf F T N w c run with
  | none => exact .pure _
  | some q =>
    obtain ⟨r, rid⟩ := q
    dsimp only [Option.elim]
    cases bodiesOf F T N w c rid with
    | none => exact .pure _
    | some x => exact (Yields.each fun a => by split_ifs; exacts [yields_point u _ _ _ _ _ _ _, .pure _]).map _
end
theorem fixed_points : fixed g ((points F T N w msg P).via (primitives F fun _ => 0)) = .pure (pointsVal F T N g w msg P) := by
  have := yields_points F T N w msg P (ev := fun p : Code E (List Bytes) => fixed g (p.via (primitives F fun _ => 0))) (g := g)
    (fun _ _ => rfl) pure
  rwa [bind_pure] at this
theorem point_of_pick {A μ S rid x o a p} (h : pickVal g A μ S rid x o a = some (some p)) :
    ∃ z, pointVal g A μ S rid x o a = some z ∧ take 48 (g (.H z)) = List.ofFn p.1 := by
  obtain ⟨streams, e, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨j, e', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, by rw [pointVal, e]; exact congrArg (Option.map _) e', take_head48 _⟩
variable {F T N g w msg P} in
theorem mem_points (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') {i run r rid I o v b a z}
    (began : w.Started i run (.sign r)) (aux : r.aux = .inr (rid, I))
    (second : Event.step (S := scheme F T N) i run (.inr (Input.openers o)) (Output.valueShares v) [] ∈ w.events)
    (bodies : bodiesOf F T N w i rid = some b) (p : P i r o a)
    (e : pointVal g w.pub.A (muOf (fun y => g (.H y)) w.pub.pk msg) r.signers rid b o a = some z) : z ∈ pointsVal F T N g w msg P := by
  obtain ⟨_, _, began⟩ := began
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
  simp only [eventPoints, requestOf_eq once began aux, bodies, Option.elim]
  exact List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos p).trans e⟩

def spot (pk : PK) (m : Bytes) (s : Sig) : Bytes := muOf (fun y => g (.H y)) pk m ++ w1Encode (highOf (fun y => g (.H y)) pk s)
theorem fixed_spots (pk m) (L : List Sig) : fixed g (L.mapM fun s => (fun r => r.1 ++ w1Encode r.2.1) <$>
    recompute OneMore.Up.ask pk m s) = .pure (L.map (spot g pk m)) :=
  (yields_mapM (fun s => (yields_recompute (v := fun y => g (.H y)) (fun _ _ => rfl) pk m s).map _) L).fixed
/-- The points that the least honest signers of released attempts picked. -/
def pickedVal (l : List Mark) (h : Threshold.Holding types) : List Bytes := pointsVal F T N g w msg fun c r o a =>
  r.share = h ∧ r.msg = msg ∧ ReleasedOn F T N l w r o a ∧ IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c
theorem fixed_picked (l h) : fixed g (picked F T N l w h msg) = .pure (pickedVal F T N g w msg l h) := fixed_points ..
/-- What the goal beyondGoal means at the table g. -/
def Beyond (l : List Mark) (f : Forgery types) : Prop := (model F T N).Protects w true f.origin ∧
  ((∃ e ∈ unpack f.sig.ct, muOf (fun y => g (.H y)) w.pub.pk f.msg ++ w1Encode e.1 ∉ pickedVal F T N g w f.msg l f.origin) ∨
    released F T N l w f.origin f.msg < (unpack f.sig.ct).length)
theorem fixed_beyond (l f) (c : Config (scheme F T N)) : fixed g (beyondGoal F T N l f c) = .pure (Beyond F T N g c.log l f) :=
  (Sign.yields_digest (ev := fixed g) (v := fun y => g (.H y)) (fun _ _ => rfl) _ _ _).trans
    ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_picked ..)).trans (PMF.pure_bind ..)))

/-! ## Counts -/
theorem calls_points {c : Call E → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.oracle (.wCommit rid a i o))).toNat ≤ j) :
    Law.Calls c (points F T N w msg P) (2 + 56 * (128 * j + 32) * steps F T N w) := by
  have one (A μ S rid x o a) : Law.Calls c (pointOf (E := E) A μ S rid x o a) (128 * j + 32) := by
    refine calls_add (Law.calls_map.2 (calls_each fun i => calls_ite (Law.calls_map.2 (calls_call _ (h ..))) (calls_pure _)))
      fun y => ?_
    cases y
    · exact calls_pure _
    · exact calls_add (n := 16 * 1) (m := 16 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
        calls_add (calls_each fun _ => Law.calls_map.2 (calls_one _)) fun _ => calls_pure _
  refine calls_add (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ =>
    calls_pure _) fun μ => Law.calls_map.2 (calls_mapM' (fun e => ?_) _)
  split
  · next i run o _ _ =>
    rw [show (isStep F T N _).toNat = 1 from rfl, mul_one]
    rcases requestOf F T N w i run with _ | ⟨r, rid⟩
    · exact calls_pure _
    show Law.Calls c ((bodiesOf F T N w i rid).elim _ _) _
    cases bodiesOf F T N w i rid
    · exact calls_pure _
    · exact Law.calls_map.2 (calls_each fun a => calls_ite (one ..) (calls_pure _))
  · exact calls_pure _
/-- The goal, where c marks calls of oracles and a commitment to w counts at most j. -/
theorem calls_beyond {c : Oracle → Bool} {j : ℕ} (h : ∀ rid a i o, (c (.wCommit rid a i o)).toNat ≤ j) (l f s) :
    Law.Calls c (beyondGoal F T N l f s) (4 + 56 * (128 * j + 32) * steps F T N s.log) := by
  have m (P) := calls_via (c' := c) (k := 1) (r := primitives F fun _ => 0)
    (calls_points F T N s.log f.msg P (c := fun | .oracle z => c z | _ => false) h) (by
      rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _])
  exact calls_le (n := 2) (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ =>
    calls_pure _) (fun _ => calls_add (m := 0) (m _) fun _ => calls_pure _) (by omega)
open Graupel.Proof.Whole (Pays costs_add costs_call costs_map) in
theorem pays_sifting (n) {d k e : ℕ} : Pays (sifting F T N n) (fun x => if x.isOracle then d else k) e
    (fun x => if x.isOracle then d else k) 0 (d * (4 * n)) := by
  have all {Q : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} (h : ∀ y, Whole.Costs w (hash y) d) (pk m) (l : List Sig) :
      Whole.Costs w (l.mapM fun s => (·, s) <$> accepts hash 55 pk m s) (d * (4 * l.length)) := by
    have one (s) : Whole.Costs w (accepts hash 55 pk m s) (d + d + d + d) := costs_map (costs_add (costs_add (costs_add (h _) fun _ =>
      costs_map (h _)) fun _ => costs_map (h _)) fun ⟨_, _, _⟩ => costs_map (h _))
    induction l with
    | nil => trivial
    | cons s l ih =>
      rw [List.mapM_cons]
      exact (costs_add (costs_map (one s)) fun _ => costs_map ih).mono (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨fun _ => trivial, fun _ _ => costs_map (costs_call _ le_rfl), fun a pk => costs_map ((all (fun _ => costs_call _ le_rfl) ..).mono
    (Nat.mul_le_mul_left d (Nat.mul_le_mul_left 4 (List.length_take_le n a.2.2))))⟩
theorem profile_sifting (n) : (sifting F T N n).Profile Move.isOracle Move.isOracle id :=
  fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem sends_sifted (n) {A : ManyAdversary F T N} {M} (sends : Sends Move.isOracle A M) : Sends Move.isOracle (sifted F T N n A) M :=
  Pass.sends_layer (profile_sifting F T N n) ((pays_sifting F T N n (d := 0) (k := 1) (e := 0)).own sends (k := 1)
    (fun x hx => by simp [hx]) (by rintro (y | y); exacts [by cases h : y.isOracle <;> simp [h], le_rfl]) (by omega))
end Graupel.Release.Marks.Up
