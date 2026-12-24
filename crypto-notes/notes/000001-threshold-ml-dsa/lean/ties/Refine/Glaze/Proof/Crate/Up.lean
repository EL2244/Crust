import Refine.Glaze.Proof.Chunks.Longer
import Refine.Glaze.Proof.Crate.Tapes
import Refine.Glaze.Proof.Untailed.Whole
/-! # The reduction at two lengths -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (via_bind via_map via_pure via_via serve_call)
variable {Y : Setup} {n : ℕ}

theorem up_passedIn (φ) (S : Finset (Party Y.ρ)) (i) (p : Pool) (x : Request) :
    (passedIn (Y := Y) φ S i p x).via (upPlayer n) = passedIn (Y := Y.longer n) φ S i p x := by
  have one (t b a ct c sent raw j) : (rewritten (Y := Y) φ p t b a ct c sent raw j).via (upPlayer n) =
      rewritten (Y := Y.longer n) φ p t b a ct c sent raw j := by
    unfold rewritten
    rw [show partsOf (Y := Y.longer n) p raw = partsOf (Y := Y) p raw from rfl]
    cases partsOf (Y := Y) p raw
    · rfl
    simp only [Option.elim_some, via_bind, up_look₂, via_via, up_look, via_pure]
    rfl
  cases x <;> try rfl
  unfold passedIn
  dsimp only
  (repeat' split) <;> first | rfl | (rw [via_map, up_members]; simp only [one]; rfl)
theorem recoding_up (φ k x) (w : Watch (Y.longer n)) : (fun r => (r.1, r.2.shorter n)) <$> (upListener n x).serve (recoding φ k) w =
    (recoding φ k x (w.shorter n)).via (upPlayer n) := by
  rcases x with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · rfl
  swap; · exact listen_up n φ k (.inr (.coins c x)) w
  have l (x') := listen_up n φ k (.inr (.send i S x')) w
  simp only [upListener, serve_call] at l
  rw [upListener, serve_call, recoding, recoding, via_bind, map_bind, show (w.shorter n).pool = w.pool from rfl]
  refine congrArg₂ _ (by cases w.pool i S; exacts [rfl, (up_passedIn ..).symm]) (funext fun x' => ?_)
  rw [via_bind, ← l, bind_map_left, map_bind]
  rfl
theorem crate_up (l : Y.L ≤ n) (K : Funs Y) (K' : Funs (Y.longer n)) (c : K'.φ = K.φ) (A : Chunker Y) (x) :
    (unmask (K'.thin (A.longer n)) x).Same ((unmask (K.thin A) x).via (upModel n)) := by
  have s1 := thinned_up l A x
  have s2 : (recoded K.φ (thinned (A.longer n)) x).Same ((recoded K.φ (thinned A) x).via (upPlayer n)) :=
    ((s1.serve _ _).map _).trans (serve_sim _ _ _ _ (Watch.shorter n) (fun y w => .of_eq (recoding_up _ _ y w)) _ _)
  have s3 : (K'.thin (A.longer n) x).Same ((K.thin A x).via (upModel n)) := by
    have := (((s2.serve (front K.φ x.1.1) {}).map Prod.fst).trans (serve_sim _ _ _ _ (Notes.shorter n) (fun y w => .of_eq (front_up n _ _ y w)) _ _)).map
      fun z => (⟨Glaze.Game.holding x.1.1, z.1, Fips204.decodeSig z.2⟩ : Forgery (types Y.G))
    rw [← via_map, Functor.map_map, Functor.map_map] at this
    rw [Funs.thin, toModel, c]; exact this
  have s4 := ((s3.serve (mending (Y := Y.longer n) fun l => (x.2 l).elim 0 (·.1.1.1.2.2.pair)) (fun _ _ => ∅, fun _ _ _ => 0)).map Prod.fst).trans
    (serve_sim _ _ _ _ id (fun y w => .of_eq (mending_up n _ y w)) _ _)
  exact ((s4.serve _ _).map _).trans (serve_sim _ _ _ _ id (fun y w => .of_eq (keeps_up n y w)) _ _)

/-- The crate's programs, put on functions X. -/
def crated (Y : Setup) (φ : Form) (X : Outer) : Outer := { X.recode φ (Argument.accepts · Argument.level192) with steer := steerOn Y X.shake }
theorem crate_over (K : Funs Y) (h g B) : (K.crate.over h).X g B = crated Y K.φ ((K.over h).X g B) := by
  simp only [Funs.crate, Funs.steered, Funs.recode, Funs.over, crated, Outer.over, Outer.recode]
theorem crate_cut {K : Funs Y} {K' : Funs (Y.longer n)} (c : OnCut K n K') : OnCut K.crate n K'.crate := ⟨c.1, fun h g B => by
  rw [crate_over, crate_over, c.1, c.2, crated, crated, show steerOn (Y.longer n) = steerOn Y by funext; rw [steerOn, steerOn]]⟩

end Refine.Glaze.Play
