import Refine.MoulinMajorityFull.Proof.LevelSplitGame
import Refine.MoulinMajorityFull.Proof.LevelSplitOdd
import Refine.MoulinMajorityFull.Proof.LevelSplitOra
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
open Refine.MoulinMajorityFull.Coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

theorem hostAt_eq (k : Kit G) (level : ℕ) (X : Tables) :
    hostAt k level X = fun x t => fixed (ans1 (tabW k level X)) ((whole k level).host x t) := by
  funext x t; simp only [hostAt, tabAns_ans1]
theorem heard_eq {α : Type} (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α)
    (q : Question G) (p : Prog (OnBytes.Play G) Play.Reply α) (hp : Sub p root) (l : OnBytes.Log G) (t : (whole k level).σ) :
    heard k level X root q p hp l t = heardG k (hostAt k level X) root q p hp l t := by
  simp only [heard, heardG, tabAns_ans1, Common.fixed_serve, ← distOn_distWith', hostAt_eq]
  rfl
theorem answersOn_eq {α : Type} (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α) :
    answersOn k level X root = answersG k X (hostAt k level X) root := by
  funext x s
  rcases s with ⟨w, l, t⟩
  rcases x with x | (_ | q)
  · rcases w with _ | e | a <;> rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · rfl
  · rcases w with _ | e | a
    · exact heard_eq k level X root q root .self l t
    · unfold answersOn
      dsimp only
      show _ = heardAt k (hostAt k level X) root q (resumeAt root (some q) ((equivShrink {p // Sub p root}).symm e)) l t
      generalize (equivShrink {p // Sub p root}).symm e = c
      rcases c with ⟨p, hp⟩
      rcases p with a | ⟨d, g⟩ | ⟨(x | a), g⟩
      all_goals exact heard_eq k level X root q _ _ l t
    · rfl

theorem coded_first (k : Kit G) (C : Code G Aeneas.Std.Result) (n : ℕ) :
    ∃ f0, coded k C n = (.ask (.inr (some (([], ∅), {}))) f0 : CoordinatorP G (Out G)) := ⟨_, rfl⟩
theorem top_first (n : ℕ) : ∃ f0, (Road.top (G := G) n).run ([], ∅) = (.ask (.inr (some (([], ∅), {}))) f0 : CoordinatorP G _) :=
  ⟨_, rfl⟩

theorem split_code (k : Kit G) (level n : ℕ) (X : Tables) (C : Code G Aeneas.Std.Result) (A : CombinedAdversary G) :
    fixed (tabW k level X) (Game.play (whole k level) (metOn k C n A)) =
      (fixed (ans1 (tabW k level X)) ((whole k level).first ())).bind fun y =>
        envOf k X (hostAt k level X) (fun r t => fixed (ans1 (tabW k level X)) ((whole k level).last r t)) (A y.1)
          (fun x => (x, x.2.1)) (coded k C n) (.fresh, {}, y.2) := by
  obtain ⟨f0, hf⟩ := coded_first k C n
  rw [hostAt_eq]
  unfold metOn
  rw [hf]
  exact split k X (whole k level) (tabW k level X) (whole_ora k level X) (whole_fn k level X) (whole_odd k level X) A _ _ f0

theorem tabG_both (k : Kit G) (level : ℕ) (X : Tables) :
    tabG k (lost level) X = both (fun e : (approvalLayer k fun o : End G => OnBytes.tested o.1).Z => e.elim)
      (tabOn k (lost level) X) := by
  funext z; rcases z with e | z
  · exact e.elim
  · rfl
theorem wholeOne_ora (k : Kit G) (level : ℕ) (X : Tables) (z : Box.Ora) (t : (wholeOne k level).σ) :
    fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).host (.inr (.ora z)) t) = PMF.pure (X.ora z, t) := by
  rw [tabG_both]
  exact gated k _ (lost level) X _ t.1 t.2 _ (gate_ora k _ _ z t.1 t.2) (onBytes_ora k _ X z t.2)
theorem wholeOne_fn (k : Kit G) (level : ℕ) (X : Tables) (f : Fun) (t : (wholeOne k level).σ) :
    fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).host (.inr (.fn f)) t) = PMF.pure (X.call f, t) := by
  rw [tabG_both]
  exact gated k _ (lost level) X _ t.1 t.2 _ (gate_fn k _ _ f t.1 t.2) (onBytes_fn k _ X f t.2)

theorem split_one (k : Kit G) (level n : ℕ) (X : Tables) (A : CombinedAdversary G) :
    fixed (tabG k (lost level) X) (Game.play (wholeOne k level) (met k n A)) =
      (fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).first ())).bind fun y =>
        envOf k X (fun x t => fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).host x t))
          (fun r t => fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).last r t)) (A y.1)
          (fun y => (acct y, y.2.1)) ((Road.top n).run ([], ∅)) (.fresh, {}, y.2) := by
  obtain ⟨f0, hf⟩ := top_first (G := G) n
  rw [show met k n A = fun pk => meet k (A pk) ((fun y => (acct y, y.2.1)) <$> (Road.top n).run ([], ∅)) {}
    from rfl, hf]
  exact split k X (wholeOne k level) (tabG k (lost level) X) (wholeOne_ora k level X) (wholeOne_fn k level X)
    (wholeOne_odd k level _) A _ _ f0

theorem hostOne_eq (k : Kit G) (level : ℕ) (X : Tables) :
    (fun x t => fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).host x t)) = hostAt k level X := by
  rw [hostAt_eq]
  funext x t
  have hi : (OnBytes.game k level).inner (approvalLayer k fun o : End G => OnBytes.tested o.1).V =
      (gameOn k level).inner (approvalLayer k fun o : EndOn G => OnBytes.tested o.1).V := by
    funext y s; rcases y with y | e
    · show right ((onBytes k (lost level)).host y s) = right ((onBytes k (lostOn level)).host y s)
      rw [onBytes_host_eq k (lost level) (lostOn level)]
      rfl
    · exact e.elim
  show fixed _ (Law.nest (approvalLayer k _).host ((OnBytes.game k level).inner _) x t) =
    fixed _ (Law.nest (approvalLayer k _).host ((gameOn k level).inner _) x t)
  rw [hi]
  congr 1
  funext z; rcases z with e | e | ((e | e | z) | f | e) <;> first | exact e.elim | rfl
theorem firstOne_eq (k : Kit G) (level : ℕ) (X : Tables) :
    fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).first ()) =
      fixed (ans1 (tabW k level X)) ((whole k level).first ()) := by
  congr 1
  · funext z; rcases z with e | e | ((e | e | z) | f | e) <;> first | exact e.elim | rfl
end Refine.MoulinMajorityFull.Level
