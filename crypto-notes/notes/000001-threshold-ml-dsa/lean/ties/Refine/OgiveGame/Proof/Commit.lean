import Refine.OgiveGame.Proof.Bytes
import Refine.OgiveGame.Proof.Commit.Keeper
import Refine.OgiveGame.Proof.Frame
/-! # Commit in both games -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common Committing
open Common.Hop (eval eval_bind eval_pure eval_map)
open Rust (le)
set_option maxRecDepth 4000

theorem Committing.refused [Shake] (φ : ℕ → Fns) {K : Keeper} {b w} (e : K.admits b = .error w) :
    (Request.commit b).run φ K = (none, K) := by
  have : w ≠ .nobody := by
    rintro rfl
    simp only [Keeper.admits, need, Keeper.pool] at e
    split at e
    swap; · cases e
    cases h : K.pools.findIdx? (·.id = (readHead b).1) <;> rw [h] at e
    · cases e
    · simp only [must, bind, Except.bind] at e
      split at e <;> rename_i c
      · split at c <;> cases c
        cases e
      · cases e
  simp only [Request.run, Keeper.commit, e, Except.error.injEq, this, if_false]; rfl

theorem Three.same_commit (b : Bytes) : Three.Same (.commit b) := fun Y K g a x fit drawn s n σ i R h => by
  intro z y
  have T := R.tidy i
  have ez : z = eval g ((commits (Three.wire i) (bare (s.keepers i)) b).serve (Three.handler a x) σ) := by simp only [z, R.notes]; rfl
  rw [commits, bare_admits] at ez
  cases e : (s.keepers i).admits b with
  | error w =>
    have ey : y = (none, s.keepers i) := @refused (shake g) _ _ _ _ e
    rw [e, onPass_error, ev_pure] at ez
    exact ⟨by rw [ez, ey], ez ▸ R.still _ (congrArg (bare ·.2) ey).symm ((congrArg (·.2) ey).symm ▸ R.holds i h)⟩
  | ok q =>
    obtain ⟨pid, P, hP, px, hh, c⟩ := commit_keeper (R.holds i h) T e
    rw [e, onPass_ok] at ez
    have hp : hashOf (bare (s.keepers i)).pools[q]!.pid = pid := by rw [bare_at]; exact hh
    simp only [readHead, hp, Three.wire] at ez
    have ew := ev_map g (Three.handler a x) (Option.map fun r => (r.1, r.2, (none : Option Ogive.Key)))
      (Three.move (.commit i pid (num b 16 2) (num b 18 1))) σ
    rw [Three.ev_move, Ogive.Three.answer, Three.ev_at] at ew
    rcases c with ⟨r, y1, notes, H⟩ | ⟨cm, parts, r, y1, notes, H⟩
    · rw [ev_onReply_none _ _ _ _ (ew.trans (by erw [r]; rfl))] at ez
      exact ⟨by rw [ez]; exact y1.symm, ez ▸ R.at _ notes.symm H⟩
    · rw [ev_onReply_some _ _ _ _ (ew.trans (by erw [r]; rfl))] at ez
      exact ⟨by rw [ez]; exact (y1.trans (by rw [if_pos rfl]; rfl)).symm, ez ▸ R.at _ notes.symm H⟩

open _root_.Ogive.Pairs (mateOf groupOf) in
/-- The link string in each reply on a pool. -/
theorem Pairs.link_eq {slots} {Y : Pairs.Setup slots} {W : World Y} {i} {K : Keeper} {k x pid} {P : Held Y} (H : Holds W i K k) (px : PoolIs W i x pid P) :
    linkBytes (W.K.φ W.g 0) K x = bits (eval W.g (Ogive.Pairs.link pid P.S (mateOf P.p)) +
      W.g (.inr (.inr (.link i (P.S (mateOf P.p)) pid)))) := by
  have mate : x.mate = (P.S (mateOf P.p)).val + 1 := by
    rw [Pool.mate, px.set.2.2.1, px.set.2.2.2.1, (by decide : ∀ p : Fin 4, p.val ^^^ 2 = (mateOf p).val) P.p, places_get]
  have pad := (reads W 0).2 (.link i (P.S (mateOf P.p)) pid)
  have key := (reads W 0).1 (.stream (W.g (.inr (.inr (.pool (P.S.group (groupOf P.p)) pid)))) pid (P.S.group (groupOf P.p))
    (.link (P.S (mateOf P.p))))
  rw [linkBytes, linkPad, mate, H.signer.2.2.1, H.signer.2.1, px.names.2.2.1, px.links, add_comm (Hop.eval _ _), ← xor_bits, Ogive.Pairs.link,
    (by decide : ∀ p : Fin 4, groupOf (mateOf p) + 1 = groupOf p) P.p, Ogive.eval_stream]
  exact congrArg₂ xor pad key

theorem Pairs.same_commit (b : Bytes) : Pairs.Same (.commit b) := fun slots Y K g a x fit drawn s n σ i R h => by
  intro next _ z y used
  have T := R.tidy i
  have cap := R.used (i := i) (r := .commit b) rfl y.1.isSome
  have ez : z = eval g ((commits (Pairs.wire i) (bare (s.keepers i)) b).serve (Pairs.handler a x) σ) := by simp only [z, R.notes]; rfl
  rw [commits, bare_admits] at ez
  cases e : (s.keepers i).admits b with
  | error w =>
    have ey : y = (none, s.keepers i) := @refused (shake g) _ _ _ _ e
    rw [e, onPass_error, ev_pure] at ez
    exact ⟨by rw [ez, ey], ez ▸ R.still _ cap (congrArg (bare ·.2) ey).symm ((congrArg (·.2) ey).symm ▸ R.holds i h)⟩
  | ok q =>
    obtain ⟨pid, P, hP, px, hh, c⟩ := commit_keeper (R.holds i h) T e
    rw [e, onPass_ok] at ez
    have hp : hashOf (bare (s.keepers i)).pools[q]!.pid = pid := by rw [bare_at]; exact hh
    simp only [readHead, hp, Pairs.wire] at ez
    have ew := ev_map g (Pairs.handler a x) (Option.map fun r => (r.1, r.2.1, some r.2.2))
      (Pairs.move (.commit i pid (num b 16 2) (num b 18 1))) σ
    rw [Pairs.ev_move, Ogive.Pairs.answer, Pairs.ev_at, Ogive.Pairs.commit, eval_bind] at ew
    rcases c with ⟨r, y1, notes, H⟩ | ⟨cm, parts, r, y1, notes, H⟩
    · generalize hr : eval g (Ogive.commit a.2 i (σ.keepers i) pid (num b 16 2) (num b 18 1)) = u at ew
      erw [hr] at r H
      obtain ⟨_, k⟩ := u
      obtain rfl := r
      rw [ev_onReply_none _ _ _ _ ew] at ez
      exact ⟨by rw [ez]; exact y1.symm, ez ▸ R.at _ cap notes.symm H⟩
    · erw [r] at ew
      have here (P') : (((σ.keepers i).setPool pid P').setBlock (pid, num b 16 2) (some (.committed (num b 18 1)))).pools pid = some P' :=
        update_self ..
      simp only [here, eval_bind, eval_pure] at ew
      rw [ev_onReply_some _ _ _ _ ew] at ez
      exact ⟨by rw [ez]; exact (y1.trans (by rw [if_neg nofun, Pairs.link_eq (R.holds i h) px]; rfl)).symm, ez ▸ R.at _ cap notes.symm H⟩
end Refine.Ogive.Play
