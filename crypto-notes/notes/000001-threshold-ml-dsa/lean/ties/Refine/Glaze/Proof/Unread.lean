import Refine.Glaze.Statement.Public
/-! # What the steps below the hedge do not read -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes)

theorem own_unread (O : Outside) (Γ) (κ : Key) (s : Signer) (c x) :
    s.step O Γ { κ with pairs := κ.pairs.set κ.id x } c = s.step O Γ κ c := by
  have at' (j) (h : j ≠ κ.id) : (κ.pairs.set κ.id x)[j]! = κ.pairs[j]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h.symm]
  have pad : checkPad O.H (κ.pairs.set κ.id x) κ.id = checkPad O.H κ.pairs κ.id := by
    funext set pool view
    unfold checkPad
    refine congrArg (fun f => List.foldlM f (0 : F3) set) (funext fun pad => funext fun other => ?_)
    by_cases c : other = κ.id
    · rw [if_pos c, if_pos c]
    · rw [at' _ c]
  have mk (p : Pool) : p.masks O { κ with pairs := κ.pairs.set κ.id x } = p.masks O κ := by
    funext content k y
    unfold Pool.masks
    refine congrArg (fun f => (p.set.map f).sum) (funext fun j => ?_)
    by_cases c : j = κ.id
    · simp only [c, lt_self_iff_false, ↓reduceIte]
    · simp only [at' j c]
  have fits : Key.Fits O Γ { κ with pairs := κ.pairs.set κ.id x } = κ.Fits O Γ := by
    simp only [Key.Fits, List.length_set]; rfl
  cases c with
  | start m u => simp only [Signer.step, Signer.start, admit, fits]; rfl
  | check m u => simp only [Signer.step, Pool.check, pad]
  | answer m => simp only [Signer.step, Pool.answer, Pool.release, Pool.respond, mk]; rfl
  | _ => rfl
theorem label_unread (O : Outside) (Γ) (κ : Key) (s : Signer) (c) (H : Hash) (h : ∀ l ≠ "glaze/hedge", H l = O.H l) :
    s.step { O with H := H } Γ κ c = s.step O Γ κ c := by
  have st (l) (hl : l ≠ "glaze/hedge" := by decide) : stream H l = stream O.H l := by funext p; rw [stream, stream, h l hl]
  have dg (l) (hl : l ≠ "glaze/hedge" := by decide) : digest H l = digest O.H l := by funext p; rw [digest, digest, st l hl]
  have nd : node H = node O.H := by funext a b; rw [node, node, h _ (by decide)]
  have e1 : shifts H = shifts O.H := by funext; simp only [shifts, st "glaze/toss-out"]
  have e2 : linkChallenge H = linkChallenge O.H := by funext; simp only [linkChallenge, st "glaze/link"]
  have e3 : coefficients H = coefficients O.H := by funext; simp only [coefficients, st "glaze/check-coefficients"]
  have e4 : pairPad H = pairPad O.H := by funext; simp only [pairPad, st "glaze/check-pad"]
  have e5 : cellPad H = cellPad O.H := by funext; simp only [cellPad, st "glaze/cell-pad"]
  have e6 : mask H = mask O.H := by funext; simp only [mask, st "glaze/mask"]
  have e7 : padCommit H = padCommit O.H := by funext; simp only [padCommit, dg "glaze/pad-commit"]
  have e8 : checkCommit H = checkCommit O.H := by funext; simp only [checkCommit, dg "glaze/check-commit"]
  have e9 : up H = up O.H := by funext; simp only [up, nd]
  have f1 : levels H = levels O.H := by funext; simp only [levels, e9]
  have f2 : Leads H = Leads O.H := by funext; simp only [Leads, nd]
  have f3 : checkPad H = checkPad O.H := by funext; simp only [checkPad, e4]
  have f4 : openSums H = openSums O.H := by funext; simp only [openSums, e5]
  have hd : Pool.head { O with H := H } = Pool.head O := by funext; simp only [Pool.head, dg "glaze/pick-view"]
  have sm : Pool.statement { O with H := H } = Pool.statement O := by funext; simp only [Pool.statement, e1]
  cases c with
  | start m u => simp only [Signer.step, Signer.start, admit, Key.Fits, Pool.make, f1, st "glaze/pool", dg "glaze/pool-group",
      dg "glaze/toss-commit", dg "glaze/check-toss-commit"]
  | toss m => simp only [Signer.step, Pool.tossed, Pool.secrets, e2, dg "glaze/toss", dg "glaze/toss-commit"]
  | check m u => simp only [Signer.step, Pool.check, Pool.secrets, e3, e8, f3, dg "glaze/check", dg "glaze/check-view",
      dg "glaze/check-toss-commit", st "glaze/check-salt"]
  | ready m => simp only [Signer.step, Signer.ready, Pool.opened, e8]
  | commit m u => simp only [Signer.step, Pool.commit, Pool.attempt, e1, e5, e7, st "glaze/commit"]
  | reveal m a => simp only [Signer.step, Pool.reveal, dg "glaze/content"]
  | score m u => simp only [Signer.step, Pool.score, Pool.sentScore, e7, f4, st "glaze/score"]
  | prove m u => simp only [Signer.step, Pool.prove, Pool.openLeaf, hd, sm]
  | answer m => simp only [Signer.step, Pool.answer, Pool.release, Pool.checkReply, Pool.respond, Pool.masks, hd, sm, f2, e6]
  | _ => rfl
theorem unread : Unread := fun O Γ κ s c => ⟨own_unread O Γ κ s c, label_unread O Γ κ s c⟩
end Refine.Glaze
