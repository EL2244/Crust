import Refine.Glaze.Proof.Good
/-! # Steps under functions that agree where the steps call them -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes)
variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges}

/-- Only Commit reads the label of Commit. -/
theorem step_hash (H : Hash) (h : ∀ l, l ≠ "glaze/commit" → H l = O.H l) (σ : Signer) (c : Call) (n : ∀ m x, c ≠ .commit m x) :
    σ.step { O with H := H } Γ κ c = σ.step O Γ κ c := by
  have st (l) (n : l ≠ "glaze/commit") : stream H l = stream O.H l := funext fun _ => by unfold stream; rw [h l n]
  have dg (l) (n : l ≠ "glaze/commit") : digest H l = digest O.H l := funext fun _ => by unfold digest; rw [st l n]
  have e1 : shifts H = shifts O.H := by funext; unfold shifts; rw [st _ (by decide)]
  have e2 : linkChallenge H = linkChallenge O.H := by funext; unfold linkChallenge; rw [st _ (by decide)]
  have e3 : coefficients H = coefficients O.H := by funext; unfold coefficients; rw [st _ (by decide)]
  have e4 : pairPad H = pairPad O.H := by funext; unfold pairPad; rw [st _ (by decide)]
  have e5 : cellPad H = cellPad O.H := by funext; unfold cellPad; rw [st _ (by decide)]
  have e6 : mask H = mask O.H := by funext; unfold mask; rw [st _ (by decide)]
  have e7 : padCommit H = padCommit O.H := by funext; unfold padCommit; rw [dg _ (by decide)]
  have e8 : checkCommit H = checkCommit O.H := by funext; unfold checkCommit; rw [dg _ (by decide)]
  have e9 : node H = node O.H := by funext; unfold node; rw [h _ (by decide)]
  have f1 : up H = up O.H := by funext; unfold up; rw [e9]
  have f2 : levels H = levels O.H := by funext; unfold levels; rw [f1]
  have f3 : Leads H = Leads O.H := by funext; unfold Leads; rw [e9]
  have f4 : checkPad H = checkPad O.H := by funext; unfold checkPad; rw [e4]
  have f5 : openSums H = openSums O.H := by funext; unfold openSums; rw [e5]
  have g1 (p : Pool) (l) (n : l ≠ "glaze/commit") : p.secrets { O with H := H } l = p.secrets O l := by
    funext; unfold Pool.secrets; dsimp only; rw [dg l n]
  have g2 (p : Pool) : p.statement { O with H := H } Γ = p.statement O Γ := by funext; unfold Pool.statement; dsimp only; rw [e1]
  have g3 : Pool.head { O with H := H } Γ = Pool.head O Γ := by funext; unfold Pool.head; dsimp only; rw [dg _ (by decide)]
  have g4 (p : Pool) : p.checkReply { O with H := H } Γ = p.checkReply O Γ := by
    funext; unfold Pool.checkReply; dsimp only; rw [g2, g3, f3]
  have g5 (p : Pool) : p.respond { O with H := H } Γ κ = p.respond O Γ κ := by
    funext; unfold Pool.respond Pool.masks; dsimp only; rw [e6]
  have g6 : κ.Fits { O with H := H } Γ = κ.Fits O Γ := by unfold Key.Fits; dsimp only; rw [dg _ (by decide)]
  cases c with
  | commit => exact (n _ _ rfl).elim
  | takeCoins | retire | echo | link | settle => rfl
  | start =>
    unfold Signer.step Signer.start admit Pool.make
    dsimp only
    rw [g6, st _ (by decide), f2, dg "glaze/toss-commit" (by decide), dg "glaze/check-toss-commit" (by decide)]
  | toss => unfold Signer.step Pool.tossed; dsimp only; simp only [g1 _ "glaze/toss-commit" (by decide), dg "glaze/toss" (by decide), e2]
  | check =>
    unfold Signer.step Pool.check
    dsimp only
    simp only [g1 _ "glaze/check-toss-commit" (by decide), dg "glaze/check" (by decide), dg "glaze/check-view" (by decide),
      st "glaze/check-salt" (by decide), e3, f4, e8]
  | ready => unfold Signer.step Signer.ready Pool.opened; dsimp only; rw [e8]
  | reveal => unfold Signer.step Pool.reveal; dsimp only; rw [dg _ (by decide)]
  | score => unfold Signer.step Pool.score; dsimp only; rw [e7, f5, st _ (by decide)]; rfl
  | prove => unfold Signer.step Pool.prove Pool.openLeaf; dsimp only; simp only [g2, g3]
  | answer => unfold Signer.step Pool.answer Pool.release; dsimp only; simp only [g4, g5]

theorem onPool_congr {σ : Signer} {f f' : Pool → Step Pool Bytes} (h : ∀ p ∈ σ.pool, f p = f' p) : σ.onPool f = σ.onPool f' := by
  unfold Signer.onPool
  split
  · rfl
  · rw [h _ ‹_›]
theorem bind_left {α β : Type} {x : Run α} {f f' : α → Run β} (h : ∀ a, x.run = some (.ok a) → f a = f' a) : x >>= f = x >>= f' := by
  apply ExceptT.ext
  rw [ExceptT.run_bind, ExceptT.run_bind]
  rcases e : x.run with _ | _ | a
  · rfl
  · rfl
  · show (f a).run = (f' a).run
    rw [h a e]
theorem foldlM_left {α β : Type} {f f' : β → α → Option β} (l : List α) (h : ∀ b, ∀ a ∈ l, f b a = f' b a) (b) :
    l.foldlM f b = l.foldlM f' b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, h b a (.head _)]
    exact congrArg _ (funext fun b => ih (fun b a m => h b a (.tail _ m)) b)

/-- Rotation, nonce and steering are called on seeds of 64 bytes, latents of 257 values and the count of signers. -/
theorem step_agree (S : Shaped O Γ ρ) {e n s} (he : ∀ x : Bytes, x.length = 64 → e x = O.expand x)
    (hn : ∀ x : List ℤ, x.length = 257 → n (x.take 256) = O.nonce (x.take 256)) (hs : ∀ mu x, s mu x Γ.signers = O.steer mu x Γ.signers)
    {σ : Signer} (good : Good O Γ κ ρ σ) (seed : ∀ p ∈ σ.pool, ∀ t ∈ p.toss, t.seed.length = 64) (c : Call) :
    σ.step { O with expand := e, nonce := n, steer := s } Γ κ c = σ.step O Γ κ c := by
  have lifted {α : Type} {x : Option α} {a} {z} (h : (monadLift (orElse x z : Except Abort α) : Run α).run = some (.ok a)) : x = some a := by
    cases x <;> cases h; rfl
  have g2 (p : Pool) (t : Toss) (h : t.seed.length = 64) :
      p.statement { O with expand := e, nonce := n, steer := s } Γ t = p.statement O Γ t := by
    funext; unfold Pool.statement; dsimp only; rw [he _ h]
  cases c with
  | commit m x =>
    refine onPool_congr fun p hp => congrArg _ ?_
    unfold Pool.commit
    refine bind_left fun ⟨id, b⟩ _ => bind_left fun _ hb => ?_
    dsimp only
    split
    swap; · rfl
    rename_i fresh
    refine bind_left fun t ht => ?_
    have lt : b < p.blocks := by
      by_contra c
      rw [Pool.names, need, if_neg fun z => c z.2] at hb
      cases hb
    have live := (good p hp).state b lt
    rw [fresh] at live
    have one (f i k) (hk : k ∈ List.range Γ.perBlock) :
        p.attempt { O with expand := e, nonce := n, steer := s } κ t.seed f (b * Γ.perBlock + k) i = p.attempt O κ t.seed f (b * Γ.perBlock + k) i := by
      unfold Pool.attempt
      dsimp only
      rw [he _ (seed p hp t (lifted ht))]
      refine Option.bind_congr fun r hr => Option.bind_congr fun y hl => ?_
      rw [hn _ (S.radius _ (S.latent _ _ _ _ _ (live k (List.mem_range.1 hk)) (S.expand _ _ _ _ hr) _ hl)).1]
    refine congrArg (fun z : Option (List (Latent × Nonce) × ℕ) => (monadLift z : Run _) >>= _) (foldlM_left _ (fun y k hk => ?_) _)
    rw [one _ _ _ hk]
  | score m x =>
    refine onPool_congr fun p hp => congrArg _ ?_
    unfold Pool.score
    dsimp only
    rw [(good p hp).set.2.1]
    simp only [hs]
    rfl
  | prove m x =>
    refine onPool_congr fun p hp => ?_
    unfold Pool.prove
    split
    · rfl
    refine congrArg _ (congrArg (· >>= _) ?_)
    unfold Pool.openLeaf
    refine bind_left fun _ _ => bind_left fun _ _ => bind_left fun t ht => ?_
    rw [g2 p t (seed p hp t (lifted ht))]
    rfl
  | answer m =>
    refine onPool_congr fun p hp => ?_
    have : p.release { O with expand := e, nonce := n, steer := s } Γ κ = p.release O Γ κ := by
      funext
      unfold Pool.release
      refine bind_left fun _ _ => bind_left fun t ht => ?_
      have : p.checkReply { O with expand := e, nonce := n, steer := s } Γ t = p.checkReply O Γ t := by
        funext; unfold Pool.checkReply; rw [g2 p t (seed p hp t (lifted ht))]; rfl
      rw [this]
      rfl
    unfold Pool.answer
    rw [this]
  | _ => rfl

end Refine.Glaze
