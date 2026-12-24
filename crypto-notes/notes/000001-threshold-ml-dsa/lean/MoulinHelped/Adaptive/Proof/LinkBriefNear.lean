import MoulinHelped.Adaptive.Proof.LinkDefs
import MoulinHelped.Adaptive.Proof.LinkOldBrief
/-! # The secrets in the notes serve as the secrets of the simulator's points -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.UpBrief
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {γ : Gap G} {n : Notes G} {l : List Box.KeyState}
  {C : Crowd G} {key : KeyInfo} {σ x o o' : OutputShares} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size}

omit [Bad] [Side] in
theorem Near.nonce (h : Near o o') (τ : ℕ) : o (.nonce τ) = o' (.nonce τ) := h.1 _ (.inl ⟨τ, .inl rfl⟩)
omit [Bad] [Side] in
theorem Near.cross (h : Near o o') (τ : ℕ) : o (.cross τ) = o' (.cross τ) := h.1 _ (.inl ⟨τ, .inr (.inl rfl)⟩)
omit [Bad] [Side] in
theorem Near.noise (h : Near o o') (τ : ℕ) : o (.noise τ) = o' (.noise τ) := h.1 _ (.inl ⟨τ, .inr (.inr rfl)⟩)
omit [Bad] [Side] in
theorem Near.keys (h : Near o o') : o .macKeys = o' .macKeys := h.1 _ (.inr rfl)
omit [Bad] [Side] in
theorem Near.bare (h : Near o o') : Near (update o .part 0) (update o' .part 0) := by
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · have ne : x ≠ .part := by rcases hx with ⟨τ, rfl | rfl | rfl⟩ | rfl <;> nofun
    rw [update_of_ne ne, update_of_ne ne, h.1 x hx]
  · rw [update_of_ne (show Output.key ≠ .part from nofun), update_of_ne (show Output.key ≠ .part from nofun), h.2 i hi]
omit [Side] in
theorem Near.test (h : Near o o') (t : Task G) (d c τ) : testShare t d c τ o = testShare t d c τ o' := by
  unfold testShare
  rw [h.nonce, h.cross, h.noise]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun k hk => ?_)) rfl
  rw [h.2 _ (by have := mem_range.1 hk; omega)]
omit [Side] in
/-- The first three rounds read the secrets at these places alone. -/
theorem Near.note (h : Near o o') (i : Party G) (d : Transcript G) (h3 : 3 ≤ C.at d) (h6 : C.at d < 6) :
    ((C.briefSent g i d key).body (update o .part 0)).sum = ((C.briefSent g i d key).body (update o' .part 0)).sum := by
  have H := h.bare
  have pt : update o .part 0 .part = update o' .part 0 .part := by rw [update_self, update_self]
  generalize update o .part 0 = u at H pt
  generalize update o' .part 0 = u' at H pt
  obtain e | e | e : C.at d = 3 ∨ C.at d = 4 ∨ C.at d = 5 := by omega
  all_goals simp only [Crowd.briefSent, e]
  · rw [sentW, briefSent_sum, briefSent_sum]
    exact congrArg _ (funext fun τ => fieldW_congr _ τ (H.nonce τ))
  · rw [sentGv, briefSent_sum, briefSent_sum]
    exact congrArg _ (funext fun τ => fieldGv_congr _ _ _ _ _ τ (H.test ..) ⟨H.keys, pt⟩)
  · rw [sentAcc, briefSent_sum, briefSent_sum]
    exact congrArg _ (funext fun τ => fieldAcc_congr _ _ _ _ τ ⟨H.keys, pt⟩)
omit [Side] in
/-- The mask from the notes is the mask of the static simulator. -/
theorem mask_eq (sums : ∀ d, n.sums d = (s.fast.notes.lookup d).getD 0) (h : ∀ τ, o (.noise τ) = s.secrets a (.noise τ)) (z : Step) :
    n.mask a.transcript o z = s.macMask a (n.masks a.transcript) z := by
  unfold Notes.mask State.macMask
  rw [funext sums]
  cases z
  case release => simp only [h]
  all_goals rfl
theorem near_secrets (hG : G.Ok) (A : At g w s s₂ ds C key a b S K) {π : Party G → Vals}
    (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j))
    (ex : γ.extra C.no = x) (h : Near (o + σ) C.tot) : Near (o + x) ((s₂.down γ l).secrets (a.less γ)) := by
  have e {y : Output} (h1 : y ≠ .pad) (h2 : y ≠ .part) (h3 : y ≠ .wideMask) :
      (s₂.down γ l).secrets (a.less γ) y = C.tot y - (σ - x) y ∧ (o + x) y = (o + σ) y - (σ - x) y :=
    ⟨by rw [A.totals' hG eγ ex h1, A.totals h2 h3], by simp only [Pi.add_apply, Pi.sub_apply]; abel⟩
  refine ⟨fun y hy => ?_, fun i hi => ?_⟩
  · have ne : y ≠ .pad ∧ y ≠ .part ∧ y ≠ .wideMask := by rcases hy with ⟨τ, rfl | rfl | rfl⟩ | rfl <;> exact ⟨nofun, nofun, nofun⟩
    obtain ⟨e1, e2⟩ := e ne.1 ne.2.1 ne.2.2
    rw [e1, e2, h.1 y hy]
  · obtain ⟨e1, e2⟩ := e (y := .key) nofun nofun nofun
    rw [e1, e2, Pi.sub_apply, Pi.sub_apply (C.tot _), Prod.fst_sub, Prod.fst_sub, h.2 i hi]
end MoulinHelped.Adaptive.Link
