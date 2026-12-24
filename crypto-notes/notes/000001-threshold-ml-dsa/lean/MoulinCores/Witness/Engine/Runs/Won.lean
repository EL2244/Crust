import MoulinCores.Witness.Engine.Runs.Turns
import MoulinCores.Witness.Play

/-! # Both games on the engine can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins with a chance of 0.6 or more,
behind any ports and beside any host. So the bounds on messages and on the functionality are no statements about games that cannot be won. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame MoulinCores.Witness

section Back
variable {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {h : (x : Z) → σ → PMF (V x × σ)}
theorem of_keeps (m : Prog (Z ⊕ Z') (Two V V') α) {T : Tab V'} {s : σ} {r} (hr : r ∈ (lawWith h (m.serve (keeps ν) T) s).support) :
    ∃ g, Extends g T ∧ (r.1.1, r.2) ∈ (lawWith h (m.via (answered g)) s).support := by
  induction m using Prog.induction_do generalizing T s with
  | hp a => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp [e], by rw [mem_lawWith_pure.1 hr]; exact mem_lawWith_pure.2 rfl⟩
  | hs γ l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr ⊢
    obtain ⟨b, hb, hr⟩ := hr
    exact (ih b hr).imp fun _ x => ⟨x.1, b, hb, x.2⟩
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call] at hr ⊢
    rcases x with x | x
    · simp only [answered, keeps, bind_map_left, lawWith_call_seq, PMF.mem_support_bind_iff] at hr ⊢
      obtain ⟨b, hb, hr⟩ := hr
      exact (ih b.1 hr).imp fun _ x => ⟨x.1, b, hb, x.2⟩
    · simp only [answered, keeps, pure_bind] at hr ⊢
      split at hr
      · next v hv => rw [pure_bind] at hr; exact (ih _ hr).imp fun g y => ⟨y.1, by rw [y.1 x v hv]; exact y.2⟩
      · next hv =>
        simp only [bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
        obtain ⟨v, -, hr⟩ := hr
        refine (ih _ hr).imp fun g y => ⟨fun z w e => y.1 z w ?_, by rw [y.1 x v (update_self ..)]; exact y.2⟩
        rwa [update_of_ne (by rintro rfl; simp [hv] at e)]
theorem of_aside (m : Prog (Z ⊕ Z') (Two V V') α) {s : σ} {r} (hr : r ∈ (lawWith h (aside ν m) s).support) :
    ∃ g, r ∈ (lawWith h (m.via (answered g)) s).support := by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact (of_keeps m hx).imp fun _ y => y.2
theorem aside_sample {γ : Type} (l : PMF γ) (f : γ → Prog (Z ⊕ Z') (Two V V') α) : aside ν (sample l >>= f) = sample l >>= fun b => aside ν (f b) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
end Back

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
variable (F β B) in
/-- The forger. -/
def keyThief : F.Player Z β B (Bytes × Sig) := do
  match ← askOn β B (.inr (.key default 0)) with
  | some k => steal (fun x => askOn β B (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)

theorem keyThief_wins (N : Counts) (E : Ports F C C' Q A Z β B) (W : Env Q A) : 0.6 ≤ W.Pr (play N E (keyThief F β B)) := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (hk : KeyTest key.2.1) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (aside (fun _ => unif Out) (aside Table.law (do
        let ((msg, σ), s) ← (keyThief F β B).serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key x s) {}
        pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)))) u).support) : r.1 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via] at hr
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
      ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    simp only [keyThief, askOn, serve_seq, serve_call, turn, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind, LawfulMonad.bind_assoc, pure_bind,
      via_pure] at hr
    obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
    simp only [via_accepts', hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
    simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure, hashed,
      via_call, answered, map_pure] at hr
    rw [mem_lawWith_pure.1 hr]
    set_option maxRecDepth 20000 in exact ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩
  have e : (W.law (play N E (keyThief F β B))) True = mean (W.law (play N E (keyThief F β B))) ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 (keysPass.trans ?_)
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_mono _ fun u _ => ?_
  rw [mean_map, play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s.1)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2.1) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_mono _ fun key hs => ?_
  by_cases hk : KeyTest key.2.1
  · rw [ind_pos hk]; exact ((mean_congr _ fun r hr => ind_pos (one key hs hk u r hr)).trans (mean_const _ _)).ge
  · rw [ind_neg hk]; exact zero_le

/-- **Control: both games can be won,** for each frame, corrupt set, rules and counts. -/
theorem bothWon (N : Counts) (X : F.Rules C C') : 0.6 ≤ onMessages N X (keyThief F _ _) ∧ 0.6 ≤ onRuns N X (keyThief F _ _) :=
  ⟨keyThief_wins .., keyThief_wins ..⟩

end MoulinCores.Run.Honest
