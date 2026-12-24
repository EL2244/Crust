import MoulinTables.Witness.Engine.Wins
import MoulinTables.Witness.Play
import MoulinTables.Witness.Engine.Honest.Plan
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The games on the engine can be won after other messages were signed

The forger of `Wins` may first run any adversary that lists the empty message nowhere, such as an honest run on another message. So the games do not end in a loss once a list is complete. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
open MoulinTables.Witness (Spares act_keeps shownKey leaves_seq leaves_fmap)
open Wire.Ends (leaves_bind)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β α : Type} {A : Q → Type} {B : Z → Type} {key : Key}

/-- The empty message is not signed, and the book holds the key that was shown, or none yet. -/
def Blanked (key : Key) (K : Book p) : Prop := [] ∉ K.signed ∧ (K.key = shownKey key ∨ ¬ K.keyed ∧ K.key = none)
/-- The move lists no empty message. -/
def Sparing (x : Bytes ⊕ F.Turn C C' Z) : Prop := ∀ y, x = .inr (.late y) → Spares (.inr y)
theorem leaves_weaker {X γ : Type} {Y : X → Type} {P P' : γ → Prop} {d : Prog X Y γ} (h : Leaves P d) (e : ∀ a, P a → P' a) : Leaves P' d := by
  induction d with
  | ret a => exact e a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_served {X X' γ σ : Type} {Y : X → Type} {Y' : X' → Type} {P : γ → Prop} {d : Prog X Y γ} (h : Leaves P d)
    (g : (x : X) → σ → Prog X' Y' (Y x × σ)) (s : σ) : Leaves (P ·.1) (d.serve g s) := by
  induction d generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_seq _ fun r => ih r.1 (h r.1) r.2
theorem step_blanked (D : Finset p.Party) (N : ℕ) {x : Call p} (hx : Spares (.inr x)) (n : x ≠ .key) {K : Book p} (h : Blanked key K) :
    Leaves (Blanked key ·.2) (Book.step C D N x K) := by
  unfold Book.step
  split
  · next k e => exact leaves_weaker (act_keeps C D N K k x hx) fun r i => ⟨i.2 h.1, .inl (i.1.trans (h.2.resolve_right fun z => by simp [e] at z))⟩
  · split
    · exact absurd rfl n
    · exact h
theorem still_blanked (D : Finset p.Party) (N : ℕ) {x : Call p} (hx : Spares (.inr x)) (n : x ≠ .key) {K : Book p} (h : Blanked key K) :
    Blanked key (still C D N K x) := by
  have := step_blanked (C := C) D N hx n h
  unfold still; split
  · next r e => rw [e] at this; exact this
  · exact h
variable (N : ℕ) (E : Ports F C C' Q A Z β B) (υ : F.Dg → F.Rounds)
theorem key_blanked (a b) {s : F.Home} (h : Blanked key s.desk.book) :
    Leaves (fun r => r.1 = shownKey key ∧ r.2.desk.book.key = shownKey key ∧ [] ∉ r.2.desk.book.signed) (turn N E key υ (.key a b) s) := by
  simp only [turn]
  split
  · next k => have e := h.2.resolve_right fun z => z.1 k; exact ⟨e, e, h.1⟩
  · rw [show (if KeyTest key.2 then some key.pub else none) = shownKey key from rfl]
    split <;> first | exact leaves_seq _ fun _ => ⟨rfl, rfl, h.1⟩ | exact ⟨rfl, rfl, h.1⟩
theorem turn_blanked (x : F.Turn C C' Z) (hx : Sparing (.inr x)) {s : F.Home} (h : Blanked key s.desk.book) :
    Leaves (Blanked key ·.2.desk.book) (turn N E key υ x s) := by
  cases x
  case key a b => exact leaves_weaker (key_blanked N E υ a b h) fun r i => ⟨i.2.2, .inl i.2.1⟩
  case collect j n =>
    simp only [turn]
    rcases s.runs j n with _ | r
    · exact h
    · refine leaves_fmap _ fun out => ?_
      rcases out with _ | out
      · exact h
      · exact List.foldlRecOn (motive := Blanked key) _ _ h fun K i y _ => still_blanked _ N (x := .hold j y) nofun nofun i
  case «show» j n i k =>
    simp only [turn]; split
    · exact still_blanked univ N (x := .reclaim j n i) nofun nofun h
    · exact h
  case late x =>
    simp only [turn]; split
    · next c =>
      refine leaves_bind (leaves_served (step_blanked C'.1 N (hx _ rfl) (by rintro rfl; exact c.1) h) _ _) fun r i => ?_
      have e : Blanked key (s.desk.note (fun _ => {}) r.1.2 x r.1.1).1.book := by unfold Desk.note; split <;> exact i
      split
      · exact leaves_fmap _ fun _ => e
      · exact e
    · exact h
  all_goals
    simp only [turn]
    repeat' first | exact h | refine leaves_fmap _ fun _ => ?_ | refine leaves_seq _ fun _ => ?_ | split | change Blanked _ _
theorem run_blanked {P : F.Player C C' Z β B α} (hP : Only Sparing P) {s : F.Home} (h : Blanked key s.desk.book)
    (g : (x : Bytes ⊕ F.Turn C C' Z) → F.Home → F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home))
    (g₁ : ∀ z s, g (.inl z) s = (·, s) <$> Frame.hashed z) (g₂ : ∀ x s, g (.inr x) s = turn N E key υ x s) {σ : Type} {X : Type} {Y : X → Type}
    (k : (z : _) → Prog X Y _) (w : (x : X) → σ → PMF (Y x × σ)) (u : σ) :
    ∀ r ∈ (lawWith w ((P.serve g s).via k) u).support, Blanked key r.1.2.desk.book := by
  induction P generalizing s u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hP b hb) h u r hr
  | ask x f ih =>
    intro r hr
    rw [show (Prog.ask x f).serve g s = g x s >>= fun y => (f y.1).serve g y.2 from rfl, via_bind] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ih _ (hP.2 _) (lawWith_leaves (P := fun r : _ × F.Home => Blanked key r.2.desk.book) (Ends.leaves_via _ ?_) u y hy) _ r hr
    rcases x with x | x
    · rw [g₁]; exact leaves_fmap _ fun _ => h
    · rw [g₂]; exact turn_blanked N E υ x hP.1 h

theorem thief_after (W : Env Q A) {P : F.Player C C' Z β B α} (hP : Only Sparing P) :
    W.Pr (play N E (P >>= fun _ => keyThief F C C' β B)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → F.Rounds) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (aside (fun _ => unif Out) (aside Table.law (do
        let ((msg, σ), s) ← (P >>= fun _ => keyThief F C C' β B).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn N E key υ x s) {}
        pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)))) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via, serve_seq, LawfulMonad.bind_assoc, via_bind] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have i := run_blanked N E υ (key := key) hP ⟨List.not_mem_nil, .inr ⟨id, rfl⟩⟩ _ (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ y hy
    rw [keyThief, serve_seq, serve_call, LawfulMonad.bind_assoc, via_bind] at hr
    obtain ⟨⟨⟨k, s⟩, u'⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨rfl, e, o⟩ := lawWith_leaves (Ends.leaves_via _ (key_blanked N E υ _ _ i)) _ _ hx
    dsimp only at e o
    by_cases hk : KeyTest key.2
    · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
        ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
      have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
      have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
      simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
      simp only [shownKey, if_pos hk] at hr e
      simp only [via_bind, via_pure, via_accepts', Frame.hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        Frame.hashed, via_call, answered, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), by simp [e], o⟩ hk
    · simp only [shownKey, if_neg hk] at hr e
      simp only [via_bind, pure_bind, via_pure, serve_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 e) hk
  have e (G : Prog Q A Prop) : (W.law G) True = mean (W.law G) ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine congrArg ENNReal.toReal ?_
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [mean_map, play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun υ _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs υ u r hr))).trans (mean_const _ _)).trans (mean_const _ _)

/-- **Both games can be won after any adversary that lists the empty message nowhere,** exactly as often as a stock key passes the key test. -/
theorem bothWonAfter (X : F.Rules C C') : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    (∀ P : F.MailPlayer C C' α, Only Sparing P → onMessages N X (P >>= fun _ => keyThief F C C' _ _) = y) ∧
    ∀ P : F.RunPlayer C C' α, Only Sparing P → onRuns N X (P >>= fun _ => keyThief F C C' _ _) = y :=
  ⟨fun _ h => thief_after _ _ _ h, fun _ h => thief_after _ _ _ h⟩
/-- **The honest runs meet the host of the games.** On messages the game is the run of `played` with its last test. On the engine one host serves the game and the run that signs. -/
theorem same_host : (∀ (R : Wire.Rings p) C C' Q (A : Wire.Player R (Bytes × Sig)), Wire.game C C' Q A = (do
      let key ← sample (ideal Stock.key); let r ← aside Wire.Table.law (Wire.Clerk.played C C' Q key A)
      pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.book.signed))) ∧
    ∀ E : Ports F ∅ C' Q A Z β B, ∃ h : Key → _ → (x : Bytes ⊕ F.Turn ∅ C' Z) → F.Home → F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home),
      let run {γ : Type} (P : F.Player ∅ C' Z β B γ) (last : Key → γ → Book p → F.Code Q A Prop) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Wire.Table.law do
        let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds)); let r ← P.serve (h key υ) {}; last key r.1 r.2.desk.book
      (∃ last, ∀ P, play N E P = run P last) ∧ ∀ msg, ∃ last, ∀ P, Honest.signingOn N E P msg = run P last :=
  ⟨fun _ _ _ _ _ => by unfold Wire.game Wire.Clerk.played; congr, fun E => ⟨fun key υ => fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn N E key υ x s,
    ⟨fun key o K => do pure ((← accepts Frame.hashed 55 key.pub.pk o.1 o.2) ∧ K.key ≠ none ∧ o.1 ∉ K.signed), fun _ => by
      unfold play; congr! 8; funext x s; cases x <;> rfl⟩,
    fun msg => ⟨fun key o K => match o with
      | some σ => do pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ K.signed)
      | none => pure False, fun _ => by unfold Honest.signingOn; congr⟩⟩⟩

end MoulinTables.Run.Witness
