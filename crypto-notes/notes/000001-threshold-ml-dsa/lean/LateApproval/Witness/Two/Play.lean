import LateApproval.Statement.Honest
import LateApproval.Proof.Gate.Two
import LateApproval.Proof.Honest.Two
import LateApproval.Witness.Thief
import MoulinTables.Witness.Two.Play

/-! # The game in two rounds can be won, also on a message that was announced and listed -/
noncomputable section
namespace LateApproval.Two.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (KeyTest)
open MoulinTables.Two
open MoulinTables.Witness (shownKey leaves_elim leaves_fmap leaves_seq)
open MoulinTables.Two.Witness (world fixed_world preparers around_eq hash_world)
open LateApproval.Witness (rob rob_msg rob_valid accepts_valid pr_key pr_never gated_thief none_given unapproved)
variable {p : Profile} {α β γ : Type}

/-- The forger. It runs `A`, asks for the key and signs the message. -/
def thief (msg : Bytes) (A : Adversary p α) : Adversary p (Bytes × Sig) := LateApproval.Witness.thief (R := Call.Reply) .key id msg A
/-- The book holds no key but the one that was shown. -/
def Keyed (key : Key) (B : Book p) : Prop := B.key = shownKey key ∨ B.key = none ∧ (B.keyed → shownKey key = none)
variable (C C' : Finset p.Party) (Q : ℕ) {key : Key} (H : Bytes → Out)
theorem act_key (B : Book p) (k : Public) (x : Call p) : Leaves (fun o => o.2.key = B.key) (B.act C C' Q k x) := by
  cases x <;> simp only [Book.act] <;> repeat' first
    | exact rfl
    | refine leaves_elim _ ?_ fun _ => ?_
    | refine leaves_fmap _ fun _ => ?_
    | refine leaves_seq _ fun _ => ?_
    | split
    | change Book.key (Option.elim _ _ _) = _; cases Book.records _ _ <;> simp only [Option.elim]
    | change Book.key _ = _
theorem key_step {B : Book p} (h : Keyed key B) (V) : ∀ r ∈ (lawWith (world H key) (Book.step C C' Q .key B) V).support,
    r.1.1 = shownKey key ∧ r.1.2.key = shownKey key ∧ r.1.2.signed = B.signed := by
  intro r hr
  unfold Book.step at hr
  split at hr
  · next k e =>
    have e' : B.key = shownKey key := h.resolve_right fun x => by simp [e] at x
    rw [mem_lawWith_pure.1 hr]; exact ⟨e.symm.trans e', e', rfl⟩
  · next e =>
    dsimp only at hr
    split_ifs at hr with k
    · have e' : shownKey key = none := h.elim (fun x => x.symm.trans e) fun x => x.2 k
      rw [mem_lawWith_pure.1 hr]; exact ⟨e'.symm, e.trans e'.symm, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [vault, lawWith_call] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, rfl, rfl⟩
theorem run_keyed (A : Adversary p α) : ∀ r ∈ (lawWith (world H key) (A.serve (preparers C C' Q) {}) {}).support, Keyed key r.1.2 := by
  refine lawWith_serve_inv (Inv := fun B _ => Keyed key B) ?_ A (.inr ⟨rfl, False.elim⟩)
  rintro (x | x) B V h r hr
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
  by_cases e : x = .key
  · subst e; exact .inl (key_step C C' Q H h V r hr).2.1
  replace hr : r ∈ (lawWith (world H key) (Book.step C C' Q x B) V).support := hr
  unfold Book.step at hr
  split at hr
  · next k e' => exact .inl ((lawWith_leaves (act_key C C' Q B k x) V r hr).trans (h.resolve_right fun x => by simp [e'] at x))
  · split at hr
    · exact absurd rfl e
    · rw [mem_lawWith_pure.1 hr]; exact h
theorem hash_run (c : P α) (B : Book p) (V) : ∀ r ∈ (lawWith (world H key) ((c.via hashed).serve (preparers C C' Q) B) V).support,
    r.1.1 ∈ (fixed H c).support ∧ r.1.2 = B := by
  induction c using Prog.induction_do with
  | hp a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨(PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩
  | hs β l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b r hr).1⟩, (ih b r hr).2⟩
  | hc x k ih =>
    intro r hr
    rw [via_bind, via_call, serve_seq, hashed, serve_call, bind_map_left, lawWith_seq, hash_world] at hr
    exact ih (H x) r (by simpa only [pure, PMF.pure_bind] using hr)
/-- The end of a run of the forger: its result, the key, and the messages of complete lists before its last moves. -/
theorem ends (msg : Bytes) (X : Adversary p β) (g : β → γ) :
    ∀ r ∈ (fixed H ((around C C' Q (X >>= fun y => (·, g y) <$> thief msg (pure ()))).serve (keeper key) {})).support,
      r.1.1.1 ∈ (fixed H (rob msg (shownKey key))).support ∧ r.1.2.key = shownKey key ∧
      ∃ y ∈ (fixed H ((around C C' Q X).serve (keeper key) {})).support, r.1.2.signed = y.1.2.signed := by
  intro r hr
  simp only [fixed_world, around_eq] at hr ⊢
  rw [serve_seq] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [serve_map] at hr
  obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
  rw [thief, LateApproval.Witness.thief, pure_bind, serve_seq, serve_call] at hu
  obtain ⟨z, hz, hu⟩ := mem_lawWith_seq.1 hu
  obtain ⟨e1, e2, e3⟩ := key_step C C' Q H (run_keyed C C' Q H X y hy) _ z hz
  obtain ⟨a, b⟩ := hash_run C C' Q H _ _ _ u hu
  exact ⟨e1 ▸ a, b ▸ e2, y, hy, b ▸ e3⟩
/-- With no approval, no notion excuses a message. -/
theorem never_excused (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (A : Adversary p α) (msg : Bytes) (ν : Notion) :
    Leaves (fun r => ¬ Excused C r.2 r.1.2 msg ν) (around C C' Q (door.gated (silent A))) := by
  refine Ends.mono (Ends.and (orders p C C' Q α (silent A) ok hC hf) (Ends.served (none_given door A) _ _)) fun r ⟨⟨k, rel⟩, e⟩ => ?_
  have a : ¬ r.1.2.Approved C msg := unapproved ok.overlap ((card_le_card hC).trans hf) (by simp [e])
  cases ν with
  | released => exact fun h => a (k.2 _ (rel _ h))
  | signedLate => exact fun h => a (k.2 _ h)
  | approved => exact a

/-- **The game can be won,** for each notion and message, exactly as often as a stock key passes the key test. The forger approves nothing, and may first run any
adversary, also one that lists this message. -/
theorem winnable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (ν : Notion) (msg : Bytes) (A : Adversary p α) :
    Pr (game C C' Q ν (silent (thief msg A))) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q ν (silent (thief msg A))) := by
  refine pr_key fun key h1 h2 H a ha => ?_
  obtain ⟨r, hr, hc⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  have no := Ends.fixed (Ends.served (never_excused C C' Q ok hC hf (thief msg A) msg ν) (keeper key) {}) H r hr
  rw [thief, gated_thief door rfl fun _ => rfl] at hr
  obtain ⟨e₁, e₂, -⟩ := ends C C' Q H msg _ Prod.snd r hr
  obtain ⟨⟨⟨⟨m, s⟩, G⟩, B⟩, V⟩ := r
  obtain rfl : m = msg := Ends.fixed (rob_msg msg _) H _ e₁
  obtain ⟨b, hb, hd⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 hc
  obtain rfl : a = (b ∧ B.key ≠ none ∧ ¬ Excused C B G m ν) := (PMF.mem_support_pure_iff _ _).1 hd
  by_cases hk : KeyTest key.2
  · rw [shownKey, if_pos hk] at e₁ e₂
    exact iff_of_true ⟨accepts_valid (rob_valid H h1 h2 m _ e₁) b hb, by simp [show B.key = _ from e₂], no⟩ hk
  · rw [shownKey, if_neg hk] at e₂
    exact iff_of_false (fun h => h.2.1 e₂) hk

/-- **The late game is stronger.** The forger runs the honest coordinator with no approval, and then signs the message that was announced and listed. It wins here for
each notion, and never wins the game in which List approves. -/
theorem stronger (v : Choices p) (runs : ∀ key : Key, KeyTest key.2 → Runs C Q v key) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
    (msg msg' : Bytes) : let A : Late p (Bytes × Sig) := silent (thief msg (coordinate C v msg msg'))
    (∀ ν, 0.66 ≤ Pr (game C C' Q ν A)) ∧ Pr (MoulinTables.Two.game C C' Q (door.shut A)) = 0 := by
  refine ⟨fun ν => (winnable C C' Q ok hC hf ν msg _).2, pr_never fun key H a ha win => ?_⟩
  obtain ⟨r, hr, hc⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  rw [Door.shut, around_eq, serve_map, serve_map, Threshold.Witness.fixed_map, ← around_eq, thief, gated_thief door rfl fun _ => rfl] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨e₁, e₂, y, hy, e₃⟩ := ends C C' Q H msg _ Prod.snd u hu
  obtain ⟨⟨⟨⟨m, s⟩, G⟩, B⟩, V⟩ := u
  obtain rfl : m = msg := Ends.fixed (rob_msg msg _) H _ e₁
  obtain ⟨b, hb, hd⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 hc
  obtain rfl : a = (b ∧ B.key ≠ none ∧ m ∉ B.signed) := (PMF.mem_support_pure_iff _ _).1 hd
  have hk : KeyTest key.2 := by_contra fun hk => win.2.1 (e₂.trans (if_neg hk))
  exact win.2.2 (e₃ ▸ (waits p C C' Q v H key m msg' (runs key hk) hC hf y hy).1)

end LateApproval.Two.Witness
