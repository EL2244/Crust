import OutsideTables.Pins.Steps
import OutsideTables.Known.Proof.Engine
import OutsideTables.Witness.Engine.Wins

/-! # A pin on whole courses: the games on the engine are won beside any course that does not list the message -/
noncomputable section
namespace OutsideTables.Pins
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Known Run Run.Frame Run.Witness
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
open MoulinTables (KeyTest Shares)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {Q Z β : Type} {A : Q → Type} {B : Z → Type}

/-- The key stands, and the empty message is not signed. -/
def Open' (K : Book p) : Prop := K.key ≠ none ∧ [] ∉ K.signed
def Lists {R : Rings p} : Move R → Bool | .call (.list _ _ [] ..) => true | _ => false
/-- Requests for List on the empty message. -/
def listsEmpty : Bytes ⊕ F.Turn C C' Z → Bool | .inr (.late y) => Lists y | _ => false
theorem booked_open {R : Rings p} (gate : Prop) (x : Call p) (hx : ∀ j n l y, x ≠ .list j n [] l y) (s : Desk R × Vault p) (h : Open' s.1.book) :
    Leaves (fun r => Open' r.2.1.book) (booked C Cs cap key gate x s) :=
  have : Leaves (fun r => Open' r.2) (Book.step C Cs cap gate x s.1.book) := Known.leaves_mono (signed_step gate x s.1.book) fun _ k =>
    ⟨k.1 h.1 ▸ h.1, fun m => (k.2.1 _ m).elim h.2 fun ⟨_, _, _, _, e, _⟩ => hx _ _ _ _ e⟩
  Known.leaves_map (Known.leaves_serve this _ _)
theorem move_open {R : Rings p} {D : Finset p.Helper} (x : Move R) (hx : Lists x = false) (hh : ∀ a b ν, x ≠ .hand a b ν) (s : Desk R × Vault p) (h : Open' s.1.book) :
    Leaves (fun r => Open' r.2.1.book) (Wire.move C D Cs cap key x s) := by
  obtain ⟨W, V⟩ := s
  have sending (x : Call p) (hx : ∀ j n l y, x ≠ .list j n [] l y) (e) : Leaves (fun r => Open' r.2.1.book) (Wire.sending C Cs cap key x e (W, V)) := by
    refine Known.leaves_bind (booked_open True x hx _ h) fun r k => ?_
    dsimp only
    rcases sends r.2.1.book e x r.1 with _ | y
    exacts [k, Known.leaves_map (Known.leaves_all _ fun _ => k)]
  cases x
  case hand => exact (hh _ _ _ rfl).elim
  case oracle => exact Known.leaves_map (Known.leaves_all _ fun _ => h)
  case key =>
    refine Known.leaves_bind (booked_open True .key nofun (W, V) h) fun r k => ?_
    show Open' (Desk.book (ite _ _ _)); split_ifs <;> exact k
  case enrol =>
    simp only [Wire.move]; split_ifs
    exacts [Known.leaves_bind (Known.leaves_true _) fun _ _ => Known.leaves_map (Known.leaves_all _ fun _ => h), h]
  case take j b w c _ => exact Known.leaves_bind (Known.leaves_true _) fun _ _ => booked_open _ (.take j b w c) nofun _ h
  case seeds j n e => exact Known.leaves_bind (Known.leaves_true _) fun _ _ => booked_open _ (.seeds j n e) nofun _ h
  case «show» j n i b _ => exact Known.leaves_bind (Known.leaves_true _) fun _ _ => booked_open _ (.show j n i b) nofun _ h
  case answer j n i e => exact Known.leaves_map (f := fun r : (Prop × Option (Message R)) × _ => (r.1.2, r.2)) (sending (.answer j n i) nofun e)
  case call x =>
    simp only [Wire.move]; split_ifs
    exacts [sending x (by rintro _ _ _ _ rfl; cases hx) 0, h]
theorem turn_open [Draws] (E : Ports F C C' Q A Z β B) (υ) (x : Bytes ⊕ F.Turn C C' Z) (hx : ∀ y, x = .inr (.late y) → Lists y = false) (s : F.Home)
    (h : Open' s.desk.book) : Leaves (fun r => Open' r.2.desk.book) (Swap.hosting Cs cap E key υ x s) := by
  have w (y : Move F.R) (a b) (t : F.Home) (c : Open' t.desk.book) : Leaves (fun r => Open' r.2.desk.book) (wired C C' Cs cap key y t : Frame.Code F Q A _) :=
    Known.leaves_map (Known.leaves_via (move_open y a b _ c) _)
  have file (t : F.Home) (rid o) (c : Open' t.desk.book) : Open' (t.file rid o).desk.book := by simp only [Home.file]; split <;> exact c
  have fold (b : ℕ) (l : List ℕ) (K : Book p) (c : Open' K) : Open' (l.foldl (fun K i => counted cap K (nameOf b i)) K) := by
    induction l generalizing K with
    | nil => exact c
    | cons i l ih => exact ih _ (by simp only [counted]; split <;> exact c)
  rcases x with z | x
  · exact Known.leaves_map (Known.leaves_all _ fun _ => h)
  cases x <;> simp only [Swap.hosting, turnBy, Frame.turn]
  case hand a n ν =>
    rcases s.runs a n with _ | r
    · exact h
    rw [Option.elim_some]; split
    · exact h
    refine Known.leaves_bind (Known.leaves_true _) fun out _ => ?_
    rcases out with _ | out
    · exact h
    rw [Option.elim_some]; split_ifs
    exacts [Known.leaves_bind (Known.leaves_true _) fun _ _ => Known.leaves_map (Known.leaves_all _ fun _ => fold _ _ _ h), fold _ _ _ h]
  case key a b =>
    refine Known.leaves_bind (w (.key a) rfl nofun s h) fun r k => ?_
    split
    exacts [Known.leaves_bind (Known.leaves_true _) fun _ _ => k, k]
  case read => exact h
  case engine => exact Known.leaves_map (Known.leaves_all _ fun _ => h)
  case late y => split_ifs with l; exacts [w y (hx y rfl) (by rintro _ _ _ rfl; exact l) s h, h]
  case fix => split_ifs; exacts [h, Known.leaves_map (Known.leaves_all _ fun _ => h)]
  case draw => split_ifs; exacts [h, Known.leaves_map (Known.leaves_all _ fun g => by cases g <;> exact h)]
  case join j o =>
    split_ifs
    · exact h
    · refine Known.leaves_bind (Known.leaves_true _) fun rid _ => ?_
      exact Known.leaves_map (w (.call (.join j (F.number rid))) rfl nofun _ (file s rid o h))
  case start a x =>
    split_ifs
    · refine Known.leaves_map (Known.leaves_all _ fun b => ?_)
      rcases b with _ | b
      · exact h
      · rcases x with o | x
        exacts [file _ _ _ h, h]
    · exact h
theorem serve_open [Draws] (E : Ports F C C' Q A Z β B) (υ) {α : Type} (P : F.Player C C' Z β B α)
    (hP : P.Calls listsEmpty 0) (s : F.Home) (h : Open' s.desk.book) :
    Leaves (fun r => Open' r.2.desk.book) (P.serve (Swap.hosting Cs cap E key υ) s) := by
  induction P generalizing s with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (hP b) s h
  | ask x _ ih =>
    refine Known.leaves_bind (turn_open E υ x ?_ s h) fun r k => ih r.1 (by simpa using hP.2 r.1) r.2 k
    rintro y rfl; simpa [listsEmpty] using hP.1

theorem after_wins [Draws] (E : Ports F C C' Q A Z β B) (W : Env Q A) {α : Type} (P : F.Player C C' Z β B α)
    (hP : P.Calls listsEmpty 0) :
    (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ≤ W.Pr (playBy Cs cap E fun _ => keyThief F C C' β B <* P) := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → F.Rounds) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (aside (fun _ => unif Out) (aside Table.law (do
        let r ← (keyThief F C C' β B <* P).serve (Swap.hosting Cs cap E key υ) {}
        pure (r.2.clash ∨ (← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)))) u).support)
      (hk : KeyTest key.2) : r.1 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    simp only [seqLeft_eq_bind, keyThief, serve_seq, serve_call, Swap.hosting, turnBy, turn, LawfulMonad.bind_assoc] at hr
    rw [same_aside _ (same_aside _ (Prog.Same.left (wired_key Cs cap key _) _)) _ W.answer u] at hr
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via] at hr
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
      ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    simp only [if_pos hk, via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure] at hr
    obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
    simp only [via_accepts', hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
    simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
      Swap.hosting, hashed, via_call, answered, map_pure] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have o := lawWith_leaves (Known.leaves_via (serve_open E υ P hP _ ⟨Option.some_ne_none _, List.not_mem_nil⟩) _) _ _ hy
    rw [mem_lawWith_pure.1 hr]
    set_option maxRecDepth 20000 in exact .inr ⟨of_eq_true (Prog.ret.inj v), o⟩
  have e (l : PMF Prop) : l True = mean l ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_mono _ fun u _ => ?_
  rw [mean_map, Swap.play_eq, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_mono _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  refine (mean_const _ _).ge.trans (mean_mono _ fun w _ => ?_)
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_const _ _).ge.trans (mean_mono _ fun υ _ => (mean_const _ _).ge.trans (mean_mono _ fun r hr => ind_mono (one key hs υ u r hr)))
/-- **The win does not narrow with the course.** A forger with no bound on its work signs the empty message, and then plays any course with no List on it: batches, hand-offs and
signatures on other messages. It wins the games of `onEngine` and `joinedOnEngine` with a chance of 0.66 or more. -/
theorem won_after (X : F.Rules C C') (ν : Shares → PMF Pair) {α : Type} (P : F.MailPlayer C C' α) (hP : P.Calls listsEmpty 0) :
    0.66 ≤ onMessages Cs cap X (keyThief F C C' _ _ <* P) ∧ 0.66 ≤ onMessagesShown ν Cs cap X fun _ => keyThief F C C' _ _ <* P := by
  have y := (bothWon Cs cap X ν).2.2.2
  refine ⟨y.trans ((@after_wins _ _ _ _ _ _ _ _ _ _ _ exactDraws _ _ _ P hP).trans (MoulinCores.Run.Swap.pr_same _ (play_exact Cs cap _ _)).le), y.trans ?_⟩
  rw [onMessagesShown, ← play_with]; exact @after_wins _ _ _ _ _ _ _ _ _ _ _ (drawsBy ν) _ _ _ P hP

end OutsideTables.Pins
