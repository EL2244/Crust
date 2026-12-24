import RobustTables.Statement.Parties
import MoulinTables.Witness.Wire.Wins

/-! # The game can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes its test.
So the claims on unforgeability are no statements about a game that cannot be won. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical Firm
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinCores.Witness (found zero_valid pr_one)
open MoulinCores (commitment Valid)
open MoulinTables.Witness (shownKey keysPass pr_zero)

namespace Plays
section Sure
variable {Z Z' α β σ : Type} {Y : Z → Type} {Y' : Z' → Type}
/-- Each result that the program can return, on any answers and on draws inside their supports, meets `P`. -/
def Sure (P : α → Prop) : Prog Z Y α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Sure P (k b)
  | .ask _ k => ∀ r, Sure P (k r)
namespace Sure
variable {P : α → Prop} {P' : β → Prop} {c : Prog Z Y α}
theorem pure {a : α} (h : P a) : Sure P (Pure.pure a : Prog Z Y α) := h
theorem bind {f : α → Prog Z Y β} (h : Sure P c) (h' : ∀ a, P a → Sure P' (f a)) : Sure P' (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem any (c : Prog Z Y α) : Sure (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem seq {f : α → Prog Z Y β} (h : ∀ a, Sure P' (f a)) : Sure P' (c >>= f) := (any c).bind fun a _ => h a
theorem map {f : α → β} (h : Sure P c) (h' : ∀ a, P a → P' (f a)) : Sure P' (f <$> c) := h.bind h'
theorem mono {P₁ : α → Prop} (h : Sure P c) (h' : ∀ a, P a → P₁ a) : Sure P₁ c := by simpa using h.map (f := id) h'
theorem via (h : Sure P c) (g : (x : Z) → Prog Z' Y' (Y x)) : Sure P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact seq fun r => ih r (h r)
theorem serve (h : Sure P c) (g : (x : Z) → σ → Prog Z' Y' (Y x × σ)) (s : σ) : Sure (fun r => P r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact seq fun r => ih r.1 (h r.1) r.2
theorem aside {c : Prog (Z ⊕ Z') (Two Y Y') α} (h : Sure P c) (ν : (z : Z') → PMF (Y' z)) : Sure P (aside ν c) := (h.serve _ _).map fun _ => id
theorem ends (h : Sure P c) (g : (z : Z) → Y z) : ∀ a ∈ (fixed g c).support, P a := by
  induction c with
  | ret a => intro b hb; rwa [(PMF.mem_support_pure_iff _ _).1 hb]
  | draw l k ih => intro a ha; obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (h b hb) a ha
  | ask x k ih => exact ih _ (h _)
end Sure
/-- Code for the first family of calls leaves the private oracles alone. -/
theorem aside_lift (ν : (z : Z') → PMF (Y' z)) (c : Prog (Z ⊕ Z') (Two Y Y') α) (f : α → Prog Z Y β) :
    aside ν (c >>= fun a => lift (f a)) = aside ν c >>= f := by
  have kept (d : Prog Z Y β) (T) : (lift d).serve (keeps ν) T = (·, T) <$> d := by
    rw [lift, serve_via]
    conv_rhs => rw [← via_self d, ← serve_still]
    exact congrArg (fun g => Prog.serve g d T) (funext₂ fun z B => serve_call ..)
  rw [aside, aside, serve_seq, _root_.map_bind, bind_map_left]
  exact congrArg _ (funext fun r => by rw [kept, Functor.map_map]; exact id_map' _)
end Sure

variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)
/-- One move of the adversary. -/
def does (x : X.Move) : X.Player x.Reply := call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inr x)
/-- A call of the preparers that names no point. -/
def asks (x : Call p) : X.Player (x.Reply × Option (Message X.R × Tags)) := does (.late (.call x fun _ => {}))
/-- The forger. It runs `A`, which gives the key that was shown, and signs the empty message. -/
def thief (A : X.Player (Option Public)) : X.Player (Bytes × Sig) :=
  A >>= fun k => (rob k).via fun z => call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)
/-- The host of a run. -/
def host (key : Key) : (x : Bytes ⊕ X.Move) → X.State → X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z)))
  | .inr x, s => Firm.move C C' Q key x s
theorem played_eq (key : Key) (A : X.Player α) : played C C' Q key A = A.serve (host C C' Q key) ({}, {}, {}) := by
  unfold Firm.played; congr
/-- The run of the forger is the run of `A`, followed by calls of the hash alone. -/
theorem closed_thief (ν : Shares → PMF Pair) (key : Key) (A : X.Player (Option Public)) : closed ν (played C C' Q key (thief A)) =
    closed ν (played C C' Q key A) >>= fun r => (·, r.2) <$> rob r.1 := by
  have e (c : P (Bytes × Sig)) (s : X.State) : (c.via fun z => call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)).serve (host C C' Q key) s =
      lift (lift (lift ((·, s) <$> c))) := by
    simp only [lift, via_map, via_via, via_call]
    rw [serve_via, ← serve_still]
    refine congrArg (fun g => Prog.serve g c s) (funext₂ fun z B => (serve_call ..).trans ?_)
    simp only [host, lift, via_call]
  simp only [played_eq, thief, serve_seq, e, closed, aside_lift]

variable (H : Bytes → Out) {key : Key}
theorem rob_valid (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) :
    ∀ y ∈ (fixed H (rob (some key.pub))).support, y.1 = [] ∧ Valid H key.pub.pk y.1 y.2 := by
  intro y hy
  have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
  have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
  have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
  obtain rfl : y = ([], ⟨commitment H key.pub.pk [] 0, modq (scale (sampleInBall (H (commitment H key.pub.pk [] 0))) (found key.pub).1),
    fun _ => false⟩) := (PMF.mem_support_pure_iff _ _).1 hy
  exact ⟨rfl, by simpa only [pk] using v⟩
theorem forged_iff {B : Book p} {y : Bytes × Sig} : ∀ a ∈ (fixed H (forged key B y)).support,
    (a → B.key ≠ none ∧ y.1 ∉ B.signed) ∧ (Valid H key.pub.pk y.1 y.2 → B.key ≠ none → y.1 ∉ B.signed → a) := by
  intro a ha
  obtain ⟨b, hb, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  refine ⟨fun h => h.2, fun v h h' => ⟨?_, h, h'⟩⟩
  simp only [Valid, accepts, verify_fixed, pure_bind] at v
  rw [(PMF.mem_support_pure_iff _ _).1 hb]
  exact of_eq_true (Prog.ret.inj v)
/-- The game of a forger that reads no masked value, key by key. -/
theorem pr_game (ν : Shares → PMF Pair) (A : X.Player (Bytes × Sig)) (E : Pair → Prop)
    (h : ∀ key : Key, size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → ∀ H : Bytes → Out, ∀ r ∈ (fixed H (closed ν (played C C' Q key A))).support,
      ∀ a ∈ (fixed H (forged key r.2.2.1.desk.book r.1)).support, a ↔ E key.2) :
    Pr (Firm.game C C' Q ν fun _ => A) = (Stock.key.toOuterMeasure {s | E s}).toReal := by
  have same : (Firm.game C C' Q ν fun _ => A).Same (sample (ideal Stock.key) >>= fun key =>
      closed ν (played C C' Q key A) >>= fun r => forged key r.2.2.1.desk.book r.1) := Prog.Same.right _ fun key => Prog.Same.sample_const _ _
  rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (E key.2)) _ fun key hkey => ?_]
  · simp only [ideal, mean_bind', mean_pure', mean_const]
  · have s : key.2 ∈ Stock.key.support := by
      simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
      obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
    have t (H : Bytes → Out) : ∀ a ∈ (fixed H (closed ν (played C C' Q key A) >>= fun r => forged key r.2.2.1.desk.book r.1)).support, a ↔ E key.2 :=
      fun a ha => let ⟨r, hr, ha⟩ := (Threshold.Witness.mem_support_fixed_bind H).1 ha; h key (Stock.key_short s).1 (Stock.key_short s).2 H r hr a ha
    by_cases hk : E key.2
    · rw [pr_one fun H a ha => (t H a ha).2 hk, ind_pos hk, ENNReal.ofReal_one]
    · rw [pr_zero fun H a ha x => hk ((t H a ha).1 x), ind_neg hk, ENNReal.ofReal_zero]
/-- The ends of the forger: an end of `A`, and a forgery on the key that it gave. -/
theorem mem_thief {ν : Shares → PMF Pair} {A : X.Player (Option Public)} {P : Option Public × X.State → Prop} (h : Sure P (played C C' Q key A)) :
    ∀ r ∈ (fixed H (closed ν (played C C' Q key (thief A)))).support, ∃ k, P (k, r.2) ∧ r.1 ∈ (fixed H (rob k)).support := by
  intro r hr
  rw [closed_thief, Threshold.Witness.mem_support_fixed_bind] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact ⟨y.1, (((h.aside _).aside _).aside _).ends H y hy, hz⟩

variable {C C' Q}
theorem move_late {x : Call p} (hx : ∀ j y, x ≠ .hold j y) (named F W V) : Firm.move (X := X) C C' Q key (.late (.call x named)) (F, W, V) =
    (fun r => (r.1, F.note ∅ (.late (.call x named)), r.2)) <$> lift (step C C' Q key (.call x named) (W, V)) := by
  cases x <;> first | rfl | exact (hx _ _ rfl).elim
theorem note_desk (W : Desk X.R) (named B) (x : Call p) (r : x.Reply) : (W.note named B x r).1.book = B ∧ (W.note named B x r).1.committed = W.committed := by
  unfold Desk.note; split <;> exact ⟨rfl, rfl⟩
/-- A call of the preparers leaves the book that the step of the book gives, and the record of Commits as it was. -/
theorem sure_step {x : Call p} {named} {W : X.Held} {V} {P : x.Reply → Book p → Prop} (a : W.desk.Admits x) (b : X.Allows x)
    (h : Sure (fun r => P r.1.1 r.1.2) (booked C Q key C' x (W.desk, V))) :
    Sure (fun r => P r.1.1 r.2.1.desk.book ∧ r.2.1.desk.committed = W.desk.committed) (step C C' Q key (.call x named) (W, V)) := by
  rw [step, if_pos ⟨a, b⟩]
  refine (h.via _).bind fun ⟨⟨r, B⟩, V⟩ h => ?_
  have e := note_desk W.desk named B x r
  have h' : P r (W.desk.note named B x r).1.book := by rw [e.1]; exact h
  dsimp only [Core.note]
  split
  · exact Sure.seq fun _ => ⟨h', e.2⟩
  · exact ⟨h', e.2⟩
/-- The first call for the key. -/
theorem sure_key : Sure (fun r => r.1.1 = shownKey key ∧ r.2.1 = {} ∧ r.2.2.1.desk.book = { key := shownKey key, keyed := True } ∧
    r.2.2.1.desk.committed = ∅) ((asks (X := X) .key).serve (host C C' Q key) ({}, {}, {})) := by
  rw [asks, does, serve_call, host, move_late (by nofun)]
  refine ((sure_step (x := .key) (W := {}) (P := fun r B => r = shownKey key ∧ B = { key := shownKey key, keyed := True }) trivial trivial ?_).via _).map
    fun r h => ⟨h.1.1, rfl, h.1.2, h.2⟩
  rw [booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
  simp only [Stays, if_true]
  intro b hb
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
  exact ⟨rfl, rfl⟩
end Plays
open Plays

/-- **The game can be won.** For each profile, setting, pair of sets, cap and sampler, the forger with no bound on its work, which makes one move beside its calls of
the hash, wins exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem winnable {p : Profile} (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) :
    let won := Pr (Firm.game (X := X) C C' Q ν fun _ => thief (Prod.fst <$> asks .key))
    won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ won := by
  intro won
  have e : won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := pr_game C C' Q ν _ KeyTest fun key h1 h2 H r hr a ha => by
    obtain ⟨k, ⟨rfl, hB⟩, hy⟩ := mem_thief C C' Q H (P := fun r => r.1 = shownKey key ∧ r.2.2.1.desk.book = { key := shownKey key, keyed := True })
      (by rw [played_eq, serve_map]; exact sure_key.map fun r h => ⟨h.1, h.2.2.1⟩) r hr
    have f := forged_iff H a ha
    dsimp only at hB
    rw [hB] at f
    by_cases hk : KeyTest key.2
    · rw [shownKey, if_pos hk] at hy f
      exact iff_of_true (f.2 (rob_valid H h1 h2 _ hy).2 (Option.some_ne_none _) List.not_mem_nil) hk
    · exact iff_of_false (fun x => (f.1 x).1 (if_neg hk)) hk
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end RobustTables.Witness
