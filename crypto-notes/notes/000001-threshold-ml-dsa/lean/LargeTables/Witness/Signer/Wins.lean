import LargeTables.Statement.Programs.Game
import LargeTables.Statement.Wire.Translator
import MoulinTables.Witness.Wire.Wins
import MoulinCores.Witness.Engine.Runs.Won

/-! # The games can be won

A forger with no bound on its work asks for the key, finds a short key for t and signs the empty message. It wins as often as the key passes its test. So the
bounds are no statements about games that cannot be won. -/
noncomputable section
namespace LargeTables.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables.Witness (shownKey keysPass)
open MoulinTables.Wire.Witness (ends pr_ends)
open MoulinTables (KeyTest Shares)
variable {p : Profile}

/-- The forger over the ideal steps. -/
def thief : Adversary p (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Call.Reply) (.inr .key) >>= fun r => (rob r).via fun z => call (R := Two (fun _ => Out) Call.Reply) (.inl z)
/-- **The game over the ideal steps can be won,** with a chance of 0.66 or more, for each profile, corrupt set and cap. -/
theorem steps_won (C : Finset p.Party) (Q : ℕ) : 0.66 ≤ Pr (game C Q thief) := by
  have one (c : P (Bytes × Sig)) (B : Book p) : (c.via fun z => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl z)).serve
      (fun | .inl x, B => (·, B) <$> LargeTables.hash x | .inr x, B => Book.step C Q x B) B = (·, B) <$> c.via LargeTables.hash := by
    rw [serve_via, ← serve_still]
    exact congrArg (fun g => Prog.serve g c B) (funext₂ fun z B => serve_call ..)
  have two (key) (c : P (Bytes × Sig)) (V : Vault p) : (c.via LargeTables.hash).serve (keeper key) V = (·, V) <$> c := by
    rw [serve_via]
    conv_rhs => rw [← via_self c, ← serve_still]
    exact congrArg (fun g => Prog.serve g c V) (funext₂ fun z B => serve_call ..)
  have same : (game C Q (thief (p := p))).Same (sample (ideal Stock.key) >>= ends) := by
    refine Prog.Same.right _ fun key => ?_
    rw [LargeTables.around, thief, serve_seq, serve_call]
    simp only []
    rw [Book.step, if_neg not_false, bind_map_left, serve_seq, vault, serve_call]
    simp only [keeper, Vault.answer]
    refine (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
    refine (congrArg (Prog.bind · _) (?_ : _ = (fun a => ((a, ({ key := shownKey key, keyed := True } : Book p)), ({} : Vault p))) <$> rob (shownKey key))).trans ?_
    · refine (congrArg (fun c => Prog.serve (keeper key) c _) (one (rob (shownKey key)) { key := shownKey key, keyed := True })).trans ?_
      rw [serve_map, two, Functor.map_map]
    · change (_ <$> rob (shownKey key)) >>= _ = _
      rw [bind_map_left, ends]
      simp only [map_eq_pure_bind]
  have e : Pr (game C Q (thief (p := p))) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass
  rw [← mean_ind]; exact mean_ind_ne_top _ _

section Messages
open LargeTables.Wire
/-- The forger on messages. -/
def wireThief (R : Rings p) : Player R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Turn.Reply) (.inr .key) >>= fun r => (rob r).via fun z => call (R := Two (fun _ => Out) Turn.Reply) (.inl z)
/-- **The game on messages can be won,** with a chance of 0.66 or more, for all rings, sets, caps and samplers. -/
theorem messages_won (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) :
    0.66 ≤ Pr (Wire.game C Q C' ν (ideal Stock.key |>.map (·, ())) fun _ => wireThief R) := by
  have same : (Wire.game C Q C' ν (ideal Stock.key |>.map (·, ())) fun _ => wireThief R).Same (sample (ideal Stock.key |>.map (·, ())) >>= fun x => ends x.1) := by
    refine Prog.Same.right _ fun ⟨key, _⟩ => ?_
    have e : (turn (R := R) C Q C' ν key .key {}).Same
        (pure (shownKey key, { desk := { book := { key := shownKey key, keyed := True } } })) := by
      rw [turn, Stock.asks, Book.step, if_neg not_false, serve_map, vault, serve_call]
      simp only [map_eq_pure_bind]
      exact (Prog.Same.sample_pure _ _).trans (.refl _)
    refine ((one_call (A := Turn.Reply (R := R)) (σ := Stock R) Table.law (h := fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn C Q C' ν key x s)
      (fun _ _ => rfl) e fun r => rob r).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  have e : Pr (Wire.game C Q C' ν (ideal Stock.key |>.map (·, ())) fun _ => wireThief R) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun x => ind (KeyTest x.1.2)) _ fun x hx => ?_]
    · simp only [ideal, PMF.map, Function.comp_def, mean_bind', mean_pure', mean_const, mean_bind, mean_pure]
    · have s : x.1.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
        obtain ⟨_, ⟨_, -, s, hs, rfl⟩, rfl⟩ := hx; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass
  rw [← mean_ind]; exact mean_ind_ne_top _ _
end Messages

section Engine
open LargeTables.Run LargeTables.Run.Frame LargeTables.Setting Finset
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {F : Frame p} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
variable (F β B) in
/-- The forger beside the engine or its functionality, under a dealt key. -/
def keyThief : F.Player Z β B (Bytes × Sig) := do
  match (← call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inr .key) : Option Public) with
  | some k => steal (fun x => call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)
theorem keyThief_wins (C C' : Finset p.Party) (N : ℕ) (E : Ports F Q A Z β B) (ν : Shares → PMF Pair) (W : Env Q A) :
    W.Pr (closed (play C C' N E true ν (keyThief F β B))) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
  have one (key : KeyOnly.Key) (hs : key ∈ (KeyOnly.ideal Stock.key).support) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (closed (do
        let ((msg, sig), s) ← aside Table.law (aside Wire.Table.law ((keyThief F β B).serve (σ := F.Home) (fun
          | .inl z, s => (·, s) <$> Frame.hashed z
          | .inr x, s => turn C C' N E (some key) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s) {}))
        match s.desk.book.key with
        | some k => pure (s.split ∨ (← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk msg sig) ∧ msg ∉ s.desk.book.signed)
        | none => pure False)) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [via_bind] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_via] at hx
    obtain ⟨T, hx⟩ := of_aside _ hx
    rw [lawWith_via] at hx
    obtain ⟨T', hx⟩ := of_aside _ hx
    rw [← lawWith_via, ← lawWith_via, via_via, via_via] at hx
    by_cases hk : KeyTest key.2
    · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
        ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
      have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
      have pk : KeyOnly.Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
      simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
      simp only [keyThief, serve_seq, serve_call, turn, if_pos hk, via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure, steal, challengeOf, digest,
        serve_pure, bind_map_left, via_map, Frame.hashed, via_call, answered, map_pure] at hx
      rw [mem_lawWith_pure.1 hx] at hr
      simp only [via_bind, via_accepts', via_call, via_pure, answered, accepts, verify_fixed, pure_bind] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true (.inr ⟨of_eq_true (Prog.ret.inj v), List.not_mem_nil⟩) hk
    · simp only [keyThief, serve_seq, serve_call, turn, if_neg hk, via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure] at hx
      rw [mem_lawWith_pure.1 hx] at hr
      simp only [via_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false id hk
  have e (x : Prog Q A Prop) : W.law x True = mean (W.law x) ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine congrArg ENNReal.toReal ?_
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [mean_map, play, runs, LawfulMonad.bind_assoc, closed, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (KeyOnly.ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  exact mean_congr _ fun key hs => (mean_congr _ fun r hr => congrArg ind (propext (one key hs u r hr))).trans (mean_const _ _)
/-- **Both games on the engine can be won** under a dealt key, exactly as often as a stock key passes its test, which is 0.66 or more. -/
theorem engine_won (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    onMessages C C' N X true ν (keyThief F _ _) = y ∧ onRuns C C' N X true ν (keyThief F _ _) = y ∧ 0.66 ≤ y := by
  refine ⟨keyThief_wins .., keyThief_wins .., (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _
end Engine

end LargeTables.Witness
