import RobustTables.Statement.Batches.Translator
import MoulinTables.Witness.Shares
import MoulinCores.Witness.Engine.Runs.Won

/-! # The games around batches can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes its test. So the
bounds on batches are no statements about games that cannot be won. This forger touches no batch. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q : Type} {A : Q → Type}

variable (Y E) in
/-- The forger. -/
def keyThief : Player Y E (Bytes × Sig) := do
  match (← call (R := Two (fun _ => Out) (Turn.Reply (Y := Y) (E := E))) (.inr (.key fun _ => {})) : Option Public) with
  | some k => steal (fun x => call (R := Two (fun _ => Out) (Turn.Reply (Y := Y) (E := E))) (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)

/-- In each environment and on all ports, it wins as often as the key passes its test. -/
theorem keyThief_wins (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair) (late : Bool) (W : Ports E Q A) (V : Env Q A) :
    V.law (play X N ν late W fun _ => keyThief Y E) True = Stock.key.toOuterMeasure {s | KeyTest s} := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → Finset p.Party → F.Rounds) (u : V.σ) (r)
      (hr : r ∈ (lawWith V.answer (aside (Inner.law ν) (do
        let (y, s) ← (keyThief Y E).serve (σ := Home Y) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn X N late W key υ x s) {}
        (Firm.forged key s.held.desk.book y).via hashed)) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨T, hr⟩ := of_aside _ hr
    let H : Bytes → Out := fun z => T (.inl (.inl (.inl (.inl z))))
    have hashes (z) : (hashed (Y := Y) (Q := Q) (A := A) z).via (answered T) = pure (H z) := rfl
    by_cases hk : KeyTest key.2
    · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
        ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
      have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
      have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
      simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
      simp only [keyThief, serve_seq, serve_call, turn, if_neg (not_false), if_pos hk, via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure, Firm.forged,
        via_via, via_accepts', via_call, hashes, accepts, verify_fixed] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        hashes, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩ hk
    · simp only [keyThief, serve_seq, serve_call, turn, if_neg (not_false), if_neg hk, via_bind, LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure,
        Firm.forged] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 rfl) hk
  rw [Env.law_true, ← mean_const V.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [play, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, mean_lawWith_sample_seq]
  refine (mean_congr _ fun w _ => ?_).trans (mean_const _ _)
  rw [aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun υ _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs υ u r hr))).trans (mean_const _ _)).trans (mean_const _ _)

/-- The forger makes four calls of `H` and one other move. -/
theorem keyThief_calls : (keyThief Y E).Calls 4 0 0 1 0 0 := by
  have all {o : Bytes ⊕ Turn Y E → Bool} {k : ℕ} (h : ∀ x, (o (.inl x)).toNat ≤ k) : Prog.Calls o (keyThief Y E) ((o (.inr (.key fun _ => {}))).toNat + 4 * k) :=
    have hash (x) := (Prog.Calls.call (R := Two (fun _ => Out) (Turn.Reply (Y := Y) (E := E))) (o := o) (.inl x)).mono (h x)
    (Prog.Calls.call _).bind fun
      | some _ => (Prog.Calls.digest hash _ _).bind_le (fun _ => (Prog.Calls.challengeOf hash _ _).bind fun _ => .pure _ 0) (by omega)
      | none => trivial
  exact ⟨all (k := 1) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl,
    all (k := 0) fun _ => le_rfl⟩
/-- **The games around batches can be won.** For all rules, caps and samplers, the forger with no bound on its work, four calls of `H` and one other move
wins on messages, with leaves set late, and over the functionality exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem winnable (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    (keyThief Y E).Calls 4 0 0 1 0 0 ∧ onMessages X N ν (fun _ => keyThief Y E) = y ∧ (E.real X.profile (lately X N ν fun _ => keyThief Y E) True).toReal = y ∧
      (E.ideal X.profile matching (lately X N ν fun _ => keyThief Y E) True).toReal = y ∧ 0.66 ≤ y := by
  refine ⟨keyThief_calls, congrArg ENNReal.toReal ?_, congrArg ENNReal.toReal ?_, congrArg ENNReal.toReal ?_,
    (ENNReal.ofReal_le_iff_le_toReal ?_).1 MoulinTables.Witness.keysPass⟩
  · rw [withPeeks, ← mean_ind_true, mean_bind]
    exact (mean_congr _ fun t _ => by rw [mean_ind_true, Env.law_serve, keyThief_wins]).trans (mean_const _ _)
  · rw [Extra.real, ← mean_ind_true, mean_bind]
    exact (mean_congr _ fun t _ => by rw [mean_ind_true, Env.law_serve, lately, keyThief_wins]).trans (mean_const _ _)
  · rw [Extra.ideal, Env.law_serve, lately, keyThief_wins]
  · rw [← mean_ind]; exact mean_ind_ne_top _ _

end RobustTables.Batch.Witness
