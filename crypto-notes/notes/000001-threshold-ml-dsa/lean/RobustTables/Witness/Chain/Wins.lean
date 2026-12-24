import RobustTables.Statement.Chain.Translator
import RobustTables.Witness.Batches.Wins

/-! # The game with batches and the run for `u` on messages can be won

The forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes its test. So the joined bound
is no statement about a game that cannot be won. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
open Firm Firm.Course Batch

/-! ## The forger, as code that calls the hash alone -/
/-- The forgery, from the reply of key generation. -/
def taken : Option Public → Common.P (Bytes × Sig) | some k => steal call k | none => pure ([], ⟨[], 0, 0⟩)
/-- The reply of key generation. -/
def shownOf (key : Key) : Option Public := if KeyTest key.2 then some key.pub else none
/-- The forgery and the last test, on a book that holds this reply and no signed message. -/
def haul (key : Key) : Common.P Prop := do
  let y ← taken (shownOf key)
  pure (((← accepts call 55 key.pub.pk y.1 y.2) ∧ shownOf key ≠ none ∧ y.1 ∉ ([] : List Bytes)) ∨ False)
/-- Under each function in place of the hash, the forger wins just if the key passes its test. -/
theorem haul_fixed {Q : Type} {A : Q → Type} {key : Key} (hs : key ∈ (ideal Stock.key).support) (H : Bytes → Out) :
    (haul key).via (fun z => (pure (H z) : Prog Q A Out)) = pure (KeyTest key.2) := by
  have sh : key.2 ∈ Stock.key.support := by
    simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
    obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
  by_cases hk : KeyTest key.2
  · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
      ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    simp only [haul, shownOf, if_pos hk, taken, via_bind, via_pure, via_accepts', via_call]
    simp only [accepts, verify_fixed, pure_bind]
    simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, via_bind, via_pure, via_call]
    refine congrArg pure (propext (iff_of_true (Or.inl ⟨?_, Option.some_ne_none _, List.not_mem_nil⟩) hk))
    set_option maxRecDepth 20000 in exact of_eq_true (Prog.ret.inj v)
  · simp only [haul, shownOf, if_neg hk, taken, via_bind, via_pure, via_accepts', via_call]
    simp only [accepts, verify_fixed, pure_bind]
    refine congrArg pure (propext (iff_of_false ?_ hk))
    exact fun y => y.elim (fun y => y.2.1 rfl) id
/-- The forgery makes four calls. -/
theorem taken_calls {Q : Type} {A : Q → Type} {o : Q → Bool} {n : ℕ} (hash : Bytes → Prog Q A Out) (h : ∀ x, Prog.Calls o (hash x) n) (k : Option Public) :
    Prog.Calls o ((taken k).via hash) (4 * n) := by
  cases k with
  | none => trivial
  | some k =>
    have e : (taken (some k)).via hash = steal hash k := by
      simp only [taken, steal, challengeOf, digest, via_bind, via_pure, via_call]
    rw [e]
    exact (Prog.Calls.digest h _ _).bind_le (fun _ => (Prog.Calls.challengeOf h _ _).bind fun _ => .pure _ 0) (by omega)
/-- The mean over keys of the test. -/
theorem mean_test : mean (ideal Stock.key) (fun key => ind (KeyTest key.2)) = Stock.key.toOuterMeasure {s | KeyTest s} := by
  rw [← mean_ind]
  simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]
theorem passes_often : 0.66 ≤ (Stock.key.toOuterMeasure {s | KeyTest s}).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).1 MoulinTables.Witness.keysPass
/-- A host that passes the calls of the first family on leaves code for this family as it is. -/
theorem serve_lift {Z Z' Z'' β σ : Type} {V : Z → Type} {V' : Z' → Type} {V'' : Z'' → Type} (g : (z : Z ⊕ Z') → σ → Prog Z'' V'' (Two V V' z × σ))
    (c : (z : Z) → Prog Z'' V'' (V z)) (e : ∀ z s, g (.inl z) s = (·, s) <$> c z) (y : Prog Z V β) (s : σ) : (lift y).serve g s = (·, s) <$> y.via c := by
  rw [lift, serve_via, ← serve_still]
  exact congrArg (fun h => Prog.serve h y s) (funext₂ fun z s => (serve_call ..).trans (e z s))

/-! ## The game -/
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q : Type} {A : Q → Type} {α : Type}
variable (E R) in
/-- The forger. -/
def keyThief : Player E R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) (Act.Reply (E := E) (R := R))) (.inr (.batch (.key fun _ => {}))) >>= fun k : Option Public => lift (taken k)
/-- Code that uses neither the oracles nor the tools of the run passes through. -/
theorem tooled_below {τ : Type} (h) (s : τ) (x : Code Y Q A α) : tooled h s (below (R := R) (C := C) x) = x := by
  rw [tooled, below, serve_lift _ _ (fun _ _ => rfl), via_self, Functor.map_map, id_map', aside, serve_lift _ _ (fun _ _ => rfl), via_self, Functor.map_map, id_map']
/-- The memory after key generation. -/
def keyedHome (Y : Yard F) (C' : Sets p.Party p.f) (key : Key) (named : Option Public → Named F.R) : Home Y := let s : Home Y := {}; let k := shownOf key
  { s with
    held := { s.held with desk := { s.held.desk with book := { s.held.desk.book with key := k, keyed := True } } }
    mine := fun j => update (s.mine j) none {
      s₁ := fun t _ l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named k).s₁ t · l) j
      gram := fun i _ => F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) ((named k).gram i) j } }
/-- The first move gives the reply of key generation. -/
theorem act_key (X : Rules F C C') (N : ℕ) (late : Bool) (W : Ports E Q A) (code : F.Dg → Bytes) (key : Key) (υ) (named : Option Public → Named F.R) :
    act (R := R) X N late W code key υ (.batch (.key named)) {} = pure (shownOf key, { home := keyedHome Y C' key named }) := by
  simp only [act, turn, if_neg (not_false), below, lift, via_pure, map_pure]
  rfl
/-- The game of the forger, after the draws, is the code above. -/
theorem play_eq (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair) (late : Bool) (W : Ports E Q A) :
    play X N code ν late W (fun _ => keyThief E R) = aside (Inner.law ν) (do
      let key ← sample (ideal Stock.key); let _ ← sample (maskedKey key.2); let _ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
      let _ ← sample (wordStreams (R.words C)); let _ ← sample (tallyStreams (R.tallying C))
      (haul key).via (hashed (Y := Y))) := by
  rw [play]
  refine congrArg _ (bind_congr fun key => bind_congr fun _ => bind_congr fun υ => bind_congr fun ws => bind_congr fun ts => ?_)
  have under (c : Common.P (Bytes × Sig)) (s : Hall R) : (·, s) <$> c.via (fun z => below (R := R) (C := C) (hashed (Q := Q) (A := A) z)) =
      below ((·, s) <$> c.via hashed) := by simp only [below, lift, via_map, via_via]
  rw [keyThief, serve_seq, serve_call]
  simp only [act_key, pure_bind]
  rw [serve_lift _ (fun z => below (hashed z)) (fun _ _ => rfl), under, tooled_below]
  simp only [haul, forged, via_bind, via_pure, bind_map_left, map_bind, map_pure]
  rfl

/-- In each environment and on all ports, it wins as often as the key passes its test. -/
theorem keyThief_wins (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair) (late : Bool) (W : Ports E Q A) (V : Env Q A) :
    V.law (play X N code ν late W fun _ => keyThief E R) True = Stock.key.toOuterMeasure {s | KeyTest s} := by
  rw [Env.law_true, ← mean_const V.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [play_eq, aside_sample, mean_lawWith_sample_seq, ← mean_test]
  refine mean_congr _ fun key hs => ?_
  simp only [aside_sample, mean_lawWith_sample_seq, mean_const]
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ _)
  obtain ⟨T, hr⟩ := of_aside _ hr
  rw [via_via, show (fun z => (hashed (Y := Y) (Q := Q) (A := A) z).via (answered T)) = fun z => pure (T (.inl (.inl (.inl (.inl z))))) from rfl,
    haul_fixed hs] at hr
  rw [mem_lawWith_pure.1 hr]
/-- The forger makes four calls of `H` and one other move. -/
theorem keyThief_calls : (keyThief E R).Calls 4 0 0 1 0 0 := by
  have all {o : Bytes ⊕ Act E R → Bool} {k : ℕ} (h : ∀ x, (o (.inl x)).toNat ≤ k) :
      Prog.Calls o (keyThief E R) ((o (.inr (.batch (.key fun _ => {})))).toNat + 4 * k) :=
    (Prog.Calls.call _).bind (taken_calls _ fun x => (Prog.Calls.call (R := Two (fun _ => Out) (Act.Reply (E := E) (R := R))) (o := o) (.inl x)).mono (h x))
  exact ⟨all (k := 1) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl,
    all (k := 0) fun _ => le_rfl⟩
/-- **The game with batches and the run on messages can be won.** For all rules, codes, caps and samplers, the forger with no bound on its work, four calls of `H` and one other
move wins on messages, with leaves set late, and over the functionality exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem chain_winnable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    (keyThief E R).Calls 4 0 0 1 0 0 ∧ onMessages X N code ν (fun _ => keyThief E R) = y ∧
      (E.real X.profile (lately X N code ν fun _ => keyThief E R) True).toReal = y ∧
      (E.ideal X.profile matching (lately X N code ν fun _ => keyThief E R) True).toReal = y ∧ 0.66 ≤ y := by
  refine ⟨keyThief_calls, congrArg ENNReal.toReal ?_, congrArg ENNReal.toReal ?_, congrArg ENNReal.toReal ?_, passes_often⟩
  · rw [withPeeks, ← mean_ind_true, mean_bind]
    exact (mean_congr _ fun t _ => by rw [mean_ind_true, Env.law_serve, keyThief_wins]).trans (mean_const _ _)
  · rw [Extra.real, ← mean_ind_true, mean_bind]
    exact (mean_congr _ fun t _ => by rw [mean_ind_true, Env.law_serve, lately, keyThief_wins]).trans (mean_const _ _)
  · rw [Extra.ideal, Env.law_serve, lately, keyThief_wins]

end RobustTables.Chain.Witness
