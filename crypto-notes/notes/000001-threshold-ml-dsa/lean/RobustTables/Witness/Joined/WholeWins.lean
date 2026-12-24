import RobustTables.Statement.Joined.Whole
import RobustTables.Witness.Chain.Wins
import RobustTables.Witness.SwornWins

/-! # The game on batches with joined accounts can be won

The forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It uses no account, no signature and no pair key. -/
noncomputable section
namespace RobustTables.Chain.Witness.Knitted
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Accounting)
open MoulinCores.Witness (fixed_of_lazy)
open RobustTables.Witness.Robbing (beside_lift)
open Adaptive.Records (Scheme)
open Firm Batch
open Whole (batchStreams)
open Whole.Knit
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]

variable (E J) in
/-- The forger. -/
def wholeThief : Whole.Knit.Player E J (Bytes × Sig) :=
  call (R := Two (fun _ => Out) (Whole.Knit.Deed.Reply (E := E) (J := J))) (.inr (.move (.batch (.key fun _ => {})))) >>= fun k : Option (Option Public) =>
    lift (taken k.join)
variable (E J) in
/-- A call of the hash. -/
def hashing (z : Bytes) : Whole.Knit.Code E J Out := Whole.Knit.routed (.inl (.inl (.inl (.inl z))))
variable (X : Rules F C C') (N many : ℕ) (code : F.Dg → Bytes)
/-- The first move gives the reply of key generation, and changes the memory of the holders alone. -/
theorem inside_key (key : Key) (υ w t) (named : Option Public → Named F.R) (u e) :
    Whole.Knit.inside (E := E) (J := J) X N code key υ w t (.batch (.key named)) (({}, u), e) =
      pure (shownOf key, ({ home := keyedHome Y C' key named }, u), e) := by
  simp only [Whole.Knit.inside, act_key, serve_pure, map_pure]
/-- The game of the forger, after the draws, calls the hash alone. -/
theorem whole_eq : Whole.Knit.whole X N many code (fun _ => wholeThief E J) = (do
      let key ← sample (ideal Stock.key); let _ ← sample (maskedKey key.2); let _ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
      let _ ← sample (wordStreams (J.R.words C)); let _ ← sample (tallyStreams (J.R.tallying C))
      let _ ← sample (batchStreams E); let _ ← sample (unif (Whole.Streams J.toJoint C))
      lift ((haul key).via (hashing E J))) := by
  rw [Whole.Knit.whole]
  refine bind_congr fun key => bind_congr fun _ => bind_congr fun υ => bind_congr fun w => bind_congr fun t => bind_congr fun e => bind_congr fun k => ?_
  rw [wholeThief, serve_seq, serve_call]
  simp only [Whole.Knit.host, Whole.Knit.moving, inside_key, map_pure, Whole.Knit.port, lift, via_pure, pure_bind]
  rw [← lift, serve_lift _ (fun z => Whole.Knit.port (hashing E J z)) (fun _ _ => rfl)]
  simp only [haul, forged, Whole.Knit.port, lift, via_bind, via_pure, via_map, via_via, via_call, Groups.real, bind_map_left, map_bind, map_pure]
  rfl

/-- It wins as often as the key passes its test. -/
theorem wholeThief_wins (ν : Shares → PMF Pair) :
    (J.Y.Γ.beside p.N False (Whole.Knit.oracles E J ν)).law (Whole.Knit.whole X N many code fun _ => wholeThief E J) True = Stock.key.toOuterMeasure {s | KeyTest s} := by
  rw [whole_eq, Env.law_sample_seq, ← mean_ind_true, mean_bind, ← mean_test]
  refine mean_congr _ fun key hs => ?_
  simp only [Env.law_sample_seq, PMF.bind_const, beside_lift]
  rw [Whole.Knit.oracles, Env.law_random]
  refine (mean_congr _ fun a ha => ?_).trans (mean_const _ _)
  obtain ⟨g, -, ha⟩ := fixed_of_lazy _ ha
  let H : Bytes → Out := fun z => g (.inl (.inl (.inr (.inl (.inl (.inl (.inl z)))))))
  rw [fixed_via g _ H (fun _ => rfl), ← fixed_via g (fun z => pure (H z)) H (fun _ => rfl), haul_fixed hs] at ha
  rw [(PMF.mem_support_pure_iff _ _).1 ha]
/-- The forger makes four calls of `H` and one other move. -/
theorem wholeThief_calls : (wholeThief E J).Calls 4 0 0 1 0 0 0 := by
  have all {o : Bytes ⊕ Whole.Knit.Deed E J → Bool} {k : ℕ} (h : ∀ x, (o (.inl x)).toNat ≤ k) :
      Prog.Calls o (wholeThief E J) ((o (.inr (.move (.batch (.key fun _ => {}))))).toNat + 4 * k) :=
    (Prog.Calls.call _).bind fun _ =>
      taken_calls _ (fun x => (Prog.Calls.call (R := Two (fun _ => Out) (Whole.Knit.Deed.Reply (E := E) (J := J))) (o := o) (.inl x)).mono (h x)) _
  exact ⟨all (k := 1) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl,
    all (k := 0) fun _ => le_rfl, all (k := 0) fun _ => le_rfl⟩
/-- **This game can be won.** For all rules, ledgers, codes, caps and samplers, the forger with no bound on its work, four calls of `H` and one other move
wins exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem joined_whole_winnable (ν : Shares → PMF Pair) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    (wholeThief E J).Calls 4 0 0 1 0 0 0 ∧ Whole.Knit.chance X N many code ν (fun _ => wholeThief E J) = y ∧ 0.66 ≤ y :=
  ⟨wholeThief_calls, congrArg ENNReal.toReal (wholeThief_wins X N many code ν), passes_often⟩

end RobustTables.Chain.Witness.Knitted
