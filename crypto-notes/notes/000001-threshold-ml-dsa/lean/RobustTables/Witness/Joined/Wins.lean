import RobustTables.Witness.SwornWins
import RobustTables.Proof.Joined.Game.Blind
import RobustTables.Proof.Joined.Game.Ends

/-! # The game with joined accounts and the run on messages can be won

The forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It uses none of the new moves. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Function Classical Firm Firm.Knit
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinCores.Witness (fixed_of_lazy)
open MoulinTables.Witness (keysPass)
open RobustTables.Sworn (forgery)
open Robbing (haul beside_lift haul_iff)
namespace Looting
variable {p : Profile} {X : Firm p} {α : Type} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (U : Sets p.Party p.f) (Q : ℕ) (key : Key)

/-- The forger. It asks for the key, and then calls the hash alone. -/
def raider (J : X.Knit) (C : Finset p.Party) : J.Player C (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Deed.Reply) (.inr (.move (.inl (.late (.call .key fun _ => {}))))) >>= fun r =>
    (rob (r.bind Prod.fst)).via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)
theorem port_via (x : J.Code C α) (hash w ω) : (port (J := J) (C := C) x).via (Groups.real (G := J.accounting C) hash w ω) = lift x := by
  simp only [port, lift, via_via, via_call]; rfl
theorem serve_hash (w t) (c : P α) (s) : (c.via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)).serve (Knit.host (J := J) (C := C) U w t Q key) s =
    port ((·, s) <$> Knit.routed (lift (lift (lift (lift c))))) := by
  simp only [port, Knit.routed, lift, via_map, via_via, via_call]
  rw [serve_via, ← serve_still]
  refine congrArg (fun g => Prog.serve g c s) (funext₂ fun z B => (serve_call ..).trans ?_)
  obtain ⟨s, K, O⟩ := B
  simp only [Knit.host, port, lift, via_call]
theorem inside_key (w t) (s : J.Inside C) : inside U w t Q key (.inr (.inl (.late (.call .key fun _ => {})))) s =
    (fun r => (r.1, (r.2, s.1.2), s.2)) <$> Knit.routed (lift (Firm.move C U.1 Q key (.late (.call .key fun _ => {})) s.1.1)) := by
  have e : Knitting.plainHost (Y := J.R) U Q key (.inr (.inl (.late (.call .key fun _ => {})))) s.1 =
      (fun r => (r.1, r.2, s.1.2)) <$> lift (lift (Firm.move C U.1 Q key (.late (.call .key fun _ => {})) s.1.1)) := rfl
  rw [inside, Knitting.uncut_eq, e, serve_map, lift, serve_via]
  simp only [serve_call]
  rw [serve_still]
  simp only [Knit.routed, lift, via_map, via_via, via_call, Functor.map_map]
theorem tested_eq : tested U Q key (raider J C) (fun y W _ => forged key W.desk.book y) =
    sample (wordStreams (J.R.words C)) >>= fun _ => sample (tallyStreams (J.R.tallying C)) >>= fun _ => sample (unif (J.Streams C)) >>= fun _ =>
      lift (Knit.routed (lift ((· ∨ False) <$> haul X C U.1 Q key))) := by
  rw [tested]
  refine bind_congr fun w => bind_congr fun t => bind_congr fun k => ?_
  have first : Knit.host (J := J) U w t Q key (.inr (.move (.inl (.late (.call .key fun _ => {}))))) (((({}, {}, {}), {}, False), .start _, ()), fun _ _ => none, {}) =
      (fun r => (r.1, r.2.1, r.2.2, {})) <$> port ((fun r => (some r.1, r.2, fun _ _ => none)) <$>
        inside U w t Q key (.inr (.inl (.late (.call .key fun _ => {})))) ((({}, {}, {}), {}, False), .start _, ())) := by
    show _ <$> port (if Ledger.Gone _ then _ else _) = _
    rw [if_neg (show ¬ Ledger.Gone (X := X) (.late (.call .key fun _ => {})) from id)]
  rw [raider, serve_seq, serve_call, first, inside_key, haul]
  simp only [serve_hash, via_bind, port_via, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind]
  simp only [forgery, Knit.routed, lift, via_bind, via_map, via_via, via_call, bind_map_left, Option.bind_some]
end Looting
open Looting

/-- **The game with joined accounts and the run on messages can be won.** For each profile, setting, data of both parts, pair of sets, cap and sampler, the forger with no bound on its
work, which makes one move beside its calls of the hash, wins exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem joined_winnable {p : Profile} {X : Firm p} (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ)
    (ν : Shares → PMF Pair) : let won := (J.Y.Γ.beside p.N False (J.oracles C (fun _ => unif Out) ν)).Pr (whole U Q fun _ => raider J C)
    won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ won := by
  intro won
  have e : won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    show ENNReal.toReal (Env.law _ _ True) = _
    rw [Knitting.Ending.whole_eq, Env.law_sample_seq, ← mean_ind_true, mean_bind, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      simp only [tested_eq, Env.law_sample_seq, PMF.bind_const, beside_lift]
      rw [Knitting.oracles_eq (J := J) (C := C) (fun _ => unif Out, ν), Env.law_random, mean_congr (g' := fun _ => ind (KeyTest key.2)) _ fun a ha => ?_, mean_const]
      obtain ⟨g, -, ha⟩ := fixed_of_lazy _ ha
      rw [Knitting.Blinding.fixed_routed, Pairs.fixed_lift, ← bind_pure_comp] at ha
      obtain ⟨a', ha', ha⟩ := Pairs.mem_seq.1 ha
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
      rw [or_false, propext (haul_iff U.1 Q key (Stock.key_short s).1 (Stock.key_short s).2 _ a' ha')]
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end RobustTables.Witness.Knitted
