import SpongeEnd.Light
import SpongeEnd.JoinStep
import SpongeEnd.JoinPass
import MoulinBinary.Join
import AdaptiveBinary.WrapLe
/-! One step over the permutation against one step of the program over the five functions, and the calls that the latter needs. -/
namespace Threshold.Moulin.Perm
open Skel Skel.Dist Classical Lang Orc Processor Sponge On
open KCode.Ora (asking)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {at_ : ι → Nat} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {w : World Store} {π : Sponge.St → Sponge.St} {c : CmdOn ι}
theorem unhash_see (m : Machine XQ Store) (t : Events) : (unhash t).map (see m) = unhash (t.map (see m)) := by
  unfold unhash
  rw [List.filter_map]
  congr 2; funext v; cases v <;> rfl
theorem answerP_nil : answerP tr c (.seen []) = some (.seen []) := by rw [answerP, answer_nil]; rfl
theorem long_le (c : CmdOn ι) : long c.1 ≤ off B code c + c.1.isXof := by
  by_cases z : off B code c + c.1.isXof = 0
  case neg => exact Nat.le_trans (show _ ≤ 1 by unfold long; repeat' split <;> try omega) (Nat.pos_of_ne_zero z)
  have len : ∀ {i H l}, unfit (B i) code H l = 0 → ∀ x ∈ l, x.length ≤ 2 ^ 31 := fun h x hx => by
    have := ((fit_of h).2 x hx).1
    rwa [Octets.nat, List.length_map] at this
  obtain ⟨q, i, H⟩ := c
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
  cases q with
  | xof p => cases z
  | start p e o a b inp coins =>
    have z : unfit (B i) code H [inp, coins] + a / 2 ^ 31 + b / 2 ^ 31 = 0 := z
    have := len (show unfit (B i) code H [inp, coins] = 0 by omega)
    exact if_pos ⟨this _ (by simp), this _ (by simp), by omega, by omega⟩
  | call j e inp msg => exact if_pos ⟨len z _ (by simp), len z _ (by simp)⟩
  | hear p inp => exact if_pos (len z _ (by simp))
  | _ => rfl
theorem caller_ok (h : off B code c = 0) {e} (he : On.called c.1 = some e) : c.2.2.Ok (B c.2.1) code := by
  obtain ⟨q, i, H⟩ := c
  cases q with
  | start p e o a b inp coins => exact (fit_of (Nat.add_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 h).1).1).1
  | make | call | hear => exact (fit_of h).1
  | _ => cases he

variable (L : Light code) (hW : ∀ d, (W d).Fit) (hw : On.Short w)
include L hW hw
theorem step_spends (O : Oracle) {l : Nat} {q : Cmd XQ} (hq : long q = 0) :
    Five.Spends (Five.Upto (depth l)) O (fun r => On.Short r.2) (step (codeMachine (text code)) W w q) [] (2 ^ 33) :=
  step_cases (code := fun e => asking (code e)) (x := fun _ _ _ => .ret []) (O := O)
    (R := fun _ y => Five.Spends (Five.Upto (depth l)) O (fun r => On.Short r.2) y [] (2 ^ 33))
    ⟨fun _ k => ⟨.nil _, k⟩, fun _ _ _ k => .coin k, fun e _ _ _ _ s _ _ k => .map ((L.spends O e l s).mono (Nat.le_refl _) fun t z => (k t z).1)⟩
    L.asking hw hW hq
theorem step_covers (hB : ∀ i, InPlaceOn (at_ i) (B i) code (· = .make) (tr i)) (hπ : Holds pinned π) (hc : off B code c + c.1.isXof = 0) :
    Covers π On.Short (·.flag = true) (answerP tr c) (step (machineP B code at_ π c.2) W w c.1) (step (codeMachine (text code)) W w c.1) := by
  refine step_cases (code := fun e => asking (code e)) (x := (machineP B code at_ π c.2).exec) (O := Five.sponge π)
    (R := Covers π On.Short (·.flag = true) (answerP tr c)) ⟨fun v k g g' _ h2 _ => ?_, fun d f f' k g g' h1 h2 h3 => ?_,
      fun e s y fin he hs hb k1 k2 g g' h1 h2 h3 => ?_⟩ L.asking hw hW (Nat.le_zero.1 (hc ▸ long_le c))
  · rw [under_ret, under_ret]; exact h2 _ _ _ k answerP_nil
  · rw [under_coin, under_coin]; exact E_mono_supp fun b hb => k b hb g g' h1 h2 h3
  have sm := (under_sizes hs (by omega)).1
  have g2 : Gives (Five.sponge π) ((prog fun e => asking (code e)).exec e s y)
    (trace (Five.sponge π) (opened (asking (code e))) [s.1, s.2, y.inp, y.msg, y.priv, y.coins]) := events_gives ..
  have k2 := k2 _ rfl
  rw [gives_under (g2.map _)]
  by_cases bad : (trace (Five.sponge π) (opened (asking (code e))) [s.1, s.2, y.inp, y.msg, y.priv, y.coins]).any (·.isFault) = true
  · refine Rat.le_trans (E_le_const _ zero_le_one' fun r _ => h1 r) (h3 _ _ ?_ (k2.2 bad))
    rw [answerP, answer_seen he, any_see, if_pos bad]; rfl
  have hn : Ev.fault ∉ trace _ _ _ := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
  cases hf : (asking (code e)).head.fits 0 ([s.1, s.2, y.inp, y.msg, y.priv, y.coins].map (·.length))
  · exact absurd (by rw [trace_of_not_fits _ (opened (asking (code e))) _ hf]; exact List.mem_cons_self) hn
  have op := trace_opened (Five.sponge π) _ _ _ _ _ _ _ hf
  rw [L.eq] at hf
  obtain ⟨a1, a2⟩ := hB c.2.1 π (hπ.2 (firstBlock, keccakF firstBlock) List.mem_cons_self) e _ _ (c.2.2.junk e _) _ (caller_ok (by omega) he e _ sm hf)
    (fun z => by rw [(hb z).1, (hb z).2]; rfl) (fun m => hn (op ▸ List.mem_append_right _ m)) (L.few _ e sm)
  have g3 : Gives (sponge π) ((machineP B code at_ π c.2).exec e s y)
    (settle s (c.2.2.eventsOn (at_ c.2.1) π (B c.2.1) code e [s.1, s.2, y.inp, y.msg, y.priv, y.coins])) := rfl
  unfold Caller.eventsOn Caller.call at g3
  rw [show (([s.1, s.2, y.inp, y.msg, y.priv, y.coins].getD 0 [], [s.1, s.2, y.inp, y.msg, y.priv, y.coins].getD 1 []) : Store) = s from rfl] at a1 a2
  generalize settle _ _ = u at g3 a1 a2
  rw [gives_under (g3.map _), k1 u _ (by rw [op, noLeak_append]; exact a1) hn]
  refine h2 _ _ _ k2.1 ?_
  rw [answerP, answer_seen he, any_see, if_neg bad,
    feed_map _ (fun _ => rfl) (fun x h l => by cases x <;> first | exact absurd rfl (h _) | exact nofun), a2, unhash_see, op]
  rfl
omit L hW hw
theorem won_narrow (m : Machine XQ Store) (o : Forgery) : Skel.Asks Narrow (won m W w Fips.verify o) := by
  unfold won
  repeat' split
  all_goals first | exact LazyTools.asks_map (verify_narrow ..) _ | trivial
theorem won_spends (O : Oracle) (m : Machine XQ Store) {o : Forgery} {l : Nat} (h : o.2.1.length ≤ l) :
    Five.Spends (Five.Upto (depth l)) O (fun _ => True) (won m W w Fips.verify o) [] (2 ^ 33 + l / 136) := by
  have b : ∀ x : Octets, IsBytes x.nat := fun x => (Upto.nat (Nat.le_refl x.length)).2
  have k := (Full.verify_spends5 (O := O) ⟨b o.1, b o.2.1, b o.2.2⟩ (K := depth l)
    (by rw [Octets.nat, List.length_map, depth]; omega)).mono (m := 2 ^ 33 + l / 136)
    (by rw [Octets.nat, List.length_map]; omega) fun _ z => z
  unfold won
  repeat' split
  all_goals first | exact ⟨.nil _, trivial⟩ | exact .map k
end Threshold.Moulin.Perm
