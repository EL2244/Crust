import Refine.Freshet.Witness.Blame.UnnamedRun
import Refine.Freshet.Witness.Honest.Live
/-! # A run with two cheaters meets the premises -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (range_map_get take_get! candidate)
open Refine.RangeKeys.Honest (length_flatMap field_body body_length)
open Refine.RangeKeys.Spec (Vals cut pack numbers bodyOf inner)
open Refine.Nilas (byteList bodyBytes field label)
open Fips204.Keccak (cshake256)
open Check (set_get)
open Sharing
variable {R : Run} {out : Deal}

/-- A party reads the plan that the coordinator writes. -/
theorem plan_read {g : Group} (hs : g.s.Ok) {sh : Shape} {S : List ℕ} (hS : g.s.Rising S) {π : Plan} (ok : π.Ok g sh S) :
    readPlan g sh S (π.sums.flatMap bodyBytes ++ byteList π.makers ++ byteList π.passing) = .ok π := by
  obtain ⟨k1, k2, nd, k3, sub, ks⟩ := ok
  have small : ∀ j ∈ S, j ≤ 128 := fun j hj => (hS.2 j hj).2.trans hs.2
  have bk : (byteList π.makers).length = g.s.f + 1 := by rw [byteList, List.length_map, k1]
  have bs : (π.sums.flatMap bodyBytes).length = 4416 * sh.keys := by rw [length_flatMap fun _ _ => body_length _, ks]
  generalize hx : π.sums.flatMap bodyBytes ++ byteList π.makers ++ byteList π.passing = x
  have K : numbers (cut x (4416 * sh.keys) (g.s.f + 1)) = π.makers := by
    rw [← hx, Refine.RangeKeys.Bridge.cut_append _ _ _ bs bk]
    exact Greet.numbers_list fun j hj => small j (sub (k3 hj))
  have P : numbers (x.drop (4416 * sh.keys + (g.s.f + 1))) = π.passing := by
    rw [← hx, List.drop_left' (by rw [List.length_append, bs, bk])]
    exact Greet.numbers_list fun j hj => small j (sub hj)
  have len : 4416 * sh.keys + (g.s.f + 1) ≤ x.length := by rw [← hx, List.length_append, List.length_append, bs, bk]; omega
  have fld : ∀ k < sh.keys, ∀ i : Fin (6 * 256), field 23 (x.drop (4416 * k)) i = (π.sums[k]! i).val := fun k hk i => by
    obtain ⟨z, e⟩ := drop_flatMap (f := bodyBytes) (fun _ _ => body_length _) (ks ▸ hk) (byteList π.makers ++ byteList π.passing)
    rw [← hx, List.append_assoc, e, field_body]
  have sums : ((List.range sh.keys).map fun k => bodyOf (x.drop (4416 * k))) = π.sums := by
    refine List.ext_getElem (by rw [ks, List.length_map, List.length_range]) fun k a b => funext fun i => ?_
    rw [List.getElem_map, List.getElem_range, bodyOf, fld k (ks ▸ b), ZMod.natCast_zmod_val, getElem!_pos π.sums k b]
  simp only [readPlan, K, P, sums]
  rw [if_neg (not_or.2 ⟨by omega, fun ⟨k, hk, i, hi, c⟩ => absurd ((fld k hk ⟨i, hi⟩).trans_lt (ZMod.val_lt _)) (not_lt.2 c)⟩),
    if_pos ⟨k2, nd, sub, k3⟩]
theorem plan_bytes {O : Oracles} {g : Group} {j : Judging} {es : List Examined} {seed : Bytes} {p : Prepare.Planned} {plan : Bytes}
    (e : j.plan O g es seed = .ok (p, plan)) : plan = p.plan.sums.flatMap bodyBytes ++ byteList p.plan.makers ++ byteList p.plan.passing ∧
      p.counted.dealers = j.counted.dealers ∧ p.counted.dealt.shape = j.counted.dealt.shape := by
  unfold Judging.plan at e
  dsimp only at e
  split at e <;> cases e
  exact ⟨rfl, rfl, rfl⟩
theorem inner_bump {r : Vals} (h : 0 < r.length) (u : Vals) : inner (r.set 0 (r[0]! + 1)) u = inner r u + u[0]! := by
  obtain ⟨n, hn⟩ : ∃ n, r.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  rw [Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner, List.length_set, hn, Finset.sum_range_succ', Finset.sum_range_succ',
    set_get _ _ _ h, if_pos rfl, Finset.sum_congr rfl fun k _ => by rw [set_get _ _ _ h, if_neg (Nat.succ_ne_zero k)]]
  ring

/-! ## Rounds 7 and 8 -/

/-- The tags of all parties on d, as party l expects them. -/
def valid (R : Run) (l : ℕ) (d : Bytes) : Bytes := (List.range R.g.s.n).flatMap fun j => echoTag R.O (R.linksOn five l).back[j]! d
theorem hold_valid (h : Seven R) {l : ℕ} (hl : l ∈ five) (d : Bytes) : (R.linksOn five l).hold R.O R.g d (valid R l d) = .ok () := by
  have len : ∀ j < R.g.s.n, (echoTag R.O (R.linksOn five l).back[j]! d).length = 32 := fun _ _ => bytesG_length ..
  rw [Links.hold, if_neg (not_not.2 (show (valid R l d).length = _ from flat_length len)), if_pos]
  refine le_of_le_of_eq ?_ (congrArg (1 + ·.length) (List.filter_congr (p := fun j => j + 1 ≠ l ∧ (R.linksOn five l).heard[j]! = true)
    fun j hj => decide_eq_decide.2 (and_congr_right fun _ => (and_iff_left (flat_cut len (List.mem_range.1 hj))).symm)))
  simp only [Run.linksOn, Run.on, h.n]
  fin_cases hl <;> decide
section
variable {seed plan : Bytes} {p : Prepare.Planned}
theorem seen_planned (h : Seven R) (F : Forged R out) (e : (judging R out).plan R.O R.g (results R.O R.g (judging R out)) seed = .ok (p, plan))
    {l : ℕ} (hl : l ∈ five) : Seen R l (.planned (holds R out l) (ask R) p plan) := .plans seed (seen_judging h F hl seed) e
variable {j : Judging} {es : List Examined} (h : Seven R) (e : j.plan R.O R.g es seed = .ok (p, plan))
  (hj : j.counted.dealers = five ∧ j.counted.dealt.shape = R.sh) (P : ∀ l ∈ five, Seen R l (.planned (holds R out l) (ask R) p plan))
include h e hj P
theorem answers {l : ℕ} (hl : l ∈ five) : ∃ reply, ∀ last : List Bytes, last[l - 1]! = reply →
    Answers R.O R.g (holds R out l) (ask R) plan last := by
  obtain ⟨s, a, b⟩ := sends (out := out) h hl
  obtain ⟨-, ok, -⟩ := (P l hl).planned_curve h.ok h.std.lengths [] []
  obtain ⟨e₁, e₂, e₃⟩ := plan_bytes e
  rw [e₂, e₃, hj.1, hj.2] at ok
  have on : s.earlier.session.on R.g = .ok () := by rw [b]; exact if_pos rfl
  have read : readPlan R.g s.earlier.session.shape s.earlier.counted plan = .ok p.plan := by
    rw [b, e₁]; exact plan_read h.ok h.rises.1 ok
  let dg := planDig R.O s.earlier.deal plan
  have hold : s.earlier.held.links.hold R.O R.g dg (valid R l dg) = .ok () := by rw [b]; exact hold_valid h hl _
  have echo : s.echo R.O R.g plan = .ok (⟨s, p.plan, dg⟩, s.earlier.held.links.echo R.O dg) := by
    simp only [Spared.echo, on, read, bind, Except.bind]; rfl
  obtain ⟨⟨o, reply⟩, opens⟩ : ∃ z, PlanEchoed.open R.O R.g ⟨s, p.plan, dg⟩ (valid R l dg) = .ok z := by
    simp only [PlanEchoed.open, on, hold, bind, Except.bind]; exact ⟨_, rfl⟩
  exact ⟨reply, fun last el => ⟨_, s, _, _, _, o, a, echo, by rw [(holds_parts l).1]; exact el.symm ▸ opens⟩⟩
/-- Round 8, with a false row of party 6. -/
theorem unlocks {s₈ : Bytes} (hw : ∀ n, 0 < n → (coins R.O s₈ n)[0]! ≠ 0) : ∃ last, (∀ l ∈ five, Answers R.O R.g (holds R out l) (ask R) plan last ∧
    Unlocks R.O R.g (R.drawn l) R.low (holds R out l) (ask R) p plan last s₈) ∧
      (eighth R.O p last s₈ (keyRow R.g R.low p)).liars R.g = [6] := by
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  choose! reply hr using fun l (hl : l ∈ five) => answers h e hj P hl
  let r := keyRow R.g R.low p 6
  let last := R.on (five ++ [6]) (fun l => if l = 6 then pack (r.set 0 (r[0]! + 1)) else reply l) []
  have ans : ∀ l ∈ five, Answers R.O R.g (holds R out l) (ask R) plan last := fun l hl =>
    hr l hl last ((on_mem h.rises.2 _ _ (List.mem_append_left _ hl)).trans (if_neg (h.honest hl).2.2.1))
  obtain ⟨-, ok, curve⟩ := (P 1 (by decide)).planned_curve h.ok h.std.lengths last s₈
  generalize hρ : eighth R.O p last s₈ (keyRow R.g R.low p) = ρ at curve
  have parts : ρ.replies = last ∧ ρ.count = ρ.len ∧ ρ.w = coins R.O s₈ (2 * ρ.len) ∧ ρ.right = keyRow R.g R.low p ∧ 0 < ρ.len := by
    subst hρ
    refine ⟨rfl, rfl, rfl, rfl, Nat.mul_pos (by decide) (Nat.add_pos_right _ (List.length_pos_of_mem (ok.2.2.2.1 (Laying.pick_mem
      (l := p.plan.makers) (i := 0) (by rw [ok.1]; omega)))))⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := parts
  have rl : r.length = ρ.len := curve.1 6
  have six : ρ.row 6 = some (r.set 0 (r[0]! + 1)) := by
    rw [Round.row, p1, p2, show last[6 - 1]! = pack (r.set 0 (r[0]! + 1)) from on_mem h.rises.2 _ _ (l := 6) (by decide),
      readVals_pack (by rw [List.length_set, rl])]
    exact congrArg some (List.take_of_length_le (by rw [List.length_set, rl]))
  have apart : inner (r.set 0 (r[0]! + 1)) (ρ.w.take ρ.len) ≠ inner r (ρ.w.take ρ.len) := fun c => by
    rw [inner_bump (rl ▸ p5), take_get! _ _ _ p5, p3, add_eq_left] at c
    exact hw _ (by omega) c
  obtain ⟨a, b⟩ := near_of (ρ := ρ) (L := [6]) h.rises.1 ⟨List.pairwise_singleton .., fun l hl => h.rises.2.2 l (List.mem_append_right _ hl)⟩
    (by rw [f2]; decide) (by rw [f2]; decide)
    (fun l hl => by
      rw [p4, ← hρ]
      exact (stays R.O R.g h.ok h.std.lengths _ _ _).2.2.1 _ _ _ _ _ s₈ (P l hl) (ans l hl))
    (fun l hl => by
      rw [List.mem_singleton.1 hl, p4]
      exact ⟨_, six, fun c => apart (congrArg (inner · _) c)⟩)
    fun l hl n₁ n₂ => by
      rw [Round.row, p1, p2, show last[l - 1]! = [] from (on_at _ _ hl).trans (if_neg fun m => (List.mem_append.1 m).elim n₁ n₂),
        read_nil p5]
      rfl
  refine ⟨last, fun l hl => ⟨ans l hl, .inr (ans l hl), hρ ▸ b, hρ ▸ fun i hi v hv => ?_⟩, hρ ▸ a⟩
  rw [a, List.mem_singleton] at hi
  subst hi
  rw [← Option.some.inj (six.symm.trans hv), p4]
  exact .inl apart
end

theorem lives_on (h : Seven R) (F : Forged R out) (s₇ : Bytes) {seed : Bytes} (hw : ∀ n, 0 < n → (coins R.O seed n)[0]! ≠ 0) :
    let j := judging R out; let x := holds R out 1
    ∃ p plan last, j.plan R.O R.g (results R.O R.g j) s₇ = .ok (p, plan) ∧
      (Seen R 1 (.planned x (ask R) p plan) ∧ ∀ i ∈ R.g.s.parties, i ∈ p.counted.dealt.named ↔ i ∈ [7]) ∧ 1 ∈ p.plan.passing ∧
      Answers R.O R.g x (ask R) plan last ∧ Unlocks R.O R.g (R.drawn 1) R.low x (ask R) p plan last seed ∧
      (eighth R.O p last seed (keyRow R.g R.low p)).liars R.g = [6] ∧ (Seen R 1 (.opened (p.open R.O R.g last seed)) ∧
      ∀ i ∈ R.g.s.parties, i ∈ (Stage.opened (p.open R.O R.g last seed)).names ↔ i ∈ [6, 7]) ∧ ∃ t, p.open R.O R.g last seed = .ok t := by
  intro j x
  obtain ⟨good, none, dealers⟩ := results_facts h F
  obtain ⟨⟨p, plan⟩, e⟩ : ∃ z, j.plan R.O R.g (results R.O R.g j) s₇ = .ok z := by
    unfold Judging.plan
    dsimp only
    rw [results_eq, good, dealers, if_neg (by rw [h.n]; decide)]
    exact ⟨_, rfl⟩
  obtain ⟨perm, named⟩ := planned e
  rw [results_eq, good, dealers] at perm
  rw [results_eq, Judging.named, none] at named
  have old : ∀ i ∈ R.g.s.parties, i ∈ p.counted.dealt.named ↔ i ∈ [7] := fun i hi => named ▸ (heard_facts h F).2.1 i hi
  obtain ⟨last, a, b⟩ := unlocks h e ⟨rfl, (left_facts h F).2.1⟩ (fun l hl => seen_planned h F e hl) hw
  have one : 1 ∈ five := by decide
  have seen {l} (hl : l ∈ five) : Seen R l (.opened (p.open R.O R.g last seed)) := .opens last seed (seen_planned h F e hl) (a l hl).2
  have free {l} (hl : l ∈ five) : l ∉ (Stage.opened (p.open R.O R.g last seed)).names :=
    (stays R.O R.g h.ok h.std.lengths _ _ _).1 _ (seen hl)
  refine ⟨p, plan, last, e, ⟨seen_planned h F e one, old⟩, perm.symm.subset one, (a 1 one).1, (a 1 one).2, b, and_assoc.2 ⟨seen one, ?_⟩⟩
  obtain ⟨c, ok, curve⟩ := (seen_planned h F e one).planned_curve h.ok h.std.lengths last seed
  have t := (decodings R.O R.g h.ok last seed (keyRow R.g R.low p)).2 p c ok curve (a 1 one).2.2.1
  revert t free
  rcases p.open R.O R.g last seed with ⟨err, N⟩ | t <;> intro free t
  · obtain ⟨m, hm, rfl, -⟩ := t
    exact absurd List.mem_cons_self (free (perm.subset (ok.2.2.2.1 hm)))
  · refine ⟨fun i hi => ?_, _, rfl⟩
    have new := (t.2 (a 1 one).2.2.2).2
    rw [h.parties] at hi
    by_cases c : i ∈ five
    · exact iff_of_false (free c) (by fin_cases c <;> decide)
    · refine iff_of_true ((new i).2 ?_) (by fin_cases hi <;> simp_all)
      rw [b, old i (h.parties ▸ hi)]
      fin_cases hi <;> simp_all

/-! ## On the standards' hashes -/

set_option maxRecDepth 100000 in
theorem coin_check : ∃ lab : String, (∀ O seed n, coins O seed n = valsG O lab seed 0 n) ∧ label lab ≠ [] ∧ ∀ b ∈ [0, 6],
    let N := Freshet.Run.gN lab (.replicate 64 b) 1
    let c := N / 256 ^ 0 % 256 + 256 * (N / 256 ^ 1 % 256) + 65536 * (N / 256 ^ 2 % 256 % 128); 0 < c ∧ c < q :=
  ⟨_, fun _ _ _ => by rw [coins], by decide, by decide +kernel⟩
theorem first_ne (s : ℕ → Fin 256) (a : 0 < (s 0).val + 256 * (s 1).val + 65536 * ((s 2).val % 128))
    (b : (s 0).val + 256 * (s 1).val + 65536 * ((s 2).val % 128) < q) : ((candidate s 0 (Nat.nth (candidate s 0 · < q) 0) : ℕ) : Fq) ≠ 0 := by
  rw [Nat.nth_zero_of_zero (p := (candidate s 0 · < q)) b]
  exact fun c => Nat.not_dvd_of_pos_of_lt a b ((ZMod.natCast_eq_zero_iff ..).1 c)
/-- The first weight that a seed of zeros or of sixes gives is not zero. -/
theorem coin_ne {s : Fin 256} (hs : s ∈ [0, 6]) (n : ℕ) (hn : 0 < n) : (coins (Honest.oracles cshake256) (.replicate 64 s) n)[0]! ≠ 0 := by
  obtain ⟨lab, e, ne, c⟩ := coin_check
  obtain ⟨a, b⟩ := c s hs
  rw [← Freshet.Run.g_byte ne _ (by omega), ← Freshet.Run.g_byte ne _ (by omega), ← Freshet.Run.g_byte ne _ (by omega)] at a b
  rw [e, valsG, range_map_get _ hn]
  exact first_ne _ a b

theorem staysLive : StaysLive := fun hw => by
  obtain ⟨grp, g, M, -, l⟩ := Honest.made (G := cshake256) (n := 7#usize) hw ⟨by decide, by decide⟩ rfl expands
  obtain ⟨x, -, -, -, -, -, -, -, U, n, hs, -⟩ := id M
  have n : g.s = ⟨7⟩ := congrArg Setting.mk n
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all U.group.setting.ok (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg l).toDeals, n, S.trans (by rw [n]; rfl), fun _ _ _ => rfl⟩
  obtain ⟨out, F⟩ := forged h
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h F
  have eO : R.O = Honest.oracles cshake256 := hR ▸ rfl
  have eS : R.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩ := hR ▸ sh
  obtain rfl : R.g = g := hR ▸ rfl
  have one : 1 ∈ five := by decide
  have start : Seen R 1 (.checking (kept R out) (holds R out 1)) := .starts (facing_holds h F one) (by rw [kept_named]; nofun)
  have hears : Hears R.O R.g (R.drawn 1) (R.deal 1) (kept R out) (holds R out 1) 1 (holds R out 1).check.2 := (if_pos rfl).mpr rfl
  obtain ⟨-, s2, s3, -⟩ := settles h F
  refine ⟨_, R.O, grp, R.g, R.drawn 1, R.deal 1, R.low, kept R out, holds R out 1, counted R out, ask R, replies R, .replicate 64 6,
    .replicate 64 7, .replicate 64 0, judging R out, Blame.shows R, eO ▸ Honest.hashed fun _ _ => rfl, eO ▸ M, rfl,
    (left_facts h F).2.1.trans eS, by decide, ⟨start, fun p _ => by rw [Stage.names, kept_named]⟩, hears,
    ⟨.hears _ _ start hears, fun p hp => heard_eq h ▸ (heard_facts h F).2.1 p hp⟩, ⟨seen_counted h F one, (heard_facts h F).2.1⟩, ?_,
    opens_eq h F _, sifts h F one _, false_sums h F one, ⟨by rw [results_eq, (settles h F).1]; decide, fun m => by
      simpa using ((heard_facts h F).2.1 6 (h.mem (l := 6) (by omega) (by omega)).2).1 m⟩, shown_six h F,
    ⟨rfl, bare_six h F, .exposes _ _ (seen_judging h F one []) (bare_six h F), exposed_six h F⟩,
    ⟨.settles _ _ _ (seen_judging h F one []) (shown_six h F), fun p hp => ?_⟩, lives_on h F _ (eO ▸ coin_ne List.mem_cons_self)⟩
  · rw [show (replies R)[0]! = answer R 1 from on_mem h.rises.2 _ _ (l := 1) (by decide)]
    refine List.ne_nil_of_length_pos ?_
    rw [answer, Refine.RangeKeys.pack_length, List.length_append, given_length, Refine.RangeKeys.Spec.packedLen]
    omega
  · rw [results_eq, s2, Stage.names, Judging.named, (results_facts h F).2.1]
    exact s3 p hp

end Refine.Freshet.Prepare.Unnamed
