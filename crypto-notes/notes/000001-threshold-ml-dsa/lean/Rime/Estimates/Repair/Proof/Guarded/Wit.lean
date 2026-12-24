import Rime.Estimates.Proof.Guarded.Wit
import Rime.Estimates.Repair.Proof.Guarded.MaskBase
import Rime.Estimates.Repair.Proof.Guarded.Mass
import Rime.Estimates.Repair.Proof.Guarded.WitBase
import Rime.Estimates.Repair.Proof.Guarded.WitSpec
import Rime.Estimates.Repair.Proof.Via
import Rime.Estimates.Witness.Live.RowGood
import Rime.Proof.Sessions.Eval
open Common.Hop Rime.Estimates.Recorded Rime.Estimates.Strict.Masked
noncomputable section
namespace Rime.Estimates.Repair.Strict.Wit
open Rime.Estimates.Strict Rime.Estimates.Strict.Wit
open Classical Finset Function Common Rime.Estimates.Recorded
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked Rime.Estimates.Repair.Strict.Masked Rime.Estimates.Live
open Shared.Games Shared.GamesRime
open Rime.Live (fine toyScheme toyKem zeroStr)
open Rime.Strict.Wit (mem_draw all_draw all_pure all_inj all_zero ofNat_inj wrap_one some_of)
local notation "fill" => Rime.Strict.Wit.all
attribute [local irreducible] gaussianSample steer cells choose admissible accept keyCheck
variable {ρ : Row} {W : World ρ.n} (τ : Table (Repair.Masked.signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W))
def Pass (last : Dig) (r : Seed) : Prop := handle τ r ≠ last ∧ handle τ r ≠ 0 ∧ r ≠ 0
theorem law_offer (s last) : fixed τ (Strict.Masked.step g a free .offer (s, last)) = (unif Seed).bind fun r => .pure
    (if Pass τ last r then (some (handle τ r), ({ s with offer := handle τ r }, handle τ r), [.offer]) else (none, (s, last), [.offer])) := by
  rw [Strict.Masked.step, if_pos (show free.offer = true from rfl), fx_strict]
  refine congrArg _ (funext fun r => ?_)
  unfold Pass; split <;> rfl
theorem law_commit {u salt o} (h : (∀ k, ((vals τ g a u salt).nonce k).isSome) ∧ Hidden g.toGroup (vals τ g a u salt)) :
    fixed τ (Strict.Masked.step g a free (.commit u salt) (⟨some u, o⟩, u)) = (unif Seed).bind fun r => .pure
    (if Pass τ u r then (some ((vals τ g a u salt).commit, fun k => (Masked.high g.toGroup (vals τ g a u salt) k).wrap + (vals τ g a u salt).pad k, handle τ r),
      (⟨handle τ r, some ((u, salt), .committed)⟩, handle τ r), [.offer, .commit]) else (none, (⟨none, o⟩, u), [.offer, .commit])) := by
  rw [Strict.Masked.step, if_pos ⟨rfl, rfl, rfl⟩, fx_values, if_pos h, fx_strict]
  refine congrArg _ (funext fun r => ?_)
  unfold Pass; split <;> rfl
theorem parts_offer {sure : Prop} (s last) (h : sure → ∀ r, ¬ Pass τ last r) :
    Parts sure (fixed τ (Repair.Masked.step g a free .offer s)) (fixed τ (Strict.Masked.step g a free .offer (s, last)))
      ((s, last), [.offer]) := by
  refine ⟨by rw [Repair.Masked.step, if_pos (show free.offer = true from rfl)]; exact ends_then fun _ => ends_pure rfl, ?_⟩
  rw [law_offer]; split_ifs with k
  · exact all_draw fun r => if_neg (h k r)
  · exact (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_pure_iff ..).2 (if_neg fun z : Pass τ last 0 => z.2.2 rfl).symm⟩
theorem lax_commit {u salt o} (n : ∀ k, ((vals τ g a u salt).nonce k).isSome) :
    ∀ r ∈ (fixed τ (Repair.Masked.step g a free (.commit u salt) ⟨some u, o⟩)).support, r.1.isSome := by
  rw [Repair.Masked.step, if_pos ⟨rfl, rfl, rfl⟩, fx_values, if_pos n]; exact ends_then fun _ => ends_pure rfl
theorem parts_late {sure : Prop} {u salt o} (n : ∀ k, ((vals τ g a u salt).nonce k).isSome) (e : Hidden g.toGroup (vals τ g a u salt))
    (h : sure → ∀ r, ¬ Pass τ u r) : Parts sure (fixed τ (Repair.Masked.step g a free (.commit u salt) ⟨some u, o⟩))
      (fixed τ (Strict.Masked.step g a free (.commit u salt) (⟨some u, o⟩, u))) ((⟨none, o⟩, u), [.offer, .commit]) := by
  refine ⟨lax_commit τ g a n, ?_⟩
  rw [law_commit τ g a ⟨n, e⟩]; split_ifs with k
  · exact all_draw fun r => if_neg (h k r)
  · exact (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_pure_iff ..).2 (if_neg fun z : Pass τ u 0 => z.2.2 rfl).symm⟩
theorem parts_early {sure : Prop} {u salt o} (n : ∀ k, ((vals τ g a u salt).nonce k).isSome) (e : ¬ Hidden g.toGroup (vals τ g a u salt)) :
    Parts sure (fixed τ (Repair.Masked.step g a free (.commit u salt) ⟨some u, o⟩))
      (fixed τ (Strict.Masked.step g a free (.commit u salt) (⟨some u, o⟩, u))) ((⟨none, o⟩, u), [.commit]) := by
  refine ⟨lax_commit τ g a n, ?_⟩
  have l : fixed τ (Strict.Masked.step g a free (.commit u salt) (⟨some u, o⟩, u)) = .pure (none, (⟨none, o⟩, u), [.commit]) := by
    rw [Strict.Masked.step, if_pos ⟨rfl, rfl, rfl⟩, fx_values, if_neg fun z => e z.2]; rfl
  rw [l]; split_ifs
  exacts [all_pure rfl, (PMF.mem_support_pure_iff _ _).2 rfl]
theorem reveals {u salt S cms sealed o} (i : a.i ∈ S.1) (c : cms a.i = (vals τ g a u salt).commit) :
    Recorded.Ends τ (Repair.Masked.step g a free (.reveal u S cms sealed [] []) ⟨o, some ((u, salt), .committed)⟩) fun r =>
      r.1.isSome ∧ ∃ mu ct, r.2.1 = ⟨o, some ((u, salt), .revealed ⟨S, mu, ct, cms, sealed⟩)⟩ := by
  rw [Repair.Masked.step]
  simp only []
  rw [if_pos ⟨trivial, i, by simp⟩, Recorded.Ends, fx_values, if_pos c]
  exact ends_then fun _ => ends_then fun _ => ends_pure ⟨rfl, _, _, rfl⟩
export Rime.Estimates.Strict.Wit (steer_fine)
theorem signs (hρ : Sign.Coins ρ) (hf : ∀ y, τ (.f y) = fine) (hc : ∀ lab, τ (.own (.coins lab)) = 0) {u salt o sd} {c : Session ρ W}
    (h : ∀ j x, (τ (.h (.commit g.gid j x))).1 = c.commits j) (m : Fin ρ.K) (n : (vals τ g a u salt).nonce m = some 0)
    (k : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (rest a.i a.E (Hop.eval τ (noise (Point.estimate g.sid) id a.i)) c.S) = true) :
    Recorded.Ends τ (Repair.Masked.step g a free (.sign u sd) ⟨o, some ((u, salt), .revealed c)⟩) fun r =>
      r.1.isSome ∧ ∃ f, r.2.1 = ⟨o, some ((u, salt), .flagged f)⟩ ∧ (f.c m).isSome := by
  rw [Repair.Masked.step]
  simp only []
  rw [if_pos trivial]
  refine ends_bind (ends_eval (noDraw_each fun j => by split; exacts [noDraw_call _, trivial])) fun p hp => ?_
  rw [if_pos fun j => by rw [hp, eval_each]; beta_reduce; split; exacts [h j _, rfl]]
  refine ends_bind (ends_eval (noDraw_each fun _ => Rime.Share.noDraw_steer (fun _ => noDraw_call _) ..)) fun q hq => ?_
  obtain ⟨x, e, ex⟩ : ∃ x, q m = some x ∧ x.c = sampleInBall fine := by
    rw [hq, picks, eval_each]; exact steer_fine τ (hash := Masked.fips) hf ..
  rw [if_pos ⟨m, by rw [e]; rfl⟩]
  refine ends_then fun X => ?_
  rw [Recorded.Ends, fx_values]
  refine ends_bind (ends_eval (noise_noDraw _ _ _)) fun Y hY => ?_
  refine ends_bind (ends_eval (noDraw_each fun j => ?_)) fun f hf' => ends_pure ⟨rfl, _, rfl, ?_⟩
  · cases q j
    exacts [trivial, noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial]
  · have : f m = true := by
      rw [hf', eval_each, hY]
      simp only [e, Option.elim, flag, eval_bind, eval_pure, n, Option.getD_some, ex]
      exact (congrArg _ (funext fun j => congrFun (hc _) _)).trans (Sign.accept_rest hρ _ _ k)
    simp [e, this, Option.filter]
theorem answers {u salt o} {f : Flagged ρ W} (m : Fin ρ.K) (h : (f.c m).isSome) :
    Recorded.Ends τ (Repair.Masked.step g a free (.answer u fun k => decide (k = m)) ⟨o, some ((u, salt), .flagged f)⟩) fun r =>
      ∃ y ∈ r.1, ∃ k, (y k).isSome := by
  rw [Repair.Masked.step]
  simp only []
  rw [if_pos ⟨trivial, (card_le_card (t := {m}) fun k hk => by simpa using hk).trans (by simp)⟩]
  refine ends_then fun v => ends_bind (ends_eval (noDraw_each fun j => ?_)) fun z hz => ends_pure ⟨_, rfl, m, ?_⟩
  · cases (f.c j).filter fun _ => decide (j = m)
    · trivial
    · refine noDraw_map _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_bind
        (noDraw_each fun _ => ?_) fun _ => trivial) fun _ => trivial)
      split; exacts [noDraw_map _ (noDraw_call _), trivial]
  · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 h
    simp [hz, eval_each, e, Option.filter]

export Rime.Estimates.Strict.Wit (Knob)
variable (X : Fin 256 → Strings) (κ : Knob)
export Rime.Estimates.Strict.Wit (sess mine)
def table : Table (Repair.Masked.signer ρ W) | .h x => sess κ x | .f _ => fine | .own u => mine ρ (W := W) X κ u | .pair _ u => mine ρ (W := W) X κ u
variable {X} (hX : (∀ k, (highOf ρ.V g.A (X k)).isSome) ∧ Injective fun k => highOf ρ.V g.A (X k)) (u salt)
include hX
theorem nonces (k) : ((vals (table X κ) g a u salt).nonce k).isSome := by
  have := hX.1 (if κ.twin then 0 else .ofNat _ k); rw [highOf, Option.isSome_map] at this; exact this
theorem high_eq (k) : some (Masked.high g.toGroup (vals (table X κ) g a u salt) k) = highOf ρ.V g.A (X (if κ.twin then 0 else .ofNat _ k)) := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (nonces g a κ hX u salt k)
  rw [Masked.high, e, highOf, show gaussianSample _ _ (X (if κ.twin then 0 else .ofNat _ k)) = some x from e]; rfl
theorem twin_iff (h : 2 ≤ ρ.K ∧ ρ.K ≤ 256) : ¬ Injective (Masked.high g.toGroup (vals (table X κ) g a u salt)) ↔ κ.twin := by
  have e := high_eq g a κ hX u salt
  cases t : κ.twin <;> simp only [t, if_true, Bool.false_eq_true, if_false, iff_false, iff_true, not_not] at e ⊢
  · exact fun j k z => ofNat_inj h.2 (hX.2 ((e j).symm.trans ((congrArg some z).trans (e k))))
  · exact fun i => absurd (i (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) (Option.some.inj ((e _).trans (e _).symm))) (by simp)
omit hX
theorem bare_iff (h : 0 < ρ.K) : (∃ j, (vals (table X κ) g a u salt).pad j = 0) ↔ ¬ κ.pad := by
  change (∃ _ : Fin ρ.K, (fun _ => if κ.pad then 1 else 0 : Wrap ρ.t) = 0) ↔ _
  cases κ.pad
  · exact iff_of_true ⟨⟨0, h⟩, rfl⟩ nofun
  · exact iff_of_false (fun ⟨_, e⟩ => wrap_one le_rfl e) (by simp)
export Rime.Estimates.Strict.Wit (hidden_iff)

export Rime.Estimates.Strict.Wit (seat world fair share quorum)
def group : Group (setting row world) := ⟨Estimates.Strict.Wit.group, Estimates.Strict.Wit.group.gid⟩
theorem some_strings : ∃ X : Fin 256 → Strings, X 0 = zeroStr (nonceWidth row) ∧
    (∀ k, (highOf row.V group.A (X k)).isSome) ∧ Injective fun k => highOf row.V group.A (X k) :=
  strings (mass row row_mem) (Figs.rows_fit row row_mem).nonce _ (Option.isSome_iff_exists.2 ⟨0, samp_zeroStr row_good.2.1⟩)
theorem noise_eq (X κ) : Hop.eval (table X κ) (noise (Point.estimate group.sid) id share.i) = fun _ => noiseStr row 0 := by
  funext j
  simp only [noise, eval_bind, eval_each]
  split <;> rfl
export Rime.Estimates.Strict.Wit (one_ne)
theorem lives : Lives := by
  obtain ⟨X, X₀, hX⟩ := some_strings
  let κ : Knob := ⟨none, false, fill 48 1, true⟩
  let m : Fin row.K := ⟨0, by decide⟩
  have rdy : ready share.i share.E (fun _ => noiseStr row 0) = true := row_good.ready _
  refine ⟨row, row_mem, row_hinted, world, fair, table X κ, group, share, fun Y hY => ?_, fill 64 1, 0, quorum, 0, 0, [], [], 0,
    fun k => decide (k = m), ?_⟩
  · rw [ends_eval (noise_noDraw _ _ _) Y hY, noise_eq]; exact rdy
  have p₁ : Pass (table (W := world) X κ) 0 (fill 48 1) := ⟨mt all_zero.1 (by decide), mt all_zero.1 (by decide), one_ne⟩
  have p₂ : Pass (table (W := world) X κ) (fill 64 1) (fill 48 2) :=
    ⟨mt all_inj.1 (by decide), mt all_zero.1 (by decide), mt all_zero.1 (by decide)⟩
  have hid : Hidden group.toGroup (vals (table X κ) group share (fill 64 1) 0) := (hidden_iff ..).2
    ⟨not_not.1 (mt (twin_iff _ _ κ hX _ _ (by decide)).1 nofun), one_ne, mt (bare_iff _ _ κ _ _ (by decide)).1 (by simp [κ])⟩
  refine ⟨_, law_offer (table X κ) group share _ _ ▸ mem_draw _ (fill 48 1), by rw [if_pos p₁]; exact ⟨_, rfl, trivial⟩, ?_⟩
  rw [if_pos p₁]
  refine ⟨_, law_commit _ _ _ ⟨nonces _ _ κ hX _ _, hid⟩ ▸ mem_draw _ (fill 48 2), by rw [if_pos p₂]; exact ⟨_, rfl, trivial⟩, ?_⟩
  rw [if_pos p₂]
  have mem : share.i ∈ quorum.1 := by decide
  obtain ⟨r, hr, y, mu, ct, e⟩ := some_of (ends_map (f := fun r => (r.1, (r.2.1, fill 64 2), r.2.2))
    (reveals (table X κ) group share (u := fill 64 1) (salt := 0) (S := quorum) (cms := 0) (sealed := 0) (o := some (fill 64 2)) mem rfl)
    (P' := fun r => r.1.isSome ∧ ∃ mu ct, r.2.1 = (⟨some (fill 64 2), some ((fill 64 1, 0), .revealed ⟨quorum, mu, ct, 0, 0⟩)⟩, fill 64 2))
    fun r ⟨y, _, _, e⟩ => ⟨y, _, _, congrArg (·, fill 64 2) e⟩)
  refine ⟨r, hr, ⟨_, Option.get_mem y, trivial⟩, ?_⟩
  rw [e]
  obtain ⟨r', hr', y', f, e', hf⟩ := some_of (ends_map (f := fun r => (r.1, (r.2.1, fill 64 2), r.2.2))
    (signs (table X κ) group share row_coins (fun _ => rfl) (fun _ => rfl) (u := fill 64 1) (salt := 0) (o := some (fill 64 2)) (sd := 0)
      (c := ⟨quorum, mu, ct, 0, 0⟩) (fun _ _ => rfl) m (X₀ ▸ samp_zeroStr row_good.2.1 : gaussianSample _ _ (X 0) = some 0)
      (by rw [noise_eq]; exact (of_decide_eq_true rdy).2 _ mem))
    (P' := fun r => r.1.isSome ∧ ∃ f, r.2.1 = (⟨some (fill 64 2), some ((fill 64 1, 0), .flagged f)⟩, fill 64 2) ∧ (f.c m).isSome)
    fun r ⟨y, f, e, h⟩ => ⟨y, f, congrArg (·, fill 64 2) e, h⟩)
  refine ⟨r', hr', ⟨_, Option.get_mem y', trivial⟩, ?_⟩
  rw [e']
  obtain ⟨r'', hr'', y''⟩ := some_of (ends_map (f := fun r => (r.1, (r.2.1, fill 64 2), r.2.2))
    (answers (table X κ) group share (u := fill 64 1) (salt := 0) (o := some (fill 64 2)) m hf)
    (P' := fun r => ∃ y ∈ r.1, ∃ k, (y k).isSome = true) fun _ y => y)
  exact ⟨r'', hr'', y'', trivial⟩
export Rime.Estimates.Strict.Wit (knob)
theorem control (t : Test) (commit : Bool) (h : commit ∨ t = .draw ∨ t = .last ∨ t = .zero) : Control t commit := by
  obtain ⟨X, -, hX⟩ := some_strings
  have alone (r t') (n : t' ≠ .draw) :
      Fails (table X (knob t)) group (fill 64 2) (vals (table X (knob t)) group share (fill 64 2) 0) r t' ↔ t' = t := by
    have a : fill 64 1 ≠ fill 64 2 := mt all_inj.1 (by decide)
    have b : fill 64 1 ≠ 0 := mt all_zero.1 (by decide)
    have c : fill 64 2 ≠ 0 := mt all_zero.1 (by decide)
    cases t' with
    | draw => exact absurd rfl n
    | last => cases t <;> simp [Fails, table, sess, knob, a, c.symm]
    | zero => cases t <;> simp [Fails, table, sess, knob, b, c]
    | twin => rw [Fails, twin_iff _ _ _ hX _ _ (by decide)]; cases t <;> simp [knob]
    | sd => change (knob t).sd = 0 ↔ _; cases t <;> simp [knob, one_ne]
    | bare => rw [Fails, bare_iff _ _ _ _ _ (by decide)]; cases t <;> simp [knob]
  refine ⟨row, row_mem, world, fair, table X (knob t), group, share, fill 64 2, 0, _,
    (congrArg _ (bind_pure _).symm).trans (fx_values _ _ _ _ _ pure), alone, ?_⟩
  have off (k : t = .last ∨ t = .zero) (r) : ¬ Pass (table (W := world) X (knob t)) (fill 64 2) r := fun z =>
    k.elim (fun e => z.1 ((alone r .last nofun).2 e.symm)) fun e => z.2.1 ((alone r .zero nofun).2 e.symm)
  have n := nonces group share (knob t) hX (fill 64 2) 0
  have hid (k : t = .draw ∨ t = .last ∨ t = .zero) : Hidden group.toGroup (vals (table X (knob t)) group share (fill 64 2) 0) :=
    (hidden_iff ..).2 ⟨by_contra fun z => by cases (alone 0 .twin nofun).1 z; simp at k,
      fun z => by cases (alone 0 .sd nofun).1 z; simp at k, fun z => by cases (alone 0 .bare nofun).1 z; simp at k⟩
  intro x o
  by_cases k : t = .draw ∨ t = .last ∨ t = .zero
  · rw [if_pos k]
    cases commit
    · exact parts_offer _ _ _ _ _ fun n => off (k.resolve_left n)
    · exact parts_late _ _ _ n (hid k) fun n => off (k.resolve_left n)
  · rw [if_neg k]
    obtain rfl : commit = true := h.resolve_right k
    refine parts_early _ _ _ n ?_
    rw [hidden_iff]
    cases t with
    | twin => exact fun z => (alone 0 .twin nofun).2 rfl z.1
    | sd => exact fun z => z.2.1 ((alone 0 .sd nofun).2 rfl)
    | bare => exact fun z => z.2.2 ((alone 0 .bare nofun).2 rfl)
    | _ => simp at k
theorem controls : Controls := by
  simp only [Controls, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact control _ _ (by simp)
end Rime.Estimates.Repair.Strict.Wit
