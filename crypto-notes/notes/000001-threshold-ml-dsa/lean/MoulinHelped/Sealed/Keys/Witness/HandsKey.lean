import MoulinHelped.Sealed.Keys.Witness.HandsMake
import MoulinHelped.Sealed.Keys.Witness.KeySome
import MoulinHelped.Sealed.Keys.Proof.Rounds
/-! # Three of six machines make the key 0 -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinHelped.Witness.More
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)

/-- Two committees of three machines, at 2 of 3 with f = 1. -/
abbrev six : Setup := ⟨6, 2 ^ 20, 1, 2 ^ 12, 1, 2 ^ 17, ∅, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem six_ok : six.Ok := ⟨(trio_ok 2).1, fun ρ => ⟨((trio_ok 2).2 ρ).1, ((trio_ok 2).2 ρ).2.1,
  ((trio_ok 2).2 ρ).2.2.imp_right fun h => ⟨⟨le_rfl, Nat.lt_succ_self 1⟩, h.2.1, rfl⟩⟩⟩
theorem six_make : (Task.keygen 0 : Task six).Ok := ⟨subset_rfl, ⟨⟨0, by decide⟩, by decide⟩, show six.minBatch 0 ≤ #(six.members 0) by decide, trivial⟩
def sixReplies (n : ℕ) : Broadcast six := if n = 0 then
  { nonces := fun j => if j ∈ six.members 0 then .inl (numbered (Task.keygen 0 : Task six) 0 j) else .inr 0 } else {}
theorem sixReplies_nonce : ∀ j ∈ six.members 0, (sixReplies 0).nonces j = .inl (numbered (Task.keygen 0 : Task six) 0 j) ∧
    ∀ j' i, (sixReplies 0).nonces j' = .inl i → i < #(six.members 0) := keyReplies2_nonce
/-- Two parties of committee 0. -/
abbrev olds : Finset (Party six) := {0, 1}
abbrev short (key : KeyInfo) : Task six := .reshare olds key 1
theorem short_ok {key : KeyInfo} (h : key.committee = 0) : (short key).Ok := by
  simp only [Task.Ok, Task.Enough, Task.parties, Task.committee, h]
  exact ⟨by decide, by decide, by decide, by decide, trivial, by decide⟩
theorem three_deal : #(born six).parties ≤ 2 * (born six).f + 1 := by show #(six.members 0) ≤ 2 * 1 + 1; decide
theorem along_after {G : Setup} {β : Type} {P E n s k} {p : PreCommit G β} (h : Along P E n p) : ∀ γ, p.after γ = .send s k → P (n + γ.length) s := by
  intro γ
  induction γ generalizing n p with
  | nil => cases p <;> intro e <;> cases e; exact h.1
  | cons x γ ih =>
    cases p with
    | send m k => exact fun e => (show n + 1 + γ.length = n + (γ.length + 1) by omega) ▸ ih (h.2 x.1 x.2) e
    | _ => exact fun e => nomatch e
/-- The network makes the key. Its three holders store shares on one line, and the other machines store nothing. -/
theorem made_on : ∃ (key : KeyInfo) (cy : ℕ → Vals) (W : Wire six) (dec : _) (T : Table six) (N : ℕ) (R : _), (key.committee = 0 ∧ key.t = 0 ∧ N ≤ 23) ∧ cut (5912, 2608) (cy 0) = cy 0 ∧ W.Undoes dec ∧
    (∀ j ∈ six.members 0, (∀ y ∈ R j, y.2 = curve 1 cy (six.point j)) ∧ key ∈ (R j).map (·.1)) ∧ (∀ j ∉ six.members 0, R j = []) ∧
    ∀ o, Akin (table Chain.table T 0) o → ∀ M : Task six → Dig → Prop, M (.keygen 0) 0 → ∃ x c d P b E, ran o (meetOn W 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>=
      roundOn W dec 0 (.keygen 0) true >>= roundsOn W dec 0 (.keygen 0) 5) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = (x, c) ∧
      Now o dec 0 (.keygen 0) 0 d M P 0 b E R (fun j => if j ∈ six.members 0 then some key else none) c x := by
  obtain ⟨T, δ, N, κ, key, u, cy, he, hu, out, calm, home, t0, hst, c0, hc⟩ := key_some six_ok rfl (born six) rfl six_make three_deal
    sixReplies sixReplies_nonce rfl Chain.table fun _ _ _ _ => rfl
  obtain ⟨⟨W, dec, hW⟩, slim, -⟩ := decodes six six_ok (by decide)
  let t := born six
  have len : N ≤ 23 := by
    obtain ⟨s, k, e, -⟩ := he.calm.fly (N - 1) (by have := he.long; omega) 0 (by decide)
    have := (along_after (along_keyRun (t := t) (i := 0) nofun six_make) _ e).le
    simp only [List.length_map, L_length, lockK, t] at this; omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by have := he.long; omega⟩
  let D₀ := D t T δ sixReplies (n + 1 + 1)
  let z (k) := within (everyone t) none fun j => firstStore (u j) (lateAt Chain.table t t.parties u (keyQ t D₀) k j).1
  have mem {j} : j ∈ everyone t ↔ j ∈ six.members 0 := by rw [all_born]; rfl
  have last (j) (m : j ∈ six.members 0) : z 8 j = some (key, curve 1 cy (six.point j)) :=
    (if_pos (mem.2 m)).trans (((once_late Chain.table t _ u D₀ j (u j) 8).2 _ _ (hst j)).trans (by rw [hc j m]; rfl))
  refine ⟨key, cy, W, dec, T, n + 1 + 1, fun j => [] ++ (z 1 j).toList ++ (z 2 j).toList ++ (z 3 j).toList ++ (z 4 j).toList ++ (z 5 j).toList ++ (z 6 j).toList ++ (z 7 j).toList ++ (z 8 j).toList, ⟨home, t0, len⟩, c0, hW,
    fun j m => ⟨fun y v => ?_, List.mem_map.2 ⟨_, List.mem_append_right _ (Option.mem_toList.2 (last j m)), rfl⟩⟩,
    fun j m => by simp only [z, within, if_neg (mt mem.1 m)]; rfl, fun o' like M hM => ?_⟩
  · simp only [List.nil_append, List.mem_append, Option.mem_toList, z, within, if_pos (mem.2 m)] at v
    rcases v with ((((((v | v) | v) | v) | v) | v) | v) | v <;> obtain ⟨sh, w, e⟩ := first_mem v <;> exact e.trans (by rw [store_share _ _ _ _ _ w]; exact hc j m)
  obtain ⟨p, rfl⟩ := akin_over like
  set o := laid Chain.table p
  have fit : FitOn W o dec T δ sixReplies (n + 1 + 1) := ⟨akin_flat like, dealers_all t rfl three_deal, rfl, hW,
    akin_wide like, he.calm, fun k v => if_neg v, fun i => (slim 0 i six_make).1⟩
  have brief (j) (m : j ∈ t.parties) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := sixReplies) (n := n + 1 + 1) (by omega) j
    have := yields_after (slim 0 j six_make).2.1 γ
    rw [← e, he.done j m] at this
    simpa [Brief, hu j m] using this j (own' t T δ j)
  choose k ek using fun j => after_one t T δ sixReplies j rfl
  obtain ⟨x₁, c₁, e₁, b₁⟩ := meet_on (W := W) (dec := dec) (p := 0) (t := t) (rid := 0) (M := M) (c := ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩) fit.flat
    ⟨clear_start, fun _ _ ⟨_, _, _, _, _, _, m, _⟩ => (nomatch m), nofun, fun _ => rfl⟩ six_make not_batch hM (akin_name like _) (T := T)
    (fun _ _ _ => (akin_streams like ..).trans (if_pos rfl)) (R := fun _ => []) (v := 0) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨.nil, nofun⟩) (fun i _ => by unfold Desk.holds; split_ifs <;> exact ⟨_, rfl⟩) fun j => ⟨_, rfl, ek j⟩
  obtain ⟨x₂, c₂, e₂, b₂⟩ := befores_on fit hM (b₁.mono (fun j _ m e => ⟨_, _, k j, e, rfl, rfl, rfl, ek j, rfl, rfl⟩)
    (funext fun j => ite_congr rfl (fun _ => by simp only [bodies, nextBody, t, ek]; rfl) fun _ => rfl)
    (funext fun j => by simp only [within, tagSets, Sealed.Seen.echoOf, t, ek, ite_self]) rfl rfl) n (by omega)
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_on (u := u) (D₀ := D₀) fit hM (Nat.succ_ne_zero _) he.done hu (by
    have := L_head t T δ sixReplies (n + 1)
    simp only [D₀, D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl) brief b₂
  have round (k) (hk : k + 1 < 9) {sp e ks} (hs : (keyKinds t).drop k = (e, sp) :: ks) {d l Z c x} (b : AfterOn (W := W) o dec M u D₀ k d l Z c x) :=
    late_on fit hM calm hk brief out (sp := sp) (by
      have (j s k') (v : stage o u D₀ k j = .send s k') : s.spread = sp := by
        have : Kinds ((e, sp) :: ks) (stage o u D₀ k j) := hs ▸ kinds_lq t Chain.table t.parties u D₀ k j
        rw [v] at this
        obtain ⟨_, _, _, e, -, v, -⟩ := this; cases e; exact v
      obtain ⟨i, hi⟩ := six_make.2.1
      obtain ⟨s, k', v, -⟩ := calm.fly k (by omega) i hi
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun w => ⟨i, hi, s, k', v, (this _ _ _ v).trans w⟩, fun ⟨j, _, s, k', v, w⟩ => (this _ _ _ v).symm.trans w⟩) b
  obtain ⟨x₄, c₄, e₄, b₄⟩ := round 0 (by decide) rfl b₃
  obtain ⟨x₅, c₅, e₅, b₅⟩ := round 1 (by decide) rfl b₄
  obtain ⟨x₆, c₆, e₆, b₆⟩ := round 2 (by decide) rfl b₅
  obtain ⟨y₁, d₁, f₁, b₆⟩ := round 3 (by decide) rfl b₆
  obtain ⟨y₂, d₂, f₂, b₆⟩ := round 4 (by decide) rfl b₆
  obtain ⟨y₃, d₃, f₃, b₆⟩ := round 5 (by decide) rfl b₆
  obtain ⟨y₄, d₄, f₄, b₆⟩ := round 6 (by decide) rfl b₆
  obtain ⟨x₇, c₇, f₅, b₇⟩ := round 7 (by decide) rfl b₆
  have e₇ : ran o (roundsOn W dec 0 (.keygen 0) 5 x₆) c₆ = (x₇, c₇) :=
    (ran_then o ((ran_then o ((ran_then o ((ran_then o ((ran_then o (ran_pure o x₆ c₆)).trans f₁)).trans f₂)).trans f₃)).trans f₄)).trans f₅
  refine ⟨x₇, c₇, _, _, _, _, (ran_then o ((ran_then o ((ran_then o e₁).trans ((ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅))).trans e₆)).trans e₇,
    b₇.mono (fun _ _ _ => id) rfl rfl rfl (funext fun j => ?_)⟩
  show (z 8 j).map _ = _
  split_ifs with m
  · rw [last j m]; rfl
  · simp only [z, within, if_neg (mt mem.1 m)]; rfl
end MoulinHelped.Sealed.Keys.Seen
