import Refine.PingoHelped.Proof.Honest.Base
import Refine.Pingo.Proof.Seeds.Make
import Refine.PingoHelped.Proof.ThenKeys
import Refine.PingoHelped.Proof.Honest.Reveal
/-! # One list of seeds gives a crew -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

theorem Ho.word_pair {n : ℕ} (a b : Fin n) : word {a, b} = 2 ^ a.val ||| 2 ^ b.val := Nat.eq_of_testBit_eq fun i => by
  rw [Bool.eq_iff_iff, Sd.testBit_word']
  simp [Nat.testBit_two_pow]
theorem crewed : Crewed := by
  intro Γ k tr S blocks size hr
  have F := Ho.facts hr
  let j : Place Γ := ⟨0, by omega⟩
  refine ⟨⟨{ signerOf k tr S j with blocks, size }, fun i l => k.sigma (2 ^ i ||| 2 ^ l), fun i l => by rw [Nat.or_comm],
    fun p => (signerOf { k with i := S p } tr S p).part⟩, fun p => ?_, fun i b ctx msg out t e => ?_⟩
  · simp only [Crew.at, signerOf, Ho.word_pair]
    rfl
  · unfold Keyed.approve at e
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    rw [run_need] at e1
    split at e1 <;> cases e1
    obtain ⟨_, _, e2, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ := take_ok e2
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨mu, _, e3, e⟩ := bind_ok e
    cases e
    rw [run_orElse] at e3
    refine ⟨mu, by rcases q : muOf tr ctx msg with _ | _ <;> rw [q] at e3 <;> cases e3; rfl, ?_⟩
    rw [List.take_of_length_le (by simp [Signer.keepers])]
    rfl
theorem IsKey.reseed {key} {K : Signer Γ} (h : IsKey key K) (σ) (hσ : ∀ U, K.j ∉ U.1 → K.seed U = σ U) : IsKey key { K with seed := σ } := by
  obtain ⟨g, s, ⟨a, b, c, d, e, l, l1, l2, l3, l4, l5, l6⟩, pr, t⟩ := h
  exact ⟨⟨g.1, g.2, g.3, g.4⟩, s, ⟨a, b, c, d, e, l, l1, l2, l3, l4, l5.trans (List.map_congr_left fun U hU => hσ U ((l2 U).1 hU)), l6⟩, pr, t⟩
theorem Ho.part_same (k k' : Keyed) (tr) (S : Place Γ ↪ Party Γ) (p) (hx : k'.x = k.x) (hi : k'.i = S p) (h1 : k'.sid = k.sid) (h2 : k'.salt = k.salt)
    (hs : ∀ H ∈ k'.held, k'.seed H = k.seed H) : (signerOf k' tr S p).part = (signerOf { k with i := S p } tr S p).part := by
  funext n
  have ka := (held_only (k := { k with i := S p }) hx hi h1 h2 hs).2.2
  have sh (A) : k'.share A = ({ k with i := S p } : Keyed).share A := by
    have mine : k'.mine = ({ k with i := S p } : Keyed).mine := by unfold Keyed.mine; rw [hx, hi]
    unfold Keyed.share
    rw [hx, mine, List.map_congr_left fun G hG => ?_]
    rw [(piece_same (k := { k with i := S p }) hx hi h1 h2 hs G (List.mem_filter.1 hG).2).2]
  simp only [signerOf, Keyed.part, ka, sh, hx]

theorem onList : OnList := by
  intro Γ k k' tr S p key hx hi h1 h3 h2 hs h
  have e3 := Ho.part_same k k' tr S p hx hi h1 h3 hs
  have sg (U : Finset (Party Γ)) (hU : S p ∈ U) : k'.sigma (word U) = k.sigma (word U) := by
    unfold Keyed.sigma
    rw [h2, root_same (k := { k with i := S p }) hx hi h1 hs _ ((Sd.testBit_word U _).2 hU)]
    rfl
  have e1 : (fun q => k'.sigma (word {S p, S q})) = fun q => k.sigma (word {S p, S q}) := funext fun q => sg _ (by simp)
  have e2 : (fun q => k'.sigma (word {S p, q})) = fun q => k.sigma (word {S p, q}) := funext fun q => sg _ (by simp)
  have := h.reseed (fun U => k.sigma (word (Seeds.group S U))) fun U hU => sg _ (Finset.mem_map_of_mem _ (Finset.mem_compl.2 hU))
  rw [show signerOf { k with i := S p } tr S p = { signerOf { k with i := S p } tr S p with part := (signerOf k' tr S p).part } by rw [e3]]
  simp only [signerOf, hx, h2, e1, e2] at this
  exact this

theorem Ho.approve_replies (hr : Γ.row ∈ rows) (k : Keyed) (hk : k.x.row = Γ.row) (ho : k.x.IsOpen) (hf : k.x.forms = 0) (K : Signer Γ) (tr ctx msg : Bytes)
    (hc : ctx.length ≤ 255) (i b : ℕ) (hi : i ∉ K.signers) :
    ∃ out, (({ k with i } : Keyed).approve tr k.kid i ctx msg (K.keepers b)).run = some (.ok (out, [])) := by
  have F := Ho.facts hr
  set l := (K.parties b).take (Γ.row.f + 1) with hl
  have nd : (K.parties b).Nodup := List.nodup_ofFn.2 fun a a' e => Ho.seat_inj K hr b (K.S.injective (Fin.ext e))
  have nl : l.Nodup := nd.sublist (List.take_sublist ..)
  have mem (j) (h : j ∈ l) : j < Γ.row.N ∧ j ∈ K.signers := by
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_take h)
    exact ⟨(K.S _).2, (mem_signers _).2 ⟨_, rfl⟩⟩
  have small : (l.map (2 ^ ·)).sum < 2 ^ 64 := Nat.lt_pow_two_of_testBit _ fun j hj => by
    rw [Bool.eq_false_iff]; exact fun e => by have := (mem j ((Ho.sum_bits l nl j).1 e)).1; omega
  have nb : number (le 8 (l.map (2 ^ ·)).sum) = (l.map (2 ^ ·)).sum := by rw [number_le, Nat.mod_eq_of_lt (by omega)]
  have ne : l ≠ [] := by
    intro e
    have : l.length = 0 := by rw [e]; rfl
    rw [hl, List.length_take, show (K.parties b).length = Γ.row.active from List.length_ofFn] at this; omega
  have tests : let R := number (K.keepers b); R ≠ 0 ∧ R &&& k.x.all = R ∧ ¬ R.testBit i := by
    show (number (le 8 (l.map (2 ^ ·)).sum) ≠ 0 ∧ number (le 8 (l.map (2 ^ ·)).sum) &&& _ = number (le 8 (l.map (2 ^ ·)).sum) ∧
      ¬ (number (le 8 (l.map (2 ^ ·)).sum)).testBit i)
    rw [nb]
    refine ⟨fun e => ?_, Nat.eq_of_testBit_eq fun j => ?_, fun e => hi (mem i ((Ho.sum_bits l nl i).1 e)).2⟩
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l ne
      have := (Ho.sum_bits l nl j).2 hj
      rw [e] at this; simp at this
    · rw [Nat.testBit_and, Plan.all, Nat.testBit_two_pow_sub_one, hk]
      by_cases e : ((l.map (2 ^ ·)).sum).testBit j
      · simp [e, (mem j ((Ho.sum_bits l nl j).1 e)).1]
      · simp [e]
  unfold Keyed.approve
  rw [run_bind, run_need, if_pos ⟨rfl, rfl, ho, hf⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have t := Eats.take (n := 8) (m := K.keepers b) (le_length 8 _) []
  rw [List.append_nil] at t
  rw [run_bind, t]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos tests]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse, show muOf tr ctx msg = some _ from if_pos hc]
  exact ⟨_, rfl⟩

theorem Ho.rises (hr : Γ.row ∈ rows) (K : Signer Γ) (hn : K.named) (set active : List ℕ) (h : ofFn K.party = placed set active)
    (ha : active.Pairwise (· < ·)) (la : active.length = Γ.row.active) (b : ℕ) : (K.parties b).Pairwise (· < ·) := by
  have F := Ho.facts hr
  have : K.parties b = active := List.ext_getElem (by simp [Signer.parties, la]) fun i h1 h2 => by
    have hi : i < Γ.row.active := la ▸ h2
    have t : K.turn b = 0 := by simp [Signer.turn, Signer.turns, hn, Nat.mod_one]
    have s : K.seat b ⟨i, hi⟩ = ⟨i, by omega⟩ := Fin.ext (by
      show (K.turn b % _ + i) % _ = i
      rw [t, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    have e : (ofFn K.party)[i]'(by simp; omega) = active[i] := by simp only [h, placed]; rw [List.getElem_append_left h2]
    simp only [Signer.parties, List.getElem_ofFn] at e ⊢
    rw [← e]; exact congrArg K.party s
  rwa [this]

theorem outsideReplies : OutsideReplies := fun _ K b hr =>
  ⟨fun k tr ctx msg i h1 h2 h3 h4 h5 => Ho.approve_replies hr k h1 h2 h3 K tr ctx msg h4 i b h5, fun s a h1 h2 h3 h4 => Ho.rises hr K h1 s a h2 h3 h4 b⟩

end Refine.PingoHelped
