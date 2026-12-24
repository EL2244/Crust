-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapRuleCall`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
import MoulinHelped.Adaptive.Static.Proof.Fast.GapPlan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (rows stage back)
variable {G : Setup} {g : Oracles} {C : Crowd G} {d : Transcript G} {key : KeyInfo} {i j : Party G} {o o' : OutputShares} {z : Bool}

theorem past_get (u : C.Under d) {k : ℕ} (h : k ≤ C.at d) : d.past.getD k {} = C.rep d (C.at d - k) := by
  have := u.length
  have l : 1 ≤ C.len := Nat.le_add_left ..
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega
theorem back_eq (u : C.Under d) {k : ℕ} (h : k ≤ C.at d) : back d k = d.upto (C.len + (C.at d - k)) := by
  have := u.length
  simp only [back, Transcript.upto]; congr 2; omega
theorem head_eq (d : Transcript G) : d.past.headD {} = d.past.getD 0 {} := by cases d.past <;> rfl

theorem sent_cases (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G) (key : KeyInfo) (h3 : 3 ≤ C.at d) (h6 : C.at d ≤ 6) :
    let f := C.briefSent g i d key; let c := C.c' g d key; let l := C.live' g d key
    (C.at d = 3 ∧ f = sentW (g (.a key.rho)) (C.ts d) ((C.pool g key).on (C.ts d))) ∨
    (C.at d = 4 ∧ f = sentGv C.t (C.pool g key).maskedKey c (C.ts d) l (C.rep d 4).sum) ∨
    (C.at d = 5 ∧ f = sentAcc C.t i c l (C.rep d 5).sum) ∨
    (C.at d = 6 ∧ f = sentShut C.t i c l (C.rep d 5).sum (C.rep d 6).sum) := by
  unfold Crowd.briefSent
  interval_cases C.at d
  exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)), .inr (.inr (.inr ⟨rfl, rfl⟩))]
theorem body_seat (i j : Party G) : (C.briefSent g i d key).body = (C.briefSent g j d key).body ∧
    (C.briefSent g i d key).step = (C.briefSent g j d key).step := by
  unfold Crowd.briefSent; dsimp only; split <;> exact ⟨rfl, rfl⟩
theorem Alike.shares (t : Task G) (i : Party G) (h : Alike o o') : Alike (additiveShares t i o) (additiveShares t i o') := fun x a b => by
  simp only [additiveShares, h x a b]
theorem sum_alike (h : Alike o o') : ((C.briefSent g i d key).body o).sum = ((C.briefSent g i d key).body o').sum := by
  have gp : o .macKeys = o' .macKeys ∧ o .part = o' .part := ⟨h _ nofun nofun, h _ nofun nofun⟩
  unfold Crowd.briefSent; dsimp only; split
  · exact congrArg (rows _ _) (funext fun τ => fieldW_congr _ τ (h _ nofun nofun))
  · exact congrArg (rows _ _) (funext fun τ => fieldGv_congr _ _ _ _ _ τ (gvPoint_congr _ _ _ τ
      ⟨h _ nofun nofun, h _ nofun nofun, h _ nofun nofun, h _ nofun nofun⟩) gp)
  · exact congrArg (rows _ _) (funext fun τ => fieldAcc_congr _ _ _ _ τ gp)
  · refine congrArg (rows _ _) (funext fun τ => ?_)
    rw [fieldShut_eq, fieldShut_eq, shutter_congr _ _ _ τ gp,
      lifted_congr _ τ fun k => by rw [h (.nonce τ) nofun nofun, h .key nofun nofun]]
theorem live_sub {τ : ℕ} (h : τ ∈ C.live' g d key) : τ ∈ C.ts d := (List.mem_filter.1 h).1
theorem gvOf_ne {l : List ℕ} {v : Vals} {τ : ℕ} : gvOf l v τ ≠ none ↔ τ ∈ l := by
  rw [gvOf, Ne, Option.map_eq_none_iff, List.idxOf?_eq_none_iff, not_not]

structure Canon (g : Oracles) (z : Bool) (C : Crowd G) (key : KeyInfo) (x : Brief.Call G) : Prop where
  batch : ∃ S K, C.t = .batch S key K
  no : x.no = C.no
  under : C.Under x.dg ∧ C.Tries x.dg ∧ x.seat ∈ C.t.signers \ G.corrupt
  short : C.Short x.dg ∧ C.at x.dg ≤ 6
  sent : let f := C.briefSent g x.seat x.dg key; x.holds = f.holds ∧ x.shown = f.shown ∧ x.step = f.step
  own : x.own = ((C.briefSent g x.seat x.dg key).body (additiveShares C.t x.seat (armed g C x.seat))).sum
  hot : x.hot = fun τ n => (C.tot (.noise τ) (1 + n)).1
  note : x.true' = if z then ((C.briefSent g x.seat x.dg key).body (update C.tot .part 0)).sum else 0
namespace Canon
variable {x y : Brief.Call G} (h : Canon g z C key x)
include h
theorem three : 3 ≤ C.at x.dg := h.short.1.1.2
theorem stage_eq : stage x.step = C.at x.dg - 3 := by
  rw [h.sent.2.2]
  rcases sent_cases g C x.seat x.dg key h.three h.short.2 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e, n] <;> rfl
theorem ts_eq : x.ts = C.ts x.dg := by
  have := h.three
  rw [Brief.Call.ts, h.stage_eq, past_get h.under.1 (by omega), show C.at x.dg - (C.at x.dg - 3) = 3 by omega]; rfl
theorem first_eq : x.first = x.dg.upto (C.len + 3) := by
  have := h.three
  rw [Brief.Call.first, h.stage_eq, back_eq h.under.1 (by omega), show C.at x.dg - (C.at x.dg - 3) = 3 by omega]
theorem live_eq (h4 : 4 ≤ C.at x.dg) : x.live = C.live' g x.dg key := by
  have gv (v : Vals) : (C.ts x.dg).filter (fun τ => @decide (gvOf (C.live' g x.dg key) v τ ≠ none) (propDecidable _)) =
      C.live' g x.dg key := List.filter_congr fun τ hτ => decide_eq_decide.2 (gvOf_ne.trans
    ⟨fun m => of_decide_eq_true (List.mem_filter.1 m).2, fun m => List.mem_filter.2 ⟨hτ, decide_eq_true m⟩⟩)
  rw [Brief.Call.live, h.ts_eq, h.sent.2.2]
  rcases sent_cases g C x.seat x.dg key h.three h.short.2 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e]
  · omega
  · exact List.filter_congr fun τ _ => decide_eq_decide.2 Iff.rfl
  · exact gv _
  · exact gv _
theorem own_iff (h4 : 4 ≤ C.at x.dg) (k : ℕ) : x.Own k ↔ ownAt C.t x.seat (C.live' g x.dg key) k := by
  rw [Brief.Call.Own, h.live_eq h4, h.under.1.t]; rfl
theorem is_batch : C.t matches .batch .. := h.short.1.1.1
theorem tries : C.ts x.dg ≠ [] ∧ (C.ts x.dg).Pairwise (· < ·) ∧ ∀ τ ∈ C.ts x.dg, C.told τ ≠ none := h.under.2.1 h.short.1.1
theorem few (hG : G.Ok) (ok : C.t.Ok) : #C.t.signers ≤ 128 := let ⟨_, _, e⟩ := h.batch; (keepers_card hG ok e).2.2.1
end Canon

theorem rows_snd_zero {l : List ℕ} {n : ℕ × ℕ} {x : ℕ → Vals} (h : ∀ τ k, (x τ k).2 = 0) (k : ℕ) : (rows l n x k).2 = 0 := by
  simp only [rows, cut, byAttempt]; split_ifs
  · cases l[k / n.2]? <;> simp [h]
  · rfl
theorem length_le {l : List ℕ} (h : l.Pairwise (· < ·)) (h' : ∀ τ ∈ l, τ < 32) : l.length ≤ 32 := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt), ← card_range 32]
  exact card_le_card fun τ m => mem_range.2 (h' τ (List.mem_toFinset.1 m))
theorem cut_rows_le {l : List ℕ} {n : ℕ × ℕ} (x : ℕ → Vals) (hl : l.length ≤ 32) (hn : n.1 ≤ 2 ^ 16 ∧ n.2 ≤ 2 ^ 16) :
    rows l n x = cut (2 ^ 21, 2 ^ 21) (rows l n x) := by
  have a := Nat.mul_le_mul hn.1 hl
  have b := Nat.mul_le_mul hn.2 hl
  rw [← cut_rows, cut_cut, min_eq_right (by omega), min_eq_right (by omega)]
variable {x y : Brief.Call G} (hG : G.Ok) (ok : C.t.Ok) (lt : ∀ τ, C.told τ ≠ none → τ < 32) (h : Canon g z C key x)
include hG ok lt h
theorem Canon.fits : x.own = cut (2 ^ 21, 2 ^ 21) x.own := by
  have n := h.few hG ok
  have l := length_le h.tries.2.1 fun τ m => lt τ (h.tries.2.2 τ m)
  have l' : (C.live' g x.dg key).length ≤ 32 := (List.length_filter_le ..).trans l
  rw [h.own]
  rcases sent_cases g C x.seat x.dg key h.three h.short.2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  exacts [cut_rows_le _ l (by decide), cut_rows_le _ l' (by decide), cut_rows_le _ l' ⟨by show 4 ≤ _; omega, by show 8 * _ ≤ _; omega⟩,
    cut_rows_le _ l' (by decide)]
theorem Canon.formed (bare : z → C.tot .macKeys = 0) : x.Formed := by
  have st := h.stage_eq
  have h3 := h.three
  have h6 := h.short.2
  have len := h.under.1.length
  have o0 : z → update C.tot .part 0 .macKeys = 0 ∧ update C.tot .part 0 .part = 0 := fun e =>
    ⟨(update_of_ne (show Output.macKeys ≠ .part from nofun) ..).trans (bare e), update_self ..⟩
  refine ⟨⟨by rw [Brief.honest, h.under.1.t]; exact h.under.2.2, h.under.1.t ▸ h.few hG ok⟩,
    ⟨by omega, by omega⟩, by rw [h.ts_eq]; exact ⟨h.tries.2.1, fun τ m => lt τ (h.tries.2.2 τ m)⟩, ?_, fun h2 v v' e => ?_, fun k => ?_⟩
  · rw [h.sent.1, st]
    rcases sent_cases g C x.seat x.dg key h3 h6 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e]
    iterate 3 rw [if_pos (by omega)]; rfl
    rw [if_neg (by omega), head_eq, past_get h.under.1 (Nat.zero_le _), n]
    exact funext fun v => propext (forall_congr' fun k => imp_congr_left (h.own_iff (by omega) k).symm)
  · rw [h.sent.2.1]
    rcases sent_cases g C x.seat x.dg key h3 h6 with ⟨n, e'⟩ | ⟨n, e'⟩ | ⟨n, e'⟩ | ⟨n, e'⟩ <;> try omega
    rw [e']
    refine congrArg (cut _) (funext fun k => Prod.ext (e k).1 ?_)
    dsimp only
    split_ifs with c
    exacts [rfl, (e k).2 fun m => c ((h.own_iff (by omega) k).1 m)]
  · rw [h.note]
    cases z
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    obtain ⟨gd, pt⟩ := o0 rfl
    rw [if_pos rfl]
    rcases sent_cases g C x.seat x.dg key h3 h6 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e] <;>
      refine ⟨fun a => ?_, fun a => ?_⟩ <;> try omega
    · refine rows_snd_zero (fun τ m => ?_) k
      have i0 (y : Vals) : inner 0 y = 0 := by
        have := inner_sub y 0 0
        rwa [sub_self, sub_self, inner_comm] at this
      simp only [fieldGv, depositOf, macOf, gd, pt, i0]
      simp [ofP, ofQ, skip]
    · have := (lin_sentAcc C.t x.seat (C.c' g x.dg key) (C.live' g x.dg key) (C.rep x.dg 5).sum).map_zero
      rw [show ((sentAcc C.t x.seat (C.c' g x.dg key) (C.live' g x.dg key) (C.rep x.dg 5).sum).body (update C.tot .part 0)).sum = _ from
        congrArg (rows _ _) (funext fun τ => fieldAcc_congr (o' := 0) _ _ _ _ τ ⟨gd, pt⟩)]
      exact congrArg (fun v : Vals => (v k).1) this
end MoulinHelped.Adaptive.Gap
