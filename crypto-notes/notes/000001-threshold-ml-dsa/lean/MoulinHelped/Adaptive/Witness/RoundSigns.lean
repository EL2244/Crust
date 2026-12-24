import MoulinHelped.Adaptive.Witness.Carry
import MoulinHelped.Adaptive.Witness.RoundAcross
import MoulinHelped.Adaptive.Witness.RoundReplies
/-! # A four-round session signs across the fall of a signer or a helper -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted Refused)
open MoulinHelped.Witness.Keyed (msg₁)
open Shared.Gauss (Chal)
variable {G : Setup} {C : Finset (Party G)} {g : Tables}
namespace Round
/-- A sum that lacks the pad of j fails the test of each other signer. -/
theorem lacks (t : Task G) (ch x) (v : Party G → Vals) {i j} (hi : i ∈ t.signers) (hj : j ∈ t.signers) (ne : i ≠ j) (few : #t.signers ≤ 1280) {e u extra : Vals}
    (he : ∀ k < 1280, (e k).2 ≠ 0) (hv : v j = u + e) (ok : (sentShut t i ch [0] x (∑ i ∈ t.signers, (sentAcc t i ch [0] x).shown (v i) + extra)).holds (v i)) :
    ¬ (sentShut t i ch [0] x (∑ i ∈ t.signers.erase j, (sentAcc t i ch [0] x).shown (v i) + (sentAcc t j ch [0] x).shown u + extra)).holds (v i) := fun no => by
  have lt : (t.signers.sort (· ≤ ·)).idxOf i < #t.signers :=
    (List.idxOf_lt_length_of_mem ((mem_sort _).2 hi)).trans_eq (length_sort _)
  have own : ownAt t i [0] ((t.signers.sort (· ≤ ·)).idxOf i) := ⟨by simp only [List.length_singleton]; omega, Nat.mod_eq_of_lt lt⟩
  generalize (t.signers.sort (· ≤ ·)).idxOf i = k at lt own
  have other : ¬ ownAt t j [0] k := fun o => ne ((List.idxOf_inj ((mem_sort _).2 hi)).1 (own.2.symm.trans o.2))
  have a := ok k own
  have b := no k own
  rw [← add_sum_erase _ _ hj, hv] at a
  have sh (y : Vals) : ((sentAcc t j ch [0] x).shown y k).2 = (y k).2 := by simp only [sentAcc, briefSent, cut, if_pos own.1, if_neg other]
  simp only [Pi.add_apply, Prod.snd_add, sh] at a b
  exact he k (by omega) (by linear_combination a - b)
/-- Streams between j and one other party give j each pad. -/
theorem any_pad {S : Finset (Party G)} {j : Party G} (hj : j ∈ S) (two : (S.erase j).Nonempty) (δ : Vals) :
    ∃ T : Table G, ∀ k < 1280, padOver j S (fun i => (T j i, T i j)) .online k = δ k := by
  obtain ⟨i, mi⟩ := two
  have hi := (mem_erase.1 mi).1
  refine ⟨fun a b _ n => if a = i ∨ b = i then (if j < i then δ n else -δ n) else 0, fun k hk => ?_⟩
  rw [padOver, if_pos hj, Finset.sum_apply, sum_eq_single_of_mem i mi fun a _ ne => by split_ifs <;> simp [nth, ne, hi.symm]]
  split_ifs with u <;> simp [nth, u, show k < 2097152 by omega]
end Round
open Round MoulinHelped.Fast.Witness in
attribute [local irreducible] pickOffset least in
theorem signs_across_round : SignsAcrossRound := by
  obtain ⟨g, w, s, key, sk, Ky, D, pool, o, c, ci, u, P, σ, h⟩ : ∃ g, ∃ (w : MoulinHelped.World (duo.static ∅)) (s : MoulinHelped.State (duo.static ∅)), ∃ key sk Ky,
    ∃ D : MoulinHelped.Transcript (duo.static ∅), ∃ pool, ∃ o : Party duo → MoulinHelped.OutputShares, ∃ c, ∃ ci : Party duo → ℕ, ∃ u P σ,
      Poised g w s key sk Ky D pool o c ci u P σ := ready_duo
  obtain ⟨xs, hp, -⟩ := h.road
  obtain ⟨ys, z₀, -, p₀, f₀, st, calm, l₀, d₀, o₀⟩ := path_of_still duo_alone (calm_start []) rfl (g := g) (fun x m c ts msg v e => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
    exact (hp.2 _ m' _ _ _).2 _ rfl) (still_of_path (G := duo) (C := ∅) hp.1)
  replace o₀ := o₀ fun x m c ts msg e => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> cases e
    exact (hp.2 _ m' _ _ _).1 rfl
  let t : Task duo := helped key.up
  let T := t.signers
  have all : duo.members 0 = univ := by decide
  have tt : T = {0, 1} := by simp only [T, t, Task.signers]; decide
  have two (j) : (T.erase j).Nonempty := by rw [tt]; revert j; decide
  let D' : Transcript duo := MoulinHelped.Transcript.up (G := duo) (C := ∅) D
  let o' (i : Party duo) := upShares (o i)
  have ew : z₀.w = MoulinHelped.World.up (G := duo) (C := ∅) w := congrArg (·.1) st
  have er : z₀.s.runs = s.runs.map (upOnline (G := duo) (C := ∅)) := congrArg (·.2.runs) st
  have es : z₀.s.stored = (MoulinHelped.State.up (G := duo) (C := ∅) s).stored := congrArg (·.2.stored) st
  have quiet : z₀.s.sessions = [] := (congrArg (·.2.sessions) st).trans (congrArg (List.map _) h.quiet)
  have dt : D'.task = t := congrArg (MoulinHelped.Task.up (G := duo) (C := ∅)) h.task
  have mem (i : Party duo) : (i, key.up, curve 1 Ky (duo.point i)) ∈ z₀.s.stored := es ▸ List.mem_map.2 ⟨_, (h.kept i).2, rfl⟩
  have at0 (x : MoulinHelped.Output) (h₁ : x ≠ .pad) (h₂ : x ≠ .part) : through duo.point (duo.members 0) (fun i => o i x) 0 = c 0 x := by
    rw [all, show (fun i => o i x) = fun i => curve 1 (c · x) (duo.point i) from funext fun i => (h.lined i x h₁ h₂).trans (by simp only [curve, Finset.sum_apply]; rfl),
      through_curve (x := duo.point) (fun a _ b _ e => Fin.ext (Nat.succ_injective e)) (fun a _ => (duo_fit.1 a).2) (by decide)]
    simp [curve, sum_range_succ]
  have nonce : through duo.point (duo.members 0) (fun i => o' i (.nonce 0)) 0 = c 0 (.nonce 0) := at0 (.nonce 0) nofun nofun
  have noise : through duo.point (duo.members 0) (fun i => o' i (.noise 0)) 0 = c 0 (.noise 0) := at0 (.noise 0) nofun nofun
  have pub (i : ℕ) : told z₀.w D' (2816 * candidateOf t (D'.reply 3) 0 + i) + (flat (rounded t u 0) i : ℤ) = pubOf w key D u i := by
    rw [ew, told_up, up_reply]; rfl
  have pA : pool.up.A = g (Ora.a key.up.rho) := h.pA
  have pK : pool.up.key = key.up := congrArg MoulinHelped.KeyInfo.up h.pK
  have acc : Accepted g (key.up.pk (g (Ora.a key.up.rho))) msg₁ σ := pA ▸ h.accepted
  obtain ⟨im, img, -⟩ := h.image
  let L (k : Fin (5 * 256)) := ∑ i ∈ (tD key).signers, ((MoulinHelped.weightIn (tD key).signers i).2 * msq P.c 0 (o i) k).val
  let Z : ℕ → Moulin.Fp := nth fun k => L k
  have main (names : Bool) (j : Party duo) (n) (hn : n < 4) (full : names ∨ n = 3) (B : Finset (Party duo)) (hB : B ⊆ T) (π : ℕ → Table duo) :
      ∃ (b : Session duo) (z₁ z : _) (f : _) (m : ℕ → Party duo → Vals),
      b.batch = D' ∧ b.τ = 0 ∧ b.msg = msg₁ ∧ b.Across names g z₀ o' j n B π z₁ z f m ∧
      (∀ k : Fin (5 * 256), (Z k).val = L k ∧ ((L k : ℕ) : Fq) = (c 0 (.nonce 0) k).2 + scale P.c (modq sk.1) k) ∧
      (∀ k < 1280, ((∑ i ∈ T, m 3 i + coordinatorTerm t o' (f 3)) k).1 = Z k + ((∑ i ∈ T, padAt names π T j n B 3 i) k).1 ∧ (coordinatorTerm t o' (f 3) k).1 = 1 ∧
        (j ∈ T → ((∑ i ∈ T.erase j, m 3 i + (f 3).shown (term t j (f 3) (o' j)) + coordinatorTerm t o' (f 3)) k).1 =
          ((∑ i ∈ T, m 3 i + coordinatorTerm t o' (f 3)) k - padAt names π T j n B 3 j k).1)) ∧
      ∑ a ∈ range 120 with Admitted t.row (b.r₂.sum 0).1 a, (c 0 (.noise 0) (1 + a)).1 = 1 ∧ b.row (z₁.history j) 3 = rowAt π T j n B 3 ∧
      z.s.stored = z₀.s.stored ∧ (∀ l, Stand.Capped { z with falls := l }) ∧ (key.keyNo, b.round 0, b.msg, muAt g b.pool b.msg) ∈ z.s.sessions ∧ b.pool = pool.up ∧
      (∀ i ∈ T.erase j, (i, b.round 0) ∈ z.s.fast.marks.map (·.1)) ∧ (∀ y ∈ z.s.tags, y.2.1 ≠ b.round 0) ∧ (∀ y ∈ z.s.sessions, y.2.1 = b.round 0) ∧
      (n = 0 → j ∉ B → (j, b.round 0) ∉ z.s.fast.marks.map (·.1)) ∧ (n = 2 → j ∈ T → (∀ k < 1280, (padAt names π T j n B 2 j k).2 ≠ 0) → ∀ i ∈ B.erase j, ∀ x,
        ∀ r ∈ (fixed g ((z₁.without j).answer (roundMove (b.run i)
          (.inr { sum := ∑ i ∈ T.erase j, m 2 i + (f 2).shown (term t j (f 2) (o' j)) + coordinatorTerm t o' (f 2) }) x))).support, roundSaid _ r.1 = .sent { sum := 0 }) := by
    obtain ⟨r₁, r₂, r₃, a⟩ := replies h (fun k => padAt names π T j n B k) (fun k hk => padAt_sum k (full.imp_right fun e => by omega)) j
    obtain ⟨c0, test, sums, gate, extra, last⟩ := a ci 0
    set b : Session duo := ⟨D', pool.up, 0, msg₁, ci, 0, r₁, r₂, r₃⟩
    have bt : b.batch.task = t := dt
    have every (i) : i ∈ b.batch.task.signers ∪ b.batch.task.holders := mem_union_right _ (by rw [bt]; exact mem_filter.2 ⟨mem_univ _, rfl⟩)
    obtain ⟨R, z₁, z, ac, hw, hs, ses, mk, few, tg, only, un, row, mid, -⟩ := across (g := g) (b := b) (o := o') (π := π) (z₀ := z₀) (j := j) (n := n) (B := B) (names := names)
      (v := fun k i => term t i (b.out g k i) (o' i) + padAt names π T j n B k i) (by rw [show b.pool.image b.τ = some im from img]; nofun)
      (by rw [show b.ch g b.τ = some P.c from c0]; nofun) f₀ l₀ (congrArg (·.marks) d₀) o₀ quiet (fun i _ => by
        obtain ⟨a, r₁, r₂, r₃, r₄, r₅⟩ := h.runs i
        exact ⟨upOnline (G := duo) (C := ∅) a, by rw [er, List.getElem?_map, show s.runs[b.ready i]? = _ from r₁]; rfl, r₂, congrArg (MoulinHelped.Transcript.up (G := duo) (C := ∅)) r₃,
          congrArg upShares r₄, by simp only [upOnline, MoulinHelped.Run.up, r₅]; rfl⟩)
      (every j) (fun ρ => (card_le_card inter_subset_right).trans (by rw [duo_f]; rfl)) hn (by rw [bt]; exact hB)
      (fun k i => by rw [bt]) (by rw [bt]; exact test) (by rw [bt]; exact sums) (by rw [bt]; exact two j)
    rw [bt] at mk row
    have val (k : Fin (5 * 256)) : Z k = _ := (dif_pos k.2).trans ((congrArg Nat.cast (last k).2.symm).trans (ZMod.natCast_zmod_val _))
    refine ⟨_, z₁, z, _, _, rfl, rfl, rfl, ac, fun k => ⟨by rw [val]; exact (last k).2, (congrArg Nat.cast (last k).2.symm).trans (last k).1⟩, fun k hk => ?_, gate, row 3 (by omega),
      hs, fun l => capped_duo (fun y m => ?_) (fun i κ => ?_) (few.trans (by decide)), h.pK ▸ ses, rfl, mk, fun y m e => ?_, only, un, fun e hj hp i hi x => ?_⟩
    · have sh (i y) : ((b.out g 3 i).shown y k).1 = (y k).1 := by simp [Session.out, sentShut, briefSent, cut, b, hk]
      refine ⟨?_, extra k hk, fun hj => ?_⟩ <;> simp only [Finset.sum_apply, Pi.add_apply, Prod.fst_add, Prod.fst_sum, sh, sum_add_distrib, Prod.fst_sub]
      · rw [show Z k = _ from val ⟨k, hk⟩]
        simp only [Finset.sum_apply, Pi.add_apply, Prod.fst_add, Prod.fst_sum]
        exact add_right_comm _ _ _
      · rw [← add_sum_erase T (fun i => (padAt names π T j n B 3 i k).1) hj, ← add_sum_erase T (fun i => (term t i (b.out g 3 i) (o' i) k).1) hj]
        ring
    · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 (show y ∈ heads z₀.w from hw ▸ m); exact (calm.prep a ma).2
    · have := h.heads i κ
      rw [show heads _ = _ from hw, heads, ew, up_prepRuns, List.map_map, List.countP_map]
      refine le_of_eq_of_le (List.countP_congr fun a _ => ?_) this
      simp only [comp_apply, upPrep, MoulinHelped.Run.up, up_task, up_cap, decide_eq_true_eq]
      rfl
    · rw [tg, show z₀.s.tags = (MoulinHelped.State.up (G := duo) (C := ∅) s).tags from congrArg (·.2.tags) st] at m
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨r, mr, q⟩ := List.mem_map.1 (show _ ∈ y.2.1.past.map (MoulinHelped.Broadcast.up (G := duo) (C := ∅)) from
        (congrArg (fun d : Transcript duo => _ ∈ d.past) e).mpr List.mem_cons_self)
      exact absurd ((h.bare y m' r mr).symm.trans (congrArg (·.request.1) q)) (List.cons_ne_nil _ _).symm
    · subst e
      obtain ⟨a, u₁, u₂, u₃⟩ := mid i hi
      refine says_zeros u₁ u₂ rfl u₃ ?_
      have ok := test i (hB (mem_erase.1 hi).2)
      have e₃ : r₃.sum = _ := sums 2 (by omega)
      simp only [Session.out, bt] at ok e₃ ⊢
      rw [show b.r₃ = r₃ from rfl, e₃] at ok
      exact lacks t _ _ (fun i => term t i (sentAcc t i (b.ch g) [0] r₂.sum) (o' i) + padAt names π T j 2 B 2 i) (hB (mem_erase.1 hi).2) hj (mem_erase.1 hi).1
        ((card_le_univ _).trans (by decide)) hp rfl ok
  refine ⟨duo, g, _, z₀, duo.members 0, key.up, sk, Ky, ⟨4, 0, 0, {1, 2}⟩, 0, msg₁, D', o', u, P, σ, duo_fit, p₀, f₀,
    ⟨h.finds, ⟨h.zero, h.tags⟩, fun i _ => ⟨?_, by rw [duo_f]; exact mem i⟩⟩, h.real, quiet, dt, rfl,
    by show T ≠ _; rw [tt, all]; decide, by show #T = _; rw [tt]; rfl, fun i _ => ?_, ?_⟩
  · exact (show z₀.s.reports = (MoulinHelped.State.up (G := duo) (C := ∅) s).reports from congrArg (·.2.reports) st) ▸ List.mem_map.2 ⟨_, (h.kept i).1, rfl⟩
  · obtain ⟨a, ma, κ, mκ, r⟩ := h.shown i
    exact ⟨upPrep (G := duo) (C := ∅) a, by rw [ew, up_peerRun]; exact congrArg (Option.map _) ma,
      MoulinHelped.PrepResult.up (G := duo) (C := ∅) κ, by simp only [upPrep, MoulinHelped.Run.up, Option.mem_def.1 mκ]; rfl, r⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, zl, -⟩ := main true 0 0 (by omega) (.inl rfl) ∅ (empty_subset _) 0
  have signs {j : Party duo} {n B π} {v : Vals} (sum : ∀ k < 1280, (v k).1 = Z k + ((∑ i ∈ T, padAt true π T j n B 3 i) k).1) : (∀ k < 1280, (v k).1 = Z k) ∧
      σ.z = opened v + fun i : Fin (5 * 256) => pubOf w key D u i + Correct.offset P.k i := by
    simp only [padAt_sum (S := T) 3 (.inl rfl), Pi.zero_apply, Prod.fst_zero, add_zero] at sum
    exact ⟨sum, h.response.trans (congrArg (· + _) (funext fun k => by rw [opened, sum k k.2, (zl k).1, (zl k).2]; rfl))⟩
  have alone {v more : Vals} (sum : ∀ k < 1280, ((v + more) k).1 = Z k) (one : ∀ k < 1280, (more k).1 = 1) : Refused g (key.up.pk pool.up.A) msg₁ σ.ct
      (opened v + fun i : Fin (5 * 256) => pubOf w key D u i + Correct.offset P.k i) := by
    obtain ⟨k₀, three⟩ := h.place
    have := h.odd (fun k => if Z k = 0 then 0 else 1) (fun i => by split_ifs <;> norm_num) ⟨k₀, by
      rw [if_neg fun e => absurd (((zl k₀).2.trans three).symm.trans (congrArg Nat.cast (zl k₀).1.symm)) (by rw [e]; decide +kernel)]; exact odd_one⟩
    refine (congrArg (Refused g (key.up.pk pool.up.A) msg₁ σ.ct) (funext fun k => ?_)).mpr this
    have m : (v k).1 = Z k - 1 := eq_sub_of_add_eq (by rw [← one k k.2, ← sum k k.2]; rfl)
    simp only [h.response, opened, Pi.add_apply, Pi.sub_apply, m, MoulinHelped.Witness.Keyed.val_pred, (zl k).1, (zl k).2, modq]
    ring
  have lone {more : Vals} (one : ∀ k < 1280, (more k).1 = 1) : Refused g (key.up.pk pool.up.A) msg₁ σ.ct
      (opened more + fun i : Fin (5 * 256) => pubOf w key D u i + Correct.offset P.k i) := by
    obtain ⟨e, few, ⟨k₀, zero⟩, val⟩ := h.small
    have := h.odd (e - 1) (fun i => by have := abs_le.1 (few i); simp only [Pi.sub_apply, Pi.one_apply, abs_le]; omega) ⟨k₀, by simp [zero]⟩
    refine (congrArg (Refused g (key.up.pk pool.up.A) msg₁ σ.ct) (funext fun k => ?_)).mpr this
    have v := val k
    simp only [h.response, opened, Pi.add_apply, Pi.sub_apply, Pi.one_apply, one k k.2, ZMod.val_one, modq] at v ⊢
    rw [v]; push_cast; ring
  have refused {v : Vals} (e : ∀ k < 1280, (v k).1 = (nth (scale P.c (modq sk.1)) k : Fq).val) : Refused g (key.up.pk pool.up.A) msg₁ σ.ct
      (opened v + fun i : Fin (5 * 256) => pubOf w key D u i + Correct.offset P.k i) := by
    have := h.less _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h.response, add_assoc, add_sub_cancel_left] at this
    rw [show opened v = scale P.c (modq sk.1) from funext fun k => by rw [opened, e k k.2, lifted_back]; exact dif_pos k.2]
    exact this
  simp only [t, helped] at pub
  simp only [nonce, pub]
  rw [← pA]
  have picked := h.picked
  simp only [MoulinHelped.Correct.Picked] at picked
  refine ⟨by simp only [MoulinHelped.Correct.Picked]; exact picked, h.ct, h.response, h.weight, h.high, h.accepted, h.others, h.less, h.carry, fun j _ n hn B hB π => ?_, fun j hj => ⟨fun n hn => ?_, ?_⟩⟩
  · obtain ⟨b, z₁, z, f, m, e₁, e₂, e₃, ac, -, sum', value, -, hs, cap, ses, e₄, mk, tg, only, un, -⟩ := main true j n hn (.inl rfl) B hB π
    obtain ⟨sum, res⟩ := signs fun k hk => (sum' k hk).1
    obtain ⟨i, mi⟩ := two j
    have hi := (mem_erase.1 mi).1
    obtain ⟨no, hno⟩ := List.getElem?_of_mem (hs ▸ mem i)
    have fz : z.fallen = {j} := congrArg List.toFinset ac.falls
    have counts : z.Counts (.forged no msg₁ σ) := ⟨cap z.falls, fun y my => by
      obtain rfl := Option.some.inj (hno.symm.trans my)
      rw [fz]; simpa using hi⟩
    have signer : (b.round 0).task.signers = T := by rw [show (b.round 0).task = t from (congrArg (·.task) e₁).trans dt]
    refine ⟨b, z₁, z, f, m, no, e₁, e₂, e₃, ac, res, List.forall_mem_cons.2 ⟨alone sum fun k hk => (sum' k hk).2.1, List.forall_mem_singleton.2 (lone fun k hk => (sum' k hk).2.1)⟩, fun k => by rw [sum k k.2]; exact (zl k).1, by rw [noise]; exact value,
      ⟨_, hno, rfl⟩, counts, fun onMu => ⟨?_, ?_, ?_, fun hj u w => ?_⟩⟩
    · rw [forged_at hno counts acc]
      refine congrArg PMF.pure (decide_eq_false fun u => ?_)
      have := u _ ses rfl fun i mi => .inr (mk i (mem_erase.2 ⟨by simpa [corrupt_at, fz] using (mem_sdiff.1 mi).2, signer ▸ (mem_sdiff.1 mi).1⟩))
      simp only [muAt, e₃, e₄, pA, pK] at this
      cases onMu <;> exact this rfl
    · rw [forged_at (z := { z with s := { z.s with sessions := [] } }) hno counts acc]
      exact congrArg PMF.pure (decide_eq_true nofun)
    · rw [forged_at (z := { z with s.fast.marks := [] }) hno counts acc]
      refine congrArg PMF.pure (decide_eq_true fun y my _ u => ?_)
      obtain ⟨τ, mτ, q⟩ | q := u i (mem_sdiff.2 ⟨by rw [only y my, signer]; exact (mem_erase.1 mi).2, by rw [corrupt_at]; exact fz ▸ by simpa using hi⟩)
      exacts [absurd (q.2.trans (only y my)) (tg τ mτ), absurd q List.not_mem_nil]
    · rw [forged_at (z := { z with falls := [] }) hno ⟨cap [], fun _ _ => notMem_empty _⟩ acc]
      refine congrArg PMF.pure (decide_eq_true fun y my _ s => ?_)
      obtain ⟨τ, mτ, q⟩ | q := s j (mem_sdiff.2 ⟨by rw [only y my, signer]; exact hj, by rw [corrupt_at]; exact notMem_empty _⟩)
      exacts [absurd (q.2.trans (only y my)) (tg τ mτ), absurd (only y my ▸ q) (un u w)]
  · obtain rfl | rfl : n = 2 ∨ n = 3 := by simpa using hn
    · obtain ⟨Y, hY⟩ := any_pad hj (two j) 1
      obtain ⟨b, z₁, z, f, m, e₁, e₂, e₃, ac, -, sum, -, -, -, -, -, -, -, -, -, -, zero⟩ := main true j 2 (by omega) (.inl rfl) (T.erase j) (erase_subset _ _) fun _ => Y
      refine ⟨_, b, z₁, z, f, m, e₁, e₂, e₃, ac, (signs fun k hk => (sum k hk).1).2, ?_⟩
      rw [if_neg (by decide)]
      exact fun i hi => zero rfl hj (fun k hk => by rw [padAt, if_pos rfl, rowAt, if_pos ⟨hj, .inr ⟨rfl, two j⟩⟩, hY k hk]; exact one_ne_zero) i (by simpa using hi)
    · obtain ⟨Y, hY⟩ := any_pad hj (two j) fun k => (Z k - ((nth (scale P.c (modq sk.1)) k : Fq).val : Moulin.Fp), (0 : Fq))
      obtain ⟨b, z₁, z, f, m, e₁, e₂, e₃, ac, -, sum, -⟩ := main true j 3 (by omega) (.inl rfl) (T.erase j) (erase_subset _ _) fun _ => Y
      obtain ⟨sum', res⟩ := signs fun k hk => (sum k hk).1
      refine ⟨_, b, z₁, z, f, m, e₁, e₂, e₃, ac, res, ?_⟩
      rw [if_pos rfl]
      refine refused fun k hk => ((sum k hk).2.2 hj).trans ?_
      rw [Prod.fst_sub, sum' k hk, padAt, if_pos rfl, rowAt, if_pos ⟨hj, .inr ⟨rfl, two j⟩⟩, hY k hk, sub_sub_cancel]
  · obtain ⟨Y, hY⟩ := any_pad hj (two j) fun k => (((nth (scale P.c (modq sk.1)) k : Fq).val : Moulin.Fp) - Z k, (0 : Fq))
    obtain ⟨b, z₁, z, f, m, e₁, e₂, e₃, ac, -, sum, -, row, -⟩ := main false j 3 (by omega) (.inr rfl) {j} (singleton_subset_iff.2 hj) fun _ => Y
    have split (names : Bool) : ∑ i ∈ T, padAt names (fun _ => Y) T j 3 {j} 3 i = padOver j T (fun i => (Y j i, Y i j)) .online +
        if names then ∑ i ∈ T.erase j, b.named (z₁.history j) j i 3 else 0 := by
      let _ := Bad.of (G := duo) ∅
      rw [← add_sum_erase _ _ hj, padAt, if_pos rfl, rowAt, if_pos ⟨hj, .inr ⟨rfl, singleton_nonempty j⟩⟩,
        sum_congr rfl fun i hi => show padAt names (fun _ => Y) T j 3 {j} 3 i = _ from if_neg (mem_erase.1 hi).1, sum_add_distrib, sdiff_singleton_eq_erase, among_sum, zero_add]
      cases names
      · exact congrArg _ (sum_eq_zero fun i hi => if_neg (by simpa using (mem_erase.1 hi).1))
      · simp only [Session.named, row, true_or, if_true]; rfl
    refine ⟨_, b, z₁, z, f, m, e₁, e₂, e₃, ac, (signs (j := j) (n := 3) (B := {j}) (π := fun _ => Y) fun k hk => ?_).2, refused fun k hk => ?_⟩
    · rw [Pi.add_apply, Prod.fst_add, (sum k hk).1, split, split]
      simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Prod.fst_add, add_assoc, Pi.zero_apply, Prod.fst_zero, zero_add]; rfl
    · rw [(sum k hk).1, split, if_neg (by decide), add_zero, hY k hk, add_sub_cancel]
end MoulinHelped.Adaptive.Witness
