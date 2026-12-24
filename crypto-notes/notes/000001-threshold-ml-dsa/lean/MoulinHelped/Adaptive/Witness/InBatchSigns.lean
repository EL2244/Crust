import MoulinHelped.Adaptive.Witness.InBatch
import MoulinHelped.Adaptive.Witness.InBatchFall
import MoulinHelped.Adaptive.Witness.RoundAcross
import MoulinHelped.Adaptive.Witness.RoundDuo
import MoulinHelped.Adaptive.Witness.RoundSums
/-! # Four rounds sign after a fall inside the batch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted Refused)

open Round MoulinHelped.Fast.Witness in
/-- Verify refuses the response that lacks a term of 1 at each place. -/
theorem refused_alone {g w s key sk Ky D pool o c ci u P σ} (h : Poised g w s key sk Ky D pool o c ci u P σ) {v more : Vals}
    (sum : ∀ k : Fin (5 * 256), (((v + more) k).1.val : Fq) = (c 0 (.nonce 0) k).2 + scale P.c (modq sk.1) k) (one : ∀ k < 1280, (more k).1 = 1) :
    Refused g (key.pk pool.A) MoulinHelped.Witness.Keyed.msg₁ σ.ct (opened v + fun i : Fin (5 * 256) => pubOf w key D u i + Correct.offset P.k i) := by
  obtain ⟨k₀, three⟩ := h.place
  have := h.odd (fun k => if ((v + more) k).1 = 0 then 0 else 1) (fun i => by split_ifs <;> norm_num) ⟨k₀, by
    rw [if_neg fun e => absurd ((sum k₀).trans three) (by rw [e]; decide +kernel)]; exact odd_one⟩
  refine (congrArg (Refused g (key.pk pool.A) MoulinHelped.Witness.Keyed.msg₁ σ.ct) (funext fun k => ?_)).mpr this
  have m : (v k).1 = ((v + more) k).1 - 1 := eq_sub_of_add_eq (by rw [← one k k.2]; rfl)
  have e := sum k
  simp only [Pi.add_apply] at m e
  simp only [h.response, opened, Pi.add_apply, Pi.sub_apply, modq]
  generalize (v k + more k).1 = x at m e
  rw [m, MoulinHelped.Witness.Keyed.val_pred, e]
  ring
open Round MoulinHelped.Fast.Witness in
attribute [local irreducible] pickOffset least in
theorem signs_after_fall_in_batch : SignsAfterFallInBatch := by
  obtain ⟨g, w, s, key, sk, Ky, D, pool, o, c, ci, u, P, σ, h⟩ : ∃ g, ∃ (w : MoulinHelped.World (duo.static ∅)) (s : MoulinHelped.State (duo.static ∅)), ∃ key sk Ky,
    ∃ D : MoulinHelped.Transcript (duo.static ∅), ∃ pool, ∃ o : Party duo → MoulinHelped.OutputShares, ∃ c, ∃ ci : Party duo → ℕ, ∃ u P σ,
      Poised g w s key sk Ky D pool o c ci u P σ := ready_duo
  obtain ⟨K, M, I, T, κ, cut, sid, held, ended, outs⟩ : ∃ K M I T, ∃ κ : MoulinHelped.PrepResult (duo.static ∅), MoulinHelped.Fast.Witness.Cut (G := duo.static ∅) g _ K M _ I T ∧ _ := h.cut
  obtain ⟨xs, z₀, p₀, f₀, st, calm, go⟩ := Early.after_cut duo_alone cut
  let t₀ : MoulinHelped.Task (duo.static ∅) := tD key
  let S : Finset (Party duo) := duo.members 0
  have all (i : Party duo) : i ∈ S := mem_filter.2 ⟨mem_univ _, rfl⟩
  have hS : S = univ := eq_univ_of_forall all
  let t : Task duo := .batch S key.up ⟨4, 0, 0, {1, 2}⟩
  let D' : Transcript duo := MoulinHelped.Transcript.up (G := duo) (C := ∅) D
  let o' (i : Party duo) := upShares (o i)
  let κ' : PrepResult duo := MoulinHelped.PrepResult.up (G := duo) (C := ∅) κ
  have ew : z₀.w = MoulinHelped.World.up (G := duo) (C := ∅) M.1 := congrArg (·.1) st
  have es : z₀.s.stored = (MoulinHelped.State.up (G := duo) (C := ∅) K.2.1).stored := (congrArg (·.2.stored) st).trans (by simp only [upGame, cut.same])
  have dt : D'.task = t := congrArg (MoulinHelped.Task.up (G := duo) (C := ∅)) h.task
  have mem (i : Party duo) : (i, key.up, curve 1 Ky (duo.point i)) ∈ z₀.s.stored := es ▸ List.mem_map.2 ⟨_, (held i).2.1, rfl⟩
  have tb : z₀.w.tables.lookup (upSid I) = some (upTable T) := by rw [ew, up_tables, cut.table]; rfl
  have each (i : Party duo) : ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.task = t ∧ a.transcript.sid = some (upSid I) ∧ a.transcript.past.length = 2 ∧ a.wait.isSome := by
    obtain ⟨a, m, e₁, e₂, e₃, e₄, e₅⟩ := cut.each i (mem_sdiff.2 ⟨all i, notMem_empty _⟩)
    exact ⟨upPrep a, ew ▸ List.mem_map_of_mem m, e₁, congrArg (·.up) e₂, (up_sid _).trans (by rw [e₅]; rfl), by simpa [upPrep, MoulinHelped.Run.up, MoulinHelped.Transcript.up] using e₃,
      by simpa [upPrep, MoulinHelped.Run.up] using e₄⟩
  have task : (upSid (G := duo) (C := ∅) I).1 = t := by
    obtain ⟨a₀, -, -, t₀, i₀, -⟩ := each 0
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 i₀
    exact (congrArg (·.1) e).symm.trans t₀
  have tops : heads z₀.w = heads (MoulinHelped.World.up (G := duo) (C := ∅) w) := by
    obtain ⟨_, q₁⟩ := cut.first; obtain ⟨_, q₂⟩ := cut.second; obtain ⟨_, q₃⟩ := cut.third
    have gr := grows_path duo0_ok q₃.1 (MoulinHelped.Witness.More.sane_reached duo0_ok ⟨_, (MoulinHelped.Witness.PathN.append g q₁ q₂).1⟩)
    rw [ew]
    refine List.ext_getElem? fun n => ?_
    simp only [heads, up_prepRuns, List.getElem?_map]
    cases e : M.1.runs[n]? with
    | none => rw [List.getElem?_eq_none ((show w.runs.length = _ from cut.len).trans_le (List.getElem?_eq_none_iff.1 e))]
    | some a =>
      obtain ⟨b, e', e₁, e₂, -⟩ := gr.runs n a e
      rw [show w.runs[n]? = some b from e']
      exact congrArg some (Prod.ext e₁.symm (congrArg (MoulinHelped.Task.up (G := duo) (C := ∅)) e₂.symm))
  have nonce : through duo.point S (fun i => o' i (.nonce 0)) 0 = c 0 (.nonce 0) := by
    rw [show (fun i => o' i (.nonce 0)) = fun i => curve 1 (c · (.nonce 0)) (duo.point i) from funext fun i => (h.lined i (.nonce 0) nofun nofun).trans (by simp only [curve, Finset.sum_apply]; rfl),
      through_curve (x := duo.point) (duo_fit.2 0).1.injOn (fun a _ => (duo_fit.1 a).2) (by rw [show duo.members 0 = univ from hS]; decide)]
    simp [curve, sum_range_succ]
  have pA : pool.up.A = g (Ora.a key.up.rho) := h.pA
  have pK : pool.up.key = key.up := congrArg MoulinHelped.KeyInfo.up h.pK
  have acc : Accepted g (key.up.pk (g (Ora.a key.up.rho))) MoulinHelped.Witness.Keyed.msg₁ σ := pA ▸ h.accepted
  obtain ⟨im, img, him⟩ := h.image
  have rev : κ'.revealed 0 = some u := by
    obtain ⟨a, ma, κ₁, m₁, r⟩ := h.shown (0 : Party duo)
    obtain ⟨a', ma', m₂⟩ := ended (0 : Party duo)
    obtain rfl := Option.some.inj (ma.symm.trans ma')
    obtain rfl := Option.some.inj (m₁.symm.trans m₂)
    exact r
  have sg : t.signers = {0, 1} := by simp only [t, Task.signers, hS]; decide
  have ro : t.dealers = [0, 1, 2] ∧ t.rounders = univ := by
    simp only [t, Task.dealers, Task.rounders, Task.holders, Task.parties, Task.f, hS, Fin.sort_univ]; decide
  refine ⟨duo, g, xs, z₀, S, key.up, sk, Ky, ⟨4, 0, 0, {1, 2}⟩, 0, MoulinHelped.Witness.Keyed.msg₁, D', upSid I, upTable T, κ', pool.up, o', u, P, σ, duo_fit, p₀, f₀,
    ⟨h.finds, ⟨by rw [show duo.params _ = .c32 from rfl]; exact h.zero, h.tags⟩, fun i _ => ⟨?_, mem i⟩⟩, h.real, dt, rfl, ro.2.trans hS.symm, by rw [show Task.signers _ = _ from sg]; rfl, (up_sid _).trans (congrArg (Option.map (upSid (G := duo) (C := ∅))) sid), rev, fun i _ => each i, fun v => ?_, tb, ?_⟩
  · exact (show z₀.s.reports = (MoulinHelped.State.up (G := duo) (C := ∅) K.2.1).reports from (congrArg (·.2.reports) st).trans (by simp only [upGame, cut.same])) ▸
      List.mem_map.2 ⟨_, (held i).1, rfl⟩
  · obtain ⟨_, q⟩ := cut.first
    have sane := MoulinHelped.Witness.More.sane_reached duo0_ok ⟨_, q.1⟩
    rw [ew] at v
    simp only [MoulinHelped.World.up, List.map_map, cut.committed, List.mem_map] at v
    obtain ⟨y, my, ey⟩ := v
    obtain ⟨a, ma, ea, -⟩ := (sane.passed.2 I).1 (List.mem_map.2 ⟨y, my, sid_up_inj.1 ey⟩)
    exact (cut.idle a ma).2 ea
  simp only [nonce]
  rw [← pA]
  refine ⟨h.ct, h.weight, h.high, h.accepted, h.others, h.less, ⟨0, ro.1 ▸ by decide, by rw [show Task.rounders _ = _ from ro.2, show Task.signers _ = _ from sg]; decide⟩,
    ⟨2, ro.1 ▸ by decide, by rw [show Task.rounders _ = _ from ro.2, show Task.signers _ = _ from sg]; decide⟩, fun j _ _ => ?_⟩
  obtain ⟨ys, z₁, p₁, ⟨fl, near, φ, at'⟩, o₁, l₁, m₁, like⟩ := go j
  have fz : z₁.fallen = {j} := congrArg List.toFinset fl
  have quiet : z₁.s.sessions = [] := List.eq_nil_of_subset_nil fun _ m =>
    (show (MoulinHelped.State.up (G := duo) (C := ∅) s).sessions = [] from congrArg (List.map _) h.quiet) ▸ at'.sessions m
  have pub (i : ℕ) : told z₁.w D' (2816 * candidateOf t (D'.reply 3) 0 + i) + (flat (rounded t u 0) i : ℤ) = pubOf w key D u i := by
    rw [Early.told_alike like, told_up, up_reply]; rfl
  have ready (i : Party duo) (ne : i ≠ j) : ∃ a, z₁.s.runs[φ (ci i)]? = some a ∧ a.party = i ∧ a.transcript = D' ∧ a.own.2 = o' i ∧ a.result = some (some pool.up) := by
    obtain ⟨a, r₁, r₂, r₃, r₄, r₅⟩ := h.runs i
    exact ⟨upOnline (G := duo) (C := ∅) a, at'.runs _ _ ((List.getElem?_map ..).trans (congrArg (Option.map _) r₁)) (fun q => ne (r₂.symm.trans q)), r₂,
      congrArg (MoulinHelped.Transcript.up (G := duo) (C := ∅)) r₃, congrArg upShares r₄, by simp only [upOnline, MoulinHelped.Run.up, r₅]; rfl⟩
  obtain ⟨i₀, s₀, hi₀⟩ : ∃ i ∈ t.signers, i ≠ j := sg ▸ (by decide : ∀ j : Party duo, ∃ i ∈ ({0, 1} : Finset (Party duo)), i ≠ j) j
  have picked := h.picked
  simp only [MoulinHelped.Correct.Picked] at picked
  simp only [t] at pub
  refine ⟨z₀.history j, ys, z₁, fun i => φ (ci i), ?_⟩
  simp only [pub]
  refine ⟨answer_fall ⟨by simp [Stand.fallen, f₀], fun ρ => (card_le_card inter_subset_right).trans (by rw [duo_f, Stand.fallen, f₀]; rfl)⟩,
    ⟨_, ((shows_any duo z₀ j).1 _ _).2 (mem j), (held j).2.2⟩,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨MoulinHelped.Witness.lookup_mem tb, by simp [task, t, Task.parties, all]⟩, rfl⟩, ?_, p₁,
    by simpa [heads, Stand.without] using congrArg List.length near.heads, ?_, quiet, fun i hi => ⟨?_, ready i (mem_erase.1 hi).1⟩,
    by simp only [MoulinHelped.Correct.Picked]; exact picked, h.response, fun π => ?_⟩
  · obtain ⟨p, e₁, e₂, e₃⟩ := outs j
    refine ⟨MoulinHelped.PartyState.up (G := duo) (C := ∅) p, by simp only [MoulinHelped.PartyState.up, e₁]; rfl, fun x n₁ n₂ n₃ => ?_,
      by rw [hS]; exact e₃, (h.part j).trans ((congrArg _ (shares_down_up _).symm).trans (up_depositShare (G := duo) (C := ∅) t₀ j pool (o' j)).symm)⟩
    have n₃' : x.down ≠ .part := fun q => n₃ (by cases x <;> first | rfl | cases q)
    have n₁' : x.down ≠ .key := fun q => n₁ (by cases x <;> first | rfl | cases q)
    have n₂' : x.down ≠ .pad := fun q => n₂ (by cases x <;> first | rfl | cases q)
    exact (e₂ x.down n₁' n₂' n₃').trans (congrArg (κ.out j · x.down) (state_down_up (G := duo) (C := ∅) p).symm)
  · obtain ⟨a, m, e₁, e₂, e₃⟩ := cut.ended i₀ (mem_sdiff.2 ⟨all _, notMem_empty _⟩)
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (near.done (upPrep a) (List.mem_map_of_mem m) (fun q => hi₀ (e₁.symm.trans q)) ((up_sid _).trans (by rw [e₂]; rfl))
      (by simpa [upPrep, MoulinHelped.Run.up] using e₃))
    exact List.mem_map_of_mem (MoulinHelped.Witness.lookup_mem e)
  · obtain ⟨a, ma, r⟩ := ended i
    have := Early.peer_alike like D' i
    rw [up_peerRun, show MoulinHelped.World.peerRun (G := duo.static ∅) w D i = some a from ma] at this
    generalize z₁.w.peerRun D' i = y at this
    cases this with
    | some v =>
      have pa : a.party = i := by have := List.find?_some ma; simp only [decide_eq_true_eq] at this; exact this.1
      exact ⟨_, rfl, (v.2.2.2 fun q => (mem_erase.1 hi).1 (pa.symm.trans q)).trans (congrArg (Option.map _) r)⟩
  let e (k : ℕ) (i : Party duo) := padAmong (π k) (t.signers \ {j}) i
  have ej (k) : e k j = 0 := if_neg (by simp)
  have he (k) : ∑ i ∈ t.signers, e k i = 0 :=
    (sum_subset sdiff_subset fun i _ hi => if_neg hi).symm.trans (@among_sum duo (Bad.of (G := duo) ∅) _ _)
  obtain ⟨W, rest⟩ := Sums.replies (G := duo) (C := ∅) (t := t₀) h.part c duo0_ok h.ok ⟨_, _, _, rfl, rfl⟩ (show 0 < 4 by decide) h.lined
    (sum_eq_zero fun i _ => h.pad i) (e := e) (fun k _ => he k) j
  let w₁ := Sums.total t o' j (fun _ => sentW pool.A [0] (pool.up.on [0])) (e 0)
  let b₀ : Session duo := ⟨D', pool.up, 0, MoulinHelped.Witness.Keyed.msg₁, fun i => φ (ci i), 0, { sum := w₁ }, {}, {}⟩
  have c0 : b₀.ch g 0 = some P.c := by
    have e : tildes pool.up [0] w₁ 0 = some (enc' 14 (MoulinHelped.imageOf pool.A fun i => (c 0 (.nonce 0) i).2 + pubOf w key D u i)) := by
      simp only [tildes, ReadyBatch.on, show pool.up.image 0 = some im from img, List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some, List.mem_singleton, Option.getD_some]
      exact congrArg (fun x => some (enc' 14 x)) (funext fun k => (congrArg (· + im k) ((congrArg (fun n => (w₁ n).2) (Nat.zero_add _)).trans (W k k.2))).trans (him k))
    have pick := h.picked
    rw [MoulinHelped.Correct.Picked, Up.fixed_bind, Hop.fixed_eval _ (noDraw_digest' _ _), PMF.pure_bind, Hop.fixed_eval _ (MoulinHelped.Fast.Witness.noDraw_steer' _ _ _ _), ← h.pK] at pick
    simp only [Session.ch, picksAt, b₀, dif_pos (show 0 < 32 by norm_num), Hop.eval_each, e, Option.elim, dt]
    exact congrArg (Option.map Pick.c) (pure_inj pick)
  obtain ⟨-, tests, one, opens⟩ := rest _ _ c0
  replace opens := opens h.gate
  let x₁ := Sums.total t o' j (fun _ => sentGv t pool.maskedKey (b₀.ch g) [0] [0] w₁) (e 1)
  let y₁ := Sums.total t o' j (sentAcc t · (b₀.ch g) [0] x₁) (e 2)
  let b : Session duo := { b₀ with r₂ := { sum := x₁ }, r₃ := { sum := y₁ } }
  have bt : b.batch.task = t := dt
  let v (k : ℕ) (i : Party duo) := term t i (b.out g k i) (o' i) + e k i
  have h₀ : At g b o' v π 0 0 z₁ := ⟨fun i _ _ up => ready i (by simpa [fz] using up), nofun, fun i k _ => by simp [m₁], fun k _ => by simp [l₁],
    fun ⟨_, u⟩ => absurd rfl u, by simp [quiet], by simp [o₁]⟩
  have live : b.ch g b.τ ≠ none := by rw [show b.ch g b.τ = some P.c from c0]; nofun
  obtain ⟨R, z, -, q, hz, hw, hf, hs, -⟩ := At.walk (by rw [show b.pool.image b.τ = some im from img]; nofun) live
    (fun i hi => by simp only [v, Session.out, bt]; exact tests i (show i ∈ t.signers from bt ▸ hi)) (F := {j}) (x := fun _ _ => 0)
    (Leads.waves (T := t.signers.erase j) 4 0 0 (fun _ _ => rfl) fun i hi k _ u =>
      ⟨by rw [bt]; exact (mem_erase.1 hi).2, by simpa using (mem_erase.1 hi).1, by omega, by rw [bt, add_zero]⟩) h₀ fz
  have full {i : Party duo} (hi : i ∈ t.signers.erase j) : (if i ∈ t.signers.erase j then 0 + 4 else (0 : Party duo → ℕ) i) = 3 + 1 := if_pos hi
  have m₀ : i₀ ∈ t.signers.erase j := mem_erase.2 ⟨hi₀, s₀⟩
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (show (i₀, key.up, curve 1 Ky (duo.point i₀)) ∈ z.s.stored from hs ▸ List.mem_of_mem_filter
    (p := fun y => decide (y.1 ≠ j)) (by rw [at'.stored]; exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (h.kept i₀).2, rfl⟩, decide_eq_true hi₀⟩))
  have fz' : z.fallen = {j} := by rw [Stand.fallen, hf]; exact fz
  have hd : heads z.w = heads z₀.w := by rw [hw, near.heads, heads, without_runs]; rfl
  have counts : z.Counts (.forged no MoulinHelped.Witness.Keyed.msg₁ σ) := ⟨capped_duo (fun y m => by
      obtain ⟨a, ma, rfl⟩ := List.mem_map.1 (hd ▸ m); exact (calm.prep a ma).2) (fun i k => by
      rw [hd, tops, heads, up_prepRuns, List.map_map, List.countP_map]
      refine le_of_eq_of_le (List.countP_congr fun a _ => ?_) (h.heads i k)
      simp only [comp_apply, upPrep, MoulinHelped.Run.up, up_task, up_cap, decide_eq_true_eq]
      rfl) (hz.spent.trans ((sum_le_card_nsmul _ _ 4 fun i _ => by split_ifs <;> simp).trans (by decide))), fun y my => by
    obtain rfl := Option.some.inj (hno.symm.trans my)
    rw [fz']; simpa using hi₀⟩
  have steps := @says_out duo g b (Bad.of (G := duo) ∅) live j
  rw [bt] at steps
  have val (k : Fin (5 * 256)) : (((∑ i ∈ t.signers, (b.out g 3 i).shown (v 3 i) + coordinatorTerm t o' (b.out g 3 j)) k).1.val : Fq) =
      (c 0 (.nonce 0) k).2 + scale P.c (modq sk.1) k := by
    have sh (i y) : ((b.out g 3 i).shown y k).1 = (y k).1 := if_pos (show k.val < 1280 * 1 from k.2)
    have sum : ((∑ i ∈ t.signers, (b.out g 3 i).shown (v 3 i) + coordinatorTerm t o' (b.out g 3 j)) k).1 =
        ((∑ i ∈ t.signers, term t i (b.out g 3 i) (o' i) + coordinatorTerm t o' (b.out g 3 j)) k).1 := by
      rw [← add_zero (∑ i ∈ t.signers, term t i _ _), ← he 3, ← sum_add_distrib]
      simp only [Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, sh, v]
    have last := (opens k).1
    rw [h.keyq] at last
    refine ((congrArg (fun x : Moulin.Fp => (x.val : Fq)) sum).trans ?_).trans last
    simp only [Session.out, bt]; rfl
  refine ⟨R, b.r₁, b.r₂, b.r₃, _, z, (b.out g · j), fun k i => (b.out g k i).shown (v k i), no, waves_sorted _ _ _, q, hf.trans fl,
    fun k hk => ⟨(hz.links k hk).trans (if_pos ⟨i₀, by rw [full m₀]; omega⟩), steps k hk, fun _ => by simp only [v, ej, add_zero]; rfl⟩,
    fun i hi => ?_, fun k hk => ?_, h.response.trans (congrArg (· + _) (funext fun k => (val k).symm)),
    refused_alone h val fun k hk => by simp only [Session.out, bt]; exact (one k hk).trans (h.helper k hk), ⟨_, hno, rfl⟩, counts, fun onMu => ⟨?_, ?_⟩⟩
  · obtain ⟨a, u₁, u₂, u₃, -, u₄, -⟩ := hz.going i 3 (full hi)
    exact ⟨mem_keys.2 (show z.s.fast.marks.lookup (i, b.round 3) ≠ none by rw [hz.marks i 3 (by omega), full hi]; simp), a, u₁, u₂, u₃, u₄⟩
  · interval_cases k <;> simp only [v, Session.out, bt] <;> rfl
  · rw [forged_at hno counts acc]
    refine congrArg PMF.pure (decide_eq_false fun u => ?_)
    have := u _ (hz.session ⟨i₀, by rw [full m₀]; omega⟩) (congrArg (·.keyNo) pK) fun i mi => .inr (mem_keys.2 (by
      rw [hz.marks i 0 (by omega), full (mem_erase.2 ⟨by simpa [corrupt_at, fz'] using (mem_sdiff.1 mi).2, bt ▸ (mem_sdiff.1 mi).1⟩)]; simp))
    simp only [muAt, b, b₀, pA, pK] at this
    cases onMu <;> exact this rfl
  · rw [forged_at (z := { z with s.sessions := [] }) hno counts acc]
    exact congrArg PMF.pure (decide_eq_true nofun)
end MoulinHelped.Adaptive.Witness
