import Moulin.Proof.Chain.WitAll
import MoulinHelped.Witness.Runs.MoreSigCoin
import MoulinHelped.Witness.Runs.MoreSigEarly
import MoulinHelped.Witness.Runs.MoreSigReady
import MoulinHelped.Witness.Runs.MoreSigWave
import MoulinHelped.Witness.Runs.RestKey
import MoulinHelped.Witness.Runs.RestWave
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval eval_bind eval_pure eval_call fixed_eval noDraw_bind noDraw_call)
variable {G : Setup}

theorem hash_eq : hash = Chain.H := rfl
attribute [local irreducible] pickOffset least
section
attribute [local irreducible] verify digest
theorem noDraw_verify (k : PK) (m : Bytes) (σ : Sig) : NoDraw (verify hash k m σ) := by
  rw [hash_eq]; exact Chain.verify_still m k σ
theorem noDraw_steer (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : NoDraw (pickOffset r hash A mu wt) := by
  rw [hash_eq]; exact Chain.noDraw_steer r A mu wt

theorem gives_forged (g : Oracles) {s : State G} {no : ℕ} {j : Party G} {key : KeyInfo} {v : Vals}
    (h : s.stored[no]? = some (j, key, v)) (onMu : Bool) (m : Bytes) (σ : Sig) {b : Bool}
    (hb : (Hop.eval g (verify hash (key.pk (g (Ora.a key.rho))) m σ) ∧ ∀ y ∈ s.sessions, y.1 = key.keyNo → s.Signed y.2.1 →
      if onMu then y.2.2.2 ≠ Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) m) else y.2.2.1 ≠ m) ↔ b = true) :
    Gives g onMu (.forged no m σ) s b := by
  have hN : NoDraw (adversaryWins onMu (.forged no m σ) s) := by
    simp only [adversaryWins, h, Option.elim_some]
    refine noDraw_bind (noDraw_call _) fun A => ?_
    refine noDraw_bind (noDraw_verify _ _ _) fun _ => ?_
    exact noDraw_bind (noDraw_digest _ _) fun _ => trivial
  rw [Gives, fixed_eval g hN]
  simp only [adversaryWins, h, Option.elim_some, eval_bind, eval_call, eval_pure]
  congr 1
  cases b
  · exact decide_eq_false fun e => Bool.false_ne_true (hb.1 e)
  · exact decide_eq_true (hb.2 rfl)
end

theorem verify_short (k : PK) (m : Bytes) {z : Vec 5 Fq} (h : size (centred z) ≤ 1) :
    Hop.eval Chain.table (verify hash k m ⟨take 48 Chain.full, z, fun _ => false⟩) := by
  simp only [verify, recompute, digest, hash, eval_bind, eval_pure, eval_call, Chain.table_h]
  exact ⟨h.trans_lt (by norm_num), trivial⟩

theorem rounded_zero (t : Task G) {x : ℕ → Moulin.Fp} (hx : ∀ g < 2816, x g = 0) : rounded t x 0 = 0 := by
  have e : both x = 0 := Prod.ext (funext fun k => hx _ (by have := k.2; omega)) (funext fun k => hx _ (by have := k.2; omega))
  rw [rounded, e, zero_add, Chain.residue_zero]

theorem verifies : Verifies := by
  obtain ⟨T, δ, r, N, κ, wd, M, key, he, hl⟩ := key_at_table
  obtain ⟨T', N', κ', x, hplain, hbe, hN', hx, hx0, ⟨X, C, hX, hC, h0, hj⟩, hq0⟩ := batch_zero key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, hsuf, hruns₀, htab, himg, hown⟩ := ready_more he hl hbe
  have hA : ∀ j, (p j).A = 0 := fun j => (hown j).1
  have hgo := wave_goes Chain.table key own p D₀ 0 [] (fun _ => rfl) hat.task hA
    ⟨X, C, fun j => ((hown j).2 0).1.trans (hX j), fun j => ((hown j).2 0).2.1.trans (hC j), h0, hj⟩
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
  obtain ⟨xs, s₁, hp₁, -, -, hrec, htag, hwv₁, -, hruns⟩ := waves_only Chain.table D₀ d hat.inj own p [0] [] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 0).2.2 (by rw [hx]; rfl)) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hreach : Reached Chain.table (w, (s₁, b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, hwaved⟩ := wave_waved Chain.table (fun _ => rfl) own p D₀ [] hold hA (img := (p j₀).on [0])
    (fun j => by unfold ReadyBatch.on; rw [himg j j₀ rfl]) (fun j k => by rw [((hown j).2 0).1]; exact hq0 j k) hgo w s₁ b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached Chain.table (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  generalize hmu : Hop.eval Chain.table (digest hash (key.pk (Chain.table (Ora.a key.rho))) []) = mu
  have hmu' : ∀ j, muAt Chain.table (p j) [] = mu := fun j => by rw [muAt, hat.pool, (hown j).1, hmu]
  have hall : s₂.sessions = ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).reverse.map
      fun _ => (key.keyNo, waveDg D₀ [0] [], ([] : Bytes), mu) := by
    have e : s₂.sessions = s₁.sessions := waves_pathN (trio_ok 1) hp₂ (inv_reached (trio_ok 1) hreach)
    rw [e, hwv₁, show s.sessions = [] from hwv, List.append_nil]
    exact List.map_congr_left fun j _ => by rw [hat.pool, hmu']
  have hin : (key.keyNo, waveDg D₀ [0] [], ([] : Bytes), mu) ∈ s₂.sessions := by
    rw [hall]; exact List.mem_map.2 ⟨j₀, List.mem_reverse.2 (hmem j₀), rfl⟩
  have hsigned : s₂.Signed (waveDg D₀ [0] []) := fun j _ =>
    .inl ⟨_, hkeep.1 _ (htag j (hmem j) (by rw [hold]; exact mem_univ _)), rfl, rfl⟩
  obtain ⟨v, hv⟩ := hat.stored j₀ (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (hkeep.2.2.1 _ (by rw [hrec]; exact hv) : (j₀, key, v) ∈ s₂.stored)
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hend
  have hdt : (waveDg D₀ [0] []).task = tb key := hat.task
  have hsuf' : (D (tb key) T' (fun _ => 0) batchReplies N').past <:+ (waveDg D₀ [0] []).past :=
    hsuf.trans (List.suffix_cons _ _)
  have hdy := dy_zero rfl rfl hplain hsane hN' hruns₀ htab hdt hsuf'
  refine ⟨trio 1, Chain.table, (w, (s₂, b)), no, (j₀, key, v), univ, 4, 0, waveDg D₀ [0] [], [], mu, 0, (p j₀).on [0],
    fun _ => 0, fun _ => 0, x, ⟨least (tb key).row 0 (enc' 14 fun k => ((0 : Vals) k).2 + (p j₀).on [0] 0 k) 0,
      take 48 Chain.full, 0⟩, ?_⟩
  intro s' key' t σ
  have hz : σ.z = 0 + Chain.shiftOf (least (tb key).row 0 (enc' 14 fun k => ((0 : Vals) k).2 + (p j₀).on [0] 0 k) 0) := by
    funext k
    simp only [σ, hdy, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, Prod.fst_zero, Int.cast_zero, Pi.add_apply,
      add_zero, zero_add]
  have hok : Hop.eval Chain.table (verify hash (key.pk (Chain.table (Ora.a key.rho))) [] σ) :=
    verify_short _ _ (z := σ.z) (by rw [hz]; exact Chain.small_shift _)
  refine ⟨trio_ok 1, hend, hno, tb_ok key hl.home, hdt, ⟨_, rfl, rfl⟩, hin, hsigned, fun j _ => hwaved j, fun j _ => ?_, ?_,
    fun onMu => ⟨gives_forged _ hno onMu _ _ ?_, gives_forged _ (j := j₀) (key := key) (v := v) (by exact hno) onMu _ _ ?_⟩⟩
  · refine ⟨_, mate_runAt hsane hN' (hruns₀ j) hdt hsuf', log_long hsane hN' (hruns₀ j), κ', ?_, hx⟩
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [runAt, hbe.done j]
    rfl
  · rw [fixed_eval _ (noDraw_steer _ _ _ _)]
    exact congrArg PMF.pure (steer_full (g := Chain.table) (fun _ => rfl) _ _ _ _)
  · refine ⟨fun h => ?_, nofun⟩
    have := h.2 _ hin rfl hsigned
    rw [hmu] at this
    cases onMu <;> simp at this
  · refine ⟨fun _ => rfl, fun _ => ⟨hok, fun y hy => ?_⟩⟩
    obtain ⟨hy, hne⟩ := List.mem_filter.1 hy
    rw [show s'.sessions = _ from hall] at hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact absurd rfl (of_decide_eq_true hne)
end MoulinHelped.Witness.More
