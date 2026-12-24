import MoulinMajority.Sealed.Identify.Proof.Plan
import MoulinMajority.Proof.CallJoinAll
import MoulinMajority.Proof.All
/-! # Over ideal channels the points of honest parties lie on polynomials -/
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Sealed.Identify
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Road
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z : MoulinMajority.St (later G g)}

theorem not_apart (planned : Planned) (hG : G.Ok) (h : ByteBlame.Road.Traced z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g) {j' key}
    (hj' : (j', key) ∈ z.2.1.reports) {S} {K : ℕ} {past o} (some' : past ≠ [])
    (runs : ∀ j ∈ S \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = .batch S key K ∧ past <:+ a.transcript.past ∧ a.own.2 = o j) :
    Lined (.batch S key K) o := by
  by_contra off
  have hρ := planned G hG
  have gl := glob hG hρ h.1
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ z.2.1.reports, x.2.keyNo = key.keyNo → z.2.1.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole ⟨_, e⟩
  obtain ⟨-, -, -, u, -, hu⟩ := hk _ hj' rfl
  let t : Task G := .batch S key K
  have came (j) (hj : j ∈ S \ G.corrupt) : ∃ b ∈ z.1.runs, ∃ κ P, b.result = some κ ∧ b.party = j ∧ b.transcript.task.afterCommit = t ∧ b.transcript.sid.isSome ∧
      b.transcript.afterCommit.sid = (⟨t, past⟩ : Transcript G).sid ∧
      o j = Function.update (κ.out j (z.1.own b) + Pi.single .pad P) .key (curve t.f u (G.point j)) := by
    obtain ⟨a, ma, rfl, a2, a3, a4⟩ := runs j hj
    obtain ⟨b, mb, κ, v, P, b1, b2, b3, b4, b5, b6⟩ := h.2 a ma S key K a2
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 mb
    have ok := (gl.sane.runs c b hc).task.1.after hG; rw [← Transcript.after_t, b3, a2] at ok
    have ne : b.transcript.past ≠ [] := fun e => by have := (Glob.kept_spec gl.sane.toTidy mb (by rw [b1]; rfl)).2; simp [e] at this
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
    refine ⟨b, mb, κ, P, b1, b2, b.transcript.after_t.symm.trans (b3.trans a2), Transcript.rid_isSome.2 ne,
      (Glob.rid_suffix b3.symm b4 (Transcript.rid_isSome.1 (by rw [Transcript.after_rid hI]; rfl))).symm.trans
      (Glob.rid_suffix (d := ⟨t, past⟩) a2 a3 some'), ?_⟩
    rw [← a4, b6, gl.single _ _ _ _ b5 (hu _ (sdiff_subset_sdiff ok.1 (Subset.refl _) hj))]; rfl
  rcases (S \ G.corrupt).eq_empty_or_nonempty with e | ⟨j₀, hj₀⟩
  · exact off ⟨0, fun j hj => by rw [show (Task.batch S key K).parties \ G.corrupt = ∅ from e] at hj; cases hj⟩
  obtain ⟨b₀, m₀, κ, -, k₀, -, t₀, some₀, r₀, -⟩ := came j₀ hj₀
  obtain ⟨c₀, hc₀⟩ := List.mem_iff_getElem?.1 m₀
  have f₀ := gl.sane.runs c₀ b₀ hc₀
  have : Nonempty (PrepResult G) := ⟨κ⟩
  have : Nonempty (PrepRun G) := ⟨b₀⟩
  choose! b mb κ' P kb sb tb ib rb ob using came
  have lined : Lined t fun j => Function.update (κ.out j (z.1.holds b₀.transcript j) + Pi.single .pad (P j)) .key (curve t.f u (G.point j)) := by
    have st := (f₀.kept κ).1 k₀
    have ok := f₀.task.1
    by_cases k0 : b₀.transcript.task.slots = 0
    · rw [Task.after_plain k0] at t₀
      replace st := (member_done k0).1 st
      obtain ⟨c, hc⟩ := gl.firm kept b₀ m₀ (by rw [k₀]; rfl) (by rw [t₀]; rfl) k0
      simp only [World.points, t₀] at hc st ok
      obtain ⟨out, r, rfl, hout⟩ := done_ended (hρ t ok rfl) rfl st
      exact lined_entry hout r (o := z.1.holds b₀.transcript) ⟨c, hc⟩ P u
    · obtain ⟨-, γ, h3, rfl⟩ := done_packed ⟨hG, ok, k0⟩ st
      have := Call.lined_ended ⟨hG, ok, k0⟩ h3 (gl.packed kept b₀ m₀ (by rw [k₀]; rfl) k0) P u
      rwa [← Task.after_f, t₀] at this
  obtain ⟨c', hc'⟩ := lined
  refine off ⟨c', fun j hj => ?_⟩
  have rid := rid_back planned hG gl.sane (mb j hj) m₀ (kb j hj) k₀ (ib j hj) some₀ ((rb j hj).trans r₀.symm)
  have e : κ' j = κ := Key.SW.kept_same passed planned hG gl.sane (mb j hj) m₀ rid (ib j hj) (kb j hj) k₀
  have own : z.1.holds b₀.transcript j = z.1.own (b j) := by
    rw [World.holds, mate_eq gl.sane.toTidy (mb j hj) (sb j hj) (ib j hj) rid]; rfl
  rw [← hc' j hj, ob j hj, e]
  simp only [own]
/-- In a traced run that is neither lost nor broken, the honest points of each batch under a reported key lie on polynomials. -/
theorem not_unlined (planned : Planned) (hG : G.Ok) (h : ByteBlame.Road.Traced z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g) {key}
    (told : ∃ j, (j, key) ∈ z.2.1.reports) : ¬ UnlinedAt key z.2.1 := by
  rintro ⟨S, K, d, b, dt, ok, runs, off⟩
  obtain ⟨j', hj'⟩ := told
  rcases (S \ G.corrupt).eq_empty_or_nonempty with e | ⟨j, hj⟩
  · exact off ⟨0, fun j hj => by rw [dt, show (Task.batch S key K).parties \ G.corrupt = ∅ from e] at hj; cases hj⟩
  obtain ⟨m, -, td⟩ := runs j hj
  obtain ⟨a, ma, κ, -, -, a1, -, a3, a4, -⟩ := h.2 _ m S key K (by rw [td, dt])
  have gl := glob hG (planned G hG) h.1
  have ne : a.transcript.past ≠ [] := fun e => by have := (Glob.kept_spec gl.sane.toTidy ma (by rw [a1]; rfl)).2; simp [e] at this
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
  have ne' : a.transcript.afterCommit.past ≠ [] := Transcript.rid_isSome.1 (by rw [Transcript.after_rid hI]; rfl)
  have k0 : d.task.slots = 0 := by rw [← td, ← a3, Transcript.after_t]; exact Task.after_k _
  obtain ⟨k, s, w⟩ := K
  rw [dt] at k0 ok off
  obtain rfl : s = 0 := k0
  obtain rfl : w = 0 := by rcases ok.2.2.2.2.2.2 with u | u; exacts [u.2, absurd u.1 (by omega)]
  refine off (not_apart planned hG h kept whole hj' (K := k) (past := d.past) (fun e => ne' (List.eq_nil_of_suffix_nil (by rwa [td, e] at a4))) fun i hi => ?_)
  obtain ⟨m, p, td⟩ := runs i hi
  exact ⟨b i, m, p, by rw [td, dt], by rw [td], rfl⟩
theorem linedBelow_of (stops : CheckSound) (whole : KeyConsistent) (planned : Planned) : LinedBelow := fun G α A keys ok => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : α → State G → X Bool := fun y s => pure (decide (∃ key ∈ keys y, UnlinedAt key s ∧ ∃ j, (j, key) ∈ s.reports)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play A) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    have hU := later_ok g last; have he := ends_any g last A
    let pay : Pay (later G g) α := fun y s =>
      if s.2 then 0 else if (∃ key ∈ keys y, UnlinedAt key s.1 ∧ ∃ j, (j, key) ∈ s.1.reports) ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (A ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · have none (p : Prog (Move G) Move.Reply α) : Law.Calls (fun x => decide (({} : MoulinMajority.CoordRuns G).Holds x)) p 0 := by
          induction p with
          | ret a => trivial
          | draw p f ih => exact fun b _ => ih b
          | ask x f ih =>
            have e : ¬ ({} : MoulinMajority.CoordRuns G).Holds x := by rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds]
            exact ⟨by simp [e], fun y => by simpa using ih y⟩
        obtain ⟨⟨key, -, un, told⟩, h3⟩ := h2
        exact absurd un (not_unlined planned ok ((traced_steady ok (planned G ok)).free (free_of_calls (none _) r hr) ⟨.refl, nofun⟩)
          (by simpa using h1) h3 told)
      · rfl
    have stop := stops G _ Task.plan (later G g) pay (A ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, ends_any g inconsistent A', zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : ∃ key ∈ keys r.1, UnlinedAt key r.2.2.1 ∧ ∃ j, (j, key) ∈ r.2.2.1.reports <;>
      simp only [l, a, b] <;> simp [l, a]
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := whole G A' ok
  rw [chance_eq] at w
  rw [zero_mul, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt, hd, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  rw [chance_eq]
  refine this.trans ((add_le_add w le_rfl).trans ?_)
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left half_le nb0
  simp only [blameError, checkError]
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith
open MoulinMajority.Linking in
theorem linedBelow : LinedBelow := linedBelow_of (stops keeps shifts) keyConsistent planned
end MoulinMajority.Sealed.Identify
