import ExactSeeds.SlotBatch.Proof.Joined.SignsRunFirst
import ExactSeeds.SlotRuns.Proof.TopReduces
/-! # If all attempts give output, the run gives what the values fix -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Proof (Trial signedOnly)
open SlotRuns.Proof.Trial (Ran)
open ExactSeeds.Proof.Runs (Scene output challenges_fixed)
open scoped ENNReal

namespace TheRun
variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires}
  {x : (J a.2).Session} {u : Left J h a} {v : Right J h a}

theorem onRun_zero {N : ℕ} {φ : ℕ → ℕ} (z : φ 0 = 0) {r : RunReq N} (hr : ∀ y ∈ r.attempts ++ r.gates, y.1 < 1) : onRun φ r = r := by
  have one (l : List Name) (hl : ∀ y ∈ l, y.1 < 1) : l.map (onName φ) = l :=
    (List.map_congr_left fun y hy => by
      obtain ⟨b, i⟩ := y
      obtain rfl : b = 0 := Nat.lt_one_iff.1 (hl _ hy)
      simp [onName, z]).trans (List.map_id l)
  rw [onRun, one _ fun y hy => hr y (List.mem_append_left _ hy), one _ fun y hy => hr y (List.mem_append_right _ hy)]

/-- At the end, the marks of the game on the engine are those of the ideal game. -/
theorem result_eq (RT : ResponseTrue) (S : Set J C a k') {C' : Finset G.H} (F : x.Takes C' k na ng) (R : Rel H C s u v)
    (some : (x.O \ C).Nonempty) (short : ∀ j, (v.1.books j).length ≤ 1 ∧ v.1.number j 0 = 0) {st : Protocol.State Γ.N (Held (rule J h))}
    (blank : (st.settled = fun _ => none) ∧ st.signed = [] ∧ st.given = []) {o view}
    (ran : Ran (Y := trial J h H E cap a s hid known points S.runs) (x.part na ng) 0 st (o, view) v.2.1.2)
    (kept : Kept (Y := trial J h H E cap a s hid known points S.runs) (x.part na ng) st.values v.2.1.2) :
    result H C a s o u.1 = signedOnly x.msg (output (E := scene J h H C cap a s) (x.part na ng) st.values) := by
  have same j (w) (hw : w ∈ (u.1.party j).mind.runs) : w.req = (x.part na ng) ∧ w ∈ (v.2.1.2.party j).runs ∧ onRun (v.1.number j) w.req = w.req := by
    have M := (R.party j).minds
    have e : onRun (v.1.number j) w.req = w.req := onRun_zero (short j).2 fun y hy =>
      (M.inside.2.2 w hw y hy).trans_le ((R.party j).books.length_eq.trans_le (short j).1)
    have : w ∈ (v.2.1.2.party j).runs := M.runs ▸ List.mem_map.2 ⟨w, hw, by rw [e]⟩
    exact ⟨kept.only j w this, this, e⟩
  have out : o = output (E := scene J h H C cap a s) (x.part na ng) st.values := ran.out
  have given (y) : y ∈ v.2.1.2.given ↔ ∃ σ ∈ o, y = (x.msg, σ) :=
    (ran.given y).trans (or_iff_right (by rw [blank.2.2]; exact List.not_mem_nil))
  rw [← out]
  refine Prod.ext rfl (Prod.ext (Set.ext fun y => ⟨fun c => (given y).1 ?_, fun c => R.given y ((given y).2 c)⟩)
    (Set.ext fun m => ⟨fun c => ?_, fun c => R.signed m ?_⟩))
  · obtain ⟨i, -, w, hw, c, b, xs, l, msg, ch, rel, all, sig⟩ := c
    obtain ⟨req, mem, -⟩ := same i w hw
    rw [req] at msg ch rel all sig
    obtain rfl : (scene J h H C cap a s).chal (x.part na ng) w.view = c :=
      Prog.ret.inj ((challenges_fixed (E := scene J h H C cap a s) (x.part na ng) w.view).symm.trans ch)
    obtain ⟨_, _, _, _, _, _, _, -, -, -, lt, -⟩ := ExactSeeds.Proof.step_tail_release rel
    have one {j r z} (c : u.1.Ran j r z) : z = (x.part na ng) := let ⟨⟨w, hw, e⟩, _⟩ := c; e ▸ (same j w hw).1
    obtain ⟨j₀, h₀⟩ := some
    obtain ⟨⟨⟨w₀, hw₀, e₀⟩, -⟩, held⟩ := all j₀ h₀
    have z₀ : onRun (v.1.number j₀) w₀.req = (x.part na ng) := (same j₀ w₀ hw₀).2.2.trans (same j₀ w₀ hw₀).1
    have := (RT Γ G J h H E C cap a s hid k' S u v R).2 j₀ l b ((scene J h H C cap a s).chal (x.part na ng) w.view b).2 w₀ hw₀ (e₀ ▸ held)
    rw [z₀] at this
    obtain ⟨xs', all', sum⟩ := this lt kept.started
    refine kept.given i w mem y ?_
    rw [show (trial J h H E cap a s hid known points S.runs).scene.stepAt (x.part na ng) w.view = .release b from rel]
    refine List.mem_singleton.2 (Prod.ext msg.symm (sig.trans (congrArg _ (funext fun p => ?_))))
    refine (sum_congr rfl fun n _ => sum_congr rfl fun j hj => ?_).trans ((sum p).trans (by rw [kept.values]; rfl))
    rw [one (all j hj).1, one (all' j hj).1]
  · obtain ⟨r, rfl, sub, card, all, -⟩ := c
    obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest (SlotRuns.Proof.card_le S.runs)
      (show Γ.f < #r.S by have := S.runs.profile.approvers; omega)
    obtain ⟨z, ⟨w, hw, rfl⟩, e⟩ := all j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    exact (congrArg (·.msg) e).symm.trans (congrArg (·.msg) (same j w hw).1)
  · obtain rfl : m = x.msg := c
    exact ran.settles.new (0, 0) (by rw [blank.1]) (ran.settled rfl _
      (List.mem_map.2 ⟨0, List.mem_range.2 F.sizes.1.1, rfl⟩))
end TheRun

open TheRun in
theorem runGood_of (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) : RunGood := by
  intro Γ G J h H E C cap a s hid k' S x k na ng g u v F R P tape p good D
  obtain ⟨c, ⟨m, st⟩, T, ⟨⟩⟩ := v
  have Z := zero S.runs F R P p D
  let Y := trial J h H E cap a s hid (streamsOf g m) m.named S.runs
  let Post (o : Option Sig) (z : Y.St) : Prop := (∃ view, Ran (Y := Y) (x.part na ng) 0 st (o, view) z) ∧ Kept (Y := Y) (x.part na ng) st.values z
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H E C cap a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C cap a s hid k' S)
    (x.runPart H (a, image a.2 s) na ng g) R
  refine (couple _ (fun r => ind (¬ (r.2.1 = c ∧ Post r.1 r.2.2.1.2))) (fun _ => ind_le_one _) fun r r' rel =>
    ind_mono fun no yes => ?_).trans ?_
  · obtain ⟨e, R'⟩ := rel.resolve_left no.1
    obtain ⟨ec, ⟨view, ran⟩, kept⟩ := yes
    exact no.2 (e ▸ result_eq RT S F R' (online S.runs F) (ec ▸ Z.short) D.rest.2 ran kept)
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H E C cap a s hid) (clerk (.plain H E)) _ c ((m, st), T, ())
    fun r => ind (¬ (r.1.2 = c ∧ Post r.1.1 r.2.1.2))).symm.le.trans ?_
  rw [serve_run (hid := hid) (known := streamsOf g m) (points := m.named) (cap := cap) S.runs x g (apart F) F.sets.2.2.2.1 Z.tag
    (fun i => by rw [reqs_eq R Z]; rfl) fun j hj => ⟨Z.own F hj, (Z.short j).2,
      (admits_local (R.party j) ..).2 (admitted F R P p good hj)⟩, mean_lawWith_map,
    mean_below (known := streamsOf g m) (points := m.named) S.runs]
  simp only [true_and]
  have := likely_kept (Y := Y) (T := T) (l := x.plan) (ready S.runs F R P p good Z D) (within S.runs F R Z D) (agree S.runs R Z)
    (fun j _ => by rw [(idle R P j).2]; rfl) (fun j => (idle R P j).1) (fun _ _ _ _ => by rw [show T = _ from R.tape.trans tape])
    (K := fun o => if ∃ j ∈ x.O, Answer.of (J a.2) (o j) = .refused then pure none else Prod.fst <$> rest Y (x.part na ng) 0 m x.plan o)
    fun o fine => if_neg fun ⟨j, hj, e⟩ => by
      obtain ⟨z, e'⟩ | ⟨z, e'⟩ := fine j (mem_sdiff.2 ⟨hj, disjoint_left.1 (apart F) hj⟩) <;> rw [e'] at e <;> cases e
  rwa [show (x.part na ng).attempts.length = na by simp [Session.part]] at this
end ExactSeeds.SlotBatch.Joined.Proof
