-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Truth`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeTidy
import MoulinHelped.Adaptive.Static.Proof.Simulation.TruthStep
open Common
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C : Crowd G} {i : Party G} {d : Transcript G}

theorem State.Reached.cons (re : s.Reached C i d) (r : Broadcast G) (tagged : ∀ j ∈ C.echo (C.at d) \ G.corrupt, s.Tagged j d)
    (tries : C.Tries ⟨d.task, r :: d.past⟩)
    (rows : C.Row i d) (long : ¬ C.Short ⟨d.task, r :: d.past⟩) :
    s.Reached C i ⟨d.task, r :: d.past⟩ := by
  have len := re.under.length
  refine ⟨re.under.cons r, re.seat, tries, fun n hn j hj => ?_, fun k hk nb h3 => ?_, long⟩
  · rw [re.under.at_cons] at hn
    rw [Transcript.upto_next (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact re.vouched n hn j hj
    · rw [Crowd.upto_at re.under]; exact tagged j hj
  · rw [re.under.at_cons] at h3
    have := C.lag_pos k (mem_Icc.1 hk).1
    rw [Crowd.entry_of (Crowd.rep_pre (d.pre_cons r) (by omega) le_rfl).symm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
    exacts [re.rows k hk nb h, rows k hk nb h]
theorem Crowd.long_cons (h : ¬ C.Short d) (u : C.Under d) (two : C.t matches .batch .. → C.at d ≠ 2) (r : Broadcast G) :
    ¬ C.Short ⟨d.task, r :: d.past⟩ := fun w => by
  have h3 : 3 ≤ C.at d := by have := w.1.2; have := two w.1.1; rw [u.at_cons] at *; omega
  exact h ⟨⟨w.1.1, h3⟩, by rw [Crowd.rep_pre (d.pre_cons r) h3 (by decide)]; exact w.2⟩
theorem Crowd.Tries.cons (h : C.Tries d) (u : C.Under d) (two : C.t matches .batch .. → C.at d ≠ 2) (r : Broadcast G) :
    C.Tries ⟨d.task, r :: d.past⟩ := fun w => by
  have h3 : 3 ≤ C.at d := by have := w.2; have := two w.1; rw [u.at_cons] at *; omega
  rw [← Crowd.ts_pre (d.pre_cons r) h3]; exact h ⟨w.1, h3⟩
theorem signing_congr {t : Task G} {p p' : ReadyBatch} {ts : List ℕ} {m : Bytes} (key : p.key = p'.key) (A : p.A = p'.A)
    (e : p.maskedKey = p'.maskedKey) (hon : p.on ts = p'.on ts) : signing t i p ts m = signing t i p' ts m := by
  have : signGv t i p ts = signGv t i p' ts := by
    funext mu z; unfold signGv tildes; rw [A, e, hon]
  rw [signing_eq, signing_eq, key, A, hon, this]

theorem truth : Truth := fun G g s cs hG T a ha C hC => by
  have F := T.fine (T.at_no hC) ha (T.no_eq hC).symm
  refine ⟨fun r p P h => ?_, fun pool ts msg hk ne up im => ?_⟩
  · obtain ⟨k, hk, f, b, hl, rfl, t2, t4⟩ := take_goes h
    obtain ⟨re, f', hd, hl', own⟩ := F.wait k hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans hl'))
    have tr : C.True g a.party a.transcript f (upEntries f r p) := fun j hj t => by
      by_cases e : j = a.party
      · rw [e, t2 (t e), Crowd.sent_of_head hd, Crowd.entry_congr F.alike]
      · obtain ⟨τ, hτ, rfl, e2, e3⟩ := t4 j hj e
        obtain ⟨-, -, -, -, -, -, ⟨f', k', h1, -, h2⟩, -⟩ := T.tag (T.at_no hC) hτ (e2 ▸ re.under)
        rw [← e3, h2, Crowd.sent_of_head h1, e2]
    refine ((Crowd.does_fly hd).next hG (T.ok hC) re.under re.seat (fun nb h => (re.rows 2 (by decide) nb h).1) tr r).imp_right fun ⟨e, rows⟩ => ⟨e, re.cons r
      (fun j hj => ?_) (re.tries.cons re.under (Crowd.not_two hd) r) rows (Crowd.long_cons re.long re.under (Crowd.not_two hd) r)⟩
    rw [← Crowd.echo_of_head hd] at hj
    by_cases e : j = a.party
    · exact e ▸ own (e ▸ (mem_sdiff.1 hj).1)
    · obtain ⟨τ, hτ, e1, e2, -⟩ := t4 j hj e; exact ⟨τ, hτ, e1, e2⟩
  · obtain ⟨re, h2, -, S, key, K, ht, e1, e2, e3, e4, -⟩ := F.kept pool hk
    intro d
    have h3 : C.at d = 3 := by rw [re.under.at_cons, h2]
    have rp : C.rep d 3 = { request := (ts, msg) } := by have := re.under.rep_cons { request := (ts, msg) }; rwa [h2] at this
    have hts : C.ts d = ts := by rw [Crowd.ts, rp]
    have hm : C.msg d = msg := by rw [Crowd.msg, rp]
    have same : ∀ τ ∈ ts, pool.image τ = (C.pool g key).image τ := fun τ h => (e4 τ).resolve_left (im τ h)
    refine ⟨?_, re.cons _ (fun j hj => ?_) (fun _ => ?_) (Crowd.row_batch ht) fun w => Bool.false_ne_true ((congrArg (·.fast) rp).symm.trans w.2), h3, hts, hm⟩
    · rw [Crowd.flow_batch ht, h3, hts, hm, re.under.t, signing_congr (p' := C.pool g key) e1 e2 e3 (funext fun τ => by
        unfold ReadyBatch.on; split_ifs with h
        exacts [by rw [same τ h], rfl])]
      rfl
    · simp [Crowd.echo, ht, h2] at hj
    · rw [hts]
      refine ⟨ne, up, fun τ h e => im τ h ?_⟩
      rw [same τ h, Crowd.pool]; simp only [e, Option.map_none]
end MoulinHelped.Adaptive
