import MoulinHelped.Adaptive.Proof.LiesPlan
import MoulinHelped.Adaptive.Proof.WrapKitsSim
/-! # From a state of the static game to the state of the game with falls that it mirrors -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {C : Finset (Party G)} {s s' : State G} {a : OnlineRun G} {j : Party G} {c : ℕ}

theorem lookup_kept {κ β : Type} [BEq κ] [LawfulBEq κ] (p : κ × β → Bool) (k : κ) (h : ∀ v, p (k, v) = true) :
    ∀ l : List (κ × β), (l.filter p).lookup k = l.lookup k
  | [] => rfl
  | (k', v) :: l => by
    by_cases e : k = k'
    · subst e; rw [List.filter_cons_of_pos (h v)]; simp
    · have e' : (k == k') = false := beq_false_of_ne e
      rw [List.filter_cons]; split_ifs <;> simp only [List.lookup_cons, e', lookup_kept p k h l]
variable (M : Mirror C s s')
include M
theorem run_down (ha : a ∈ s'.runs) : a ∈ s.runs := List.mem_of_mem_filter (M.runs ▸ ha)
theorem run_up (ha : a ∈ s.runs) (h : a.party ∉ C) : a ∈ s'.runs := M.runs ▸ List.mem_filter.2 ⟨ha, decide_eq_true h⟩
theorem marked_iff (h : j ∉ C) (d : Transcript G) : s'.Marked j d ↔ s.Marked j d := Wrap.marks_cut C M.marks h d
theorem total_same (t : Task G) (no : ℕ) : @total G (Bad.of C) s' t no = @total G (Bad.of C) s t no :=
  letI := Bad.of C; Wrap.secretOf_congr fun j hj => Wrap.shares_cut C M.runs _ (by simpa using hj)
theorem marksOf_same (h : j ∉ C) (d : Transcript G) : marksOf s' j d = marksOf s j d := by
  unfold marksOf; rw [M.marks]; exact lookup_kept _ _ (fun _ => decide_eq_true h) _
theorem upcoming_same (hc : s.runs[c]? = some a) (h : a.party ∉ C) (r : Broadcast G) :
    upcoming g s' (handle C (s.runs.map (·.party)) c) r = upcoming g s c r := by
  unfold upcoming; rw [M.get hc h, M.waits c a hc h, hc]
theorem told_down (h : @Told G g (Bad.of C) s') : @Told G g (Bad.of C) s := by
  let _ := Bad.of C
  obtain ⟨a, ha, hC, post, y, pre, d, e, p, n, m0, m1, m2, hit⟩ := h
  have out : a.party ∉ C := by simpa using hC
  exact ⟨a, run_down M ha, hC, post, y, pre, d, e, p, n, (marked_iff M out _).1 m0, (marked_iff M out _).1 m1,
    mt (marked_iff M out _).2 m2, total_same M .. ▸ hit⟩
theorem lied_up (gone : Apart.Gone C s) (e : @State.Lied G g (Bad.of C) s) : @State.Lied G g (Bad.of C) s' := by
  let _ := Bad.of C
  obtain ⟨a, ha, hC, S, key, k, ht, r, hr, d, hd, hp, hm, hn, y, hy, e⟩ := e
  have out : a.party ∉ C := by simpa using hC
  refine ⟨a, run_up M ha out, hC, S, key, k, ht, r, hr, d, hd, hp, fun n hn => (marked_iff M out _).2 (hm n hn),
    mt (marked_iff M out _).1 hn, y, hy, ?_⟩
  rw [← show secretOf _ _ (s'.sharesOf a.own.1) = secretOf _ _ (s.sharesOf a.own.1) from total_same M d.task a.own.1] at e
  obtain ⟨n, hn, e⟩ := e
  refine ⟨n, hn, ?_⟩
  generalize y.1.step = x at e ⊢
  cases x with
  | release v =>
    refine ⟨e.1, e.2.1, e.2.2.imp_right fun ⟨e0, y', hy', c, hc, b, hb, nb, p, hp, e⟩ => ⟨e0, y', hy', c, hc, b, ?_, nb, p, hp, e⟩⟩
    refine run_up M hb fun hF => ?_
    rw [(gone.1 b hb hF).2] at hp; cases hp
  | _ => exact e
theorem nice_down (gone : Apart.Gone C s) (N : @Nice G g (Bad.of C) s') : @Nice G g (Bad.of C) s := by
  let _ := Bad.of C
  have out {i : Party G} (h : i ∉ G.corrupt) : i ∉ C := by simpa using h
  refine ⟨fun e => told_down M (N.norm (lied_up M gone e)), fun a ha hC d p m => ?_, fun a ha hC w r d p m => ?_,
    fun a ha hC pool k ts msg ne im b hb e => ?_, fun c a k r hc hC hk => ?_⟩
  · obtain ⟨f1, f2, f3, f4, v, f5⟩ := N.fit a (run_up M ha (out hC)) hC d p ((marked_iff M (out hC) _).2 m)
    refine ⟨f1, f2, f3, fun i hi => (f4 i hi).imp fun b hb => ⟨run_down M hb.1, hb.2⟩, v, fun i hi x h1 h2 h3 => ?_⟩
    rw [← Wrap.shares_cut C M.runs _ (out (mem_sdiff.1 hi).2)]; exact f5 i hi x h1 h2 h3
  · exact N.idle a (run_up M ha (out hC)) hC w r d p ((marked_iff M (out hC) _).2 m)
  · exact N.opens a (run_up M ha (out hC)) hC pool k ts msg ne im b (run_up M hb (e ▸ out hC)) e
  · obtain ⟨f1, f2, f3⟩ := N.goes _ a k r (M.get hc (out hC)) hC ((M.waits c a hc (out hC)).trans hk)
    refine ⟨fun b hb e => f1 b (run_up M hb (e ▸ out hC)) e, mt (marked_iff M (out hC) _).2 f2, fun f k' e => ⟨(f3 f k' e).1, fun n => ?_⟩⟩
    rw [← marked_iff M (out hC)]; exact (f3 f k' e).2 n
omit M

theorem mirrors : Mirrors := by
  intro G g C s s' M gone
  let _ := Bad.of C
  refine ⟨(State.Holds.of (s := s') (s' := s) (fun x hx => List.mem_of_mem_filter (M.stored ▸ hx)) fun _ => run_down M).torn,
    nice_down M gone, told_down M, fun c r a hc h => ⟨by unfold weighs; rw [upcoming_same M hc h], ?_⟩⟩
  rintro ⟨y, hy, hC, hold, hit⟩
  have out : y.1.party ∉ C := by simpa using hC
  exact ⟨y, (upcoming_same M hc h r).trans hy, hC, marksOf_same M out _ ▸ hold, total_same M .. ▸ hit⟩
end MoulinHelped.Adaptive.Liar
