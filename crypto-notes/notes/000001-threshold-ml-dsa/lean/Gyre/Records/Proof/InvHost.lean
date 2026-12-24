import Gyre.Records.Proof.ConcealDefs
/-! # The games keep the invariant -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {enc : Text p π → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem Good.cast {g g' m m' s t} (h : Good (readerAt z keys g m) enc s t) : Good (readerAt z keys g' m') enc s t :=
  h.across rfl fun _ _ _ _ _ _ c => c
theorem runs_inside {α : Type} {g m} {c : Code p π α} {T y} (hy : y ∈ (lawWith (ro law₂) (inside g z keys m c) T).support) :
    (readerAt z keys g m).Runs c (m.book, T) y.1.1 (y.1.2, y.2) := by
  rw [lawWith_inside] at hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact hw
theorem kind_strict (g) (m : Mem p π) (mv) : (strict g m mv).kind = mv.kind ∧ (strict g m mv).proc = mv.proc := by
  unfold strict
  split
  · exact ⟨rfl, rfl⟩
  · unfold sieve
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
def Move.tells : Move p π → Bool | .disclose .. => true | _ => false
theorem Move.of_three {mv : Move p π} (h : mv.kind = 3) : ∃ n M e a b, mv = .deal n M e a b := by
  cases mv <;> simp_all [Move.kind]
theorem host_plain (g) {mv : Move p π} (m : Mem p π) (h : mv.kind ≠ 3 ∨ m.state.procs[mv.proc]? = none) :
    host g z keys ω enc Γ H E (.inr mv) m = (fun y => (y.1.1, { m with
        state := y.1.2, book := y.2, gifts := noted Γ H E m.state m.gifts mv
        opened := if mv.tells ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })) <$>
      inside g z keys { m with gifts := noted Γ H E m.state m.gifts mv } (drive enc Γ H E (strict g m mv) m.state) := by
  cases mv with
  | deal n M e a b =>
    have : m.state.procs[n]? = none := h.resolve_left fun h => h rfl
    simp only [host, Move.proc, this]; rfl
  | disclose => simp only [host, Move.tells]; rfl
  | _ => simp only [host]; rfl
theorem rest_runs (inj : Injective enc) {τ} {ρ : Reader z τ} {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x}
    (hx : s.procs[n]? = some x) {M e links c k r t'} (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : Linked z x M links)
    (run : ρ.Runs (dealRest enc x M e links c k) t r t') :
    Good ρ enc { s with procs := s.procs.set n r.2 } t' ∧ s.Later { s with procs := s.procs.set n r.2 } ∧ r.2.out = k ∧
      r.2.members = some (M, e) := by
  obtain ⟨κ, t₁, r1, run⟩ := run.bind
  obtain ⟨v, t₂, r2, run⟩ := run.bind
  refine publish_good inj ((g.quiet (.each fun l => .ask (.kappa (k l) _ _ l)) r1).quiet (.each fun l => (Quiet.ask (.stream (k l) _ _ l)).map _) r2) hx h1 h2 h3
    (fun l => ?_) (fun _ => .ask _) run
  obtain ⟨u, u', -, e1, l2⟩ := r1.each l
  exact (l2.trans r2.le).1 _ _ (e1.ask (x := .kappa ..) trivial).1
theorem State.Frame.out {s s' : State p π} {n} (f : State.Frame n s s') (m : ℕ) (x) (hx : s'.procs[m]? = some x)
    (hb : x.members.isSome) : ∃ x' ∈ s.procs[m]?, x'.members.isSome ∧ x.out = x'.out := by
  rcases f with e | ⟨c, d, e1, e2, k⟩ | ⟨c, e, d, -⟩
  · exact ⟨x, e ▸ hx, hb, rfl⟩
  · by_cases hn : n = m
    · subst hn
      rw [e2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e1).1] at hx
      cases hx; exact ⟨c, e1, k.members ▸ hb, k.out⟩
    · rw [e2, List.getElem?_set_ne hn] at hx; exact ⟨x, hx, hb, rfl⟩
  · by_cases hl : m < s.procs.length
    · rw [e, List.getElem?_append_left hl] at hx; exact ⟨x, hx, hb, rfl⟩
    · rw [e, List.getElem?_append_right (by omega)] at hx
      obtain rfl : x = c := by simpa using List.mem_of_getElem? hx
      simp [d] at hb
theorem drive_runs (inj : Injective enc) {τ} {ρ : Reader z τ} {s : State p π} {t} (g : Good ρ enc s t) {mv : Move p π} {r t'}
    (hm : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none) (run : ρ.Runs (drive enc Γ H E mv s) t r t') :
    Good ρ enc r.2 t' ∧ s.Later r.2 ∧ State.Frame mv.proc s r.2 := by
  by_cases k3 : mv.kind = 3
  · obtain ⟨n, M, e, a, b, rfl⟩ : ∃ n M e a b, mv = .deal n M e a b := by cases mv <;> simp_all [Move.kind]
    have : s.procs[n]? = none := hm.resolve_left fun h => h rfl
    simp only [drive, Move.proc, this] at run
    obtain ⟨rfl, rfl⟩ := run.pure
    exact ⟨g, later_same rfl, .inl rfl⟩
  · exact ⟨(drive_good inj g k3 run).1, (drive_good inj g k3 run).2,
      run.leaves (drive_frame enc Γ H E _ (by cases mv <;> simp_all [Move.kind]) _)⟩
/-- Each move of each game keeps the invariant, and processes stay. -/
theorem sound_step (inj : Injective enc) (g x) {u : Mem p π × Tab₂ p π} (h : Sound z keys enc u) {r}
    (hr : r ∈ (hostAt z keys ω enc Γ H E g x u).support) :
    Sound z keys enc r.2 ∧ u.1.state.Later r.2.1.state ∧ (∀ n ∈ u.1.opened, n ∈ r.2.1.opened) ∧
      ∀ w v, u.2 w = some v → r.2.2 w = some v := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have grow := fun w v => table_grows _ hy (w := w) (v := v)
  have out {s' : State p π} (f : ∀ (n : ℕ) x, s'.procs[n]? = some x → x.members.isSome →
      ∃ x' ∈ u.1.state.procs[n]?, x'.members.isSome ∧ x.out = x'.out) (n : ℕ) (x : Proc p π)
      (a : s'.procs[n]? = some x) (b : x.members.isSome) : x.out = keys n := by
    obtain ⟨x', c, d, e⟩ := f n x a b; exact e ▸ h.2 n x' c d
  rcases x with x | mv
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine ⟨⟨(h.1.same (t' := (u.1.book, w.2)) ⟨fun x v hv => ?_, fun _ _ h => h, fun _ h => h⟩ rfl fun _ _ h => .inl h).cast, h.2⟩,
      later_same rfl, fun _ h => h, grow⟩
    refine ⟨hv.1, ?_⟩
    have := hv.2
    rw [joined_kept z keys hv.1] at this ⊢
    by_cases h : Private z keys u.2 x
    · rw [if_pos h] at this; rw [if_pos ((private_kept z keys hv.1 _ _).2 h)]; exact grow _ _ this
    · rw [if_neg h] at this; rw [if_neg (mt (private_kept z keys hv.1 _ _).1 h)]; exact grow _ _ this
  by_cases hk : mv.kind ≠ 3 ∨ u.1.state.procs[mv.proc]? = none
  · rw [host_plain g _ hk] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have run := runs_inside hw
    obtain ⟨a, b, c⟩ := drive_runs inj (h.1.cast (g' := g) (m' := { u.1 with gifts := noted Γ H E u.1.state u.1.gifts mv }))
      (by rwa [(kind_strict g u.1 mv).1, (kind_strict g u.1 mv).2]) run
    refine ⟨⟨a.cast, out c.out⟩, b, fun n hn => ?_, grow⟩
    dsimp only; split <;> simp [hn]
  · push Not at hk
    obtain ⟨n, M, e, a, b, rfl⟩ : ∃ n M e a b, mv = .deal n M e a b := Move.of_three hk.1
    obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x := Option.ne_none_iff_exists'.1 hk.2
    simp only [host, Move.proc, hx, dealAt] at hy
    obtain ⟨c, hc, hy⟩ := mem_lawWith_seq.1 hy
    rw [(mem_lawWith_sample.1 hc).2] at hy
    obtain ⟨o, ho, hy⟩ := mem_lawWith_seq.1 hy
    have r1 := runs_inside ho
    have g1 := h.1.cast.quiet (.checkList ..) r1
    rcases o with ⟨⟨_ | links, bk⟩, T⟩
    · cases mem_lawWith_pure.1 hy
      exact ⟨⟨g1.cast, h.2⟩, later_same rfl, fun _ h => h, grow⟩
    · obtain ⟨a1, a2, a3⟩ := admit_runs h.1.cast hx r1
      obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
      cases mem_lawWith_pure.1 hy
      rw [(mem_lawWith_sample.1 hv).2] at hw
      obtain ⟨b1, b2, b3, -⟩ := rest_runs inj g1.cast hx a1 a2 a3 (runs_inside hw)
      refine ⟨⟨b1.cast, fun m y hy hb => ?_⟩, b2, fun _ h => h, grow⟩
      dsimp only at hy
      by_cases hn : n = m
      · subst hn
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
        cases hy; exact b3
      · rw [List.getElem?_set_ne hn] at hy; exact h.2 m y hy hb
theorem sound_start (h : z.Apart) : Sound z keys enc (Mem.start (p := p) (π := π)) :=
  ⟨good_start h rfl, fun _ _ h => by simp [Mem.start] at h⟩
end Gyre.Records
