import Gyre.Records.Proof.RedrawDeal
/-! # Uniform streams give uniform polynomials, items and gifts -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open Gyre.Keyed.Shape (once)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {m m' : Mem p π} {T T' : Tables p π}

/-- A move keeps the shape of the state, and a dealing marks its process. -/
theorem host_moves {g : Stage} (x : In p π ⊕ Move p π) (h : Fine keys m.state) :
    ∀ r ∈ (runs (host g z keys ω enc Γ H E x m) T).support, Fine keys r.1.2.state ∧ Grows m.state r.1.2.state := by
  intro r hr
  cases x with
  | inl x => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨h, .refl _⟩
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq, dealAt_eq] at hr
      obtain ⟨⟨coins, U₀⟩, -, hr₁⟩ := mem_lawWith_seq.1 hr
      obtain ⟨⟨⟨links, book⟩, U⟩, hy, hr⟩ := mem_lawWith_seq.1 hr₁
      have h1 := (inside_holds (S := fun _ => True) (I := fun _ => True) (path_admit _ n x M e a b coins (x.job, M) x.party)
        (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial _ hy).1
      cases links with
      | none => rw [mem_lawWith_pure.1 hr]; exact ⟨h, .refl _⟩
      | some links =>
        obtain ⟨⟨u, U'⟩, hu, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨⟨⟨⟨o, y⟩, book'⟩, U''⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨hd, f, rfl⟩ := (inside_holds (S := fun _ => True) (I := fun _ => True) (path_body n x M e links coins)
          (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial _ hy).1
        exact (dealt_moves (e := e) (h := hd) (f := f) h hx (h1 rfl).1 (h1 rfl).2).symm
    · rw [eq] at hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨Y, hY⟩ := path_drive (enc := enc) (S := fun _ => True) (Γ := Γ) (H := H) (E := E) h (strict g m mv)
        fun n M e a b e' => hm n M e a b (by unfold strict at e'; split at e'; exact e'; exact sieve_deal e')
      have mo := (inside_holds (I := fun _ => True) hY (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
        trivial _ hy).1
      exact ⟨mo.fine, mo.grows⟩
def place' : In p π ⊕ Move p π → Option (Fin p.procs)
  | .inr (.deal n ..) => if h : n < p.procs then some ⟨n, h⟩ else none
  | _ => none
theorem host_coins (x : In p π ⊕ Move p π) {ω' : Coins p} (h : ∀ n ∈ place' x, ω n = ω' n) :
    host 3 z keys ω enc Γ H E x m = host 3 z keys ω' enc Γ H E x m := by
  cases x with
  | inl x => rfl
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · have : ω.of n = ω'.of n := by
        unfold Engine.Coins.of nth; split
        · next c => exact h _ (by simp [place', c])
        · rfl
      rw [eq, eq, dealAt_eq, dealAt_eq, show dealt ω x.job.com n = dealt ω' x.job.com n by unfold dealt; rw [this]]
    · rw [eq, eq]
abbrev late (z : Seeds p.N π) (keys : ℕ → Party p → Key) (enc : Text p π → Bytes) (Γ H E) (x : In p π ⊕ Move p π)
    (s : Mem p π × Tables p π) (c : Rows p (Poly p)) := under (ro laws) (host 3 z keys (fun _ => c) enc Γ H E) x s
theorem late_unused (x : In p π ⊕ Move p π) (s : Mem p π × Tables p π) (n : Fin p.procs) (hn : place' x = some n) (r)
    (hr : (∃ y, s.1.state.procs[n.val]? = some y ∧ y.members.isSome) ∨ ¬ ∃ y, r.2.1.state.procs[n.val]? = some y ∧ y.members.isSome)
    (c c') : late z keys enc Γ H E x s c r = late z keys enc Γ H E x s c' r := by
  obtain ⟨m, T⟩ := s
  obtain _ | mv := x
  · cases hn
  rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨k, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
  swap; · simp only [late, under, eq]
  obtain rfl : k = n := by simp only [place'] at hn; split at hn <;> cases hn; rfl
  simp only [late, under, eq, dealAt_eq, lawWith_seq, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun y₀ => congrArg _ ?_
  obtain ⟨coins, T₀⟩ := y₀
  simp only [PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (runs (inside 3 z keys m (checkList enc m.state.seeds n x M e a b coins)) T₀).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 hy, zero_mul, zero_mul]
  have h1 := (inside_holds (S := fun _ => True) (I := fun _ => True) (path_admit _ n x M e a b coins (x.job, M) x.party)
    (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial _ hy).1
  obtain ⟨⟨links, book⟩, U⟩ := y
  cases links with
  | none => rfl
  | some links =>
    rcases hr with ⟨y, h2, h3⟩ | hr
    · rw [hx] at h2; cases h2; simp [(h1 rfl).1] at h3
    refine congrArg _ (((PMF.apply_eq_zero_iff _ _).2 ?_).trans ((PMF.apply_eq_zero_iff _ _).2 ?_).symm)
    all_goals
      intro h
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      obtain ⟨⟨u, U'⟩, hu, hw⟩ := mem_lawWith_seq.1 hw
      obtain ⟨⟨⟨⟨o, y⟩, book'⟩, U''⟩, hy, rfl⟩ := mem_lawWith_map.1 hw
      obtain ⟨hd, f, rfl⟩ := (inside_holds (S := fun _ => True) (I := fun _ => True) (path_body n x M e links coins)
        (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial _ hy).1
      exact hr ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl⟩
theorem late_eq (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (φ : α × Mem p π → ℝ≥0∞) (h : Fine keys m.state) :
    mean (unif (Coins p)) (fun ω => val (A.serve (host 3 z keys ω enc Γ H E) m) φ T) =
      mean (lawWith (fun x s => (unif _).bind (late z keys enc Γ H E x s)) A (m, T)) fun r => φ (r.1, r.2.1) := by
  rw [← once (late z keys enc Γ H E) place' 0 (fun s => Fine keys s.1.state)
    (fun s n => ∃ y, s.1.state.procs[n.val]? = some y ∧ y.members.isSome) (fun x s e c c' => ?_)
    (fun x s n e u c c' => PMF.ext fun r => late_unused x s n e r (.inl u) c c') (fun x s n e r u => late_unused x s n e r (.inr u))
    (fun x s c hs r hr => ?_) A _ h]
  · refine congrArg _ (funext fun ω => ?_)
    have : under (ro laws) (host 3 z keys ω enc Γ H E) = fun x s => late z keys enc Γ H E x s ((place' x).elim 0 ω) := by
      funext x s
      unfold late under
      rw [host_coins (ω := ω) (ω' := fun _ => (place' x).elim 0 ω) x fun n e => by rw [Option.mem_def.1 e]; rfl]
    exact (mean_lawWith_serve (ro laws) _ A m T fun r => φ r.1).trans (by rw [this])
  · unfold late under; rw [host_coins (ω := fun _ => c) (ω' := fun _ => c') x fun n e' => by rw [e] at e'; cases e']
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨h1, h2⟩ := host_moves x hs y hy
    refine ⟨h1, fun n ⟨w, hw, hm⟩ => ?_⟩
    obtain ⟨v, hv, k⟩ := h2 _ _ hw
    exact ⟨v, hv, by rw [(k.dealt hm).1]; exact hm⟩
theorem twin_step (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) (x : In p π ⊕ Move p π) (s t : Mem p π × Tables p π) (h : Twin enc keys s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ True ∧ Twin enc keys r.2 r'.2) 1 0 (under (ro laws) (host 2 z keys ω enc Γ H E) x s)
      ((unif _).bind (late z keys enc Γ H E x t)) := by
  obtain ⟨m, T⟩ := s; obtain ⟨m', T'⟩ := t
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  unfold late under
  rw [← PMF.map_bind]
  refine Coupled.map ?_
  cases x with
  | inl x =>
    simp only [host, PMF.bind_const, lawWith_map]
    exact Coupled.map ((look_match hs ho False x (fun _ _ _ _ _ => False.elim) (fun _ _ _ _ _ _ _ => False.elim) h.tables).mono
      (fun _ _ e => ⟨e.1, trivial, hs, h.book, ho, h.fine, h.signed, e.2⟩) le_rfl le_rfl)
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · have eq' (ω) : host 3 z keys ω enc Γ H E (.inr (.deal n M e a b)) m' = dealAt 3 z keys ω enc n x M e a b m' := by
        simp only [host, Move.proc, ← hs, hx]
      simp only [eq, eq']
      exact (twin_deal hr inj h hx M e a b).mono (fun _ _ e => ⟨e.1, trivial, e.2⟩) le_rfl le_rfl
    · rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m' with ⟨n, M, e, a, b, x, rfl, hx, -⟩ | ⟨-, eq'⟩
      · rw [← hs, hm _ _ _ _ _ rfl] at hx; cases hx
      simp only [eq, eq', PMF.bind_const, lawWith_map]
      rw [show drive enc Γ H E (strict 3 m' mv) m'.state = drive enc Γ H E (strict 2 m mv) m.state by simp [strict, hs, ho]]
      refine Coupled.map ((twin_drive inj (h.noting mv) (strict 2 m mv) fun n M e a b e' =>
        hm n M e a b (by unfold strict at e'; split at e'; exact e'; exact sieve_deal e')).mono ?_ le_rfl le_rfl)
      rintro ⟨y, U⟩ ⟨_, U'⟩ ⟨rfl, h1, h2, h3⟩
      exact ⟨rfl, trivial, rfl, rfl, by dsimp only; rw [ho], h2, h1, h3⟩
theorem redraws (Γ : Suite) : Redraws Γ := fun p π enc H E 𝒜 NG N Q a ⟨_, hr, _, _, inj, _⟩ => by
  dsimp only
  rw [wins_eq, wins_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le_one _ (fun _ => ind_le_one _) _)
    (mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_le _ fun ω _ => ?_)
  have fi := Fine.first (π := π) (nth keys)
  unfold winsAt
  rw [late_eq _ _ fi, val, runs, mean_lawWith_serve]
  have := Path.couples (fun x s t _ h => twin_step (z := z) (ω := ω) (Γ := Γ) (H := H) (E := E) hr inj x s t h) (path_any (ans := fun _ _ => True) (𝒜 z.public))
    (s := (Mem.first, fun _ => none)) (t := (Mem.first, fun _ => none)) ⟨rfl, rfl, rfl, fi, ⟨nofun, nofun⟩,
      fun _ _ => rfl, fun k sid i l _ => by simp [dealers, State.dealer, Mem.first], fun _ _ _ _ _ _ _ => .inl ⟨rfl, rfl⟩⟩
  simpa using this _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono (by rw [h.1, h.2.2.state]; exact id)
end Gyre.Records.Shape
