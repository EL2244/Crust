import RimeCapped.Proof.Any.Front.StepOpenTabs
/-! # Any T of N: the step Open -/
noncomputable section
namespace RimeCapped.Any.Middle
open Classical Finset Function Common Row
open scoped ENNReal
open RimeCapped.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open RimeCapped.Mid (redraw_open)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G}
namespace Opening

theorem open_run (h : ℕ) {S : Signers G} {list sums} {s : State G} {g : Dig} (hg : s.gid = some g) (i : Party G) (u : Committed G.ρ) :
    (Direct.onOpen D h S list sums s i (.committed u)).run =
      if (∃ n, S.at n = i ∧ list n = (u.cm, u.cm')) ∧ (s.books i).att + G.ρ.K ≤ G.ρ.Qa ∧ (s.books i).Holds G.ρ.ns then
        Code.ask D (.view g S list sums) >>= fun vw => pure (some (u.sd, s.put h i (.opened ⟨u, (s.books i).next, S, list, sums, vw⟩)
          (((s.books i).opened G.ρ.ns).drawn G.ρ.K))) else pure none := by
  simp only [Direct.onOpen, Direct.«open», hg, need_bind, Option.elim_some, bind_assoc, test_bind, lift_bind, pure_bind]
  rfl
/-- The seed that a cell of the order holds at the place n. -/
def seedAt (n : Fin G.ρ.T) : Spot G → Option Seed | .inr (.inl (.order _ sds _)) => some (sds n) | _ => none
end Opening
open Opening

theorem step_open (h S list sums) : StepAt D a key (.open h S list sums) := by
  intro t T' b Q N s hQ hN
  have hc : cost (G := G) (.open h S list sums) = G.N + 3 * G.ρ.K + 5 := rfl
  refine matches_some fun ⟨_, _, H₀⟩ => ?_
  have size : Tab.size T' ≤ Q := H₀.size'.trans (by exact_mod_cast le_self_add.trans hQ)
  refine matches_take s h 1 (Direct.onOpen D h S list sums) (fun u g => «open» a t T' h u g S list sums) le_self_add
    (fun _ _ v c => by cases v <;> first | rfl | simp [number] at c) fun u g hu h0 _ hg => ?_
  have m := List.mem_of_getElem? hu
  have h1 : u.passed = 1 := by have := (s.well u m).stage; omega
  have lt := s.shape.lt u (St.mem_all m)
  have run1 (ω : Hidden G.ρ) := open_run (D := D) h (S := S) (list := list) (sums := sums) (s := t.real ω) hg u.i (u.made (ω u.run))
  simp only [fill_one h0]
  rcases hp : place S u.i with _ | n
  · exact meets_fail hu le_self_add (fun ω => (run1 ω).trans (if_neg fun ⟨⟨n, c, _⟩, _⟩ => place_eq_none.1 hp n c)) (by simp only [«open», hp]; rfl)
  have hn := place_eq_some.1 hp
  by_cases c : list n = (u.cm, u.cm') ∧ (t.books u.i).att + G.ρ.K ≤ G.ρ.Qa ∧ (t.books u.i).Holds G.ρ.ns
  swap
  · exact meets_fail hu le_self_add (fun ω => (run1 ω).trans (if_neg fun ⟨⟨n', c1, c2⟩, c3⟩ =>
      c ⟨Signers.at_inj S (c1.trans hn.symm) ▸ c2, c3⟩)) (by simp only [«open», hp, Option.elim_some, if_neg c])
  simp only [«open», hp, Option.elim_some, if_pos c]
  refine ⟨All.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure fun _ e => by cases e; rfl,
    fun ω => (run (Code.ask D (.view g S list sums)) T').bind fun r => (each G.ρ.K fun _ => unif G.ρ.Keys).bind fun keys =>
      let v := opened a t r.2 h u g S list sums n r.1 (ω u.run).sd (ω u.run).y keys
      pure (some ((ω u.run).sd, v.1), v.2),
    fun ω => ind (Old T' ([] : List Unit) (seedAt n) (fun _ => 0) (ω u.run).sd) + clash Q N, fun ω T H => ?_, fun Φ hΦ => ?_, ?_⟩
  · refine Below.unless _ fun new => ?_
    beta_reduce
    rw [run1 ω, if_pos ⟨⟨n, hn, c.1⟩, c.2⟩]
    refine ((lockstep H (open_ask not_covered_view) (Q := Q) (N := N) (by omega) (le_self_add.trans hN)).bind (e' := 0)
      fun r r' ⟨e1, e2, _, e4⟩ => ?_).weaken (by simp)
    have e5 : r'.2 = update T' (cell (.view g S list sums)) (some r'.1) := (mem_ro _ ((run_call _ T') ▸ e4)).1
    obtain ⟨o1, o2⟩ := opened_tabs (sums := sums) (vw := r'.1) e2 s hg hu h0 hn c.1 (by rw [e5]; exact update_self ..) fun sds j q => by
      rw [e5]; exact (update_of_ne (by simp) _ _).trans (Old.none new (congrArg some q))
    have fin (keys) : Below (Ends a (b + cost (.open h S list sums)) t h u ω) 0 (pure (some ((u.made (ω u.run)).sd, (t.real ω).put h u.i
        (.opened ⟨u.made (ω u.run), ((t.real ω).books u.i).next, S, list, sums, r.1⟩) ((((t.real ω).books u.i).opened G.ρ.ns).drawn G.ρ.K))))
        (ordered r.2 r'.1 (joins t r'.2 u g S list n r'.1 (ω u.run).sd) keys)
        (let v := opened a t r'.2 h u g S list sums n r'.1 (ω u.run).sd (ω u.run).y keys; pure (some ((ω u.run).sd, v.1), v.2)) := by
      refine Below.pure ⟨?_, (o2 keys).mono (by omega)⟩
      have := real_put (t := t) (h := h) (ω := ω) (u.opened S list sums r'.1 (ω u.run).sd (ω u.run).y (t.books u.i).next)
        (((t.books u.i).opened G.ρ.ns).drawn G.ρ.K)
      rw [fill_two rfl rfl] at this
      have made : (u.opened S list sums r'.1 (ω u.run).sd (ω u.run).y (t.books u.i).next).made (ω u.run) = u.made (ω u.run) := by
        simp [Rec.made, Rec.seed, Rec.seed', Rec.nonces, Rec.pads, Rec.opened, h1]
      rw [e1]
      refine congrArg some (Prod.ext (by simp [Rec.made, Rec.seed, h1]) (Eq.trans ?_ this))
      rw [← made]; rfl
    rcases ho : joins t r'.2 u g S list n r'.1 (ω u.run).sd with _ | o
    · rw [ho] at fin
      exact (Below.right _ (e := fun _ => 0) fun keys _ => fin keys).weaken (by simp)
    · rw [ho] at fin
      exact Below.puts (order_inj r'.1 _) (o1 o ho) (unif G.ρ.Keys) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fin
  · simp only [mean_bind, mean_bind', mean_pure', unif_pi (n := G.ρ.K) (α := G.ρ.Keys)]
    rw [redraw_open lt]
    simp only [update_self]
    rw [mean_comm (run _ _)]
    refine mean_mono _ fun sd _ => ?_
    rw [mean_comm (run _ _)]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun r _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun keys _ => mean_mono _ fun ω _ => (hΦ _ _ _ _ (agree_put s.shape hu
      (u' := u.opened S list sums r.1 sd y (t.books u.i).next) rfl rfl ?_)).le
    simp [Rec.Same, Rec.nonces, Rec.pads, Rec.opened]
  · rw [mean_add_const, redraw_open lt]
    simp only [update_self, mean_const]
    have old := mean_old (N := 0) size (l := ([] : List Unit)) le_rfl (seedAt n) fun _ => (0 : Seed)
    rw [card_Seed, Nat.cast_zero, add_zero] at old
    refine le_trans ?_ le_self_add
    rw [add_comm]
    refine add_le_add (le_trans (by simp) (errors_mono (x := 0) (y := 1) (N := N) (Q := Q) (Nat.zero_le _) (by omega))) (old.trans ?_)
    simp only [Move.isOracle, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul, stale]
    exact le_trans (ENNReal.div_le_div_right (le_mul_of_one_le_left' (by norm_num)) _) le_self_add
end RimeCapped.Any.Middle
