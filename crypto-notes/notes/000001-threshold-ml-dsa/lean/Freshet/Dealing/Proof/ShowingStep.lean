import Freshet.Dealing.Proof.ShowingBase
import Freshet.Dealing.Proof.Packed
/-! # The showing of leaves: each move, and the whole run

The game's state is the state of the first game below the reduction, and its oracle table is the one that the reduction's
notes give (`Link`). Each move of the adversary gets the same reply from the game's host and from the reduction over the
first game's host, and the link is kept, but for the chance `2^-256` at a call of a hash (`step`). These chances add up
along the run (`run_le`). -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- The first game's host, on its state and its oracle table. -/
def hostB (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Dealing.Move G) → State G × BTab G → PMF (x.Reply × State G × BTab G) :=
  under (ro Dealing.Point.law) fun x s => (Dealing.host a x s).via (below sk)
/-- The first game's table is full, its state meets the invariant, and the notes are good. -/
def Link (φ : Fix G) (n : Notes G) (s : State G) (T : BTab G) : Prop := φ.Full T ∧ Inv φ s ∧ Good φ.sh (φ.held s) n
variable {φ : Fix G} {sh : Place G → Share G} {n : Notes G} {s : State G} {T : BTab G} {a : Rho × Mat} {sk : Party G → G.Γ.SK}

theorem Phi_up (P : O G α) (k : α → Code G Prop) : Phi sh T n (up P >>= k) =
    mean (lawWith (ro Dealing.Point.law) P T) fun r => Phi sh r.2 n (k r.1) := by
  unfold Phi
  rw [← across_mean]
  exact across_congr fun σ _ => val_up ..
theorem Phi_is (hT : φ.Full T) {P : O G α} {v : α} (h : φ.Is P v) (k : α → Code G Prop) :
    Phi sh T n (up P >>= k) = Phi sh T n (k v) := by rw [Phi_up, h T hT, mean_pure]
theorem Phi_sample (l : PMF α) (k : α → Code G Prop) :
    Phi sh T n (sample l >>= k) = mean l fun v => Phi sh T n (k v) := by
  unfold Phi
  rw [← across_mean]
  exact across_congr fun σ _ => val_sample ..
theorem Phi_pure (b : Prop) : Phi sh T n (pure b) = ind b := by
  rw [← across_const n.salt (ind b)]
  exact across_congr fun σ _ => mean_pure _ _
theorem see_eq (n : Notes G) (x : Dealing.Move G) (y : x.Reply) : ∃ H, n.see x y = { n with held := H } := by
  unfold Notes.see
  split
  · exact ⟨_, rfl⟩
  · exact ⟨n.held, rfl⟩
theorem mean_move (x : Dealing.Move G) (K : x.Reply → Lower G β) (B : (β × Notes G) × State G × BTab G → ℝ≥0∞) :
    mean (lawWith (hostB a sk) ((move x >>= K).run n) (s, T)) B =
      mean (lawWith (ro Dealing.Point.law) ((Dealing.host a x s).via (below sk)) T) fun r =>
        mean (lawWith (hostB a sk) ((K r.1.1).run (n.see x r.1.1)) (r.1.2, r.2)) B := by
  rw [st_bind, show (move x).run n = (fun y => (y, n.see x y)) <$> call x from rfl, bind_map_left, mean_lawWith_call_seq,
    hostB, under, mean_map]

/-- A step that keeps the state of the first game. -/
theorem of_sim (h : Link φ n s T) {e : ℝ≥0∞} {P : Code G α} {P' : Prog (Dealing.Move G) Dealing.Move.Reply (α × Notes G)}
    (hs : Sim φ.sh T (hostB a sk) (s, T) e n P P' fun y r => r.1 = y ∧ Good φ.sh (φ.held s) r.2)
    (k : α × State G → Code G Prop) (B : (α × Notes G) × State G × BTab G → ℝ≥0∞)
    (hB : ∀ y n s T, Link φ n s T → Phi φ.sh T n (k (y, s)) ≤ B ((y, n), s, T)) :
    Phi φ.sh T n (((·, s) <$> P) >>= k) ≤ mean (lawWith (hostB a sk) P' (s, T)) B + e := by
  rw [bind_map_left]
  refine hs _ B fun y r hr => ?_
  obtain ⟨y', n'⟩ := r
  obtain ⟨rfl, g⟩ := hr
  exact hB _ n' s T ⟨h.1, h.2.1, g⟩

/-- All leaves of an honest dealer. -/
theorem same_leaves {κ : Fin G.U} {i : Party G} (hi : i ∉ G.C) {H : Held G} :
    Same φ.sh T (hostB a sk) (s, T) H
      (each G.N fun l => each G.Λ fun b => read (.salt (κ, i, l, b)) >>= fun r =>
        read (.leaf (κ, i, l, b) r (φ.sh (κ, i, l, b))))
      (each G.N fun l => each G.Λ fun b =>
        if _hl : l ∈ G.C then saltAt (κ, i, l, b) >>= fun r => leafAt ((κ, i, l, b), r, φ.sh (κ, i, l, b))
        else givenAt (κ, i, l, b)) := by
  refine .each fun l => .each fun b => ?_
  split
  · rename_i hl
    exact (same_salt fun c => c.2 hl).bind fun r => same_leaf (fun c => c.2 hl) r _
  · rename_i hl
    exact same_given ⟨hi, hl⟩
/-- The spares that an honest holder shows. -/
theorem same_spares (hG : G.Valid) (hs : Inv φ s) {κ : Fin G.U} {l : Party G} (hl : l ∉ G.C) {d : Deal G}
    (hd : (s.proc κ l).deal = some d) :
    Same φ.sh T (hostB a sk) (s, T) (φ.held s)
      (each G.N fun i => each G.Λ fun b => if i ∉ G.C ∧ d.Spare i b then
        (fun r => some (r, (s.proc κ l).packed i b)) <$> read (.salt (κ, i, l, b)) else pure none)
      (each G.N fun i => each G.Λ fun b => match (if i ∉ G.C ∧ d.Spare i b then
          some ((φ.lot κ i (φ.c κ i) b).1, (φ.lot κ i (φ.c κ i) b).2, ((φ.c κ i).seed b).1) else none :
          Option (Pair × Op × Op)) with
        | some y => some <$> showOne (κ, i, l, b) y.1
        | none => pure none) := by
  refine .each fun i => .each fun b => ?_
  by_cases c : i ∉ G.C ∧ d.Spare i b
  · rw [if_pos c, if_pos c]
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ((hs κ l).2 d hd i c.2.1)
    obtain ⟨dealt, e⟩ := (hs κ l).1 i t c.1 ht
    have e1 : (s.proc κ l).packed i b = φ.sh (κ, i, l, b) := by
      rw [Process.packed, if_neg c.1, ht]; exact e b
    have e2 : shownShare (φ.held s) (κ, i, l, b) (φ.lot κ i (φ.c κ i) b).1 = φ.sh (κ, i, l, b) := by
      rw [shownShare]
      simp only [Fix.held_pos c.1 dealt, Option.map_some, Option.getD_some]
      exact ((packedFits G hG (modq (φ.lot κ i (φ.c κ i) b).1.1)).1 ((φ.c κ i).extra b) l).symm
    have := (same_show (T := T) (hb := hostB a sk) (u := (s, T)) (p := (κ, i, l, b)) ⟨c.1, hl⟩ e2).map some
    rw [Functor.map_map] at this
    rw [e1]; exact this
  · rw [if_neg c, if_neg c]; exact .pure _

/-- **Each move is matched**, but for the chance that a call of the hash holds a hidden salt. -/
theorem step (hG : G.Valid) (h : Link φ n s T) (x : Move G) (k : x.Reply × State G → Code G Prop)
    (B : (x.Reply × Notes G) × State G × BTab G → ℝ≥0∞)
    (hB : ∀ y n s T, Link φ n s T → Phi φ.sh T n (k (y, s)) ≤ B ((y, n), s, T)) :
    Phi φ.sh T n (host a sk x s >>= k) ≤
      mean (lawWith (hostB a sk) ((plays x).run n) (s, T)) B + (x.isHash).toNat * (2 ^ 256)⁻¹ := by
  have none' : ∀ {ρ : Type} (k : Option ρ × State G → Code G Prop) (B : (Option ρ × Notes G) × State G × BTab G → ℝ≥0∞),
      (∀ y n s T, Link φ n s T → Phi φ.sh T n (k (y, s)) ≤ B ((y, n), s, T)) →
      Phi φ.sh T n (pure (none, s) >>= k) ≤ mean (lawWith (hostB a sk) ((pure none : Lower G _).run n) (s, T)) B :=
    fun k B hB => by rw [pure_bind, st_pure, mean_lawWith_pure]; exact hB _ n s T h
  cases x with
  | base x =>
    refine le_trans ?_ le_self_add
    rw [host, Phi_up, plays, ← bind_pure (move x), mean_move]
    refine mean_mono _ fun r hr => ?_
    rw [st_pure, mean_lawWith_pure]
    obtain ⟨h1, h2⟩ := host_keeps h.2.1 a sk h.2.2.1 x T h.1 r hr
    obtain ⟨H, e⟩ := see_eq n x r.1.1
    refine le_trans (le_of_eq ?_) (hB r.1.1 _ r.1.2 r.2 ⟨h.1.keeps _ r hr, h1, h2, ?_⟩)
    · rw [e]; rfl
    · rw [e]; exact h.2.2.2
  | salt p =>
    refine le_trans ?_ le_self_add
    rw [host, plays]
    by_cases c : p.2.1 ∈ G.C ∨ p.2.2.1 ∈ G.C
    · rw [if_pos c, if_pos c]
      have := of_sim h ((same_salt (T := T) (hb := hostB a sk) (u := (s, T)) (p := p)
        fun hp => c.elim hp.1 hp.2).map some n h.2.2) k B hB
      rwa [Functor.map_map, add_zero] at this
    · rw [if_neg c, if_neg c]; exact none' k B hB
  | leaf p r x =>
    refine (of_sim h (sim_leaf h.2.2 p r x) k B hB).trans (add_le_add le_rfl ?_)
    split <;> simp [Move.isHash]
  | leaves κ i =>
    refine le_trans ?_ le_self_add
    rw [host, plays, st_bind, st_get, pure_bind]
    by_cases c : i ∉ G.C ∧ s.dealt κ i
    · have e : n.held κ i = some fun c b => φ.sh (κ, i, c.1, b) := by rw [h.2.2.1, Fix.held_pos c.1 c.2]
      rw [if_pos c, LawfulMonad.bind_assoc, Phi_is h.1 (Fix.is_coins κ i), LawfulMonad.bind_assoc,
        Phi_is h.1 (Fix.Is.each fun l => Fix.is_holding κ i _ l)]
      simp only [e]
      have := of_sim h ((same_leaves (a := a) (sk := sk) (κ := κ) c.1).map some n h.2.2) k B hB
      rw [Functor.map_map, add_zero, ← bind_pure_comp] at this
      exact this
    · have e : n.held κ i = none := by rw [h.2.2.1, Fix.held_neg c]
      rw [if_neg c]
      simp only [e]
      exact none' k B hB
  | «show» κ l =>
    refine le_trans ?_ le_self_add
    rw [plays, mean_move, host_ask]
    by_cases c : ∃ d, (s.proc κ l).deal = some d ∧ l ∉ G.C ∧ s.HoldsDeal κ l d
    · obtain ⟨d, hd, hl, hh⟩ := c
      rw [if_neg hl, is_spares (φ := φ) a hd hh T h.1, mean_pure]
      simp only [host, hd, if_pos (And.intro hl hh)]
      have := of_sim h ((same_spares (a := a) (sk := sk) hG h.2.1 hl hd).map some n h.2.2) k B hB
      rw [Functor.map_map, add_zero, ← bind_pure_comp] at this
      exact this
    · have e1 : host a sk (.show κ l) s = pure (none, s) := by
        rcases hd : (s.proc κ l).deal with _ | d
        · simp only [host, hd]
        · simp only [host, hd]; exact if_neg fun c' => c ⟨d, hd, c'⟩
      have e2 : (if l ∈ G.C then pure (none, s) else act s κ l a .spares) = pure (none, s) := by
        split
        · rfl
        · rename_i hl
          rcases hd : (s.proc κ l).deal with _ | d
          · simp only [act, hd]
          · simp only [act, hd]; exact if_neg fun c' => c ⟨d, hd, hl, c'⟩
      rw [e1, e2, mean_lawWith_pure]
      exact none' k B hB

/-- **The whole run.** -/
theorem run_le (hG : G.Valid) (k : α × State G → Code G Prop) (B : (α × Notes G) × State G × BTab G → ℝ≥0∞)
    (hB : ∀ y n s T, Link φ n s T → Phi φ.sh T n (k (y, s)) ≤ B ((y, n), s, T)) (p : Prog (Move G) Move.Reply α) :
    ∀ (q : ℕ) n s T, p.Calls Move.isHash q → Link φ n s T → Phi φ.sh T n (p.serve (host a sk) s >>= k) ≤
      mean (lawWith (hostB a sk) (p.serve (fun x n => (plays x).run n) n) (s, T)) B + q * (2 ^ 256)⁻¹ := by
  induction p with
  | ret y => exact fun q n s T _ h => ((hB y n s T h).trans (Eq.ge (mean_pure _ _))).trans le_self_add
  | draw l f ih =>
    intro q n s T hq h
    rw [Prog.draw_eq, serve_seq, serve_seq, serve_sample, serve_sample, bind_map_left, bind_map_left,
      LawfulMonad.bind_assoc, Phi_sample, mean_lawWith_sample_seq, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b q n s T (hq b) h
  | ask x f ih =>
    intro q n s T hq h
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, LawfulMonad.bind_assoc, mean_lawWith_seq]
    refine (step hG h x _ (fun r => mean (lawWith (hostB a sk) ((f r.1.1).serve (fun x n => (plays x).run n) r.1.2) r.2) B +
      (q - (x.isHash).toNat : ℕ) * (2 ^ 256)⁻¹) fun y n s T h => ih y _ n s T (hq.2 y) h).trans (le_of_eq ?_)
    rw [mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hq.1]
end Freshet.Dealing.Showing
