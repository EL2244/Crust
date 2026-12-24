import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Gather
/-! # The layer hides the secrets of h: an order below round 31 to a party other than h -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View honest)
open Graupel.Keygen.Links (Tools Seat Order Peer)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P : Stand} {k : Desk Λ} {z : Solo} {n : Notes Λ} {g g' : Config (scheme F T N)} {l l' : List Entry} {i : Party}
  {x y : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ} {o : Order Λ} {b : Seat Λ}

/-- The relation with a store that keeps all that the relation reads. -/
theorem tied_vault (t : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
    (names : Same k.vault w .names) (given : Same k.vault w .given) (pad : Same k.vault w .pad) (y') :
    Tied T N h F P ({ k with vault := w }, g, l) (veiled h { k with vault := w } x y' L) (m, K, z, g', l') n := by
  have e1 := congrArg (·.1) names; have e3 := congrArg (·.2.2) names
  dsimp only [linked] at e1 e3
  refine ⟨t.safe, t.fallen, t.named, t.keys, t.record, { t.order with out := fun j => (congrFun e3 j).le.trans (t.order.out j) },
    ⟨x, y', L, rfl, { points with after := fun d j hj => (congrFun given j).trans (points.after d j hj) }⟩,
    { t.sync with last := fun v q => (show w.pad = k.vault.pad from pad) ▸ t.sync.last v q },
    { t.games with after := fun d q => ?_ }⟩
  obtain ⟨v, p, all⟩ := t.games.after d q
  refine ⟨v, p, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := all j hj
  refine ⟨a1, a2, a3, a4, fun i' hi => ?_, a6⟩
  have := a5 i' hi
  unfold Keyed Vault.cell at *
  dsimp only at this ⊢
  rwa [e1, e3]
variable (ne : i ≠ h)
include ne
theorem Sync.moved (s : Sync h P k z n) (pad : Same k.vault w .pad) : Sync h P (moved k i b w) z n := by
  have a : (Hide.moved k i b w).seats h = k.seats h := moved_other ne.symm
  have d : (Hide.moved k i b w).said h = k.said h := said_other ne.symm
  exact ⟨s.draw, a ▸ s.held, s.lift, a ▸ s.fresh, s.changed, a ▸ s.masks, a ▸ s.errors, a ▸ s.round, a ▸ s.view, d ▸ s.list,
    by rw [a, d, show (Hide.moved k i b w).vault.pad = k.vault.pad from pad]; exact s.last⟩
/-- The sums of points after a message. At round 28 the value Y stands for the point of h. -/
theorem Points.moved (p : Points N h P k z x L) (hi : i ∉ k.fallen) (s : Sent N (k.seats i) o b) (u : Orderly N h k)
    (given : Same k.vault w .given) {v Y : Point} (got : (k.seats i).round = 28 → Y.1 = 0 ∧ (k.said h 28).isSome ∧
      b.points = v + (z.given i - Y) ∧ b.view.list Y = b.view.list (z.given i))
    (low : (k.seats i).round < 28 → v = b.points) (high : 28 < (k.seats i).round → v = x i) :
    Points N h P (moved k i b w) z (update x i v) (if (k.seats i).round = 28 then update L i Y else L) := by
  have r := s.range; have r' := s.round
  have Lj {j} (q : j ≠ i) : (if (k.seats i).round = 28 then update L i (some Y) else L) j = L j := by
    split_ifs; exacts [update_of_ne q .., rfl]
  have a : (Hide.moved k i b w).seats h = k.seats h := moved_other ne.symm
  have d : (Hide.moved k i b w).said h = k.said h := said_other ne.symm
  have late (q : 28 < (k.seats i).round) : (L i).isSome := p.late i (k.seats i).round (by omega) (by rw [u.now i (by omega) (by omega)]; rfl)
  refine ⟨fun j a1 a2 => ?_, fun j ι a1 a2 => ?_, fun j Y' q => ?_, fun j a1 q => ?_, fun q => ?_, p.before,
    fun q j hj => (congrFun given j).trans (p.after q j hj)⟩
  · by_cases t : j = i
    · subst t; rw [moved_self] at a2; rw [if_neg (by omega)]; exact p.early j (by omega) (by omega)
    · rw [moved_other t] at a1 a2; rw [Lj t]; exact p.early j a1 a2
  · by_cases t : j = i
    · subst t
      split_ifs with q
      · rw [update_self]; rfl
      rw [said_self] at a2
      split_ifs at a2
      exacts [late (by omega), p.late j ι a1 a2]
    · rw [said_other t] at a2; rw [Lj t]; exact p.late j ι a1 a2
  · rw [d]
    by_cases t : j = i
    · subst t
      rw [moved_self, update_self]
      split_ifs at q with q'
      · rw [update_self] at q; cases q
        obtain ⟨a1, a2, a3, a4⟩ := got q'
        exact ⟨a1, a2, fun _ => a3, fun _ => a4⟩
      · have : 28 < (k.seats j).round := by
          by_contra f; rw [p.early j (by omega) (by omega)] at q; cases q
        obtain ⟨a1, a2, a3, -⟩ := p.got j Y' q
        exact ⟨a1, a2, fun _ => by rw [s.points (by omega) q', high this]; exact a3 hi, fun f => by omega⟩
    · rw [Lj t] at q; rw [moved_other t, update_of_ne t]; exact p.got j Y' q
  · by_cases t : j = i
    · subst t
      rw [moved_self, update_self]
      split_ifs at q with q'
      · rw [update_self] at q; cases q
      · refine (low ?_).symm
        by_contra f; have := late (by omega); rw [q] at this; cases this
    · rw [Lj t] at q; rw [moved_other t, update_of_ne t]; exact p.other j a1 q
  · rw [Lj ne.symm] at q; rw [a]; exact p.own q
omit ne in
theorem update_seat : update k.seats i (k.seats i) = k.seats := update_eq_self ..

omit ne in
theorem others : Others := by
  rintro Λ T N h loads E F c e P fit keep none i o ne whole ⟨k, g, l⟩ k' ⟨n, K, z, g', l'⟩ t tied last
  obtain ⟨x, y, L, rfl, points⟩ := tied.cover
  dsimp only at points last
  rw [middle_order, serving_order]
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [if_pos hi, if_pos (by exact hi)]; exact Coupled.pure ⟨rfl, rfl, tied⟩
  have order : Orderly N h k := tied.order
  have sync : Sync h P k z t.2 := tied.sync
  have lead : h ∈ honest N k.fallen := tied.lead fit
  have me : (k.seats i).me ≠ h := (order.me i).trans_ne ne
  have safe := (mem_honest.1 hi).2
  have seat (u : Seat Λ) : veil h i u = fun v => { u with points := v } := funext fun _ => if_neg ne
  rw [if_neg (not_not.2 hi), if_neg (not_not.2 (by exact hi)), early_other _ _ _ ne, serve_pure, pure_bind, if_neg nofun, serve_fetch,
    pure_bind, if_neg (show ¬ (i = h ∧ _) from fun a => ne a.1), veiled_seats, veil_round, seat]
  dsimp only
  generalize hY : (if (k.seats i).round = 28 then (z.list i).elim 0 listed else 0 : Point) = Y
  obtain ⟨ψ, eq, stay, sent⟩ : ∃ ψ : Result Λ → Result Λ, ((Seat.step T N loads { k.seats i with points := x i } o).serve
      (guarded N h call k.fallen e (zeros Y)) (regive y k.vault) : Base Λ _) =
        (fun u => (ψ u.1, regive y u.2)) <$> ((k.seats i).step T N loads o).serve (guarded N h call k.fallen e P) k.vault ∧
      (∀ ι, ψ (.none, .none, { k.seats i with round := ι }) = (.none, .none, { k.seats i with round := ι, points := x i })) ∧
      ∀ m b, Sent N (k.seats i) o b → ∃ m' v, ψ (some m, .none, b) = (some m', .none, { b with points := v }) ∧
        ((k.seats i).round ≠ 28 → m' = m) ∧ ((k.seats i).round = 28 → v = b.points + (Y - k.vault.given i) ∧
          m' = { m with list := b.view.list v }) ∧ ((k.seats i).round < 28 → v = b.points) ∧ (28 < (k.seats i).round → v = x i) := by
    by_cases r : (k.seats i).round = 0 ∨ 29 ≤ (k.seats i).round
    · refine ⟨shifted (k.seats i).round (x i) (x i - (k.seats i).points), ?_, fun _ => rfl, fun m b s => ⟨m, _, ?_, fun _ => rfl,
        fun q => by omega, fun q => by have := s.range; omega, fun _ => rfl⟩⟩
      · rw [step_late r last _ fun q => ?_, serve_map, serve_neutral (P := P)
          (calm_mono (plain_step me (by omega) last o) fun _ u => u.1), Functor.map_map]
        obtain ⟨Y', f⟩ := Option.isSome_iff_exists.1 (points.late i 29 le_rfl (by rw [← q, order.now i (by omega) (by omega)]; rfl))
        obtain ⟨-, -, a3, a4⟩ := points.got i Y' f
        have := congrArg (k.seats i).view.list (show (k.seats i).points + Y' = x i + z.given i by rw [a3 safe]; abel)
        rw [Plays.list_add, Plays.list_add, a4 q] at this
        exact (add_right_cancel this).symm
      · have := s.range
        simp only [shifted, Option.map_some, if_neg (show (k.seats i).round ≠ 28 by omega), Option.isSome_some, if_true,
          s.points (by omega) (by omega), add_sub_cancel]
    have same : x i = (k.seats i).points := (points.other i ne (points.early i (by omega) (by omega))).symm
    rw [same]
    by_cases r' : (k.seats i).round = 28
    · refine ⟨_, step_gather me fit.2.2 none r' Y y _ o, fun _ => rfl, fun m b s => ⟨_, _, rfl, fun q => absurd r' q,
        fun _ => ⟨by rw [order.me]; rfl, rfl⟩, fun q => by omega, fun q => by omega⟩⟩
    · exact ⟨id, serve_neutral (calm_mono (plain_step me r' last o) fun _ u => u.1) y _, fun _ => rfl, fun m b s =>
        ⟨m, _, rfl, fun _ => rfl, fun q => absurd q r', fun _ => rfl, fun q => by omega⟩⟩
  erw [eq]
  rw [bind_map_left, lawWith_seq, lawWith_seq]
  refine Keygen.Whole.Mirror.bind_same _ ?_
  rintro ⟨⟨res, w⟩, t'⟩ hr
  have shape := lawWith_leaves (Keygen.Links.Trim.leaves_serve (step_shape _ o last) _ _) _ _ hr
  have given := lawWith_leaves (serve_same .given (still_step me last o _ (.inl rfl)) _) _ _ hr
  have pad := lawWith_leaves (serve_same .pad (still_step me last o _ (.inr rfl)) _) _ _ hr
  have out := lawWith_leaves (serve_out _ _ order.out) _ _ hr
  have list (q) := lawWith_leaves (Keygen.Links.Trim.leaves_serve (step_list q o) _ _) _ _ hr
  have grows := (holds_law (reads_serve _ _) _ _ hr).2
  have names (p s u) (q : o = .reply p s u) : Same k.vault w .names := by
    subst q; exact lawWith_leaves (serve_same .names (reply_names last p s u) _) _ _ hr
  replace tied := tied.holds grows
  dsimp only at shape given pad out grows list ⊢
  have stop (r : 22 ≤ (k.seats i).round ∧ (k.seats i).round ≤ 31) (names : Same k.vault w .names) : Alike (α := Option Keygen.Links.Message) T N h F P
      ((Option.none, stopped k i w, g, l), t') (((Option.none, noted (veiled h k x y L) (stopped (veiled h k x y L) i (regive y w)) i Y),
        n, K, z, g', l'), t') := by
    refine ⟨rfl, rfl, ?_⟩
    convert tied_stop tied points r names given pad (.inl rfl) y (.inl rfl) using 1
    unfold noted
    rw [if_neg fun a => by have := a.2; rw [show (stopped (veiled h k x y L) i (regive y w)).seats i = _ from update_self ..] at this; cases this]
    show ({ veiled h k x y L with seats := update (veiled h k x y L).seats i { veil h i _ (x i) with round := 0 }, vault := _ } : Desk Λ) = _
    rw [veil_stop, veiled_update]; rfl
  rcases shape with _ | ⟨r, p, s, u, q⟩ | ⟨m, b, s⟩
  · have names : Same k.vault w .names := by
      rcases o with ⟨name, past, names', keys⟩ | ⟨p, s, u⟩
      swap; · exact names p s u rfl
      by_cases r : (k.seats i).round = 22
      · exfalso
        have := lawWith_leaves (P := fun r => r.1.1.isSome) (Keygen.Links.Trim.leaves_serve (P := fun r : Result Λ => r.1.isSome) ?_ _ _) _ _ hr
        · cases this
        unfold Seat.step; dsimp only; rw [if_neg (not_not.2 r)]
        split_ifs
        exacts [fun _ _ => leaves_map (Keygen.Links.Trim.leaves_all _) fun _ _ => rfl, fun _ => leaves_map (Keygen.Links.Trim.leaves_all _) fun _ _ => rfl]
      · unfold Seat.step at hr; dsimp only at hr; rw [if_pos r] at hr
        cases mem_lawWith_pure.1 hr; rfl
    rw [show ψ (.none, .none, k.seats i) = _ from stay (k.seats i).round, settle_none, settle_none]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    rw [update_seat]
    convert tied_vault tied points names given pad y using 1
    have same : update (veiled h k x y L).seats i { k.seats i with points := x i } = (veiled h k x y L).seats := by
      rw [← update_eq_self i (veiled h k x y L).seats, update_idem, veiled_seats, seat]
    unfold noted
    dsimp only
    rw [same, if_neg fun a => by omega]; rfl
  · rw [stay 0, settle_none, settle_none]
    have := stop r (names p s u q)
    rw [stopped, stopped, veiled_seats, seat] at this
    exact Coupled.pure this
  obtain ⟨m', v, val, a1, a2, a3, a4⟩ := sent m b s
  have r := s.range; have r' := s.round
  have iff := sound_veiled (N := N) (h := h) (k := k) (i := i) (x := x) (y := y) (L := L) (w := w) o b { b with points := v } y rfl
  rw [val]
  by_cases sound : k.Sound N h i o b w
  swap
  · rw [settle_bad sound, settle_bad (mt iff.1 sound)]
    refine Coupled.pure (stop (by omega) ?_)
    rcases o with ⟨name, past, names', keys⟩ | ⟨p, s', u⟩
    swap; · exact names p s' u rfl
    by_cases f : (k.seats i).round = 22
    · exact absurd ⟨fun a => by omega, fun a => by omega⟩ sound
    · unfold Seat.step at hr; dsimp only at hr; rw [if_pos f] at hr
      cases mem_lawWith_pure.1 hr
  have got (q : (k.seats i).round = 28) : Y.1 = 0 ∧ (k.said h 28).isSome ∧ b.points = v + (z.given i - Y) ∧
      b.view.list Y = b.view.list (z.given i) := by
    have said := (sound.1 (.inl q) h lead ne.symm).1
    rw [q] at said
    have dealt : k.dealt = true := order.later 28 (by omega) (by rw [said]; rfl)
    rw [← hY, if_pos q, Solo.list, sync.list _ said, (a2 q).1, points.after dealt i ⟨(mem_honest.1 hi).1, ne⟩, ← hY, if_pos q, Solo.list,
      sync.list _ said, said]
    refine ⟨rfl, rfl, by abel, ?_⟩
    rw [Plays.list_congr (s.weights q)]
    exact Plays.list_listed ..
  rw [settle_sound sound, settle_sound (iff.2 sound)]
  simp only [midTail, simTail, if_pos ne]
  refine Coupled.pure ⟨congrArg some ?_, rfl, tied.safe, tied.fallen, tied.named, tied.keys, tied.record,
    order.moved s (fun q => ?_) k.commits k.dealt (by simp [ne]) out,
    ⟨update x i v, y, _, ?_, points.moved ne safe s order given got a3 a4⟩, (show Sync h P k z t'.2 from tied.sync).moved ne pad,
    (show Games T N F P k t'.2 g g' from tied.games).moved order hi s k.commits k.dealt⟩
  · by_cases q : (k.seats i).round = 28
    swap; · exact (a1 q).symm
    obtain ⟨-, -, b3, b4⟩ := got q
    have := congrArg b.view.list (show b.points + Y = v + z.given i by rw [b3]; abel)
    rw [Plays.list_add, Plays.list_add, b4] at this
    rw [(a2 q).2, ← add_right_cancel this, ← list q m rfl]
  · obtain ⟨said, -, vow⟩ := sound.1 (.inr q.ge) h lead ne.symm
    obtain ⟨X, s', u, rfl, vows⟩ := s.vows q
    exact ⟨by rw [← q, said]; rfl, (vows h (mem_honest.1 lead).1).trans vow⟩
  · unfold noted
    have : update (veiled h k x y L).seats i { b with points := v } = _ := (seat b ▸ veiled_update b v :)
    have cond : (((veiled h k x y L).seats i).round = 28 ∧
        ((moved (veiled h k x y L) i { b with points := v } (regive y w)).seats i).round = 29) ↔ (k.seats i).round = 28 := by
      rw [moved_self, veiled_seats, veil_round]; dsimp only; omega
    rw [if_congr cond rfl rfl]
    dsimp only
    rw [this]; rfl
end Graupel.Adaptive.Keygen.Wire.Hide
