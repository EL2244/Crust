import Ogive.Witness.Adaptive.Three
import Ogive.Witness.PairsRun
/-! # Two pairs sign with nobody corrupt -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Function Common Common.Hop Ogive.Adaptive Witness Witness.Adaptive
variable {slots : Bool} {Γ : Setting}

/-- The calls that leave the party u alone and name the piece zero. -/
def Away : Ora (.pairs slots) Γ ⊕ Move slots Γ → Prop
  | .inl (.inr (.inr _)) => False | .inl _ => True
  | .inr (.deal rest) => rest = 0 | .inr (.keep ..) => True | .inr m => party m ≠ Γ.u
structure Even (σ : State slots Γ) (τ : Pairs.State slots Γ) : Prop where
  link : Link (u := Γ.u) σ τ
  bad : σ.bad = none
  attempts : τ.attempts = σ.attempts
  runs : τ.runs = σ.runs
  others : ∀ y, some y ∈ σ.runs → owner y ≠ Γ.u
  log : τ.log = σ.log
def Calm (t : Ground slots Γ) (w : World slots Γ) : Prop := ∃ τ, t = (w.1, some 0, τ) ∧ w.2.1 = (fun _ => some 0) ∧ Even w.2.2 τ
variable {g : Table (.pairs slots) Γ} {σ σ' : State slots Γ} {τ τ' : Pairs.State slots Γ} {a : Rho × Mat}
theorem Even.stays (h : Even σ τ) (l : Link (u := Γ.u) σ' τ') (s : Stays (u := Γ.u) σ σ' τ τ') (e₁ : τ'.attempts = σ'.attempts) (e₂ : τ'.runs = σ'.runs)
    (e₃ : ∀ y, some y ∈ σ'.runs → owner y ≠ Γ.u) : Even σ' τ' := by
  obtain ⟨y, l₁, l₂⟩ := s.log
  exact ⟨l, s.bad.trans h.bad, e₁, e₂, e₃, by rw [l₁, l₂, h.log]; exact congrArg (· ++ σ.log) (List.map_id y)⟩
theorem calm_move (h : Even σ τ) (x) (m : Move slots Γ) (hc : Away (.inr m)) (hm : ∀ rest, m ≠ .deal rest) :
    Both (fun r r' => r.1 = m.back Γ.u r'.1 ∧ Even r.2 r'.2) (fixed (pull Γ.u g) (answer a x (.move m) σ))
      (fixed g (Pairs.answer (Γ := Γ.beside Γ.u) a (some 0) (m.recast Γ.u) τ)) := by
  by_cases ask : Asks m
  · have ne : party m ≠ Γ.u := by cases m <;> first | exact False.elim ask | exact hc
    by_cases cap : Capped m σ.attempts
    · refine (both_request h.link a x _ ask rfl (fun e => (ne e).elim) cap (h.attempts ▸ cap)).mono ?_
      rintro r r' ⟨e, l, s, r₁, r₂, a₁, a₂⟩
      exact ⟨e, h.stays l s (by rw [a₁, a₂, h.attempts]) (by rw [r₁, r₂, h.runs]) (r₁ ▸ h.others)⟩
    · cases m <;> try exact (cap trivial).elim
      simp only [answer_over a x cap, Move.recast, Pairs.answer, h.attempts, if_neg (show ¬ _ ≤ Γ.Qa from cap)]
      exact Both.pure ⟨rfl, h⟩
  cases m with
  | deal rest => exact (hm rest rfl).elim
  | toss i S J =>
    by_cases hp : ∃ p, S p = i
    · refine (both_toss h.link a x _ J hp hp fun _ => ⟨fun _ => hc, fun _ => by rw [h.bad]; nofun⟩).mono ?_
      rintro ⟨r, σ'⟩ ⟨_, τ'⟩ ⟨rfl, l, s, a₁, a₂, r₁, r₂, -⟩
      refine ⟨rfl, h.stays l s (by rw [a₁, a₂, h.attempts]) (by rw [r₁, r₂, h.runs]) fun y hy => ?_⟩
      rw [r₁] at hy
      refine (List.mem_append.1 hy).elim (h.others y) fun e => ?_
      rcases r with _ | r
      · cases e
      · cases List.mem_singleton.1 e
        exact fun c => hc (hp.choose_spec.symm.trans c)
    · simp only [answer, Move.recast, Pairs.answer, Pairs.toss]
      rw [dif_neg fun e => hp e.2.2.2.2.2, dif_neg fun e => hp e.2.2.2.2.2]
      exact Both.pure ⟨rfl, h⟩
  | keep n r =>
    have rest : ∀ y, some y ∈ σ.runs.set n none → owner y ≠ Γ.u := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h.others y) nofun
    cases e : σ.runs[n]?.join with
    | none =>
      simp only [answer, Move.recast, Pairs.answer, Pairs.keep, h.runs, e]
      have := link_runs h.link (seated_set h.link n) (σ.runs.set n none)
      exact Both.pure ⟨trivial, h.stays this.1 this.2 h.attempts rfl rest⟩
    | some y =>
      refine (both_keep h.link a x _ n r e (h.runs ▸ e) (h.others y (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)))).mono ?_
      rintro s s' ⟨l, st, r₁, r₂, a₁, a₂⟩
      exact ⟨rfl, h.stays l st (by rw [a₁, a₂, h.attempts]) (by rw [r₁, r₂, h.runs]) (r₁ ▸ rest)⟩
  | _ => exact (ask trivial).elim
theorem calm_step (h : Even σ τ) (c) (hc : Away c) :
    Both (fun (r' : Pairs.Reply slots Γ c × World slots Γ) (r : Pairs.Reply slots Γ c × Ground slots Γ) => r.1 = r'.1 ∧ Calm r.2 r'.2)
      (fixed g ((lift c).serve (fun c w => recast Γ.u (host c w)) (a, fun _ => some 0, σ))) (fixed g (ground c (a, some 0, τ))) := by
  rcases c with z | m
  · simp only [lift, serve_call, host, ground, fixed_self]
    refine Both.evals (noDraw_map _ (noDraw_shown _ _)) (noDraw_map _ (noDraw_answer _)) ?_
    rw [eval_map, eval_map]
    rcases z with y | y | y
    exacts [⟨rfl, τ, rfl, rfl, h⟩, ⟨rfl, τ, rfl, rfl, h⟩, hc.elim]
  by_cases hm : ∀ rest, m ≠ .deal rest
  · have := (calm_move (g := g) (a := a) h (fun _ => some 0) m hc hm).map (k := fun r => (r.1, a, fun _ => some 0, r.2))
      (k' := fun r => (m.back Γ.u r.1, a, some 0, r.2)) (Rel' := fun r' r => r.1 = r'.1 ∧ Calm r.2 r'.2) fun r r' y => ⟨y.1.symm, _, rfl, rfl, y.2⟩
    rw [← fixed_recast] at this
    cases m <;> first | exact (hm _ rfl).elim | (rw [lift, serve_call]; exact this; nofun)
  · push Not at hm
    obtain ⟨rest, rfl⟩ := hm
    obtain rfl : rest = 0 := hc
    simp only [lift, serve_map, serve_call, host, ground, answer, Pairs.answer, h.link.dealt]
    refine Both.pure ?_
    by_cases d : σ.dealt
    · simp only [if_pos d]; exact ⟨rfl, τ, rfl, rfl, h⟩
    simp only [if_neg d, h.bad, Option.not_mem_none, false_imp_iff, implies_true, if_true, Option.isSome_some, Option.getD_some, Option.map_some]
    refine ⟨trivial, _, rfl, rfl, ⟨nofun, rfl, ?_, h.link.seated, fun i e => h.link.keepers i (h.bad ▸ e), fun _ => h.link.empty h.bad⟩, rfl,
      h.attempts, h.runs, h.others, h.log⟩
    exact congrArg (fun s => Option.filter (fun s => ∀ c, Γ.ρ.Checked (s c)) (some s)) (update_eq_self (hidden Γ) fun _ => (0 : Pair))
/-- If each piece is zero, an adversary that leaves u alone has at least its static chance with nobody corrupt. -/
theorem calm (sure : Γ.D.piece = pure (some 0)) (B : Pairs.Adversary slots Γ) (hB : ∀ a, Avoids {c | ¬ Away c} (B a)) (new : Goal (.pairs slots) Γ) :
    (Pairs.game new).chance B ≤ (game fun bad log msg => bad = none ∧ new log msg).chance fun a => (B a).via lift := by
  rw [moves slots Γ Γ.u, moved, static_eq, on_lift]
  refine on_le_avoids Ora.law (fun _ => Calm) ?_ ?_ ?_ hB
  · intro g F F' e
    simp only [first, opening, avg_fixed_bind, avg_fixed_sample, avg_fixed_pure, sure, each_sure]
    refine avg_le_avg fun a _ => ?_
    rw [avg_eq_mean, avg_eq_mean, mean_pure', mean_pure']
    exact e _ _ _ ⟨.start, rfl, rfl, ⟨nofun, rfl, rfl, nofun, fun _ _ => sim_empty, fun _ => rfl⟩, rfl, rfl, rfl, nofun, rfl⟩
  · rintro g c hc _ ⟨a, _, σ⟩ ⟨τ, rfl, rfl, h⟩
    exact calm_step h c (not_not.1 hc)
  · rintro g o _ ⟨a, _, σ⟩ ⟨τ, rfl, rfl, h⟩
    simp only [verdict, closing, show τ.key = σ.key from h.link.key]
    rcases σ.key with _ | s
    · exact le_rfl
    · simp only [Option.elim_some]
      exact wins_ge_wins (new := new) (new' := fun log msg => σ.bad = none ∧ new log msg) Γ.u g (.of a (vector a.2 s)) τ.log σ.log o
        fun f => ⟨h.bad, h.log ▸ f⟩
attribute [local irreducible] Avoids in
theorem away_pairs {S : Seats false Γ} (h : ∀ p, S p ≠ Γ.u) (K n a) : Avoids {c | ¬ Away c} (pairs S K n a) := by
  have s {m : Move false Γ} (e : Away (.inr m)) : Avoids {c | ¬ Away c} (send (f := .pairs false) (R := Move.Reply) m) := avoids_send (not_not.2 e)
  have o {α : Type} (p : Code false Γ α) : Avoids {c | ¬ Away c} (open' (R := Move.Reply) p) :=
    avoids_open (fun _ => not_not.2 trivial) (fun _ => not_not.2 trivial) p
  unfold pairs
  refine .bind (s rfl) fun _ => .bind (.each fun p => .map _ (s (h p))) fun _ => .bind (.each fun p => s trivial) fun _ => .bind (o _) fun _ =>
    .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (o _) ?_
  rintro ⟨d₁, l⟩
  refine .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (o _) fun _ => .bind (o _) fun _ =>
    .bind (.each fun _ => o _) fun _ => .bind (.foldlM (fun _ _ => .bind (.each fun _ => o _) fun _ => .bind (.each fun _ => o _) fun _ => .ret _) _) ?_
  rintro ⟨ch, missed⟩
  refine .bind (.each fun _ => o _) fun _ => .elim (.ret _) fun _ => .bind (.each fun p => .bind (o _) fun _ => .map _ (s (h p))) fun _ => ?_
  split_ifs; exacts [o _, .ret _]
end Ogive.Pairs.Adaptive
theorem Ogive.Witness.Adaptive.played : Ogive.Witness.Adaptive.Played :=
  have h₃ : ∀ p, Run3.S p ≠ Run3.Γ.u := by decide
  have h₄ : ∀ p, Run4.S p ≠ Run4.Γ.u := by decide
  ⟨⟨_, _, h₃, Run3.played.trans_le (Three.Adaptive.calm rfl _ (Three.Adaptive.away_three h₃ 3 1) _)⟩,
    _, _, h₄, Run4.played.trans_le (Pairs.Adaptive.calm rfl _ (Pairs.Adaptive.away_pairs h₄ 2 1) _)⟩
