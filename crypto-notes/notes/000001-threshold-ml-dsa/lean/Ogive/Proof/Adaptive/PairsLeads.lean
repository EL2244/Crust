import Ogive.Proof.Adaptive.PairsFollows
/-! # Two pairs: the adaptive game follows the static one, if u is corrupted first -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
open scoped ENNReal
variable {slots : Bool} {Γ : Setting}

theorem early_eq (B : Pairs.Adversary slots Γ) (a) : early B a = Common.call (R := Reply slots Γ) (.inr (.corrupt Γ.u)) >>= fun _ => (B a).via lift := rfl
theorem on_first {I Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q') → σ → Prog Z V (R' x × σ)) (l : α → σ → Prog Z V Bool) (x₀ : Q') (r : (x : Q) → Prog Q' R' (R x)) (B : I → Prog Q R α) :
    (Game.on ν f h l).chance (fun a => Common.call x₀ >>= fun _ => (B a).via r) =
    (Game.on ν (f >>= fun y => (fun s => (y.1, s.2)) <$> h x₀ y.2) (fun x s => (r x).serve h s) l).chance B := by
  rw [chance_on, chance_on]
  congr 3
  simp only [play, LawfulMonad.bind_assoc, serve_seq, serve_call, serve_via, bind_map_left]
theorem fixed_self {α : Type} (g : Table (.pairs slots) Γ) (p : Code slots Γ α) : fixed g (recast Γ.u p) = fixed g p :=
  (fixed_recast Γ.u g p).trans (by rw [pull_self])

structure Equal (σ : State slots Γ) (τ : Pairs.State slots Γ) : Prop where
  link : Link (u := Γ.u) σ τ
  bad : σ.bad = some Γ.u
  attempts : τ.attempts = σ.attempts
  runs : τ.runs = σ.runs
  others : ∀ y, some y ∈ σ.runs → owner y ≠ Γ.u
  log : τ.log = σ.log
def Ahead (t : Ground slots Γ) (w : World slots Γ) : Prop := ∃ τ, t = (w.1, w.2.1 (hidden Γ), τ) ∧ Equal w.2.2 τ
variable {g : Table (.pairs slots) Γ} {σ σ' : State slots Γ} {τ τ' : Pairs.State slots Γ} {a : Rho × Mat} {x : Fin 2 → Option Pair}
theorem Equal.stays (h : Equal σ τ) (l : Link (u := Γ.u) σ' τ') (s : Stays (u := Γ.u) σ σ' τ τ') (e₁ : τ'.attempts = σ'.attempts) (e₂ : τ'.runs = σ'.runs)
    (e₃ : ∀ y, some y ∈ σ'.runs → owner y ≠ Γ.u) : Equal σ' τ' := by
  obtain ⟨y, l₁, l₂⟩ := s.log
  exact ⟨l, s.bad.trans h.bad, e₁, e₂, e₃, by rw [l₁, l₂, h.log]; exact congrArg (· ++ σ.log) (List.map_id y)⟩
theorem leads_move (h : Equal σ τ) (m : Move slots Γ) (hm : ∀ rest, m ≠ .deal rest) :
    Both (fun r r' => r.1 = m.back Γ.u r'.1 ∧ Equal r.2 r'.2) (fixed (pull Γ.u g) (answer a x (.move m) σ))
      (fixed g (Pairs.answer (Γ := Γ.beside Γ.u) a (x (hidden Γ)) (m.recast Γ.u) τ)) := by
  by_cases ask : Asks m
  · by_cases cap : Capped m σ.attempts
    · refine (both_request h.link a x _ ask rfl (fun _ => h.bad) cap (h.attempts ▸ cap)).mono ?_
      rintro r r' ⟨e, l, s, r₁, r₂, a₁, a₂⟩
      exact ⟨e, h.stays l s (by rw [a₁, a₂, h.attempts]) (by rw [r₁, r₂, h.runs]) (r₁ ▸ h.others)⟩
    · cases m <;> try exact (cap trivial).elim
      simp only [answer_over a x cap, Move.recast, Pairs.answer, h.attempts, if_neg (show ¬ _ ≤ Γ.Qa from cap)]
      exact Both.pure ⟨rfl, h⟩
  cases m with
  | deal rest => exact (hm rest rfl).elim
  | toss i S J =>
    by_cases hp : ∃ p, S p = i
    · refine (both_toss h.link a x _ J hp hp fun _ => by rw [h.bad]; exact not_congr ⟨fun e => (Option.some.inj e).symm, fun e => e ▸ rfl⟩).mono ?_
      rintro ⟨r, σ'⟩ ⟨_, τ'⟩ ⟨rfl, l, s, a₁, a₂, r₁, r₂, nb⟩
      refine ⟨rfl, h.stays l s (by rw [a₁, a₂, h.attempts]) (by rw [r₁, r₂, h.runs]) fun y hy => ?_⟩
      rw [r₁] at hy
      refine (List.mem_append.1 hy).elim (h.others y) fun e => ?_
      rcases r with _ | r
      · cases e
      · cases List.mem_singleton.1 e
        exact fun c => nb rfl (by rw [h.bad, ← hp.choose_spec]; exact congrArg some c.symm)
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
theorem leads_deal (h : Equal σ τ) (rest : Pair) :
    (eval g (Pairs.answer a (x (hidden Γ)) (.deal rest) τ)).1 = (eval g (answer a x (.deal rest) σ)).1.map (· (hidden Γ)) ∧
      Equal (eval g (answer a x (.deal rest) σ)).2 (eval g (Pairs.answer a (x (hidden Γ)) (.deal rest) τ)).2 := by
  simp only [answer, Pairs.answer, eval_pure]
  by_cases d : σ.dealt
  · simp only [if_pos d, if_pos (h.link.dealt.trans d)]; exact ⟨rfl, h⟩
  simp only [if_neg d, if_neg (h.link.dealt ▸ d : ¬ τ.dealt), h.bad, Option.mem_def, Option.some.injEq, forall_eq']
  have e : (if ∀ c, (if lacked Γ.u = c then x c else some rest).isSome then some fun c => (if lacked Γ.u = c then x c else some rest).getD 0 else none) =
      (x (hidden Γ)).map (update (fun _ => rest) (hidden Γ)) := by
    cases hy : x (hidden Γ) with
    | none => exact if_neg fun all => by simpa [hy] using all (hidden Γ)
    | some y =>
      rw [if_pos fun c => by split_ifs with i; exacts [i ▸ (by rw [hy]; rfl), rfl]]
      refine congrArg some (funext fun c => ?_)
      split_ifs with i
      · obtain rfl : hidden Γ = c := i
        rw [hy, update_self]; rfl
      · rw [update_of_ne (show c ≠ hidden Γ from Ne.symm i)]; rfl
  rw [e]
  refine ⟨?_, ⟨h.bad ▸ h.link.fits, rfl, rfl, h.link.seated, h.bad ▸ h.link.keepers, nofun⟩, rfl, h.attempts, h.runs, h.others, h.log⟩
  cases x (hidden Γ)
  · rfl
  · simp only [Option.map_some, update_self]
theorem leads : Leads := fun slots Γ B new => by
  rw [static_eq, moved, funext (early_eq B), on_first]
  refine on_le Ora.law (fun _ => Ahead) ?_ ?_ ?_ B
  · intro g F F' e
    simp only [first, opening, avg_fixed_bind, avg_fixed_sample, avg_fixed_pure, avg_fixed_map, fixed_self, host, answer]
    refine avg_le_avg fun a _ => le_trans ?_ (mean_each_update _ (hidden Γ) _).ge
    refine avg_le_avg fun y _ => (avg_const (each 2 fun _ => Γ.D.piece) _).symm.trans_le (avg_le_avg fun x _ => e _ _ _ ⟨.start, ?_, ?_⟩)
    · dsimp only; rw [update_self]
    refine ⟨⟨fun _ e => (Option.some.inj e).symm, rfl, rfl, nofun, fun j _ => ?_, nofun⟩, rfl, rfl, rfl, nofun, rfl⟩
    show Alike (Γ := Γ.beside j) Γ.u (update (fun i => (Keeper.empty : Keeper slots (Γ.beside i))) Γ.u .empty j) .empty
    rw [update_eq_self]; exact sim_empty
  · rintro g c _ ⟨a, x, σ⟩ F F' ⟨τ, rfl, h⟩ e
    rcases c with z | m
    · simp only [ground, lift, serve_call, fixed_self, host, avg_fixed_map, show σ.bad = some Γ.u from h.bad]
      rw [avg_fixed_eval (noDraw_answer z), avg_fixed_eval (noDraw_shown _ _)]
      refine le_trans (le_of_eq (congrArg (fun r => F (r, _)) ?_)) (e _ _ _ ⟨τ, rfl, h⟩)
      rcases z with y | y | y
      exacts [rfl, rfl, by
        have : (y.recast Γ.u).Known ↔ y.Known := by cases y <;> rfl
        simp only [Adaptive.shown, Ora.answer, shown_some, this]]
    by_cases hm : ∀ rest, m ≠ .deal rest
    · have := leads_move (g := g) (a := a) (x := x) h m hm
      rw [pull_self] at this
      have := this.2 (fun r => F' (r.1, a, x, r.2)) (fun r => F (m.back Γ.u r.1, a, x (hidden Γ), r.2)) fun r r' c => c.1 ▸ e _ _ _ ⟨_, rfl, c.2⟩
      cases m <;> (try exact (hm _ rfl).elim) <;> simp only [ground, lift, serve_call, fixed_self, host, avg_fixed_map] <;> exact this
    · push Not at hm
      obtain ⟨rest, rfl⟩ := hm
      simp only [ground, lift, serve_map, serve_call, fixed_self, host, avg_fixed_map]
      have := leads_deal (g := g) (a := a) (x := x) h rest
      rw [avg_fixed_eval (p := Pairs.answer a _ (.deal rest) τ) trivial, avg_fixed_eval (p := answer a x (.deal rest) σ) trivial, this.1]
      exact e _ _ _ ⟨_, rfl, this.2⟩
  · rintro g o _ ⟨a, x, σ⟩ ⟨τ, rfl, h⟩
    simp only [verdict, closing, show τ.key = σ.key from h.link.key]
    cases σ.key
    · exact le_rfl
    · have e : σ.log.map (Entry.recast Γ.u) = τ.log := (List.map_id σ.log).trans h.log.symm
      have two (c : new τ.log o.1) : σ.bad = some Γ.u ∧ fits Γ.u new σ.bad σ.log o.1 := ⟨h.bad, h.link.fits, by rw [e]; exact c⟩
      exact wins_ge_wins Γ.u (new := new) (new' := fun log msg => σ.bad = some Γ.u ∧ fits Γ.u new σ.bad log msg) g _ τ.log σ.log o two
end Ogive.Pairs.Adaptive
