import Rime.Mldsa87.Proof.EndStopLe
import Rime.Mldsa87.Proof.EndStopSearch
import Rime.Proof.OpenSessions.BoxLe
open Common.Hop Rime.Keygen
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Sess.Box (Le)
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn} {α β : Type}

section
variable {Z : Type} {V : Z → Type}
theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw q k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_logger {c : Z → Bool} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (l : Seen V) :
    Leaves (fun r => P r.1) (p.serve (logger c) l) := by
  induction p generalizing l with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) l
  | ask z k ih => exact fun v => ih v (h v) _
theorem le_logger_map {g : (z : Z) → V z} {c : Z → Bool} {p : Prog Z V α} {l : Seen V} {γ : Type} (φ : α × Seen V → γ)
    {P : γ → α → Prop} {D : γ → Prop} (h : ∀ r ∈ (fixed g (p.serve (logger c) l)).support, P (φ r) r.1) :
    Le ((fixed g (p.serve (logger c) l)).map φ) (fixed g p) P D := fun F F' hF _ => by
  rw [avg_map]
  calc avg (fixed g (p.serve (logger c) l)) (fun r => F (φ r)) ≤ avg (fixed g (p.serve (logger c) l)) (fun r => F' r.1) :=
        avg_le_avg fun r hr => hF _ _ (h r hr)
    _ = avg ((fixed g (p.serve (logger c) l)).map Prod.fst) F' := (avg_map ..).symm
    _ = _ := by rw [logger_fst]
theorem le_map_same {p : PMF α} {γ : Type} (φ : α → γ) {P : γ → α → Prop} {D : γ → Prop} (h : ∀ a ∈ p.support, P (φ a) a) :
    Le (p.map φ) p P D := fun F F' hF _ => by rw [avg_map]; exact avg_le_avg fun a ha => hF _ _ (h a ha)
theorem map_true_zero {p : PMF α} {E : α → Bool} (h : ∀ a ∈ p.support, E a = false) : p.map E true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨a, ha, e⟩
  rw [h a ha] at e; cases e
theorem map_true_le {p : PMF α} {E E' : α → Bool} (h : ∀ a, E a = true → E' a = true) : p.map E true ≤ p.map E' true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases e : E a = true
  · rw [if_pos e.symm, if_pos (h a e).symm]
  · rw [if_neg (fun c => e c.symm)]; exact zero_le
end
theorem via_call_self {Z : Type} {V : Z → Type} (p : Prog Z V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
omit [Fintype Cn] [Nonempty Cn] in
theorem ending_route (o : Dig × Bytes) (s : State ρ T) :
    (ending O .first .given o s).via (route s.slots) = ending O .plain .given o s := by
  have h1 : read O .first s.slots = fun y => cell (.f y) := funext (read_not (by decide) _)
  have h2 : read O .plain s.slots = fun y => cell (.f y) := funext (read_not (by decide) _)
  have e : ending O .first .given o s = ending O .plain .given o s := by simp only [ending, h1, h2]
  rw [e]
  have asks : Asks (fun z => ∃ y, z = Cell.f y) (ending O .plain .given o s) := by
    simp only [ending, h2, accepted]
    repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
    all_goals exact ⟨_, rfl⟩
  refine (Keygen.via_congr (r' := call) (fun z hz => ?_) asks).trans (via_call_self _)
  obtain ⟨y, rfl⟩ := hz
  rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem peekRest_inv (b : Bool) (a : Addr ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T)
    (sv : Seed ρ) (hs : Inv s) : Leaves (fun r => Inv r.2) (peekRest O b a d tk mu i s sv) := by
  simp only [peekRest]
  repeat' (first | refine leaves_ite (fun _ => ?_) (fun _ => ?_) | refine leaves_dite (fun _ => ?_) (fun _ => ?_) | refine leaves_elim' (fun _ => ?_) (fun _ _ => ?_) | refine leaves_each' fun _ => ?_ | refine leaves_bind' ?_ fun _ => ?_)
  all_goals first | exact hs | exact trivial | exact leaves_true _ | exact ⟨fun h => (h rfl).elim, hs.2⟩
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_ora_route (x : Call ρ T) (hx : x.isOra) (t : State ρ T) :
    (answer O .first x t).via (route t.slots) = answer O .plain x t := by
  cases x <;> simp [Call.isOra] at hx <;>
    exact (Hop.via_map _ _ _).trans (congrArg _ (reading_route t.slots _ (by simp [Call.isOra])))
theorem step_le (g : (z : Cell ρ T) → Cell.Ans Cn z) (x : Call ρ T) (t : State ρ T) (l : Seen (Cell.Ans Cn)) (hI : Inv t)
    (_hl : ¬ ∃ a ∈ l, a.2 ∈ rare Cn a.1) :
    Le (fixed g (if Call.isOra x then (fun r => (r.1, r.2, l)) <$> (answer O .first x t).via (route t.slots)
        else (fun r => (r.1.1, r.1.2, r.2)) <$> ((answer O .first x t).via (route t.slots)).serve (logger watch) l))
      (fixed g (answer O .plain x t)) (fun a b => a.1 = b.1 ∧ a.2.1 = b.2 ∧ Inv b.2) fun a => ∃ c ∈ a.2.2, c.2 ∈ rare Cn c.1 := by
  by_cases hx : Call.isOra x = true
  · rw [if_pos hx, answer_ora_route x hx t, fixed_map]
    exact le_map_same _ fun b hb => ⟨rfl, rfl, fixed_leaves g (answer_inv x t hI) b hb⟩
  rw [if_neg hx, fixed_map]
  have plainSame (p : X ρ T Cn _) (e : (answer O .first x t).via (route t.slots) = p) (hp : p = answer O .plain x t) :
      Le ((fixed g (((answer O .first x t).via (route t.slots)).serve (logger watch) l)).map fun r => (r.1.1, r.1.2, r.2))
        (fixed g (answer O .plain x t)) (fun a b => a.1 = b.1 ∧ a.2.1 = b.2 ∧ Inv b.2) fun a => ∃ c ∈ a.2.2, c.2 ∈ rare Cn c.1 := by
    rw [e, hp]
    exact le_logger_map _ fun r hr => ⟨rfl, rfl, fixed_leaves g (leaves_logger (answer_inv x t hI) l) r hr⟩
  cases x with
  | f _ | gm _ | digits _ _ _ | offset _ _ _ => exact absurd rfl hx
  | deal rest => exact plainSame _ rfl rfl
  | plant tk a => exact plainSame _ rfl rfl
  | peek tk mu i =>
    cases e : t.slots tk with
    | none =>
      refine plainSame _ rfl ?_
      rw [answer_peek (m := .first) (by decide), answer_peek (m := .plain) (by decide)]
      simp only [e]
      rfl
    | some d =>
      by_cases hc : ¬ t.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ t.used tk i = none
      swap
      · refine plainSame _ rfl ?_
        rw [answer_peek (m := .first) (by decide), answer_peek (m := .plain) (by decide)]
        simp only [e, if_neg hc]
        rfl
      have ef : (answer O .first (.peek tk mu i) t).via (route t.slots) = peekP O false (some d, tk, mu) d tk mu i t := by
        rw [answer_peek (m := .first) (by decide)]
        simp only [e, if_pos hc, addr, if_true, show decide (Mode.first ≠ Mode.first) = false by decide]
        rw [peekP_route, e]
      have ep : answer O .plain (.peek tk mu i) t = peekP O true (some d, tk, mu) d tk mu i t := by
        rw [answer_peek (m := .plain) (by decide)]
        simp only [e, if_pos hc, addr, show (Mode.plain = Mode.first) = False by simp, if_false,
          show decide (Mode.plain ≠ Mode.first) = true by decide]
      rw [ef, ep]
      have good : Lemmas.OneRound.Lat.Good ρ.V d.A := (hI.2 tk d e).symm ▸ hI.1 hc.1
      show Le ((fixed g ((if Named tk mu (g (.gm (head mu))) then
          (cell (.seed (some d, tk, mu)) >>= fun sv => peekRest O false (some d, tk, mu) d tk mu i t sv) else pure (none, t)).serve
            (logger watch) l)).map _)
        (fixed g (if Named tk mu (g (.gm (head mu))) then
          (cell (.seed (some d, tk, mu)) >>= fun sv => peekRest O true (some d, tk, mu) d tk mu i t sv) else pure (none, t))) _ _
      split_ifs with hn
      · show Le ((fixed g ((peekRest O false (some d, tk, mu) d tk mu i t (g (.seed (some d, tk, mu)))).serve (logger watch)
            (⟨.seed (some d, tk, mu), g (.seed (some d, tk, mu))⟩ :: l))).map _)
          (fixed g (peekRest O true (some d, tk, mu) d tk mu i t (g (.seed (some d, tk, mu))))) _ _
        by_cases sh : Shared d mu (g (.seed (some d, tk, mu)))
        · refine Le.dead _ fun r hr => ?_
          obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact ⟨⟨.seed (some d, tk, mu), g (.seed (some d, tk, mu))⟩,
            fixed_leaves g (log_grows watch _ _) r' hr' _ List.mem_cons_self, sh⟩
        · rw [peekRest_lone _ d tk mu i t _ (lone_of d mu _ good sh)]
          exact le_logger_map _ fun r hr =>
            ⟨rfl, rfl, fixed_leaves g (leaves_logger (peekRest_inv false _ d tk mu i t _ hI) _) r hr⟩
      · exact le_logger_map _ fun r hr => ⟨rfl, rfl, fixed_leaves g (leaves_logger (show Leaves (fun r => Inv r.2)
          (pure (none, t) : X ρ T Cn ((Call.peek tk mu i).Reply × State ρ T)) from hI) l) r hr⟩
end Rime.Mldsa87.Ideal.Stopping
