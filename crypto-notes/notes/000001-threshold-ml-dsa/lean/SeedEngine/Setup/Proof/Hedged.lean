import SeedEngine.Setup.Statement.Hedged
import SeedEngine.Setup.Proof.HedgedTools
import SeedEngine.Setup.Proof.Ahead
/-! Salts and coins from fresh bytes are uniform until a call holds these bytes. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Hedge
open Finset Classical Common Common.Hop Setting
open Common.Prog (Calls)
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask)
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} {W : G.Wiring} (D : Hedging W) {α : Type}

/-- The answers of both oracles. -/
abbrev Both : G.Pairing Key ⊕ Derive D → Type := Two (fun _ => G.K) (Derive.Ans D)
/-- Their distributions. -/
def both : (z : G.Pairing Key ⊕ Derive D) → PMF (Both D z)
  | .inl _ => unif G.K
  | .inr z => Derive.law D z
/-- The state of the parties with fresh bytes. -/
abbrev St := (G.Id → Option D.Fresh) × G.Kept Key × G.State G.K
/-- The calls. -/
abbrev Cl := (Wire W ⊕ G.Look) ⊕ Derive D
/-- The answers. -/
abbrev An : Cl D → Type := Two (Two Wire.Ans Look.Ans) (Derive.Ans D)
/-- The fresh bytes in an input. -/
def fresh : Derive D → D.Fresh := Sum.elim id (·.2.1)

variable (d : G.H → D.Seed)
/-- The key pairs. -/
abbrev keys : G.H → W.κ.EK × W.κ.DK := fun j => D.gen (d j)
/-- The KEM and the hash, as the steps after the name reach them. -/
def route : (q : Outer W) → Prog (G.Pairing Key ⊕ Derive D) (Both D) q.Ans
  | .inl (.link x) => sample (W.κ.encaps (D.gen (d x.host)).1)
  | .inl (.open j c) => pure (W.κ.decaps (D.gen (d j)).2 c)
  | .inr z => .ask (.inl z) .ret
/-- The layer over the honest parties. -/
abbrev core (c : Wire W ⊕ G.Look) (t : G.Kept Key) (s : G.State G.K) := (layer (onBytes fun j => (keys D d j).1) c t).serve underBytes s
/-- A start on given bytes. -/
def begin (m : G.Id) (i : G.H) (τ : G.Terms) (w : St D) (s : D.Fresh) : Prog (G.Pairing Key ⊕ Derive D) (Both D) (Option G.Dg × St D) :=
  .ask (.inr (.inl s)) fun a => pure (some a, update w.1 m (some s), w.2.1, update w.2.2 m (.salted i τ a))
/-- The parties with the bytes `u` drawn ahead. -/
def ahead (u : G.Id → D.Fresh) : (c : Cl D) → St D → Prog (G.Pairing Key ⊕ Derive D) (Both D) (An D c × St D)
  | .inl (.inl (.start m i τ)), w => if Acts w.2.2 (.inl (.start m i τ)) then begin D m i τ w (u m) else pure (none, w)
  | c, w => hedging D d c w

/-- The call is neither a start nor a list of salts. -/
def Late : Wire W ⊕ G.Look → Prop
  | .inl (.start ..) | .inl (.name ..) => False
  | _ => True

theorem hedging_late {c} (h : Late c) (w : St D) : hedging D d (.inl c) w =
    (fun r => (r.1.1, w.1, r.1.2, r.2)) <$> (core D d c w.2.1 w.2.2).via (route D d) := by
  have e : route D d = fun
      | .inl (.link x) => sample (W.κ.encaps (D.gen (d x.host)).1)
      | .inl (.open j c) => pure (W.κ.decaps (D.gen (d j)).2 c)
      | .inr z => .ask (.inl z) .ret := by
    funext q; rcases q with (_ | _) | _ <;> rfl
  rw [e]
  rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact h.elim | rfl
theorem hedging_start (m i τ) (w : St D) : hedging D d (.inl (.inl (.start m i τ))) w =
    if Acts w.2.2 (.inl (.start m i τ)) then sample (unif D.Fresh) >>= begin D m i τ w else pure (none, w) := by
  simp only [hedging, Acts]
  split <;> rename_i e
  · simp only [e, true_and]; rfl
  · exact (if_neg fun k => e k.1).symm

/-- The key under which `i` encapsulates to `l`. -/
def toward (τ : G.Terms) (l : G.H) : W.κ.EK := if l ∈ G.corrupt then W.ek τ l else (D.gen (d l)).1
theorem steps_name {s : G.State G.K} {m salts i τ} (e : s m = .salted i τ (salts i)) : steps (.name m salts) s =
    pure (some ⟨i, τ, G.hashName (naming τ salts)⟩, update s m (.named i (naming τ salts))) := by
  simp only [steps, e, if_true]; rfl
theorem steps_idle {s : G.State G.K} {m salts} (e : ¬ Acts s (.inl (.name m salts))) : steps (.name m salts) s = pure (none, s) :=
  honest_idle e
theorem hedging_idle {m salts} {w : St D} (e : ¬ Acts w.2.2 (.inl (.name m salts))) :
    hedging D d (.inl (.inl (.name m salts))) w = pure (none, w) := by
  simp only [hedging, steps_idle e, via_pure, pure_bind]
theorem hedging_name {m salts i τ s} {w : St D} (e : w.2.2 m = .salted i τ (salts i)) (f : w.1 m = some s) :
    hedging D d (.inl (.inl (.name m salts))) w =
      (fun out : G.H → Option (W.κ.CT × Key) => (some (⟨i, τ, G.hashName (naming τ salts)⟩, fun l => (out l).map Prod.fst),
        update w.1 m none, update w.2.1 m (some (⟨i, τ, G.hashName (naming τ salts)⟩, fun l => (out l).map Prod.snd)),
        update w.2.2 m (.named i (naming τ salts)))) <$>
      eachOf fun l => if l ∈ (G.holders τ).erase i then
        .ask (.inr (.inr (d i, s, G.hashName (naming τ salts), i, l))) fun c => pure (some (D.enc (toward D d τ l) c)) else pure none := by
  simp only [hedging, steps_name e, via_pure, pure_bind, f]; rfl

/-! ## Runs do not go back -/

/-- No run has become unused or newly salted. -/
def Back (s s' : G.State G.K) : Prop := ∀ m, (s' m = .unused → s m = .unused) ∧ ∀ i τ a, s' m = .salted i τ a → s m = .salted i τ a
/-- The call starts a run. -/
def isStart : G.Call G.K ⊕ Outer W → Bool
  | .inl (.inl (.start ..)) => true
  | _ => false

theorem back_update {s : G.State G.K} {m r} (a : r ≠ .unused) (b : ∀ i τ x, r ≠ .salted i τ x) : Back s (update s m r) := fun n => by
  by_cases c : n = m
  · subst c; rw [update_self]; exact ⟨fun e => absurd e a, fun _ _ _ e => absurd e (b _ _ _)⟩
  · rw [update_of_ne c]; exact ⟨id, fun _ _ _ => id⟩
theorem serve_back {p : Prog (G.Call G.K ⊕ Outer W) (Two Call.Ans Outer.Ans) α} (h : p.Calls isStart 0) {s₀ s : G.State G.K}
    (i : Back s₀ s) : Leaves (fun r => Back s₀ r.2) (p.serve underBytes s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b (h b) i
  | ask c k ih =>
    have n : isStart c = false := by simpa using h.1
    have h2 (r) : (k r).Calls isStart 0 := by simpa using h.2 r
    rcases c with c | c
    · rcases Net.honest_fixed (Q := Outer W) (R := Outer.Ans) (fun y => W.F y.1 y.2.label) s c with ⟨_, _, _, rfl, -⟩ | ⟨a, s', _, mv, e⟩
      · cases n
      simp only [Prog.serve, underBytes, e]
      refine ih a (h2 a) fun m => ?_
      have b : Back s s' := by
        cases mv with
        | idle | result | read => exact fun _ => ⟨id, fun _ _ _ => id⟩
        | start => cases n
        | name | deal | echo => exact back_update nofun fun _ _ _ => nofun
        | finish => exact back_update (by split_ifs <;> nofun) fun _ _ _ => by split_ifs <;> nofun
      exact ⟨fun e => (i m).1 ((b m).1 e), fun _ _ _ e => (i m).2 _ _ _ ((b m).2 _ _ _ e)⟩
    · exact fun r => ih r (h2 r) i
theorem core_back {c} (h : Late c) (t s) : Leaves (fun r => Back s r.2) (core D d c t s) := by
  refine serve_back ?_ fun _ => ⟨id, fun _ _ _ => id⟩
  rcases c with (_ | _ | _ | _ | ⟨m, cts⟩ | _ | _) | _
  case inl.deal =>
    simp only [layer]
    split
    · trivial
    · refine Calls.bind (a := 0) (b := 0) (Net.calls_eachOf fun l => ?_) fun _ => ⟨le_rfl, fun _ => trivial⟩
      split
      · trivial
      · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  all_goals first | exact h.elim | trivial | exact ⟨le_rfl, fun _ => trivial⟩

theorem late_or (c : Wire W ⊕ G.Look) : Late c ∨ (∃ m i τ, c = .inl (.start m i τ)) ∨ ∃ m x, c = .inl (.name m x) := by
  rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp [Late]
theorem ahead_late {c} (h : Late c) (u w) : ahead D d u (.inl c) w = hedging D d (.inl c) w := by
  rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact h.elim | rfl

theorem ahead_used (u) (c : Cl D) (w : St D) {m} (h : w.2.2 m ≠ .unused) : Leaves (fun r => r.2.2.2 m ≠ .unused) (ahead D d u c w) := by
  have up {n r} (a : r ≠ .unused) : update w.2.2 n r m ≠ .unused := by
    by_cases c : m = n
    · subst c; rwa [update_self]
    · rwa [update_of_ne c]
  rcases c with c | z
  · rcases late_or c with l | ⟨n, i, τ, rfl⟩ | ⟨n, x, rfl⟩
    · rw [ahead_late D d l, hedging_late D d l]
      exact Marking.leaves_bind (leaves_via (core_back D d l _ _) _) fun r k e => h ((k m).1 e)
    · simp only [ahead]
      split_ifs
      exacts [fun _ => up nofun, h]
    · show Leaves _ (hedging D d _ w)
      by_cases a : Acts w.2.2 (.inl (.name n x))
      · obtain ⟨i, τ, e⟩ := a
        cases f : w.1 n with
        | none => simp only [hedging, steps_name e, via_pure, pure_bind, f]; exact h
        | some s =>
          rw [hedging_name D d e f]
          refine Marking.leaves_bind (P := fun _ => True) (Marking.leaves_bind (P := fun _ => True) ?_ fun _ _ => trivial)
            fun _ _ => up nofun
          generalize (each _ _ : Prog (G.Pairing Key ⊕ Derive D) (Both D) _) = q
          induction q with
          | ret => trivial
          | draw _ _ ih | ask _ _ ih => exact ih
      · rw [hedging_idle D d a]; exact h
  · exact fun _ => h

/-- The fresh bytes may be drawn at the start. -/
theorem hedging_ahead (A : Caller D α) (s) (φ) : mean (lawWith (under (ro (both D)) (hedging D d)) A s) φ =
    mean (unif (G.Id → D.Fresh)) fun u => mean (lawWith (under (ro (both D)) (ahead D d u)) A s) φ := by
  refine drawn_ahead (Used := fun s m => s.1.2.2 m ≠ .unused) (fun u c s m h r hr => ?_) (fun c s => ?_) A s φ
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (ahead_used D d u c s.1 h) _ x hx
  rcases c with c | z
  swap
  · exact .inl fun _ => rfl
  rcases late_or c with l | ⟨m, i, τ, rfl⟩ | ⟨n, x, rfl⟩
  · exact .inl fun u => by simp only [under, ahead_late D d l]
  · by_cases a : Acts s.1.2.2 (.inl (.start m i τ))
    · refine .inr ⟨m, fun v => (lawWith (ro (both D)) (begin D m i τ s.1 v) s.2).map fun r => (r.1.1, r.1.2, r.2), not_not.2 a.1, ?_,
        fun u => by simp only [under, ahead, if_pos a], fun v r hr => ?_⟩
      · simp only [under, hedging_start, if_pos a, lawWith_sample_seq, PMF.map_bind]
      · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact lawWith_leaves (P := fun r : _ × St D => r.2.2.2 m ≠ .unused) (p := begin D m i τ s.1 v)
          (fun _ => by dsimp only [Leaves, pure]; rw [update_self]; nofun) _ x hx
    · exact .inl fun u => by simp only [under, ahead, hedging_start, if_neg a]
  · exact .inl fun _ => rfl

end SeedEngine.Setup.Proof.Hedge
