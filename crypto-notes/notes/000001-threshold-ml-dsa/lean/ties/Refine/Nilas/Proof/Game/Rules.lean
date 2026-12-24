import Refine.Nilas.Statement.GameRows
import Refine.Nilas.Proof.Game.Top
import Common.Hops.Main
import Common.Tools.Prog
import Quantum.Proof.BaseServe
/-! # The rules on oracles pass through the reduction, and a quantum adversary stays one -/
noncomputable section
namespace Refine.Nilas.Code
open Common
variable {Y : Setting}

section Up
variable {Q α : Type} {R : Q → Type}
/-- A program, as code of a layer with no private oracle. -/
def up (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun x => call (Sum.inl x)
theorem keeps_up (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Q R α) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem calls_up {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : Law.Calls (onBelow o) (up p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Up

abbrev Input (Y : Setting) := (Rho × Mat) × List Y.I.PK
/-- The relay, on notes that also keep the input. -/
def noting (x : Move Y) (s : Notes × Input Y) : Below Y (x.Reply × Notes × Input Y) := (fun v => (v.1, v.2, s.2)) <$> relay x s.1
theorem serve_noting {α : Type} (p : Prog (Move Y) Move.Reply α) (t : Notes) (i : Input Y) :
    p.serve noting (t, i) = (fun r => (r.1, r.2, i)) <$> p.serve relay t := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    show Prog.bind (Prog.bind _ _) _ = Prog.bind (Prog.bind _ _) _
    rw [bind_bind, bind_bind]
    exact congrArg _ (funext fun v => ih v.1 v.2)
/-- The reduction as a layer. -/
def layer (mat : Rho × Mat → Rho → Mat) :
    Layer (Input Y) (Move.Reply (Y := Y)) Output (Input Y) (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) :=
  ⟨Notes × Input Y, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ⟨[], fun _ => none, 0, []⟩, i),
    fun x s => up (noting x s), fun o s => pure (o.read (mat s.2.1))⟩
theorem serve_up {α : Type} (p : Prog (Move Y) Move.Reply α) (s : Notes × Input Y) :
    p.serve (fun x s => up (noting x s)) s = up (p.serve noting s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    show Prog.bind _ _ = Prog.via _ (Prog.bind _ _)
    rw [via_bind]; exact congrArg _ (funext fun v => ih v.1 v.2)
theorem run_layer (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) : (layer mat).run A = toModel mat A := by
  funext i
  have e : (layer mat).run A i = aside (fun _ => .pure ()) (up (toModel mat A i)) := by
    show aside _ (Prog.bind (Prog.serve (fun x s => up (noting x s)) (A i) _) _) = aside _ (Prog.via _ (Prog.bind _ _))
    rw [serve_up, serve_noting, via_bind]
    show aside _ (Prog.bind (Prog.via _ (Prog.bind _ _)) _) = _
    rw [via_bind]; exact congrArg _ (bind_bind ..)
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _

theorem relay_oracle (x : Move Y) (t : Notes) : Law.Calls Nilas.Move.isOracle (relay x t) (x.isOracle).toNat := by
  simpa using (relay_calls _ Nilas.Move.isOracle (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) x t).law
theorem noting_oracle (x : Move Y) (s) : Law.Calls Nilas.Move.isOracle (noting x s) (x.isOracle).toNat :=
  Law.calls_bind.2 (Law.spends_of_calls (relay_oracle x s.1) le_rfl fun _ _ _ => trivial)

theorem bounds_toModel (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) (v : Rules) (h : v.Bounds Move.isOracle A) :
    v.Bounds Nilas.Move.isOracle (toModel mat A) := by
  rw [← run_layer]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer mat) Move.isOracle Nilas.Move.isOracle id (fun x s hx => ?_)
    ⟨(⟨[], fun _ => none, 0, []⟩, (0, 0), [])⟩ A v 0 (fun i => ?_) h
  · cases x <;> cases hx
    next z => exact ⟨.ask (.inl (.point z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show (layer mat).Mine _ _ (A i) (⟨[], fun _ => none, 0, []⟩, i) 0
    generalize ((⟨[], fun _ => none, 0, []⟩, i) : (layer mat).σ) = s
    induction A i generalizing s with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b s
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r s
      · have c := calls_up (noting_oracle x s)
        rw [Bool.not_eq_true] at hx
        rw [hx] at c
        exact Law.spends_of_calls (k := 0) c le_rfl fun r m _ => Hop.Pass.mine_mono (ih r.1 r.2) (Nat.zero_le m)

theorem moves_toModel (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) {qS U w : ℕ} (h : Moves A qS U w) :
    Nilas.Moves Y.P Y.I (toModel mat A) qS U w := fun i => by
  obtain ⟨h2, h3, h4⟩ := h i
  refine ⟨?_, ?_, leaves_serve _ _ (fun r l => by simpa [Output.read] using l) _ h4 _⟩
  · simpa [toModel] using (Prog.Calls.serve (relay_calls _ (fun x => !x.isOracle) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl)) h2 _).map
  · simpa [toModel] using (Prog.Calls.serve (relay_calls _ Nilas.Move.isOffer (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; rfl)) h3 _).map

theorem secureRules_of (hc : Carried) (hb : Nilas.BoundRules) (hr : ShortLived.RowsFit) : SecureRules :=
  fun Y C n qS U w qI A v ok hI hA hv =>
    (hc Y C n A ok).2.1.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (hb Y.P Y.I _ _ _ n qS U w qI _ v
      (hr Y.row (List.mem_of_find?_eq_some ok) Y.row.cap).1 hI (moves_toModel _ A hA) (bounds_toModel _ A v hv))) _)

theorem relay_pointwise : Law.Pointwise Move.isOracle Nilas.Move.isOracle 1 (relay (Y := Y)) := fun x t hx => by
  cases x <;> cases hx
  next z => exact ⟨ask (.point z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
theorem caps_relay {S : Quantum.Regs} {α β : Type} (fin : α → β) {t : Quantum.Tree S (Move Y) Move.Reply α} {q d h : ℕ}
    (ht : t.Caps Move.isOracle (Law.Plain Move.isOracle · 1) q d h) (s : Notes) :
    (t.serve relay (fun a _ => pure (fin a)) s).Caps Nilas.Move.isOracle (Law.Plain Nilas.Move.isOracle · 1) q d h := by
  induction t generalizing s q d h with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    exact Quantum.caps_after.2 (Law.spends_of_calls (relay_oracle x s) ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨ht.1, fun o => ih o (ht.2 o) s⟩
  | layer l f k ih => exact ⟨fun x => Quantum.plain_served relay_pointwise (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩

theorem staysQuantum : StaysQuantum := fun Y => ⟨fun X O x s hx => by
    cases x <;> cases hx
    next z => exact ⟨call z, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩,
  fun mat A q d h c => ⟨⟨c.1, fun i => caps_relay _ (c.2 i) _⟩, fun i =>
    Quantum.shadow_serve (fun o _ => pure (Output.read (mat i.1) o)) (c.2 i)
      (fun _ u => Quantum.stays_plain relay_pointwise u) _ _⟩⟩
end Refine.Nilas.Code
