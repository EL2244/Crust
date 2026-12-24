import Ml87.ShortLived.Statement.Quantum
import Ml87.Common.Hops.Proof.Reduction
import Ml87.Common.Hops.Proof.Basic
import Ml87.Common.Tools.Calls
import Ml87.Common.Tools.Prog
import Quantum.Proof.BuiltSame
-- A copy of `ShortLived.Proof.QuantumLayer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The reductions of the one-signer bound as layers, and their shape as quantum programs -/
noncomputable section
namespace ShortLived.Layers
open Common Common.Hop Quantum Classical Function

/-! ## General rules -/
section General
variable {Q Q' Z α β σ κ ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem serve_under (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (up (h x s) : Prog (Q' ⊕ Z) (Two R' V) _)) s = up (p.serve h s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (up_bind ..).symm
/-- A host may carry a constant in its state. -/
theorem serve_const (h : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (c : κ) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (u : κ × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (c, s) =
      (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun x => ih x s)
  | ask x k ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem calls_up {a : Q → Bool} {b : Z → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls a p n) :
    Law.Calls (Sum.elim a b) (up p : Prog (Q ⊕ Z) (Two R V) α) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_up {E : α → Prop} {p : Prog Q R α} (h : Leaves E p) : Leaves E (up p : Prog (Q ⊕ Z) (Two R V) α) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_fmap {E : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => E (f a)) p) : Leaves E (f <$> p) :=
  leaves_bind (p := p) h fun _ e => e
/-- A map that fixes each result fixes the program. -/
theorem map_fixed {f : α → α} {p : Prog Q R α} (h : Leaves (fun a => f a = a) p) : f <$> p = p := by
  induction p with
  | ret a => exact congrArg Prog.ret h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem leaves_weaken {E E' : α → Prop} {p : Prog Q R α} (h : Leaves E p) (i : ∀ a, E a → E' a) : Leaves E' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem calls_list {o : Q → Bool} {l : List ι} {f : ι → Prog Q R α} {c : ℕ} (h : ∀ i, (f i).Calls o c) :
    (l.mapM f).Calls o (l.length * c) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Prog.Calls.bind_le (h i) (fun _ => Prog.Calls.bind (b := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
/-- A write adds at most one point to a table. -/
theorem encard_update {X Y : Type} [DecidableEq X] (t : X → Option Y) (x : X) (v : Option Y) :
    {y | update t x v y ≠ none}.encard ≤ {y | t y ≠ none}.encard + 1 := by
  refine (Set.encard_le_encard (t := insert x {y | t y ≠ none}) fun y hy => ?_).trans (Set.encard_insert_le _ _)
  by_cases e : y = x
  · exact Or.inl e
  · exact Or.inr (by simpa [update_of_ne e] using hy)
end General

/-! ## The simulated signer as a layer -/
variable (S : Signer) {I' α' : Type} (arg : I' → Rho × Mat) (fix : I' → Prg Fixed) (fin : I' → Bytes × List Sig → Sim → Prg α')
/-- The first step fixes the values, the host is the simulated signer, and the last step reads its state. -/
def simLayer : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) I' (fun _ : Bytes => Out) α' where
  σ := (I' × Fixed) × Sim
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := up ((fun p => (arg i, (i, p), Sim.empty)) <$> fix i)
  host x s := up ((fun r => (r.1, s.1, r.2)) <$> simStep S (arg s.1.1) s.1.2 x s.2)
  last out s := up (fin s.1.1 out s.2)
theorem simLayer_run (𝒜 : Adversary S) (i : I') : (simLayer S arg fix fin).run 𝒜 i =
    fix i >>= fun p => (𝒜 (arg i)).serve (simStep S (arg i) p) .empty >>= fun r => fin i r.1 r.2 := by
  refine (aside_up_bind ..).trans ((Law.map_bind ..).trans (congrArg _ (funext fun p => ?_)))
  have e := serve_under (Z := Empty) (V := Nothing)
    (fun x (s : (I' × Fixed) × Sim) => (fun r => (r.1, s.1, r.2)) <$> simStep S (arg s.1.1) s.1.2 x s.2) (𝒜 (arg i)) ((i, p), .empty)
  rw [serve_const (fun (c : I' × Fixed) x s => simStep S (arg c.1) c.2 x s)] at e
  refine (congrArg (fun u => aside _ (Prog.bind u _)) e).trans ((aside_up_bind ..).trans ((Law.map_bind ..).trans ?_))
  exact congrArg _ (funext fun r => aside_up ..)
/-- The answer to a call of `H`, from the table alone. -/
def reading (t : Bytes → Option Out) : (x : Move S.X S.Off) → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) x.Reply
  | .hash y => up (look t y)
  | .key .. => pure none
  | .open .. => pure none
  | .answer _ => pure none
theorem reads {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) :
    (simLayer S arg fix fin).Reads Move.isHash (fun _ => true) (·.2.table) (reading S) c where
  host s x hx := by
    cases x with
    | hash y => exact (congrArg up (Functor.map_map ..)).trans (up_map ..)
    | _ => cases hx
  weigh t x k hx := by
    cases x with
    | hash y =>
      show Weigh _ _ (up (look t y)) _
      unfold look
      cases t y with
      | none => exact ⟨rfl, hc k, fun _ => trivial⟩
      | some v => trivial
    | _ => cases hx
theorem coded (j : ℕ) : Coded Move.isHash (fun _ => true) (reading S) j := fun G _ code =>
  ⟨fun e => e.elim, fun _ e => e.elim, fun t x hx => by
    cases x with
    | hash y =>
      show (∃ z m, _ ∧ up (look t y) = _ ∧ _) ∨ Ends _ _ (_ <$> up (look t y)) _
      unfold look
      cases t y with
      | none => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
      | some v => exact .inr trivial
    | _ => cases hx⟩
/-- The table has no more points than there are opened slots. -/
def Small (st : Sim) : Prop := {x | st.table x ≠ none}.encard ≤ ((Finset.range S.cap).filter fun k => st.sessions k ≠ none).card
theorem calls_look (t : Bytes → Option Out) (y : Bytes) : (look t y).Calls (fun _ => true) 1 := by
  unfold look; cases t y with
  | none => exact Prog.Calls.call_one y
  | some v => trivial
theorem step_calls (a p) (x : Move S.X S.Off) (st : Sim) : (simStep S a p x st).Calls (fun _ => true) 2 := by
  cases x with
  | hash y => exact Prog.Calls.map ((calls_look _ y).mono one_le_two)
  | key r o => trivial
  | answer k => trivial
  | «open» k msg g o =>
    simp only [simStep]
    split
    · exact Prog.Calls.ite (Prog.Calls.bind (b := 0) (Prog.Calls.digest (k := 1) (calls_look _) _ _) fun _ => trivial) trivial
    · trivial
theorem step_small (a p) (x : Move S.X S.Off) {st : Sim} (h : Small S st) : Leaves (fun r => Small S r.2) (simStep S a p x st) := by
  cases x with
  | hash y => exact leaves_map _ fun _ => h
  | key r o => show Small S _; split <;> exact h
  | answer k => show Small S _; split <;> [split; skip] <;> exact h
  | «open» k msg g o =>
    simp only [simStep]
    split
    · rename_i t _ hs
      split
      · rename_i hk
        refine leaves_bind (leaves_true _) fun mu _ => (encard_update _ _ _).trans ((add_le_add_left h 1).trans (le_of_eq ?_))
        rw [← Nat.cast_succ, Nat.cast_inj, Nat.succ_eq_add_one, ← Finset.card_insert_of_notMem (a := k) (by simp [hs])]
        congr 1
        ext i
        by_cases e : i = k <;> simp [e, hk, update_apply]
      · exact h
    · exact h
theorem shaped {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) {n j : ℕ} (hj : 1 ≤ j) (adds : Prop) (h2 : 2 ≤ n)
    (hf : ∀ i, (fix i).Calls (fun _ => true) n) (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) n) :
    Shaped (simLayer S arg fix fin) Move.isHash (fun _ => true) (·.2.table) (fun t => {x | t x ≠ none}.encard ≤ S.cap) c n j adds :=
  ⟨reading S, fun s => Small S s.2, reads S arg fix fin hc,
    ⟨fun i => spends_of (P := fun y : _ × (I' × Fixed) × Sim => Small S y.2.2) (calls_up (hf i).map.law) (leaves_up (leaves_map _ fun _ => by simp [Small, Sim.empty])),
      fun x s _ hs => spends_of (P := fun y : _ × (I' × Fixed) × Sim => Small S y.2.2) (calls_up ((step_calls S _ _ x s.2).mono h2).map.law)
        (leaves_up (leaves_fmap (step_small S _ _ x hs))),
      fun out s _ => calls_up (hl _ out s.2).law⟩,
    fun s hs => hs.trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp))), fun _ => added_of hj (coded S j)⟩
theorem small_hash {X Off : Type} : Hop.Small (Move.isHash (X := X) (Off := Off)) Move.Reply :=
  small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun x hx => by
    cases x with
    | hash y => exact List.mem_singleton_self _
    | _ => cases hx
theorem forwards : Forwards (simLayer S arg fix fin) Move.isHash fun _ => true := fun x s hx => by
  cases x with
  | hash y =>
    rw [(reads S arg fix fin (c := id) fun _ => le_rfl).host s _ hx]
    show (∃ r, _ <$> up (look s.2.table y) = _) ∨ ∃ z e, _ ∧ _ <$> up (look s.2.table y) = _
    unfold look
    cases s.2.table y with
    | none => exact .inr ⟨.inl y, rfl, rfl, rfl⟩
    | some v => exact .inl ⟨v, rfl⟩
  | _ => cases hx
theorem up_look {Z : Type} {V : Z → Type} (t : Bytes → Option Out) (y : Bytes) :
    (up (look t y) : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Out) = lookBelow t y := by
  unfold look lookBelow; cases t y <;> rfl
theorem solves [Nonempty α'] {F : Adversary S → I' → Prg α'} {n : ℕ} (h2 : 2 ≤ n) (hF : ∀ 𝒜, F 𝒜 = (simLayer S arg fix fin).run 𝒜)
    (hf : ∀ i, (fix i).Calls (fun _ => true) n) (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) n) : Solves F S.cap n :=
  let ⟨ans, r⟩ := (shaped S arg fix fin (c := id) (fun _ => le_rfl) le_rfl False h2 hf hl).reduction hF rfl
    ⟨fun e => e.elim, fun e => e.elim⟩ small_hash (small_const _) (.inr (.inr ⟨forwards S arg fix fin, le_rfl⟩))
  ⟨simLayer S arg fix fin, (·.2.table), ans, fun y s =>
    ((reads S arg fix fin (c := id) fun _ => le_rfl).host s (.hash y) rfl).trans (congrArg _ (up_look _ y)), r⟩

/-! ## The two reductions -/
variable {S} (W : Widths) (w : ℕ)
theorem calls_ahead : (ahead S).Calls (fun _ => true) S.cap :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => (Prog.Calls.call_one _).map)
    (fun _ => trivial) (by omega)
theorem calls_wins (t : Bytes → Option Out) (a out k ss) :
    (winsWith S (look t) a out k ss).Calls (fun _ => true) (7 * out.2.length + 2) := by
  cases k with
  | none => trivial
  | some k =>
    exact Prog.Calls.bind_le (calls_list fun s => Prog.Calls.accepts (k := 1) (calls_look t) 75 _ out.1 s) (fun _ =>
      Prog.Calls.bind (calls_list (c := 3 * 1) fun s => (Prog.Calls.recompute (calls_look t) _ out.1 s).map) fun _ =>
        Prog.Calls.bind (b := 0) (Prog.Calls.digest (k := 1) (calls_look t) _ out.1) fun _ => trivial) (by omega)
/-- What `toKey` fixes before it runs the adversary. -/
def keyFix (i : (Rho × Mat) × Vec 8 Fq) : Prg Fixed := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (ν, hs) ← sample (copied W S.B fun k : Fin S.cap => cs' k)
  let t := i.2 + image i.1.2 ν
  pure ⟨fun o => (t + o, t), outs, cs, cs', fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩
/-- The last step of `toKey`, on the first `w` signatures. -/
def keyEnd (i : (Rho × Mat) × Vec 8 Fq) (out : Bytes × List Sig) (st : Sim) : Prg Prop :=
  winsWith S (look st.table) i.1 (out.1, out.2.take w) (st.t.map (·.1)) st.sessions
/-- What `toSis` fixes before it runs the adversary. -/
def sisFix (i : (Rho × Mat) × Vec 8 Fq) : Prg Fixed := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  let h k := if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0
  pure ⟨fun o => (i.2, i.2 - o), outs, cs, cs', h⟩
/-- The last step of `toSis`, on the first `w` signatures. -/
def sisEnd (i : (Rho × Mat) × Vec 8 Fq) (out : Bytes × List Sig) (st : Sim) : Prg World.Target := do
  let found ← (out.2.take w).mapM fun sg => do
    let x ← recompute (look st.table) (PK.of i.1 i.2) out.1 sg; pure (x.1, x.2.1, sg.z)
  pure ((found.find? fun x => st.table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0))
theorem serve_cut {σ β : Type} (h : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)) (𝒜 : Adversary S) (a s)
    (f : (Bytes × List Sig) × σ → Prg β) :
    (cut w 𝒜 a).serve h s >>= f = (𝒜 a).serve h s >>= fun r => f ((r.1.1, r.1.2.take w), r.2) :=
  (congrArg (Prog.bind · f) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
theorem toKey_eq (𝒜 : Adversary S) : (fun i : (Rho × Mat) × Vec 8 Fq => toKey W (cut w 𝒜) i.1 i.2) =
    (simLayer S Prod.fst (keyFix (S := S) W) (keyEnd (S := S) w)).run 𝒜 := funext fun i => by
  rw [simLayer_run]
  refine Eq.trans ?_ (Law.bind_assoc ..).symm
  exact congrArg (Prog.bind (ahead S)) (funext fun x => congrArg (Prog.draw _) (funext fun y => serve_cut w _ 𝒜 _ _ _))
theorem toSis_eq (𝒜 : Adversary S) : (fun i : (Rho × Mat) × Vec 8 Fq => toSis W (cut w 𝒜) i.1 i.2) =
    (simLayer S Prod.fst (sisFix (S := S) W) (sisEnd w)).run 𝒜 := funext fun i => by
  rw [simLayer_run]
  refine Eq.trans ?_ (Law.bind_assoc ..).symm
  exact congrArg (Prog.bind (ahead S)) (funext fun x => congrArg (Prog.draw _) (funext fun y =>
    congrArg (Prog.draw _) (funext fun z => serve_cut w _ 𝒜 _ _ _)))
theorem calls_keyFix (i) : (keyFix (S := S) W i).Calls (fun _ => true) S.cap :=
  Prog.Calls.bind (b := 0) calls_ahead fun _ _ => trivial
theorem calls_sisFix (i) : (sisFix (S := S) W i).Calls (fun _ => true) S.cap :=
  Prog.Calls.bind (b := 0) calls_ahead fun _ _ _ => trivial
theorem calls_keyEnd (i out st) : (keyEnd (S := S) w i out st).Calls (fun _ => true) (7 * w + 2) :=
  (calls_wins ..).mono (by have := List.length_take_le w out.2; simp only; omega)
theorem calls_sisEnd (i out st) : (sisEnd w i out st).Calls (fun _ => true) (3 * w) :=
  Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
    Prog.Calls.bind (b := 0) (Prog.Calls.recompute (calls_look _) _ out.1 s) fun _ => trivial) (fun _ => trivial)
    (by have := List.length_take_le w out.2; omega)
theorem cut_eq (𝒜 : Adversary S) (h : ∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) : cut w 𝒜 = 𝒜 :=
  funext fun a => map_fixed (leaves_weaken (h a) fun r hr => by rw [List.take_of_length_le hr])
theorem pointwise (a) : Law.Pointwise Move.isHash (fun _ => true) 1 (step S a) := fun x s hx => by
  cases x with
  | hash y => exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem solvers : Solvers := fun S W w =>
  ⟨pointwise, cut_eq w,
  solves S _ _ _ (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by omega)) fun i out st =>
    (calls_keyEnd w i out st).mono (by omega),
  solves S _ _ _ (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by omega)) fun i out st =>
    (calls_sisEnd w i out st).mono (by omega)⟩
end ShortLived.Layers
