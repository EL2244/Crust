import MoulinHelped.Strong.Algorithms.Statement
import MoulinHelped.Strong.Proof.Algorithm
import MoulinHelped.Algorithms.Main
import MoulinHelped.Algorithms.Fronts.Main
/-! # The shapes of the solvers of strong unforgeability on bytes -/
noncomputable section
namespace MoulinHelped.Strong.OnBytes
open Common Common.Hop Moulin.Proof MoulinHelped.UniformRelay MoulinHelped.UniformRelay.Approved MoulinHelped.Algorithms MoulinHelped.ManyKeys MoulinHelped.Linking
open MoulinMajority.Strong (Many outnumber oneKey keyFree twinSolver run_forging run_twinning Pace pace_sparse pace_twin)
variable {G : Setup} {α β γ Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} {k : Kit G}

theorem reducer_host (α β : Type) : (UniformRelay.reducer k α).host = (UniformRelay.reducer k β).host := by
  have a {Z₀ : Type} (V₀ : Z₀ → Type) : (UniformRelay.relay k α).inner V₀ = (UniformRelay.relay k β).inner V₀ := by
    funext y s; rcases y with x | z <;> rfl
  have b : ((vault (G := G) true (Party G → Bytes) α).comp (UniformRelay.relay k α)).host =
      ((vault (G := G) true (Party G → Bytes) β).comp (UniformRelay.relay k β)).host :=
    congrArg (Law.nest (vault (G := G) true (Party G → Bytes) α).host) (a _)
  refine congrArg (Law.nest (wire k α).host) ?_
  funext y s; rcases y with x | z
  · dsimp only [Layer.inner]; rw [b]; rfl
  · rfl
theorem leads_any (hk : k.Ok) (α : Type) : ShapedAbove (UniformRelay.reducer k α) ByteMove.isOra Move.isOra
    (fun s => (ByteMove.storeData s.2.2.1, s.2.2.2)) (fun _ => True) (fun n => 2 * max n 1) (2 ^ 40) (2 ^ 30) 1 False := by
  obtain ⟨ans, Inv, r, a, b, c, _⟩ := leads_twin k hk 1
  have e := reducer_host (k := k) α Win
  exact ⟨ans, Inv, ⟨fun s x hx => (congrFun (congrFun e x) s).trans (r.host s x hx), r.weigh⟩,
    ⟨a.first, fun x s hx i => by rw [e]; exact a.host x s hx i, fun _ _ _ => trivial⟩,
    ⟨b.first, fun x s hx i => by rw [e]; exact b.host x s hx i, fun _ _ _ => trivial⟩, c, False.elim⟩
theorem behind_of (hk : k.Ok) {L : Layer Unit (Move.Reply (G := G)) (ℕ × Many) I' (fun _ : Bytes => Out) β} {F} {data : L.σ → T}
    {fits c w e} (run : ∀ A, F A = L.run A) (m : Pace L Move.isOra data fits c w e) (one : c 1 = 1) (l : w ≤ 2 ^ 20 - 2 ^ 11)
    (u : Flat L.ν ∧ ∀ z, L.V z ∈ MoulinMajority.KeyOnly.kinds) : Behind k L F data fits e := by
  obtain ⟨ans, J, r, g, f⟩ := m.under (leads_any hk _) one
  have num (N : ℕ) : 2 ^ 40 + (2 ^ 30 + 1) * w + (2 ^ 40 + (2 ^ 30 + 1) * w) * N + (2 ^ 40 + (2 ^ 30 + 1) * w + e) ≤ 2 ^ 50 * (N + 2) + e := by
    have a : 2 ^ 40 + (2 ^ 30 + 1) * w ≤ 2 ^ 50 := by omega
    have b := Nat.mul_le_mul_right N a
    omega
  have x := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2) ans kinds _ (fun N => 2 ^ 50 * (N + 2) + e) 4 r
    ((Hop.pacedCounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun N => num N).1 _ _ _ g f)
    (kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩)
    (Hop.small_of_kinds _ (Approved.claims.1 G).1 (UniformRelay.claims.2.1 G k hk).1.2) (Hop.small_const Out) (.inl (by simp [one]))
  simp only [one, max_self, Nat.mul_one] at x
  refine ⟨fun A i => ?_, ans, x⟩
  rw [tools.composes, run]; exact same_run L (same_reduced UniformRelay.claims.1 A) i
theorem bind_leaves {p : Prog Q R β} {P : β → Prop} {f g : β → Prog Q R γ} (h : Leaves P p) (e : ∀ a, P a → f a = g a) :
    p.bind f = p.bind g := by
  induction p with
  | ret a => exact e a h
  | draw q c ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x c ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem leaves_then {p : Prog Q R β} {P : γ → Prop} {f : β → Prog Q R γ} (h : ∀ a, Leaves P (f a)) : Leaves P (p.bind f) := by
  induction p with
  | ret a => exact h a
  | draw q c ih => exact ih
  | ask x c ih => exact ih
theorem leaves_served {σ : Type} {p : Prog Q R β} {P : β → Prop} (h : Leaves P p) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Leaves (P ·.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b) s
  | ask x c ih => exact leaves_then fun r => ih r.1 (h r.1) r.2
theorem above_run {f g : α → State G → Box.X Bool} {P : α → Prop} (e : ∀ a, P a → f a = g a) (A : ByteAdversary G α)
    (h : ∀ i, Leaves P (A i)) : (above k f).run A = (above k g).run A := by
  funext i
  refine congrArg (aside _) ?_
  show Prog.bind (((A i).serve (above k f).host _)) _ = Prog.bind ((A i).serve (above k g).host _) _
  rw [above_host f g]
  refine bind_leaves (leaves_served (h i) _ _) fun r hr => ?_
  show right (right ((f r.1 r.2.2.2.2).via _)) = right (right ((g r.1 r.2.2.2.2).via _))
  rw [e _ hr]
theorem wins_calls (n : ℕ) (o) (s : State G) : Law.Calls (fun _ => true) (winsUpTo n o s) (3 + 4 * n) := by
  unfold winsUpTo wins
  cases s.stored[o.1]?
  · trivial
  have one (pk : PK) (m) (l : List Sig) : Law.Calls (fun _ => true) (l.mapM (MoulinMajority.KeyOnly.accepts hash 55 pk m)) (4 * l.length) := by
    induction l with
    | nil => trivial
    | cons σ l ih =>
      rw [List.mapM_cons]
      exact Hop.calls_le (n := 4) (m := 4 * l.length + 0) (Hop.calls_add (n := 4) (m := 0) (Hop.calls_add (n := 3) (m := 1)
        (Shared.Gauss.Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ => Hop.calls_add (m := 0) (calls_hash _) fun _ => trivial) fun _ => trivial)
        (fun _ => Hop.calls_add ih fun _ => trivial) (by simp only [List.length_cons]; omega)
  have l := List.length_take_le n o.2.2
  exact Hop.calls_le (n := 1) (m := 4 * (o.2.2.take n).length + 2) (Hop.calls_one _) (fun _ => Hop.calls_add (one ..) fun _ =>
    Hop.calls_add (n := 2) (m := 0) (Hop.calls_add (n := 1) (m := 1) (calls_hash _) fun _ => Law.calls_map.2 (calls_hash _)) fun _ => trivial) (by omega)
theorem kem_grows (hk : k.Ok) {last : α → State G → Box.X Bool} {c : ℕ} (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) c)
    {L : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool I' R' Bool} {J'} (p : L.Profile Sec.isOra (fun _ => false) fun _ => 1)
    (s : L.Steps Sec.isOra (Sum.elim (fun _ => false) fun _ => true) J' 8) :
    ∃ Inv, MoulinHelped.OnBytes.KemSolverCalls.Grows ((above k last).comp L) ByteMove.isOra (Sum.elim (fun _ => false) fun _ => true) Inv
      (8 + (2 ^ 39 + 2 ^ 30 * 8)) (2 ^ 39 + 2 ^ 30 * 8) fun _ => c + 2 ^ 30 * 8 + 8 := by
  let q : α → State G → Box.X Bool := fun _ _ => pure false
  obtain ⟨J, s1, s2⟩ := ByteMove.above_steps G k α q hk fun _ _ => trivial
  let Inv (_ : ℕ) (s : (above k last).σ) := J s
  have a : MoulinHelped.OnBytes.KemSolverCalls.Grows (above k last) ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) Inv (2 ^ 39) (2 ^ 39) fun _ => c :=
    ⟨s1.first, fun x t _ hx hs => by rw [above_host last q]; exact s1.host x t hx hs, fun a t _ _ =>
      ByteMove.calls_right_all (ByteMove.calls_right_all (ByteMove.calls_via_side Sec.isOra (hl a t.2.2.2))), fun _ _ h => h⟩
  have b : MoulinHelped.OnBytes.KemSolverCalls.Grows (above k last) ByteMove.isOra (onBelow (!Sec.isOra ·)) Inv (2 ^ 30) (2 ^ 30) fun _ => 2 ^ 30 :=
    ⟨s2.first, fun x t _ hx hs => by
      rw [above_host last q]
      exact s2.host x t hx hs,
      fun a t _ _ => Law.calls_mono (Byte.calls_right (Byte.calls_right (Count.calls_side _ _))) (Nat.zero_le _), fun _ _ h => h⟩
  have g := MoulinHelped.OnBytes.KemSolverCalls.Grows.comp p a b (.of_steps s)
  simp only [max_self, Nat.mul_one] at g
  exact ⟨_, g⟩
theorem solversNamed : SolversNamed := fun G k hk => by
  intro C w
  refine ⟨fun κ => ⟨behind_of hk (fun A => ?_) ((((pace_sparse C).under (MoulinMajority.Strong.leads_for C) rfl).under (MoulinMajority.Strong.leads_one C κ) rfl).under (leads_simulator G) rfl)
      rfl (by norm_num) (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.none_kind (MoulinMajority.KeyOnly.kinds_comp (L := oneKey C κ)
        (L' := (MoulinMajority.Strong.Ideal.keyFreeFor C).comp (MoulinMajority.Strong.Ideal.solverFor C)) MoulinMajority.KeyOnly.none_kind (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.flat_ora MoulinMajority.KeyOnly.none_kind))),
    behind_of hk (fun A => ?_) ((((pace_twin C).under (MoulinMajority.Strong.leads_free C) rfl).under (MoulinMajority.Strong.leads_one C κ) rfl).under (leads_simulator G) rfl)
      rfl (by norm_num) (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.none_kind (MoulinMajority.KeyOnly.kinds_comp (L := oneKey C κ) (L' := (keyFree C).comp (twinSolver C))
        MoulinMajority.KeyOnly.none_kind (MoulinMajority.KeyOnly.kinds_comp MoulinMajority.KeyOnly.flat_ora MoulinMajority.KeyOnly.none_kind)))⟩, fun n => ⟨fun A h => ?_, ?_, fun m h => ?_⟩⟩
  · rw [tools.composes, Strong.inner, run_forging]
  · rw [tools.composes, Strong.inner, run_twinning]
  · exact above_run (fun a (l : a.2.2.length ≤ n) => by unfold winsUpTo; rw [List.take_of_length_le l]) A h
  · obtain ⟨_, g⟩ := kem_grows hk (wins_calls n) (safeMany_profile k) (safeMany_steps k)
    have x := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kinds _ (fun N => 2 ^ 40 * (N + 2) + 4 * n) 4 (reads_kem k (winsUpTo n))
      (counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => by omega)
      (kinds_comp (kinds_comp none_kind (kinds_comp none_kind ora_kind)) (kinds_comp flat_fun none_kind))
      (Hop.small_of_kinds _ (Approved.claims.1 G).1 (UniformRelay.claims.2.1 G k hk).1.2) unmarked (.inl le_rfl)
    rw [show kemSolver k (winsUpTo n) = ((above k (winsUpTo n)).comp ((safe k false).comp (toMany k))).run from funext fun A => by
      simp only [kemSolver, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]]
    exact ⟨_, x⟩
  · obtain ⟨_, g⟩ := kem_grows hk (wins_calls n) (ByteMove.safeKem_profile k m h) (ByteMove.safe_kem_steps k m h)
    have x := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kinds _ (fun N => 2 ^ 40 * (N + 2) + 4 * n) 4 (ByteMove.reads_kem k (winsUpTo n) m h)
      (counted_of (fits := fun _ _ => True) g (fun _ _ _ => trivial) fun N => by omega)
      (key_kind m h (kinds_comp none_kind (kinds_comp none_kind ora_kind)))
      (Hop.small_of_kinds _ (Approved.claims.1 G).1 (UniformRelay.claims.2.1 G k hk).1.2) unmarked (.inl le_rfl)
    rw [show (fun A => (toKem k m h).run ((safe k false).run ((above k (winsUpTo n)).run A))) =
      ((above k (winsUpTo n)).comp ((safe k false).comp (toKem k m h))).run from funext fun A => by
        simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]]
    exact ⟨_, x⟩
end MoulinHelped.Strong.OnBytes
