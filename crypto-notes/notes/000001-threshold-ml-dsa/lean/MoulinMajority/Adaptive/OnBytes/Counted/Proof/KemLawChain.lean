import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Count
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemLawSplit
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayLawOnce
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopLaw
import MoulinMajority.Adaptive.OnBytes.Solvers.Proof.All
/-! # The chain has the distribution of the solver against ML-KEM -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Byte OnBytes.Byte OnBytes.Linking OnBytes.Linking.Count
open Common.Hop (tools calls_via)
open MoulinMajority.Counted.Programs (split_host limit_same step_same)
open MoulinMajority.Counted.Programs.Flat (comp_run step_comp pieces_limit)
open Solvers (mute All safe_calls solver_run)
open Twin (Once once_run downAfter)
open Quantum (Same)
variable {G : Setup} {α β I Q I' Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (k : Kit G) (p : Party G × Party G)

/-! ## The guard on second falls -/
theorem side_serve {α' I'' Q'' : Type} {R'' : Q'' → Type} (L : Layer I' R' α' I'' R'' α) (s) : ∀ q : Prog Z V β,
    (q.via fun y => .ask (.inr y) .ret).serve (L.inner V) s = (·, s) <$> q.via fun y => .ask (.inr (.inl y)) .ret
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun b => side_serve L s (f b)) | .ask _ f => congrArg _ (funext fun b => side_serve L s (f b))
theorem guard_serve (q : Low G α) : ∀ z s D D', Once D q → (∀ h ∈ D', h ∈ D) →
    (q.serve ((core (mute (α := α))).comp (safe k false)).host (z, s)).bind (fun _ => .ret false) =
      (q.serve ((core (mute (α := α))).comp (guard k)).host (z, s, D')).bind fun _ => .ret false := by
  induction q with
  | ret a => exact fun _ _ _ _ _ _ => rfl
  | draw q f ih => exact fun z s D D' h u => congrArg _ (funext fun b => ih b z s D D' (h b) u)
  | ask x f ih =>
    intro z s D D' h u
    refine (Law.bind_assoc ..).trans (((Law.bind_assoc ..).trans ?_).trans ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).symm)
    rcases x with x | x
    · refine (congrArg (Prog.bind · _) (side_serve (safe k false) s _)).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (side_serve (guard k) (s, D') _)).symm)
      exact (Law.bind_assoc ..).trans ((congrArg _ (funext fun r => by exact ih r.1 r.2 s D D' (h r.1) u)).trans (Law.bind_assoc ..).symm)
    obtain ⟨E, e, v⟩ : ∃ E, once k x (s, D') = (fun r => (r.1, r.2, E)) <$> s.answer k false x ∧ ∀ h ∈ E, h ∈ downAfter D x := by
      cases x
      case fall j a b => exact ⟨j :: D', if_neg fun m => h.1 _ _ _ rfl (u _ m), by simpa [downAfter] using fun h m => .inl (u h m)⟩
      all_goals exact ⟨D', rfl, u⟩
    refine (Law.bind_assoc ..).trans (Eq.trans ?_ ((Law.bind_assoc ..).trans (congrArg (Prog.bind · _) ((congrArg right e).trans (right_map ..)))).symm)
    exact (congrArg _ (funext fun r => by exact ih r.1 z r.2 _ E (h.2 r.1) v)).trans (Law.bind_assoc ..).symm
theorem guard_run {B : (Party G → Bytes) → Low G α} (h : ∀ pk, Once [] (B pk)) :
    (safe k false).run ((core mute).run B) = (guard k).run ((core mute).run B) := by
  rw [← comp_run, ← comp_run]
  exact funext fun pk => congrArg (aside _) (guard_serve k _ _ _ _ _ (h pk) nofun)

/-! ## The calls of ML-KEM -/
/-- A query that l marks costs one call, another query none, and a move w. -/
theorem calls_logged (L : Layer I R α I' R' β) (o l : Q → Bool) (c : Q' → Bool) (Inv : L.σ → Prop) (w : ℕ)
    (ora : ∀ x s, o x → Inv s → Law.Spends (onBelow c) (L.host x s) (l x).toNat fun r _ => Inv r.2) (st : L.Steps o (onBelow c) Inv w)
    {A : I → Prog Q R α} {n M : ℕ} (hn : ∀ i, Law.Calls l (A i) n) (hM : Common.Sends o A M) (i : I') : Law.Calls c (L.run A i) (n + w * (M + 2)) := by
  have all (q : Prog Q R α) : ∀ (s : L.σ) n M, Inv s → Law.Calls l q n → Law.Calls (!o ·) q M →
      Law.Calls (onBelow c) ((q.serve L.host s).bind fun r => L.last r.1 r.2) (n + w * (M + 1)) := by
    induction q with
    | ret b => exact fun s n M u _ _ => Law.calls_mono (st.last b s u) (by rw [Nat.mul_succ]; omega)
    | draw q f ih => exact fun s n M u c c' b hb => ih b s n M u (c b hb) (c' b hb)
    | ask x f ih =>
      intro s n M u ⟨c1, c2⟩ ⟨d1, d2⟩
      rw [Prog.serve, Law.bind_assoc, Law.calls_bind]
      cases hx : o x <;> simp only [hx, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at d1 d2
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' d1
        exact Hop.Pass.spends_up (st.host x s (by simp [hx]) u) (by rw [Nat.mul_succ]; omega)
          fun r m m' e l => Law.calls_mono (ih r.1 r.2 _ M e (c2 r.1) (d2 r.1)) (by rw [Nat.mul_succ w (M + 1)] at l; omega)
      · exact Hop.Pass.spends_up (ora x s hx u) (by omega) fun r m m' e l => Law.calls_mono (ih r.1 r.2 _ M e (c2 r.1) (d2 r.1)) (by omega)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Hop.Pass.spends_up (st.first i) (by rw [Nat.mul_succ]; omega)
    fun y m m' e l => Law.calls_mono (all _ _ _ _ e (hn y.1) (hM y.1)) (by rw [Nat.mul_succ w (M + 1)] at l; omega)))) _
def paired : Fun → Bool | .prf _ w _ => w = label "pair" | _ => false
def ringed : SecretCall G → ℕ | .ask f => (paired f).toNat | _ => 8
theorem ringed_le (x : SecretCall G) : ringed x ≤ 8 := by cases x <;> first | exact le_rfl | exact (Bool.toNat_le _).trans (by decide)
theorem safe_ringed (x : SecretCall G) (s) : Law.Calls (onBelow All) ((safeS k).host x s) (ringed x) := by
  have a : Law.Calls (onBelow All) (once k x s) (ringed x) := by
    cases x
    case ask f =>
      refine Law.calls_map.2 (Law.calls_map.2 ?_)
      cases f <;> simp only [Safe.ask, ringed, paired]
      · exact ⟨le_rfl, fun _ => trivial⟩
      · split <;> exact ⟨le_rfl, fun _ => trivial⟩
      · split_ifs with e <;> simp only [e] <;> exact ⟨le_rfl, fun _ => trivial⟩
    case fall => rw [once]; split_ifs; exacts [trivial, Law.calls_map.2 (calls_true (safe_calls k _ _))]
    all_goals exact Law.calls_map.2 (calls_true (safe_calls k _ _))
  rw [split_host, ← one_mul (ringed x), ← one_mul (1 * _)]
  refine calls_via (c := onBelow All) (calls_via a ?_) ?_
  · rintro (_ | _ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (_ | _)
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_side ..]
theorem weightless (w : Q → ℕ) (n) : ∀ q : Prog Z V β,
    WSpends (Sum.elim w fun _ => 0) (q.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) (V y))) n fun _ _ => True
  | .ret _ => trivial | .draw _ f => fun b _ => weightless w n (f b) | .ask _ f => ⟨Nat.zero_le _, fun b => weightless w n (f b)⟩
abbrev lower := (core (G := G) (mute (α := Win))).comp (safeS k)
theorem lower_ringed (y t) : Law.Calls (onBelow All) ((lower k).host y t) (Sum.elim (fun _ => 0) ringed y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_inner (safeS k) _ ringed (safe_ringed k) t.2 (P := fun _ => True) ?_))
  rcases y with x | x
  exacts [weightless .., ⟨le_rfl, fun _ => trivial⟩]
def vaulted : Vault G → ℕ | .sec x _ => ringed x | x => Count.weight 8 0 0 x
theorem vault_ringed (y t) : Law.Calls (onBelow All) (((vault false (Party G → Bytes) Win).comp (lower k)).host y t) (vaulted y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_inner (lower k) _ _ (lower_ringed k) t.2 (P := fun _ => True)
    (wspends_bind.2 ((wspends_via _ (P := fun _ _ => True) ?_).imp fun _ _ _ => trivial))))
  have := vault_weighs (w := Sum.elim (fun _ => 0) ringed) ringed_le (fun _ => le_rfl) (fun _ => le_rfl) false y
  cases y <;> first | exact this | exact ⟨le_rfl, fun _ => trivial⟩
def marks : ByteMove G → Bool | .fn f => paired f | _ => false
theorem ring_calls (ok : k.Ok) {A : ByteAdversary G Win} {n M} (hn : ∀ i, Law.Calls marks (A i) n) (hM : Common.Sends ByteMove.isOra A M) :
    Common.Sends (fun _ => false) ((safeS k).run ((core mute).run ((vault false _ Win).run ((wire k Win).run A)))) (n + 2 ^ 21 * (M + 2)) := fun i => by
  rw [← comp_run, ← comp_run, ← comp_run]
  refine calls_logged ((wire k Win).comp ((vault false _ Win).comp (lower k))) _ marks _ (fun s => Count.Inv s.1) (2 ^ 21) (fun x s o i => Law.spends_map.2 ?_) (low_steps false k ok (lower k) _ _ 8 0 0 _ ringed_le
    (fun _ => le_rfl) (fun _ => le_rfl) (lower_ringed k) (fun _ => trivial) (fun _ _ => trivial) (by norm_num) fun _ => by simp) hn hM i
  refine spends_serve_inner _ _ vaulted (vault_ringed k) (f := (wire k Win).host x s.1) (P := fun a => Count.Inv a.2) s.2 (wspends_via _ ?_)
  cases x with
  | ora z => exact ⟨le_rfl, fun _ => i⟩
  | fn f =>
    refine wspends_bind.2 ?_
    cases f with
    | g a y => exact ⟨le_rfl, fun z => by dsimp only; split_ifs; exacts [⟨le_rfl, fun _ => i⟩, i]⟩
    | _ => exact ⟨le_rfl, fun _ => i⟩
  | _ => cases o

attribute [local irreducible] Common.Sends
theorem logged_calls {A : Counted.Adversary G Win} {n} (l : ∀ i, Law.Calls (fun z => z.isOra ∧ ¬ Counted.Kem.Call.passes z) (A i) n) (i) :
    Law.Calls marks (Counted.onWire A i) (1 * n) := calls_via (l i) fun z => by
  cases z <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨by simp [marks, paired, Counted.Kem.Call.passes, Counted.Call.isOra,
    Counted.Call.kind], fun _ => trivial⟩
theorem solver_split (A : ByteAdversary G Win) (i) : Same ((Solvers.kemSolver k Win p).run A i)
    ((ringS k p).run ((safeS k).run ((core mute).run ((vault false _ Win).run ((wire k Win).run A)))) i) := by
  rw [solver_run, show (above k mute).run A = _ from (comp_run _ _ _).trans (comp_run _ _ _), guard_run k (once_run k false _), ← comp_run (guard k),
    ← comp_run (safeS k)]
  exact low_same k p _ i
theorem upper_same {M d₁ d₃ d₄} {A : Counted.Adversary G Win} (ok : k.Ok) (w : Counted.width k ≤ 2 ^ 16) (h : Common.Sends Counted.Call.isOra A M)
    (hB : Common.Sends ByteMove.isOra (Counted.onWire A) M) (i) :
    Same ((safeS k).run ((core mute).run ((vault false _ Win).run ((wire k Win).run (Counted.onWire A)))) i)
      (((((wireL k M d₁).comp (vault false (Party G → Bytes) Win)).comp (coreL M d₃)).comp (safeL k M d₄)).run A i) := by
  obtain ⟨-, c₃, -⟩ := Code.counts k Win _ M false ok w hB
  have c₄ := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (above_profile k mute)).2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ _ _ _ _ M hB).1 _ _ (above_steps k ok mute))
  rw [show (above k mute).run (Counted.onWire A) = _ from (comp_run _ _ _).trans (comp_run _ _ _)] at c₄
  have a := step_comp (L := vault false _ Win) (C := wireL k M d₁) (D := (wire k Win).run (Counted.onWire A))
    (fun i => wired_run k A ▸ limit_same h i) fun _ => .refl _
  have a := step_comp (L := core mute) (L₁ := coreL M d₃) a (pieces_limit MoulinMajority.Counted.Forgery.Laws.pieces_ora c₃)
  exact step_comp (L := safeS k) (L₁ := safeL k M d₄) a (limit_same (MoulinMajority.Counted.Programs.sends_more c₄ (by omega))) i
theorem chainLaw : ChainLaw k p := fun M d₁ d₃ d₄ A n ok w hM hn h l i => by
  have hB : Common.Sends ByteMove.isOra (Counted.onWire A) M := by unfold Common.Sends at h ⊢; exact calls_onWire (!·) h
  exact Moulin.Counted.Same.trans (solver_split k p _ i) (step_comp (L := ringS k p) (L₁ := ringL k p) (upper_same k ok w h hB)
    (limit_same (MoulinMajority.Counted.Programs.sends_more (ring_calls k ok (logged_calls l) hB) (by omega))) i)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
