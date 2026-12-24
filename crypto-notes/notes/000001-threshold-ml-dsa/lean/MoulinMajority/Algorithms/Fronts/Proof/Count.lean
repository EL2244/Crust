import MoulinMajority.Algorithms.Fronts.Statement
import MoulinMajority.Algorithms.Proof.More
import Common.Hops.Proof.Reduction
import Common.Hops.Growing
/-! # The solvers behind a layer in front -/
noncomputable section
namespace MoulinMajority.Algorithms
open Classical Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved MoulinMajority.ManyKeys MoulinMajority.Linking
open MoulinMajority.OnBytes OnBytes.SolverCalls OnBytes.KemSolverCalls
open Common.Hop.Made (reads_comp)
variable {G : Setup} {α : Type} {k : Kit G}

section
variable {I' Q' β T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β}
theorem kinds_front {I Q γ : Type} {R : Q → Type} {U : Layer I R γ (Party G → Bytes) (ByteMove.Reply (G := G)) α} {more}
    (u : Uniform U.ν more) (v : Flat L.ν ∧ ∀ z, L.V z ∈ kinds) : Uniform (U.comp L).ν (more ++ kinds) :=
  ⟨fun | .inl z => u.1 z | .inr z => v.1 z,
    fun | .inl z => List.mem_append_left _ (u.2 z) | .inr z => List.mem_append_right _ (v.2 z)⟩
theorem behind_fronts [Nonempty β] {o' F} {data : L.σ → T} {fits w} (s' : Hop.Small o' R')
    (h : (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ (∃ c, c 1 = 2 ∧ Shaped L ByteMove.isOra o' data fits c w 1 False) ∧
      Flat L.ν ∧ ∀ z, L.V z ∈ kinds) : BehindFronts L o' F data fits w := by
  intro I Q γ S R o U front ok c v m more ⟨a, J, r, s1, s2, f, _⟩ u s
  obtain ⟨e, ⟨c', h2, a', J', r', t, f', _⟩, u'⟩ := h
  refine ⟨fun A i => by rw [tools.composes]; exact e _ i, Shaped.reduction (adds := False) (c := fun n => c (c' n))
    ⟨_, _, reads_comp r r', ByteMove.steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ U L o ByteMove.isOra o' c' J J' v m w
      (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 s1 s2 t) ?_, fun x i => ⟨f _ i.1, f' _ i.2⟩, False.elim⟩
    (fun _ => rfl) (by rw [h2]) (kinds_front u u') s s' (.inl le_rfl)⟩
  rw [h2, Nat.mul_comm v]; exact le_rfl
theorem grows_behind {F ans c' Inv v' w' a b} (hk : k.Ok) (e : ∀ A, F A = L.run A)
    (r' : L.Reads ByteMove.isOra (fun _ => false) (fun _ => ()) ans c') (h2 : c' 1 = 2)
    (g : OnBytes.KemSolverCalls.Grows L ByteMove.isOra (Sum.elim (fun _ => false) fun _ => true) Inv v' w' fun j => a + b * j)
    (l : w' + b ≤ 2 ^ 40) (l' : v' + a ≤ 2 ^ 41) (u' : Flat L.ν ∧ ∀ z, L.V z ∈ kinds) : GrowsBehindFronts L F := by
  obtain rfl : F = L.run := funext e
  have none : Hop.Small (fun _ => false) R' := ⟨0, fun _ h => nomatch h⟩
  have x := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c' (fun N => 2 ^ 40 * (N + 2)) 4 r' (counted_of (fits := fun _ _ => True) g
    (fun _ _ _ => trivial) fun N => by nlinarith [Nat.mul_le_mul_right N l]) u'
    (Hop.small_of_kinds _ (Approved.claims.1 G).1 (UniformRelay.claims.2.1 G k hk).1.2) none (.inl (by omega))
  rw [h2] at x
  refine ⟨⟨ans, x⟩, ?_⟩
  intro I Q γ S R o U front ok c v m more ⟨a₀, J, r, s1, s2, f, _⟩ u s
  have r₀ := reads_comp r r'
  have g₀ := OnBytes.KemSolverCalls.Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 (.of_steps s1) (.of_steps s2) g
  have e₀ : (fun A => L.run (U.run A)) = (U.comp L).run := funext fun A => (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ U L A).symm
  rw [e₀, ← show c (c' 1) = c 2 by rw [h2]]
  refine ⟨fun t x => _, Hop.grows _ _ _ _ _ _ _ _ _ (U.comp L) o _ _ _ _ _ (fun n => c (c' n)) _ _ ⟨r₀.host, fun t => r₀.weigh (t, ())⟩
    (counted_of (fits := fun _ => ok) g₀ (fun _ _ i => f _ i.1) fun N => ?_) (kinds_front u u') s none (.inl le_rfl)⟩
  rw [h2, show max 1 2 = 2 from rfl]
  nlinarith [Nat.mul_le_mul_left (m * (N + 2)) l, Nat.zero_le N]
end
theorem above_host (f g : α → State G → Box.X Bool) : (above k f).host = (above k g).host := by
  have a {Z₀ : Type} (V₀ : Z₀ → Type) : (core f).inner V₀ = (core g).inner V₀ := by funext y s; rcases y with x | z <;> rfl
  have b : ((vault (G := G) false (Party G → Bytes) α).comp (core f)).host = ((vault (G := G) false (Party G → Bytes) α).comp (core g)).host :=
    congrArg (Law.nest (vault (G := G) false (Party G → Bytes) α).host) (a _)
  refine congrArg (Law.nest (wire k α).host) ?_
  funext y s; rcases y with x | z
  · dsimp only [Layer.inner]; rw [b]; rfl
  · rfl
theorem reports_grow {I' Q' : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool I' R' Bool} {J}
    (hk : k.Ok) {last : α → State G → Box.X Bool} (hl : PerReport last) (p : L.Profile Sec.isOra (fun _ => false) fun _ => 1)
    (s : L.Steps Sec.isOra (Sum.elim (fun _ => false) fun _ => true) J 8) :
    ∃ Inv, OnBytes.KemSolverCalls.Grows ((above k last).comp L) ByteMove.isOra (Sum.elim (fun _ => false) fun _ => true) Inv 8 (2 ^ 39 + 2 ^ 33)
      fun j => 2056 + 2 ^ 33 + 2 ^ 19 * j := by
  let q : α → State G → Box.X Bool := fun _ _ => pure false
  have a : OnBytes.KemSolverCalls.Grows (above k last) ByteMove.isOra (Sum.elim Sec.isOra fun _ => true) Grown 0 (2 ^ 39) fun j => 2048 + 2 ^ 19 * j :=
    ⟨fun pk => grown_first pk, fun x t j hx hs => by
      have u := above_grows k last hk x hx t j hs
      rw [above_host last q] at u ⊢
      exact (ByteMove.YCount.spends_ends ((ByteMove.above_marks k q hk fun _ _ => trivial).host x t hx ⟨hs.1, hs.2.1.1⟩) u).imp
        fun _ _ h => h.2,
    fun a t j hs => Law.calls_mono (ByteMove.calls_right_all (ByteMove.calls_right_all (ByteMove.calls_via_side Sec.isOra (hl a t.2.2.2))))
      (by have := hs.2.2.2; omega), grown_up⟩
  have b : OnBytes.KemSolverCalls.Grows (above k last) ByteMove.isOra (onBelow (!Sec.isOra ·)) Grown 0 (2 ^ 30) fun _ => 2 ^ 30 :=
    ⟨fun pk => grown_first pk, fun x t j hx hs => (ByteMove.YCount.spends_ends ((ByteMove.above_moves k last hk).host x t hx hs.1)
      (above_grows k last hk x hx t j hs)).imp fun _ _ h => h.2, fun a t _ hs => (ByteMove.above_moves k last hk).last a t hs.1, grown_up⟩
  have g := OnBytes.KemSolverCalls.Grows.comp p a b (.of_steps s)
  simp only [max_self] at g
  exact ⟨_, fun i => spends_mono (g.first i) (by omega), fun x t j hx i => spends_mono (g.host x t j hx i) (by omega),
    fun a t j i => Law.calls_mono (g.last a t j i) (by omega), g.up⟩
theorem storedShares : StoredShares := fun G k hk => by
  have u (α) (last : α → State G → Box.X Bool) : Flat (above k last).ν ∧ ∀ z, (above k last).V z ∈ kinds :=
    kinds_comp none_kind (kinds_comp none_kind ora_kind)
  have b (s : State G) : Law.Calls (fun _ => true) (inconsistent () s) s.reports.length :=
    calls_le (m := 0) (ByteMove.YCount.calls_mapM' (n := 1) (fun _ => Law.calls_map.2 (calls_one _)) _) (fun _ => trivial) (by omega)
  refine ⟨fun _ s => Law.calls_mono (b s) (by omega), fun α last hl => ⟨?_, fun m h => ?_⟩⟩
  · obtain ⟨_, g⟩ := reports_grow hk hl (safeMany_profile k) (safeMany_steps k)
    exact grows_behind hk (fun A => by simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]) (ManyKeys.reads_kem k last) rfl g
      (by norm_num) (by norm_num) (kinds_comp (u α last) (kinds_comp flat_fun none_kind))
  · obtain ⟨_, g⟩ := reports_grow hk hl (ByteMove.safeKem_profile k m h) (ByteMove.safe_kem_steps k m h)
    exact grows_behind hk (fun A => by simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]) (ByteMove.reads_kem k last m h) rfl g
      (by norm_num) (by norm_num) (key_kind m h (u α last))
end MoulinMajority.Algorithms
