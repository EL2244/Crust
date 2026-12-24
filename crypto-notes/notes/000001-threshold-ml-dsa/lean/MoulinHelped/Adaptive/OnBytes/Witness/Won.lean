import MoulinHelped.Adaptive.OnBytes.Witness.Falls
import Common.Hops.Proof.LawPlay
/-! # The game can be won within the counts -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Common (Game)
variable {G : Setup} {α : Type}

theorem fixed_sub_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (g : (z : Z) → V z)
    (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (T : Common.Tab V) (hT : Agrees T g) : (fixed g p).support ⊆ (lazy ν p T).support := by
  induction p generalizing T with
  | ret a => exact subset_rfl
  | draw q f ih =>
    rw [lazy_draw]
    show ((q.bind fun b => fixed g (f b)).support) ⊆ _
    rw [PMF.support_bind, PMF.support_bind]
    exact Set.iUnion₂_mono fun b _ => ih b T hT
  | ask z f ih =>
    show (fixed g (f (g z))).support ⊆ _
    cases e : T z with
    | some v =>
      rw [lazy_ask_some f e, ← hT z v e]
      exact ih (g z) T hT
    | none =>
      rw [lazy_ask_none f e, PMF.support_bind]
      refine (ih (g z) (update T z (some (g z))) ?_).trans (Set.subset_biUnion_of_mem (u := fun v => (lazy ν (f v) (update T z (some v))).support) (hg z))
      intro z' v' h'
      by_cases hz : z' = z
      · subst hz; simp at h'; exact h'
      · rw [update_of_ne hz] at h'; exact hT z' v' h'
theorem script_calls (c : ByteMove G → Bool) (o : α) : ∀ (xs : List (ByteMove G)) (n : ℕ), xs.length ≤ n → Law.Calls c (script o xs) n
  | [], _, _ => trivial
  | x :: xs, n, h => by
    have := Bool.toNat_le (c x)
    rw [List.length_cons] at h
    exact ⟨by omega, fun _ => script_calls c o xs _ (by omega)⟩
theorem Path.snoc {k : Kit G} {g s s' s'' l x r} (p : Path k g s l s') (a : Answers k g s' x r s'') : Path k g s (l ++ [⟨x, r⟩]) s'' := by
  induction p with
  | nil s => exact .cons _ _ _ _ _ _ a (.nil _)
  | cons s x r s' l s'' b _ ih => exact .cons _ _ _ _ _ _ b (ih a)
theorem serve_script {k : Kit G} {g : Tab k} (o : α) {s s' : St k} {l} (hp : Path k g s l s') :
    (o, s') ∈ (fixed g ((script o (l.map (·.1))).serve (fun x st => raise ((Γ k).host x st)) s)).support := by
  induction hp with
  | nil s => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | cons s x r s' l s'' h _ ih =>
    show _ ∈ (fixed g (raise ((Γ k).host x s) >>= fun q => (script o (l.map (·.1))).serve (fun x st => raise ((Γ k).host x st)) q.2)).support
    rw [fixed_bind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨(r, s'), h, ih⟩
theorem last_eq (k : Kit G) (last : α → Stand G → X Bool) (g : Tab k) (o : α) (s : St k) :
    fixed g (raise ((onBytes k last).last o s)) = fixed (oraTab k g) (last o s.steps) := by
  show fixed g (raise (Prog.serve _ (right ((last o s.steps).via fun y => .ask (.inr y) .ret) |> right) s.2 >>= _)) = _
  generalize last o s.steps = p
  induction p with
  | ret a => cases a <;> rfl
  | draw q f ih => exact congrArg q.bind (funext ih)
  | ask z f ih => exact ih _
theorem pos_of {I Q : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) (A : I → Prog Q R α) {i s₀ o s}
    (h0 : (i, s₀) ∈ (fixed g (raise (Γ.first ()))).support) (hp : (o, s) ∈ (fixed g ((A i).serve (fun x st => raise (Γ.host x st)) s₀)).support)
    (w : fixed g (raise (Γ.last o s)) = .pure true) : 0 < Γ.chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff]
  refine fixed_sub_lazy g hg _ _ (fun _ _ h => by simp at h) ?_
  unfold Game.play play
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(i, s₀), h0, ?_⟩
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(o, s), hp, ?_⟩
  rw [w]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem same_first (k : Kit G) (last : α → Stand G → X Bool) : (onBytes k last).first () = (Γ k).first () := rfl
theorem same_host (k : Kit G) (last : α → Stand G → X Bool) : (onBytes k last).host = (Γ k).host := by
  have e0 : (core last).inner Nothing = (core fun (_ : Unit) _ => pure true).inner Nothing := by funext y s; rcases y with (y | y) | y <;> rfl
  have e1 : ((vault false _ α).comp (core last)).inner Nothing = (Mid G).inner Nothing := by
    funext y s
    rcases y with y | y
    · exact congrArg (fun h => right (Law.nest (vault false (Party G → Bytes) Unit).host h y s)) e0
    · rfl
  exact congrArg (fun h => Law.nest (Law.nest (wire k Unit).host h) ((Lows k).inner (Two Nothing (Mid G).V))) e1
theorem chance_pos {k : Kit G} {g : Tab k} (hg : Fair k g) {pk s₀ s l} (last : α → Stand G → X Bool) (o : α)
    (h0 : (pk, s₀) ∈ (fixed g (raise ((Γ k).first ()))).support) (hp : Path k g s₀ l s) (w : fixed (oraTab k g) (last o s.steps) = .pure true) :
    0 < (onBytes k last).chance fun _ => script o (l.map (·.1)) :=
  pos_of (onBytes k last) g hg _ (i := pk) (s₀ := s₀) (o := o) (s := s) (by rw [same_first]; exact h0) (by rw [same_host]; exact serve_script o hp) ((last_eq k last g o s).trans w)
theorem canBeWon_of (u : FallAfterKey) : CanBeWon := by
  obtain ⟨G, k, g, pk, s, key, v, ok, n3, sz, fair, ⟨s₀, l, h0, hp, len⟩, -, -, w⟩ := u
  let p (i : ℕ) (h : i < 3 := by decide) : Party G := ⟨i, n3 ▸ h⟩
  obtain ⟨y, s', a, -, -, m, w⟩ := w (p 0)
  obtain ⟨no, w⟩ := w (p 1) (p 2) (by simp [p]) (by simp [p]) (by simp [p])
  replace w := w s'.steps (by simp)
  generalize Win.shareModP no _ = o at w
  refine ⟨G, k, l.map (·.1), p 0, o, fun n hn M hM => ⟨ok, sz M (mem_Icc.1 hM).2, (mem_Icc.1 hn).2, fun _ => script_calls _ _ _ _ ?_,
    fun _ => script_calls _ _ _ _ ?_⟩, (chance_pos fair _ _ h0 (hp.snoc a) ?_).trans_eq (by rw [List.map_append]; rfl)⟩
  · have := (mem_Icc.1 hn).1; simp; omega
  · have := (mem_Icc.1 hM).1; simp; omega
  · rw [fixed_map, w, PMF.pure_map, decide_eq_true m]; rfl
end MoulinHelped.Adaptive.OnBytes.Witness
