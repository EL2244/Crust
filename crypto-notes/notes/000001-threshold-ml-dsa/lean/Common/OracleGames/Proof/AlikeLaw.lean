import Common.OracleGames.Proof.Alike
import Common.OracleGames.Statement.Machine
import Common.OracleGames.Statement.Probe
import Common.OracleGames.Proof.ReprogramLaw
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Alike programs have one law under each host, and one count of calls -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

namespace Alike
theorem lazy_eq {p p' : Prog Z V α} (h : Alike p p') (ν : (z : Z) → PMF (V z)) (T : (z : Z) → Option (V z)) :
    lazy ν p T = lazy ν p' T := by
  induction h generalizing T with
  | ret a => rfl
  | @ask z k k' _ ih =>
    cases hT : T z with
    | some v => rw [lazy_ask_some _ hT, lazy_ask_some _ hT]; exact ih v T
    | none => rw [lazy_ask_none _ hT, lazy_ask_none _ hT]; exact congrArg _ (funext fun v => ih v _)
  | map q f _ ih =>
    change q.bind _ = (q.map f).bind _
    rw [PMF.bind_map]; exact Common.bind_congr_support q fun b hb => ih b hb T
  | sure b k => exact PMF.pure_bind _ _
  | split q f k => exact PMF.bind_bind _ _ _
  | symm _ ih => exact (ih T).symm
  | trans _ _ ih ih' => exact (ih T).trans (ih' T)
theorem fixed_eq {p p' : Prog Z V α} (h : Alike p p') (g : (z : Z) → V z) : fixed g p = fixed g p' := by
  induction h with
  | ret a => rfl
  | ask z _ ih => exact ih (g z)
  | map q f _ ih =>
    change q.bind _ = (q.map f).bind _
    rw [PMF.bind_map]; exact Common.bind_congr_support q fun b hb => ih b hb
  | sure b k => exact PMF.pure_bind _ _
  | split q f k => exact PMF.bind_bind _ _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem calls_iff {o : Q → Bool} {p p' : Prog Q R α} (h : Alike p p') (n : ℕ) : Law.Calls o p n ↔ Law.Calls o p' n := by
  induction h generalizing n with
  | ret a => rfl
  | ask x _ ih => exact and_congr_right fun _ => forall_congr' fun r => ih r _
  | @map β γ q f k k' _ ih =>
    change (∀ b ∈ q.support, Law.Calls o (k b) n) ↔ ∀ c ∈ (q.map f).support, Law.Calls o (k' c) n
    rw [PMF.support_map]
    exact ⟨fun a c ⟨b, hb, e⟩ => e ▸ (ih b hb n).1 (a b hb), fun a b hb => (ih b hb n).2 (a _ ⟨b, hb, rfl⟩)⟩
  | sure b k =>
    change (∀ c ∈ (PMF.pure b).support, Law.Calls o (k c) n) ↔ _
    simp
  | split q f k =>
    change (∀ c ∈ (q.bind f).support, Law.Calls o (k c) n) ↔ ∀ b ∈ q.support, ∀ c ∈ (f b).support, Law.Calls o (k c) n
    simp only [PMF.mem_support_bind_iff]
    exact ⟨fun a b hb c hc => a c ⟨b, hb, hc⟩, fun a c ⟨b, hb, hc⟩ => a b hb c hc⟩
  | symm _ ih => exact (ih n).symm
  | trans _ _ ih ih' => exact (ih n).trans (ih' n)
end Alike
namespace Reprogram
variable {X S Y : Type} [Fintype Y] [Nonempty Y]
theorem Alike.law_eq {D D' : Player X S Y α} (h : Alike D D') (new : Bool) (T : X → Option Y) :
    law new D T = law new D' T := by
  induction h generalizing T with
  | ret a => rfl
  | @ask c k k' _ ih =>
    cases c with
    | ask x =>
      cases hT : T x with
      | some y => rw [law_ask_some _ _ hT, law_ask_some _ _ hT]; exact ih y T
      | none => rw [law_ask_none _ _ hT, law_ask_none _ _ hT]; exact congrArg _ (funext fun y => ih y _)
    | set p => exact congrArg _ (funext fun z => congrArg _ (funext fun y => ih z _))
  | map q f _ ih =>
    change q.bind _ = (q.map f).bind _
    rw [PMF.bind_map]; exact bind_congr_support q fun b hb => ih b hb T
  | sure b k => exact PMF.pure_bind _ _
  | split q f k => exact PMF.bind_bind _ _ _
  | symm _ ih => exact (ih T).symm
  | trans _ _ ih ih' => exact (ih T).trans (ih' T)
theorem Alike.masses_eq {D D' : Player X S Y α} (h : Alike D D') (T : X → Option Y) : masses D T = masses D' T := by
  induction h generalizing T with
  | ret a => rfl
  | @ask c k k' _ ih =>
    cases c with
    | ask x =>
      cases hT : T x with
      | some y => simp only [masses, hT]; exact ih y T
      | none => simp only [masses, hT]; exact tsum_congr fun y => congrArg _ (ih y _)
    | set p => exact congrArg _ (tsum_congr fun z => congrArg _ (ih z T))
  | map q f _ ih =>
    change ∑' b, q b * masses _ T = ∑' c, q.map f c * masses _ T
    rw [tsum_map_mul]; exact tsum_support_congr q fun b hb => ih b hb T
  | sure b k =>
    change ∑' c, PMF.pure b c * masses (k c) T = _
    rw [tsum_eq_single b fun c hc => by rw [PMF.pure_apply, if_neg hc, zero_mul], PMF.pure_apply, if_pos rfl, one_mul]
  | split q f k =>
    change ∑' c, q.bind f c * masses (k c) T = ∑' b, q b * ∑' c, f b c * masses (k c) T
    exact tsum_bind_mul q f _
  | symm _ ih => exact (ih T).symm
  | trans _ _ ih ih' => exact (ih T).trans (ih' T)
end Reprogram
end Common
