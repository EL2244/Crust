import Sylvanite.Proof.Impl.Ind.ShippedModel
import Sylvanite.Proof.Math.Ind.Tie
import Sylvanite.Proof.Math.Final.TransferFamily
/-! The model of the library's client is the same program in every model. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Function Impl Impl.Tok Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {D Leak α : Type} (g : Config) (shows : Bool)
  (sh : sylvanite_core.scheme.Shape) (short : Bytes → Comp Q R (Option Bytes))

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem classical_key (i l j) : classical M (Holder.simKey (D := D) (Leak := Leak) i l j) = Holder.simKey i l j := by
  cases i <;> simp only [Holder.simKey] <;> (repeat' split) <;>
    simp only [classical_map, classical_call, classical_pure']

theorem classical_job (i l j) : classical M (Holder.simJob (D := D) (Leak := Leak) i l j) = Holder.simJob i l j := by
  unfold Holder.simJob
  (repeat' split) <;> simp only [classical_map, classical_call, classical_pure']

theorem classical_wrap {G G' σ : Type} {RG : G → Type} {RG' : G' → Type}
    {k : ∀ q, σ → (rom Q R).Adv G' RG' (RG q × σ)} {k' : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    (e : ∀ q s, classical M (k q s) = k' q s) (c : (rom Q R).Adv G RG α) (s) :
    classical M (wrap k c s) = wrap k' (classical M c) s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun x => ih x s)
  | query q f ih =>
    rcases q with (x | q) | q
    · exact x.elim
    · exact congrArg (Comp.query (R := SumR (SumR M.RE R) RG') (.inl (.inr q))) (funext fun x => ih x s)
    · show classical M (wrap k (call q >>= f) s) = wrap k' (classical M (call q >>= f)) s
      simp only [wrap_bind, wrap_call, classical_bind, classical_call, e, ih]

theorem classical_turn (k xs) (q : Core Unit) (z) : classical M (turn (Leak := Leak) k xs q z) = turn k xs q z := by
  cases q <;> simp only [turn, classical_map, classical_call, classical_pure']

theorem classical_serve (c e l x j) : classical M (serve (D := D) (Leak := Leak) g sh short c e l x j) =
    serve g sh short c e l x j := by
  cases c <;> simp only [serve, apply_ite (classical M), classical_map, classical_bind, classical_pure', classical_key,
    classical_job, classical_hon]

abbrev WorldSt := (ℕ → Ideal g) × (Option Bytes × ℕ) × Seats

theorem classical_world (one : D) (q : Wire) (s : WorldSt g) :
    classical M (Ideal.world shows one (keeper (Leak := Leak) g sh short) q s) =
      Ideal.world shows one (keeper (M := M) g sh short) q s := by
  obtain ⟨d, z, s⟩ := s
  rcases q with ⟨n, i⟩ | _ | x | _
  · cases i <;> simp only [Ideal.world] <;> (repeat' split) <;>
      first
      | rfl
      | (simp only [keeper, classical_map, classical_serve]; done)
      | (simp only [classical_map, classical_mapM, classical_call]; done)
      | (simp only [classical_map, classical_mapM, classical_call]; rfl)
  · rfl
  · cases x <;> simp only [Ideal.world, keeper, classical_map, classical_call, classical_pure']
  · rfl

theorem classical_mid (q : Wire) (s : Mid g) :
    classical M (mid (Leak := Leak) g shows sh short q s) = mid (M := M) g shows sh short q s := by
  unfold mid
  split
  · rfl
  all_goals
    simp only [classical_map, classical_wrap (classical_turn _ _)]
    exact congrArg (fun c => _ <$> wrap _ c _) (classical_world g shows sh short () _ _)

theorem play_re {σ} (i : PMF σ) (st) (A : M.Adv Wire Wire.Ans α) :
    midPlay (M := M.re i st) (Leak := Leak) g shows sh short A = midPlay (M := M) g shows sh short A := by
  unfold midPlay
  rw [wrap_re (M := M)]
  congr 2; funext q s
  refine (classical_mid g shows sh short q s).symm.trans (Eq.trans ?_ (classical_mid (M := M) g shows sh short q s))
  unfold classical; congr 1

end Sylvanite.Ind.Shipped
