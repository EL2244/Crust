import Refine.Serac.Statement.Party
import Refine.Serac.Proof.View
import Refine.Serac.Proof.Order
import Refine.SeedEngine.Proof.Order
import Refine.SeedEngine.Proof.Prime.Field
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem map_inj_on {α β : Type} {g : α → β} {R : α → Prop} (h : ∀ a b, R a → R b → g a = g b → a = b) :
    ∀ {l l' : List α}, (∀ a ∈ l, R a) → (∀ a ∈ l', R a) → l.map g = l'.map g → l = l'
  | [], [], _, _, _ => rfl
  | a :: l, b :: l', x, y, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [h a b (x a (by simp)) (y b (by simp)) e1, map_inj_on h (fun c hc => x c (by simp [hc])) (fun c hc => y c (by simp [hc])) e2]
theorem resP_inj (a b : U64) (ha : a.val < wideP) (hb : b.val < wideP) (e : resP a = resP b) : a = b := UScalar.eq_of_val_eq (cast_P_inj ha hb e)
theorem resQ_inj {l l' : List U32} (h : Red l) (h' : Red l') (e : resQ l = resQ l') : l = l' :=
  map_inj_on (R := fun x : U32 => x.val < q) (fun a b ha hb e => UScalar.eq_of_val_eq (by
    have := congrArg ZMod.val e
    rwa [res, res, ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this)) h h' e
theorem statistic_inj {t t' : answer.Statistic} {k c} (h : IsStatistic t k c) (h' : IsStatistic t' k c) : t = t' := by
  obtain ⟨a, b⟩ := t
  obtain ⟨a', b'⟩ := t'
  rw [alloc.vec.Vec.ext a a' (map_inj_on resP_inj h.1 h'.1 (h.2.1.trans h'.2.1.symm)),
    alloc.vec.Vec.ext b b' (map_inj_on resP_inj h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm))]

theorem flying_inj {p : Profile} {S : ℕ} {x x' : pool.Flight} (h : FitFlight p S x) (h' : FitFlight p S x') (e : flying x = flying x') : x = x' := by
  obtain ⟨a, b, c, d, w, r, κ, u, ⟨y, z⟩, o⟩ := x
  obtain ⟨a', b', c', d', w', r', κ', u', ⟨y', z'⟩, o'⟩ := x'
  simp only [flying, Flying.mk.injEq, Prod.mk.injEq, bytes_inj] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, ⟨e9, e10⟩, e11⟩ := e
  obtain rfl : b = b' := shown_inj h.view h'.view e2
  have ek : κ = κ' := by
    rcases κ with _ | ⟨n, k, t⟩ <;> rcases κ' with _ | ⟨n', k', t'⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at e7
    · rfl
    · rw [nameId_inj e7.1, e7.2, show t = t' from statistic_inj (h.kit.2 _ rfl).2.2 (h'.kit.2 _ rfl).2.2]
  rw [Aeneas.Std.Array.ext _ _ e1, Aeneas.Std.Array.ext _ _ e3, UScalar.eq_of_val_eq e4, e5,
    alloc.vec.Vec.ext r r' (resQ_inj h.rest.2 h'.rest.2 e6), ek, resP_inj u u' h.values.1 h'.values.1 e8,
    show y = y' from faithful_holds.2.1 _ _ h.values.2 h'.values.2 e9, show z = z' from faithful_holds.1 e10, alloc.vec.Vec.ext _ _ e11]

end Refine.Serac.Proof
