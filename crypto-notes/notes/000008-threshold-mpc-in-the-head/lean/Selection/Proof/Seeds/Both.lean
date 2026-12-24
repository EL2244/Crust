import Selection.Proof.Seeds.OneKey
import Selection.Proof.Seeds.Zk
/-! The two bounds from pseudorandomness together. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat}

theorem nonempty_of_prog {α : Type} (p : Prog Sig.empty α) : Nonempty α := by
  induction p with
  | pure a => exact ⟨a⟩
  | unif n k ih => exact ih 0
  | query q => exact nomatch q

theorem place_names {S : Scheme} (X : OneTree S lam s m) {n q τ : Nat} {kind} {F : Keyed S.O lam s n} {B : PrfAdv S.O lam s n}
    (h : B.Names q (X.Hidden kind τ)) (i p) : (placeAdv F B i p).Names 1 (X.Hidden kind 1) := by
  refine always_iff.2 (all_bind.2 ((always_iff.1 h).mono fun (qs, k) hr => ⟨by simp, fun x hx => ?_⟩))
  obtain rfl := List.mem_singleton.1 hx
  have hs : (((qs.getD i []).drop p).take 1).Sublist (qs.getD i []) := (List.take_sublist ..).trans (List.drop_sublist ..)
  have : X.Hidden kind τ (qs.getD i []) := by
    by_cases hi : i < qs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hr.2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact (nonempty_of_prog (X.index none)).elim fun j => ⟨List.nodup_nil, Nat.zero_le _, j, List.nil_subset _⟩
  obtain ⟨h1, -, j, h3⟩ := this
  exact ⟨hs.nodup h1, by simp [List.length_take]; omega, j, fun _ hv => h3 (hs.subset hv)⟩

theorem one_key_le {f} {F : Keyed O lam s m} {B : PrfAdv O lam s m} {q n : Nat} {ok : List Nat → Prop} {a : Rat}
    (h : B.Names q ok) (e : ∀ l, ok l → l.length ≤ n) (ha : ∀ i < q, ∀ p < n, advPrf f F (placeAdv F B i p) ≤ a) :
    advPrf f F B ≤ q * n * a := by
  rw [(prfFromOneKey _ _ _ _ f F B q n
    (always_iff.2 ((always_iff.1 h).mono fun _ hr => ⟨hr.1, fun x hx => e x (hr.2 x hx)⟩))).2, Rat.mul_assoc]
  exact sumTo_le fun i hi => sumTo_le (ha i hi)

theorem zkFromOneKey : ZkFromOneKey := by
  intro S lam s m X f sim τ D qp Dist hf hs B inner leaf
  obtain ⟨h1, h2, h3⟩ := zkFromPrf S lam s m X f sim τ D qp Dist hf hs
  refine ⟨fun j => place_names X (h1 j), place_names X h2, fun a b ha hb => ?_⟩
  have := h3 _ _ (fun j hj => one_key_le (h1 j) (fun _ h => h.2.1) (ha j hj)) (one_key_le h2 (fun _ h => h.2.1) hb)
  grind

end Selection.Seeds
