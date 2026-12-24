import Twins.ToyTwinField
/-! The toy meets Sound and, for distinct derived keys, Keys; its set-up log has no event. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] {a : Par K}
theorem sound : (S a).Sound where
  norec i R q hq e := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq
    cases e
  noclaim i t h e := by simpa [S, mk] using e
  HProof s lam R t v0 h l g d e c n := by
    rcases t with _ | ⟨⟨m1, ⟨_, U⟩, v⟩, _ | ⟨⟨m, ⟨R', U'⟩, w⟩, _ | _⟩⟩ <;> try (simp [S, mk] at l; done)
    simp only [S, mk, List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at g
    obtain ⟨g, rfl⟩ := g
    obtain rfl : s = (stOf m).1 := by rw [g]
    have n1 := n.1
    simp [S, mk, clear, nth] at d e c n1 ⊢
    have hm : (if (stOf m).1.id = .hist then a.mu (stOf m).1.id * U (0, [false]) else h * U (0, [false])) =
        a.mu (stOf m).1.id * U (0, [false]) := by
      split_ifs with x
      · rfl
      · have := c x
        simp [Pi.single_apply] at this
        rw [this]
    rw [hm] at d
    by_cases k : chk a (stOf m).1 R
    · exact ⟨k, by simpa [k, d] using e⟩
    · exact (n1 _ _ rfl k (by simp [k] at e; rw [d, e]; ring)).elim
  HGates O s W _ v t := by
    have m : ∀ c v, get (lift W.1.tbl) c = some v → on O (lift W.1.tbl) c = some v := fun c v e => by
      have := get_mem e
      rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
    obtain ⟨⟨out, h⟩, -, r, h1, h2⟩ := v.1
    refine ⟨⟨out, holds_of (X := ⟨linksOf a, fun _ _ => True, fun _ _ _ _ => False⟩) (Y := ⟨linksOf a, chk a, fbad a⟩) rfl m h⟩,
      h2.imp (fun e => ?_) fun ⟨q, x, y⟩ => ⟨q, x, y.1, (t q x).trans y.2⟩⟩
    subst e
    exact app_eq (a := a) s.id W.1 W.2 _ ▸ run_mono m h1
  HFold i rk t ks acc _ k d tr n c hc := by
       obtain ⟨m, v, p, e, hp, l, rfl⟩ := d
       rcases t with _ | ⟨⟨m', ⟨s1, s2⟩, v'⟩, _ | _⟩ <;> simp [clear] at e
       obtain ⟨rfl, rfl⟩ := e
       simp [kidsOf] at k hp
       subst k hp
       by_contra x
       exact n.1 ⟨rfl, ks, p, rfl, l, ⟨c, hc, x⟩, tr⟩

theorem parse_none {c} (h : ∀ k e, (S a).enc k e ≠ some c) : (S a).parse c = none := dif_neg fun ⟨e, x⟩ => h _ e x
theorem parse_kdf (κ b) : (S a).parse (.inl (.kdf κ b)) = none :=
  parse_none fun k e => by cases e <;> simp [S, mk]
def un (a : Par K) : (T K).C → Ent (T K)
  | .inl (.step k n p m) => .step (if k = none then .inl true else if k = some a.k1 then .inl false else .inr ()) n p m
  | .inl (.root k ps) => .root (k = none) ps | .inl (.node k i l r) => .node (k = none) i l r
  | .inl (.leaf k c) => .leaf (k = none) c | .inl (.hdr i rk κ r acc) => .hdr i rk κ r acc
  | .inl (.fc y) => .fc y | .inr (i, R) => .rcd i R | .inl (.fp y) => .fp y | _ => .fp 0
theorem un_cell (h : a.k1 ≠ a.k2) {e c} (x : (S a).cell e = some c) : un a c = e := by
  cases e with
  | step d n p m => rcases d with (_ | _) | _ <;> cases x <;> simp [un, h.symm, S, mk, Ent.dom]
  | root d ps =>
    change (if _ then _ else _) = _ at x
    split_ifs at x
    cases d <;> cases x <;> simp [un, S, mk, Ent.dom]
  | node d i l r => cases d <;> cases x <;> simp [un, S, mk, Ent.dom]
  | leaf d c => cases d <;> cases x <;> simp [un, S, mk, Ent.dom]
  | _ => cases x; rfl
theorem keys (h : a.k1 ≠ a.k2) : (S a).Keys (D0 a) where
  inj e e' c x y := (un_cell h x).symm.trans (un_cell h y)
  key := by rintro ((_ | _) | _) <;> simp [S, mk, key, D0, LazyTwins.get]
  cst := List.nil_subset _
theorem freeStart : Free (S a).Ev (D0 a) := by
  have c : ∀ b, (S a).cls (.inl (.kdf a.reg b)) = .free := fun b => by
    rw [cls, parse_kdf]; simp [S, mk]
  have t : ∀ b v, ¬ (S a).trap (.inl (.kdf a.reg b)) v := by simp [S, mk]
  simp [D0, Free, LazyTwins.get, Ev, Clash, BadCoin, LatePair, Armed, late, parse_kdf, c, t]
end LazyTwins.Toy
