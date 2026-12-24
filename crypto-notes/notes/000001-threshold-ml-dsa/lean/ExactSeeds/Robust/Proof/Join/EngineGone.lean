import ExactSeeds.Robust.Proof.Join.EngineMoves
/-! # The relation after a batch has gone on, and after a spoil -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (Akin Near Off set_cases map_set_same sum_set)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {bad : Prop} {cap : ℕ}
  {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop}
  {d d' : (J A).Desk (h A)} {x : Ideal J h} {rid : (J A).E.Dg} {B : (J A).E.Record}

/-- A batch keeps its request when its marks change. -/
theorem set_back {l : List (Protocol.Batch Γ.N)} {b b' : ℕ} {T T' U : Protocol.Batch Γ.N} (hT : l[b]? = some T) (e : T'.req = T.req)
    (hU : (l.set b T')[b']? = some U) : ∃ U₀, l[b']? = some U₀ ∧ U.req = U₀.req := by
  rcases set_cases hT hU with ⟨rfl, rfl⟩ | ⟨-, q⟩
  exacts [⟨T, hT, e⟩, ⟨U, q, rfl⟩]
theorem set_forth {l : List (Protocol.Batch Γ.N)} {b b' : ℕ} {T T' U : Protocol.Batch Γ.N} (hT : l[b]? = some T) (e : T'.req = T.req)
    (g : T'.going = true) (hU : l[b']? = some U) :
    ∃ U₁, (l.set b T')[b']? = some U₁ ∧ U₁.req = U.req ∧ (U.going = true → U₁.going = true) := by
  by_cases q : b' = b
  · subst q
    rw [hT] at hU; cases hU
    exact ⟨T', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hT).1, e, fun _ => g⟩
  · exact ⟨U, by rw [List.getElem?_set_ne (Ne.symm q), hU], rfl, id⟩
theorem Earlier.set {b₀ r} {l : List (Protocol.Batch Γ.N)} {b T T'} (hT : l[b]? = some T) (e : T'.req = T.req)
    (g : T'.going = true) (c : Earlier B b₀ r l) : Earlier B b₀ r (l.set b T') := fun a p q hp hq y hy n => by
  obtain ⟨u, U, hU, gU⟩ := c a p q hp hq y hy n
  obtain ⟨U₁, hU₁, -, g₁⟩ := set_forth hT e g hU
  exact ⟨u, U₁, hU₁, g₁ gU⟩
theorem length_set {l : List (Protocol.Batch Γ.N)} {b T T'} (hT : l[b]? = some T) (e : T'.req = T.req) (b' : ℕ) :
    (l.set b T')[b']?.elim 0 (·.req.attempts.length) = l[b']?.elim 0 (·.req.attempts.length) := by
  by_cases q : b' = b
  · subst q; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hT).1, hT, Option.elim_some, Option.elim_some, e]
  · rw [List.getElem?_set_ne (Ne.symm q)]

theorem Core.go (c : Core bad cap k ends d d' x) (F : (J A).Fits A) (hB : d.state.1.records rid = some B) (j : B.Joined)
    (hv : d.state.2 rid = none) {T} (hT : x.2.1.batches[k.names.idxOf B.x]? = some T) (g : (J A).E.Dg) (gives) {held held' v}
    (m : Matches B (k.names.idxOf B.x) T.req held v) (o : Off (k.names.idxOf B.x) x.2.1.values v) :
    Core bad cap k ends ⟨(d.state.1, update d.state.2 rid (some (held, gives))), d.table, d.offers, update d.went rid (some g)⟩
      ⟨(d'.state.1, update d'.state.2 rid (some (held', gives))), d'.table, d'.offers, update d'.went rid (some g)⟩
      (gone x ((J A).digest g) (k.names.idxOf B.x) T v) := by
  have ng := (c.may_go hB j hv hT).1
  obtain ⟨s1, s2, -, s4⟩ := c.stage _ T hT
  obtain ⟨-, t2, t3, -⟩ := s4 rid B hB rfl
  have hT' := List.getElem?_set_self (a := { T with going := true }) (List.getElem?_eq_some_iff.1 hT).1
  exact { c with
    same := ⟨c.same.1, c.same.2.1, by rw [c.same.2.2.1], c.same.2.2.2⟩
    held := fun rid' => by
      by_cases q : rid' = rid
      · subst q
        refine ⟨by simp only [update_self, Option.map_some], fun B' hB' sp => ?_⟩
        rw [Option.mem_def, hB] at hB'; cases hB'
        rw [s2 (.inl (t2.2 sp))] at ng; cases ng
      · simpa only [update_of_ne q] using c.held rid'
    names := ⟨c.names.1, by simp [gone, c.names.2.1], c.names.2.2.1.trans
      (map_set_same (y := { T with going := true }) _ hT rfl).symm, c.names.2.2.2⟩
    request := fun b y hy => by
      obtain ⟨U, hU, r⟩ := c.request b y hy
      obtain ⟨U₁, hU₁, e, -⟩ := set_forth (T' := { T with going := true }) hT rfl rfl hU
      exact ⟨U₁, hU₁, e ▸ r⟩
    stage := fun b U hU => by
      rcases set_cases hT hU with ⟨rfl, rfl⟩ | ⟨q, hU⟩
      · refine ⟨s1, fun _ => rfl, fun _ => ⟨rid, by simp only [numberOf, hB, Option.map_some]⟩, fun rid' B' hB' e => ?_⟩
        obtain rfl := c.unique hB hB' e
        rw [hB] at hB'; cases hB'
        exact ⟨by simp, t2, t3, by simp [gone]⟩
      · obtain ⟨u1, u2, u3, u4⟩ := c.stage b U hU
        refine ⟨u1, u2, u3, fun rid' B' hB' e => ?_⟩
        have n : rid' ≠ rid := by rintro rfl; rw [hB] at hB'; cases hB'; exact q e.symm
        simpa only [gone, update_of_ne n, update_of_ne q] using u4 rid' B' hB' e
    blank := fun b hb => by
      have q : b ≠ k.names.idxOf B.x := by rintro rfl; cases hb _ hT'
      simpa only [gone, update_of_ne q] using c.blank b fun U hU => hb U (by
        rw [Option.mem_def, gone, List.getElem?_set_ne (Ne.symm q)]; exact hU)
    count := by rw [gone, sum_set _ _ hT ng rfl, c.count]
    carried := fun rid' B' U hB' hU => by
      obtain ⟨U₀, hU₀, e⟩ := set_back (T' := { T with going := true }) hT rfl hU
      obtain ⟨c1, c2⟩ := c.carried rid' B' U₀ hB' hU₀
      rw [e]
      exact ⟨c1.trans (c.cars_off F hT ng o hB' hU₀).symm, c2.set hT rfl rfl⟩
    values := fun rid' B' U w γ hB' hU hw => by
      by_cases q : rid' = rid
      · subst q
        rw [hB] at hB'; cases hB'
        simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hw
        rw [gone, hT'] at hU; cases hU
        exact hw.1 ▸ m
      · obtain ⟨U₀, hU₀, e⟩ := set_back (T' := { T with going := true }) hT rfl hU
        rw [e]
        exact c.matches_off F hT ng o hB' hU₀ (fun u => q (c.unique hB hB' u))
          (c.values rid' B' U₀ w γ hB' hU₀ (by simpa only [update_of_ne q] using hw))
    going := fun rid' hw => by
      by_cases q : rid' = rid
      · subst q; exact ⟨B, hB, j⟩
      · exact c.going rid' (by simpa only [update_of_ne q] using hw)
    joined := fun rid' B' U hB' j' hU => by
      obtain ⟨U₀, hU₀, e⟩ := set_back (T' := { T with going := true }) hT rfl hU
      exact e ▸ c.joined rid' B' U₀ hB' j' hU₀
    cap := fun S hS => by simpa only [gone, length_set (T' := { T with going := true }) hT rfl] using c.cap S hS }

theorem Core.spoil (c : Core bad cap k ends d d' x) (hB : d.state.1.records rid = some B) {r}
    (hT : x.2.1.batches[k.names.idxOf B.x]? = some ⟨r, true, false, false⟩) {held held' gives} (hv : d.state.2 rid = some (held, gives))
    (e : held'.spoils 0 = held.spoils 0) {d₁ d₁' : (J A).Desk (h A)}
    (e₁ : d₁.state.1.records = update d.state.1.records rid (some { B with spoiled := True }) ∧ d₁.state.2 = d.state.2 ∧
      d₁.offers = d.offers ∧ d₁.went = d.went)
    (e₁' : d₁'.state.2 = update d'.state.2 rid (some (held', gives)) ∧ d₁'.offers = d'.offers ∧ d₁'.went = d'.went)
    (ht : d₁'.table = d₁.table) (hh : hollow d₁'.state.1 = hollow d₁.state.1) :
    Core bad cap k ends d₁ d₁' (spoilt x (k.names.idxOf B.x) r) := by
  have n : Near (fun rid' B₀ B₁ => if rid' = rid then B₀ = B ∧ B₁ = { B with spoiled := True } else B₁ = B₀) d.state.1 d₁.state.1 :=
    .of_note hB e₁.1 ⟨rfl, rfl, rfl, rfl⟩ (by simp) fun _ _ q => by simp [q]
  obtain ⟨s1, -, s3, s4⟩ := c.stage _ _ hT
  obtain ⟨t1, -, -, t4⟩ := s4 rid B hB rfl
  exact {
    same := ⟨ht, by rw [e₁.2.2.1, e₁'.2.1, c.same.2.1], by rw [e₁.2.2.2, e₁'.2.2, c.same.2.2.1], hh⟩
    held := fun rid' => by
      rw [e₁.2.1, e₁'.1]
      by_cases q : rid' = rid
      · subst q; simp only [update_self, hv, Option.map_some, e, implies_true, and_self]
      · rw [update_of_ne q]
        refine ⟨(c.held rid').1, fun B₁ hB₁ sp => ?_⟩
        obtain ⟨B₀, hB₀, -, p⟩ := n.back rid' B₁ hB₁
        rw [if_neg q] at p
        exact (c.held rid').2 B₀ hB₀ (p ▸ sp)
    names := ⟨c.names.1, by simp [spoilt, c.names.2.1], c.names.2.2.1.trans
      (map_set_same (y := ⟨r, true, true, false⟩) _ hT rfl).symm, fun rid B₁ hB => by
      obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB; exact a.1 ▸ c.names.2.2.2 rid B hB⟩
    request := fun b y hy => by
      obtain ⟨U, hU, r'⟩ := c.request b y hy
      obtain ⟨U₁, hU₁, e, -⟩ := set_forth (T' := ⟨r, true, true, false⟩) hT rfl rfl hU
      exact ⟨U₁, hU₁, by rw [near_number n, e, r']⟩
    stage := fun b U hU => by
      rw [near_number n, e₁.2.1, e₁.2.2.2]
      rcases set_cases hT hU with ⟨rfl, rfl⟩ | ⟨q, hU⟩
      · refine ⟨s1, fun _ => rfl, s3, fun rid' B₁ hB₁ e => ?_⟩
        obtain ⟨B₀, hB₀, a, p⟩ := n.back rid' B₁ hB₁
        obtain rfl := c.unique hB hB₀ (a.1 ▸ e)
        rw [if_pos rfl] at p
        exact ⟨t1, by simp [p.2], by simp, t4⟩
      · obtain ⟨u1, u2, u3, u4⟩ := c.stage b U hU
        refine ⟨u1, u2, u3, fun rid' B₁ hB₁ e => ?_⟩
        obtain ⟨B₀, hB₀, a, p⟩ := n.back rid' B₁ hB₁
        have ne : rid' ≠ rid := by rintro rfl; rw [hB] at hB₀; cases hB₀; exact q (a.1 ▸ e).symm
        rw [if_neg ne] at p
        exact p ▸ u4 rid' B₀ hB₀ (a.1 ▸ e)
    blank := fun b hb => by
      have q : b ≠ k.names.idxOf B.x := by
        rintro rfl; cases hb _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hT).1)
      exact c.blank b fun U hU => hb U (by rw [Option.mem_def, spoilt, List.getElem?_set_ne (Ne.symm q)]; exact hU)
    count := by
      have := map_set_same (y := ⟨r, true, true, false⟩) (fun T => (T.going, T.req.attempts.length)) hT rfl
      have k (l : List (Protocol.Batch Γ.N)) : (l.filter (·.going)).map (·.req.attempts.length) =
        ((l.map fun T => (T.going, T.req.attempts.length)).filter (·.1)).map (·.2) := by
        rw [List.filter_map, List.map_map]; rfl
      rw [spoilt, k, this, ← k]; exact c.count
    known := ⟨c.known.1, c.known.2.1, by rw [e₁.2.2.1]; exact c.known.2.2⟩
    offers := fun g => by
      have := c.offers g
      rw [e₁.2.2.1]
      split <;> rename_i q <;> rw [q] at this
      · exact this
      · obtain ⟨B, hB, o⟩ := this
        obtain ⟨B₁, hB₁, a, -⟩ := n.forth _ B hB
        exact ⟨B₁, hB₁, by unfold offerOf at *; rwa [a.1, a.2.1]⟩
    carried := fun rid' B₁ U hB₁ hU => by
      obtain ⟨B₀, hB₀, a, -⟩ := n.back rid' B₁ hB₁
      obtain ⟨U₀, hU₀, e⟩ := set_back (T' := ⟨r, true, true, false⟩) hT rfl hU
      obtain ⟨c1, c2⟩ := c.carried rid' B₀ U₀ hB₀ (a.1 ▸ hU₀)
      have := c2.set (T' := ⟨r, true, true, false⟩) hT rfl rfl
      unfold Earlier at *
      rw [e, carsOf_akin a, a.1, a.2.1, a.2.2.2]
      exact ⟨c1, this⟩
    values := fun rid' B₁ U w γ hB₁ hU hw => by
      obtain ⟨B₀, hB₀, a, -⟩ := n.back rid' B₁ hB₁
      obtain ⟨U₀, hU₀, e⟩ := set_back (T' := ⟨r, true, true, false⟩) hT rfl hU
      rw [e, a.1]
      exact (c.values rid' B₀ U₀ w γ hB₀ (a.1 ▸ hU₀) (e₁.2.1 ▸ hw)).akin a
    fixed := fun rid => (c.fixed rid).trans (n.map id rid).symm
    ends := fun T r g s y hy q => by
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 (c.ends T r g s y hy)
      obtain ⟨B₁, hB₁, -⟩ := n.forth _ B hB
      rw [q] at hB₁; cases hB₁
    record := fun rid B₁ hB => by
      obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
      obtain ⟨r1, r2, r3⟩ := c.record rid B hB
      refine ⟨r1, by rwa [a.1, a.2.1], fun rid' B₂ hB₂ q => ?_⟩
      obtain ⟨B', hB', a', -⟩ := n.back rid' B₂ hB₂
      exact r3 rid' B' hB' (by rw [← a'.1, q, a.1])
    going := fun rid hv => by
      obtain ⟨B, hB, j⟩ := c.going rid (e₁.2.1 ▸ hv)
      obtain ⟨B₁, hB₁, a, -⟩ := n.forth _ B hB
      exact ⟨B₁, hB₁, a.joined.2 j⟩
    joined := fun rid B₁ U hB j hU => by
      obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
      obtain ⟨U₀, hU₀, e⟩ := set_back (T' := ⟨r, true, true, false⟩) hT rfl hU
      exact e ▸ a.1 ▸ c.joined rid B U₀ hB (a.joined.1 j) (a.1 ▸ hU₀)
    cap := fun S hS => by
      simp only [spoilt, length_set (T' := ⟨r, true, true, false⟩) hT rfl]
      exact c.cap S fun b hb => by
        obtain ⟨rid, B₁, hB, j, q⟩ := hS b hb
        obtain ⟨B, hB, a, -⟩ := n.back rid B₁ hB
        exact ⟨rid, B, hB, a.joined.1 j, a.1 ▸ q⟩ }
end ExactSeeds.Robust.Join.Proof.Backs
