import ExactSeeds.Robust.Proof.Join.StartEngine
/-! # Requests, books and memories when a batch is added -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Common.Prog Setup
open RobustTools (Extra)
open Engine (memory)
open Protocol (partsOf)

theorem mapM_eq_some {α β : Type} (f : α → Option β) (l : List α) (l' : List β) :
    l.mapM f = some l' ↔ List.Forall₂ (fun a b => f a = some b) l l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons a l ih =>
    rw [List.mapM_cons]
    constructor
    · intro e
      obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      exact .cons hb ((ih m).1 hm)
    · intro e
      cases e with
      | cons hb hm => rw [hb, (ih _).2 hm]; rfl

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
/-- The name of a part of a request. -/
def nameIn (y : J.D.Order) (b : ℕ) (number : J.E.Dg → Option ℕ) (p : Name) : Option Name :=
  if p.1 = 0 then some (b, p.2) else (·, p.2) <$> number (y.source p.1)
theorem request_eq_some {x : J.E.Name} {b : ℕ} {number : J.E.Dg → Option ℕ} {r : BatchReq Γ.N} :
    J.request x b number = some r ↔ ∃ y, J.order x = some y ∧
      r = ⟨J.preparers y, none, y.r.kept, y.r.fresh, y.r.gates, r.attempts⟩ ∧
      List.Forall₂ (fun p q : Name × Name => nameIn y b number p.1 = some q.1 ∧ nameIn y b number p.2 = some q.2)
        y.r.attempts r.attempts := by
  have key (y : J.D.Order) (p q : Name × Name) :
      (do pure (← nameIn y b number p.1, ← nameIn y b number p.2) : Option (Name × Name)) = some q ↔
        nameIn y b number p.1 = some q.1 ∧ nameIn y b number p.2 = some q.2 := by
    cases nameIn y b number p.1 <;> cases nameIn y b number p.2 <;> simp [Prod.ext_iff]
  constructor
  · intro e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, hl, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact ⟨y, hy, rfl, ((mapM_eq_some _ _ _).1 hl).imp fun p q k => (key y p q).1 k⟩
  · rintro ⟨y, hy, e, hl⟩
    refine Option.bind_eq_some_iff.2 ⟨y, hy, Option.bind_eq_some_iff.2 ⟨r.attempts, ?_, congrArg some e.symm⟩⟩
    exact (mapM_eq_some _ _ _).2 (hl.imp fun p q k => (key y p q).2 k)
theorem nameIn_mono {y : J.D.Order} {b : ℕ} {f g : J.E.Dg → Option ℕ} (e : ∀ rid m, f rid = some m → g rid = some m) {p q : Name}
    (k : nameIn y b f p = some q) : nameIn y b g p = some q := by
  unfold nameIn at k ⊢
  split_ifs at k ⊢ with h0
  · exact k
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 k
    rw [e _ _ hm]; rfl
theorem request_mono {x : J.E.Name} {b : ℕ} {f g : J.E.Dg → Option ℕ} (e : ∀ rid m, f rid = some m → g rid = some m)
    {r : BatchReq Γ.N} (k : J.request x b f = some r) : J.request x b g = some r := by
  obtain ⟨y, hy, hr, hl⟩ := request_eq_some.1 k
  exact request_eq_some.2 ⟨y, hy, hr, hl.imp fun _ _ k => ⟨nameIn_mono e k.1, nameIn_mono e k.2⟩⟩
theorem nameIn_map (φ : ℕ → ℕ) (y : J.D.Order) (b : ℕ) (f : J.E.Dg → Option ℕ) (p : Name) :
    nameIn y (φ b) (fun rid => φ <$> f rid) p = (nameIn y b f p).map (onName φ) := by
  unfold nameIn
  split_ifs
  · rfl
  · beta_reduce; cases f (y.source p.1) <;> rfl
theorem request_map (φ : ℕ → ℕ) (x : J.E.Name) (b : ℕ) (f : J.E.Dg → Option ℕ) :
    J.request x (φ b) (fun rid => φ <$> f rid) = (J.request x b f).map (onBatch φ) := by
  cases e : J.request x b f with
  | some r =>
    obtain ⟨y, hy, hr, hl⟩ := request_eq_some.1 e
    refine request_eq_some.2 ⟨y, hy, by rw [hr]; rfl, ?_⟩
    simp only [onBatch, List.forall₂_map_right_iff]
    exact hl.imp fun p q k => ⟨by rw [nameIn_map, k.1]; rfl, by rw [nameIn_map, k.2]; rfl⟩
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun r' e' => ?_
    obtain ⟨y, hy, -, hl⟩ := request_eq_some.1 e'
    have : ∃ l, List.Forall₂ (fun p q : Name × Name => nameIn y b f p.1 = some q.1 ∧ nameIn y b f p.2 = some q.2)
        y.r.attempts l := by
      generalize y.r.attempts = l₀, r'.attempts = l₁ at hl
      induction hl with
      | nil => exact ⟨[], .nil⟩
      | cons k _ ih =>
        obtain ⟨l, hl⟩ := ih
        rw [nameIn_map, nameIn_map] at k
        obtain ⟨q₁, h₁, -⟩ := Option.map_eq_some_iff.1 k.1
        obtain ⟨q₂, h₂, -⟩ := Option.map_eq_some_iff.1 k.2
        exact ⟨(q₁, q₂) :: l, .cons ⟨h₁, h₂⟩ hl⟩
    obtain ⟨l, hl⟩ := this
    have := (request_eq_some (r := ⟨J.preparers y, none, y.r.kept, y.r.fresh, y.r.gates, l⟩)).2 ⟨y, hy, rfl, hl⟩
    rw [e] at this; cases this

theorem byName_spec {books : List J.Book} {rid : J.E.Dg} {n : ℕ} (e : byName books rid = some n) :
    ∃ B, books[n]? = some B ∧ B.rid = rid ∧ B.out ≠ none := by
  obtain ⟨hn, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  exact ⟨books[n], List.getElem?_eq_getElem hn, of_decide_eq_true hp⟩
theorem byName_lt {books : List J.Book} {rid : J.E.Dg} {n : ℕ} (e : byName books rid = some n) : n < books.length := by
  obtain ⟨B, hB, -⟩ := byName_spec e
  exact (List.getElem?_eq_some_iff.1 hB).1
theorem byName_congr {books books' : List J.Book}
    (e : List.Forall₂ (fun B B' : J.Book => B'.rid = B.rid ∧ B'.out.map hollowOut = B.out.map hollowOut) books books') :
    byName books' = byName books := by
  funext rid
  unfold byName
  induction e with
  | nil => rfl
  | @cons B B' l l' k _ ih =>
    have o : B'.out ≠ none ↔ B.out ≠ none := by
      have := congrArg Option.isSome k.2
      simp only [Option.isSome_map] at this
      simp only [ne_eq, ← Option.not_isSome_iff_eq_none, this]
    simp only [List.findIdx?_cons, ih, k.1, o]

section Congr
variable {φ φ' : ℕ → ℕ} {n : ℕ} (e : ∀ b < n, φ' b = φ b)
include e
theorem onName_congr {x : Name} (k : x.1 < n) : onName φ' x = onName φ x := by rw [onName, onName, e _ k]
theorem onBatch_congr {N : ℕ} {r : BatchReq N} (k : ∀ y ∈ r.attempts, y.1.1 < n ∧ y.2.1 < n) : onBatch φ' r = onBatch φ r := by
  unfold onBatch
  congr 1
  exact List.map_congr_left fun y hy => by rw [onName_congr e (k y hy).1, onName_congr e (k y hy).2]
theorem onRun_congr {r : Request Γ} (k : ∀ x ∈ r.attempts ++ r.gates, x.1 < n) : onRun φ' r = onRun φ r := by
  unfold onRun
  congr 1
  · exact List.map_congr_left fun y hy => onName_congr e (k y (List.mem_append_left _ hy))
  · exact List.map_congr_left fun y hy => onName_congr e (k y (List.mem_append_right _ hy))
theorem onRefusal_congr {y : Refusal Γ} (k : ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < n) : onRefusal φ' y = onRefusal φ y := by
  rw [onRefusal, onRefusal, onRun_congr e k]
theorem minds_congr {p p' : Local Γ} (m : Minds φ n p p') : Minds φ' n p p' where
  inj b hb b' hb' k := m.inj b hb b' hb' (by rwa [e b hb, e b' hb'] at k)
  approves := m.approves
  refused := ⟨m.refused.1.trans (List.map_congr_left fun y hy => (onRefusal_congr e (m.inside.2.2.2 y (List.mem_append_left _ hy))).symm),
    m.refused.2.trans (List.map_congr_left fun l hl => List.map_congr_left fun y hy =>
      (onRefusal_congr e (m.inside.2.2.2 y (List.mem_append_right _ (List.mem_flatten.2 ⟨l, hl, hy⟩)))).symm)⟩
  runs := m.runs.trans (List.map_congr_left fun u hu => by rw [onRun_congr e (m.inside.2.2.1 u hu)])
  within b hb := by
    rw [e b hb]
    refine ⟨fun k j => ((m.within b hb).1 k j).trans ?_, (m.within b hb).2⟩
    cases hh : p.hold k (b, j) with
    | gone | free => rfl
    | bound a => simp only [onHold, onName_congr e (m.inside.1 _ _ _ hh)]
    | locked c =>
      by_cases hk : k = .gate
      · simp only [onHold, if_pos hk]
      · simp only [onHold, if_neg hk, e c (m.inside.2.1 _ _ _ hk hh)]
  outside b' k := m.outside b' fun b hb => e b hb ▸ k b hb
  above := m.above
  inside := m.inside
  placed := m.placed
end Congr

/-! ## A join and a name, written out -/

variable (H : Bytes → Out) (a : Rho × Mat) (s : Pair)
/-- The memory after a join of batch b. -/
def joins (p : Local Γ) (b : ℕ) (r : BatchReq Γ.N) : Local Γ :=
  { p with
    joined := update p.joined b (some true)
    hold := fun k x => if x ∈ partsOf r k ∧ x.1 ≠ b then .locked b else p.hold k x }
theorem rules_join (i : G.H) (reqs : List (BatchReq Γ.N)) (r : BatchReq Γ.N) (p : Local Γ) :
    rules (J := J) H a s i (reqs ++ [r]) (.join i reqs.length) p = pure (.refused, p) ∨
    (rules (J := J) H a s i (reqs ++ [r]) (.join i reqs.length) p = pure (.done, joins p reqs.length r) ∧ i ∉ G.corrupt ∧
      ∀ k, ∀ x ∈ partsOf r k, x.1 ≠ reqs.length → p.hold k x = .free) := by
  simp only [rules, memory, Robust.host, List.map_append, List.map_cons, List.map_nil]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero]
  split_ifs with k
  · refine Or.inr ⟨?_, k.1, fun c x hx hb => ?_⟩
    · simp only [map_pure, update_self]; rfl
    · have := (k.2.2.2.2 c).2 x hx
      rw [if_neg hb] at this
      exact this.1
  · exact Or.inl rfl
end ExactSeeds.Robust.Join.Proof.Start
