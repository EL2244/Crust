import ExactSeeds.Joined.Proof.UsableSweep
/-! # Control: a carried part is locked by its name

Two inputs carry one kept part, which they name by the name of the batch that made it and its index. A party that takes the first
refuses the second. If the join left the part free, the rules would let the second pass too. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup Proof
open Shares (Engine)
open Protocol (Local MayJoin partsOf)
open ExactSeeds.Proof (leaves_bind leaves_then leaves_mono joinAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H}

/-- The input carries kept part `k` of the batch with the name `rid`. -/
def CarriesKept (x : J.E.Name) (rid : J.E.Dg) (k : ℕ) : Prop :=
  ∃ y ∈ J.order x, ∃ p ∈ y.r.attempts, p.1.1 ≠ 0 ∧ y.source p.1.1 = rid ∧ p.1.2 = k
theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {l' : List β} (h : l.mapM f = some l') {p} (m : p ∈ l) :
    ∃ q ∈ l', f p = some q := by
  induction l generalizing l' with
  | nil => cases m
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨q, hq, e⟩ := ih hys m
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩
theorem request_carries {x b number r rid k} (h : J.request x b number = some r) (c : CarriesKept x rid k) :
    ∃ n, number rid = some n ∧ (n, k) ∈ partsOf r .kept := by
  obtain ⟨y, hy, p, hp, ne, rfl, rfl⟩ := c
  simp only [request, show J.order x = some y from hy, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨as, has, rfl⟩ := h
  obtain ⟨q, hq, f⟩ := mapM_mem has hp
  simp only [Option.bind_eq_some_iff, Option.some.injEq, if_neg ne] at f
  obtain ⟨q₁, f₁, q₂, -, rfl⟩ := f
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 f₁
  exact ⟨n, hn, List.mem_map.2 ⟨_, hq, rfl⟩⟩
theorem byName_lt {books : List J.Book} {rid n} (h : byName books rid = some n) : n < books.length :=
  (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem byName_new (books : List J.Book) {B : J.Book} (new : B.out = none) : byName (books ++ [B]) = byName books := by
  funext rid
  simp only [byName, List.findIdx?_append, List.findIdx?_cons, List.findIdx?_nil, new]
  simp

/-- What a start can answer, and the state that it leaves. -/
theorem start_cases (x : J.E.Name) : Leaves (fun y => (y.1 = .refused ∧ y.2 = st) ∨ ∃ r rid macs,
    J.request x (st.party i).books.length (byName (st.party i).books) = some r ∧
    MayJoin Γ (alone ((st.party i).mem.reqs ++ [r]) (st.party i).mind) i (st.party i).books.length r ∧ y.1 = .named rid macs ∧
    y.2 = st.put i { st.party i with
      mind := joinAt (st.party i).mind (st.party i).books.length r
      books := (st.party i).books ++ [⟨x, (st.party i).salts, rid, r, none⟩] }) (host H C a s streams (.inr (.start i x)) st) := by
  simp only [host]
  cases e : J.request x (st.party i).books.length (byName (st.party i).books) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some r =>
    have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
    simp only [Option.elim_some]
    rw [l, rules_join, ← l, pure_bind]
    split_ifs with m
    · refine leaves_then fun o => ?_
      rcases o with _ | ⟨rid, macs⟩
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨r, rid, macs, rfl, m.2, rfl, rfl⟩]
    · exact .inl ⟨rfl, rfl⟩

/-- **A carried part serves one batch.** From each state and on all answers of the engine, a party that takes an input which carries a kept
part refuses the next input that carries this part. -/
theorem second_refused {x x' : J.E.Name} {rid k} (c : CarriesKept x rid k) (c' : CarriesKept x' rid k) :
    Leaves (fun y : J.Answer × J.Answer => y.1 = .refused ∨ y.2 = .refused) (do
      let y ← host H C a s streams (.inr (.start i x)) st
      let y' ← host H C a s streams (.inr (.start i x')) y.2
      pure (y.1, y'.1)) := by
  refine leaves_bind (start_cases x) ?_
  rintro ⟨o, st'⟩ (⟨rfl, -⟩ | ⟨r, g, macs, e, -, -, rfl⟩)
  · exact leaves_then fun _ => .inl rfl
  refine leaves_bind (start_cases x') ?_
  rintro ⟨o', _⟩ (⟨rfl, -⟩ | ⟨r', _, _, e', m, -, -⟩)
  · exact .inr rfl
  exfalso
  simp only [State.put, update_self, List.length_append, List.length_singleton] at e' m
  rw [byName_new _ rfl] at e'
  obtain ⟨n, hn, p⟩ := request_carries e c
  obtain ⟨n', hn', p'⟩ := request_carries e' c'
  obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
  have lt := byName_lt hn
  have free := (m.2.2.2.2 .kept).2 _ p'
  rw [if_neg (by dsimp only; omega)] at free
  have : n ≠ (st.party i).books.length := lt.ne
  simp [alone, joinAt, p, this] at free

/-- **Without the lock the rules let it pass.** Let a party be free to join batch `b` on the request `r`, which carries all its parts. If the
join marks the batch and locks nothing, the party is then free to join batch `b + 1` on the same request. -/
theorem unlocked_joins {reqs : List (BatchReq Γ.N)} {p : Local Γ.N} {r : BatchReq Γ.N}
    (m : MayJoin Γ (alone (reqs ++ [r]) p) i reqs.length r) (carried : ∀ k, ∀ x ∈ partsOf r k, x.1 < reqs.length)
    (next : p.joined (reqs.length + 1) = none) :
    MayJoin Γ (alone (reqs ++ [r] ++ [r]) { p with joined := update p.joined reqs.length (some true) }) i (reqs.length + 1) r ∧
    ((∃ k x, x ∈ partsOf r k) → ¬ MayJoin Γ (alone (reqs ++ [r] ++ [r]) (joinAt p reqs.length r)) i (reqs.length + 1) r) := by
  refine ⟨⟨m.1, m.2.1, by simpa [alone] using next, m.2.2.2.1, fun k => ⟨(m.2.2.2.2 k).1, fun x hx => ?_⟩⟩, fun ⟨k, x, hx⟩ m' => ?_⟩
  · have lt := carried k x hx
    have := (m.2.2.2.2 k).2 x hx
    rw [if_neg lt.ne] at this
    rw [if_neg (by omega)]
    refine ⟨this.1, ?_⟩
    simpa [alone, Protocol.State.From, List.getElem?_append_left, lt] using this.2
  · have lt := carried k x hx
    have := (m'.2.2.2.2 k).2 x hx
    rw [if_neg (by omega)] at this
    simp [alone, joinAt, hx, lt.ne] at this
/-- The premises of `unlocked_joins` can be met if all holders prepare and the online set is not fixed. -/
theorem unlocked_met (all : Γ.M = Γ.N) (open' : Γ.fixed = false) (i : Fin Γ.N) :
    ∃ (reqs : List (BatchReq Γ.N)) (p : Local Γ.N) (r : BatchReq Γ.N), MayJoin Γ (alone (reqs ++ [r]) p) i reqs.length r ∧
      (∀ k, ∀ x ∈ partsOf r k, x.1 < reqs.length) ∧ p.joined (reqs.length + 1) = none ∧ ∃ k x, x ∈ partsOf r k := by
  refine ⟨[⟨univ, none, 1, 1, 0, []⟩], ⟨[], [], fun _ _ => .free, fun _ => false, fun _ => none, []⟩,
    ⟨univ, none, 0, 0, 0, [((0, 0), (0, 0))]⟩, ⟨mem_univ _, by simp [all], rfl, by simp [open'], fun k => ?_⟩, fun k => ?_, rfl,
    .kept, (0, 0), by simp [partsOf]⟩ <;> cases k <;> simp [partsOf, alone, Protocol.State.From]
/-- A start that the rules allow is taken whenever the engine takes it. -/
theorem start_taken {x : J.E.Name} {r} (e : J.request x (st.party i).books.length (byName (st.party i).books) = some r) (hi : i ∉ C)
    (m : MayJoin Γ (alone ((st.party i).mem.reqs ++ [r]) (st.party i).mind) i (st.party i).books.length r) :
    Prod.fst <$> host H C a s streams (.inr (.start i x)) st =
      (fun o => o.elim .refused fun y => .named y.1 y.2) <$> engine (.start (J.holder i) x ()) := by
  have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
  simp only [host, e, Option.elim_some]
  rw [l, rules_join, ← l, pure_bind, if_pos ⟨hi, m⟩]
  simp only [map_bind, map_eq_pure_bind, bind_assoc]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨rid, macs⟩ <;> rfl
end ExactSeeds.Joined.Witness
