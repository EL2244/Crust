import KeyMoves.Proof.SetupHide
import KeyMoves.Proof.SetupLoads
import KeyMoves.Proof.KeyedReal

/-! # Admitted set-ups: agreement and hidden keys -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p j : ℕ} {su : T.Name} {x : Setup T} {K : Com T}

/-- What all that have admitted `su` hold. `x₀` is the common task, with the keys as the honest members hold them. -/
structure Agreed (D : Design T) (st : State T) (tr : List (State T)) (su : T.Name) (x₀ : Setup T) (pair : ℕ → ℕ → Key T) : Prop where
  adm : x₀.K.Admissible D
  fits : (D.forest x₀.K x₀.kind x₀.L).Fits D x₀.L x₀.K x₀.kind
  lines : x₀.L ⊆ x₀.K.all
  name : ∃ heard list, su = suOf D x₀.K x₀.kind x₀.L heard list
  members : ∀ l ∈ x₀.L \ x₀.K.bad D, ∃ q, x₀.K.line l = some (q, q) ∧ (st.place q).seat = some (x₀.K, l)
  holds : ∀ s ∈ st :: tr, ∀ p x K j, (s.place p).setups su = some x → (s.place p).seat = some (K, j) → K = x₀.K ∧ x.K = x₀.K ∧ x.kind = x₀.kind ∧ x.L = x₀.L ∧
    j ∈ x₀.L \ x₀.K.bad D ∧ (∀ U ∈ (D.forest x₀.K x₀.kind x₀.L).family, j ∉ U → x.node U = x₀.node U) ∧
    ∀ l ∈ (x₀.L \ x₀.K.bad D).erase j, x.pair l = pair (min j l) (max j l)
  named : ∀ s ∈ st :: tr, su ∈ s.past.admitted → ∀ x : Setup T, x.K = x₀.K → x.L = x₀.L → ∀ U ∈ (D.forest x₀.K x₀.kind x₀.L).family,
    namedSeeds D s su x U = x₀.node U
  seeds : ∀ U ∈ (D.forest x₀.K x₀.kind x₀.L).family, x₀.K.bad D ∩ x₀.L ⊆ U → ¬ st.Knows D (x₀.node U)
  pairs : ∀ a ∈ x₀.L \ x₀.K.bad D, ∀ b ∈ x₀.L \ x₀.K.bad D, a < b → ¬ st.Knows D (pair a b)
section
variable {kind kind' : Kind} {L L' : Finset ℕ} {K' : Com T} {rid rid' : T.Name} {list list' : List ((ℕ × ℕ) × T.Name)} {who who' : ℕ → ℕ × ℕ × Run T}
theorem Accord.wrote (c : Accord D st tr su K kind L rid list who) (e : st.past.accepted su j = some x) :
    j ∈ L \ K.bad D ∧ x = ⟨K, kind, L, rid, (who j).2.2.pairKey D, (who j).2.2.node, false⟩ := by
  obtain ⟨-, -, s, -, r, -, a⟩ := c.run j (c.only j x e)
  exact ⟨c.only j x e, by rw [Option.some.inj (e.symm.trans a), Run.written, s.sets, r]⟩
theorem Accord.least (c : Accord D st tr su K kind L rid list who) {U} (hU : U ∈ (D.forest K kind L).family) :
    ∃ i ∈ L \ K.bad D, i ∉ U ∧ (rising (L \ (K.bad D ∪ U))).head? = some i := by
  have := c.fits.holders c.adm.1 hU; have := c.adm.2
  obtain ⟨a, ha, hb⟩ := exists_mem_notMem_of_card_lt_card (s := K.bad D) (t := L \ U) (by omega)
  have : a ∈ rising (L \ (K.bad D ∪ U)) := mem_rising.2 (by simp_all)
  rcases e : rising (L \ (K.bad D ∪ U)) with _ | ⟨i, l⟩
  · simp [e] at this
  · have : i ∈ L \ (K.bad D ∪ U) := mem_rising.1 (by simp [e])
    exact ⟨i, by simp_all, by simp_all, rfl⟩
theorem Accord.unique (hH : Injective D.H) {tr'} (c : Accord D st tr su K kind L rid list who) (c' : Accord D s tr' su K' kind' L' rid' list' who') :
    K' = K ∧ kind' = kind ∧ L' = L := by
  obtain ⟨_, e⟩ := c.task; obtain ⟨_, e'⟩ := c'.task
  have := c'.name.symm.trans c.name
  simp only [e, e', hH.eq_iff, Word.su.injEq, Word.rid.injEq, Task.setup.injEq] at this
  exact this.1.1
theorem Accord.pair_eq (hH : Injective D.H) (c : Accord D st tr su K kind L rid list who) {a b} (ha : a ∈ L \ K.bad D) (hb : b ∈ L \ K.bad D) (ne : a ≠ b) :
    (who a).2.2.pairKey D b = (who b).2.2.pairKey D a := by
  obtain ⟨-, -, -, m, r, -⟩ := c.run a ha
  obtain ⟨-, -, -, m', r', -⟩ := c.run b hb
  simp only [Run.pairKey, m, m', r, r', (c.ends hH ha hb ne).1, min_comm a b, max_comm a b]
theorem Accord.node_eq (hH : Injective D.H) (c : Accord D st tr su K kind L rid list who) {a b U} (ha : a ∈ L \ K.bad D) (hb : b ∈ L \ K.bad D)
    (hU : U ∈ (D.forest K kind L).family) (na : a ∉ U) (nb : b ∉ U) : (who a).2.2.node U = (who b).2.2.node U := by
  by_cases e : a = b
  · rw [e]
  · exact (c.ends hH ha hb e).2 U hU na nb
end

theorem Trace.agreed (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : su ∈ st.past.admitted) : ∃ x₀ pair, Agreed D st tr su x₀ pair := by
  obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH e
  let node (U) := (((rising (L \ (K.bad D ∪ U))).head?.bind (st.past.accepted su)).map (·.node U)).getD (.own 0)
  have is {U i} (hU : U ∈ (D.forest K kind L).family) (hi : i ∈ L \ K.bad D) (ni : i ∉ U) : (who i).2.2.node U = node U := by
    obtain ⟨a, ha, na, hd⟩ := c.least hU
    simp only [node, hd, Option.bind_some, (c.run a ha).2.2.2.2.2.2, Option.map_some, Option.getD_some, Run.written]
    exact c.node_eq hH hi ha hU ni na
  refine ⟨⟨K, kind, L, rid, fun _ => .own 0, node, false⟩, fun a b => (who a).2.2.pairKey D b, c.adm, c.fits, c.lines, ?_, c.seats, ?_, ?_, ?_, ?_⟩
  · obtain ⟨heard, e⟩ := c.task; exact ⟨heard, list, by rw [c.name, e]; rfl⟩
  · intro s hs p x K' j ex eK
    obtain ⟨pre, -, h'⟩ := h.upTo hs
    obtain ⟨rfl, a⟩ := h'.setup_ok hH ex eK
    obtain ⟨hj, b⟩ := c.wrote ((h.earlier hH hs).accepted _ _ _ a)
    simp only [Setup.mk.injEq] at b
    obtain ⟨b1, b2, b3, -, b4, b5, -⟩ := b
    refine ⟨b1, b1, b2, b3, hj, fun U hU nj => b5 ▸ is hU hj nj, fun l hl => ?_⟩
    rw [b4]; rcases le_total j l with o | o
    · simp only [min_eq_left o, max_eq_right o]
    · simp only [min_eq_right o, max_eq_left o]; exact c.pair_eq hH hj (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm
  · intro s hs es x eK eL U hU
    obtain ⟨pre, -, h'⟩ := h.upTo hs
    obtain ⟨_, _, _, _, _, who', c'⟩ := h'.accord hH es
    obtain ⟨rfl, rfl, rfl⟩ := c.unique hH c'
    obtain ⟨a, ha, na, hd⟩ := c.least hU
    have e := (c'.run a ha).2.2.2.2.2.2
    simp only at eK eL
    simp only [namedSeeds, node, eK, eL, hd, Option.bind_some, e, (h.earlier hH hs).accepted _ _ _ e]
  · intro U hU hC
    obtain ⟨a, ha, na, -⟩ := c.least hU
    have := c.seed_hidden hH h ha hU hC na
    rwa [is hU ha na] at this
  · exact fun a ha b hb lt => c.pair_hidden hH h ha (mem_erase.2 ⟨lt.ne', hb⟩)
theorem setupAgrees : SetupAgrees := fun T D C hH => always_of_trace fun st tr h => by
  refine ⟨fun su e => ?_, fun su j x ⟨e, w⟩ => ?_, fun p su x K j e eK => ?_⟩
  · obtain ⟨_, _, _, _, _, j, x, -, a, -⟩ := h.record hH e; exact ⟨j, x, e, a⟩
  · obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH e
    obtain ⟨hj, rfl⟩ := c.wrote w
    refine ⟨hj, c.shut, fun U hU => c.fits.holders c.adm.1 hU, fun l hl => ?_⟩
    have a := (c.run l hl).2.2.2.2.2.2
    refine ⟨_, ⟨e, a⟩, ?_⟩
    rw [(c.wrote a).2]
    exact ⟨rfl, fun ne => c.pair_eq hH hl hj ne, fun U hU nj nl => c.node_eq hH hl hj hU nl nj⟩
  · obtain ⟨a, b⟩ := h.setup_ok hH e eK
    exact ⟨a, h.admitted List.mem_cons_self e, _, b, rfl⟩
theorem setupHides : SetupHides := fun T D C hH => always_of_trace fun st tr h su j x ⟨e, w⟩ => by
  obtain ⟨K, kind, L, rid, list, who, c⟩ := h.accord hH e
  obtain ⟨hj, rfl⟩ := c.wrote w
  exact ⟨fun l hl => c.pair_hidden hH h hj hl, fun U hU nj hC => c.seed_hidden hH h hj hU hC nj⟩
theorem worksAgree : WorksAgree := fun T D C hH => always_of_trace fun st tr h p q kid w e => by
  obtain ⟨K, j, hK⟩ := h.work_seat hH (.head _) e
  obtain ⟨-, -, x, a, b, -⟩ := h.work_ok hH (.head _) e hK
  exact ⟨h.admitted (.head _) a b, fun w' e' => h.work_eq hH (.head _) (.head _) e e'⟩

end KeyMoves
