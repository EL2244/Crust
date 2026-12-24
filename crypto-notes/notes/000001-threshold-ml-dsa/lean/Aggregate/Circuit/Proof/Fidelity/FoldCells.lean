import Aggregate.Circuit.Proof.Fidelity.FoldSums
import Aggregate.Circuit.Statement.Fidelity.FoldMeaning
open Aggregate.Circuit.Rounds Aggregate.Iop.ClaimFold

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle Aggregate.Iop.FoldGame

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E}

theorem fold_steps : StepsStmt := by
  intro K R E _ _ _ _ _ _ _ X φ ι _ J S fix ord P v hl
  have a : ∀ γ (ks : List ι) Q c, Follows (ClaimFold.rounds S γ P ks Q c) (later X φ ks.length) := by
    intro γ ks
    induction ks with
    | nil =>
      refine fun Q c => .msg _ _ fun a => ?_
      unfold Prot.check
      split_ifs
      · exact .ret _
      · exact .refuse _
    | cons k ks ih => exact fun Q c => .msg _ _ fun a => .draw _ _ _ hl fun r => ih _ _
  have b : ∀ n, Sound 0 (later X φ n) := fun n => by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨by decide, by decide, by decide, by decide, ih⟩
  exact ⟨.draw _ _ _ hl fun γ => a γ ord _ _, by decide, by decide, by decide, by decide, b _⟩

theorem chunks_nil {α : Type} (n f : ℕ) : chunks n f ([] : List α) = [] := by cases f <;> rfl

theorem mem_chunks {α : Type} {n : ℕ} (hn : 0 < n) (f : ℕ) (l : List α) :
    ∀ g ∈ chunks n f l, g ≠ [] ∧ g.length ≤ n ∧ ∀ a ∈ g, a ∈ l := by
  induction f generalizing l with
  | zero => simp [chunks]
  | succ f ih =>
    intro g hg
    unfold chunks at hg
    split_ifs at hg with he
    · simp at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨by simp; exact ⟨hn.ne', fun e => he (by simp [e])⟩, by simp, fun _ => List.mem_of_mem_take⟩
      · exact ⟨(ih _ g hg).1, (ih _ g hg).2.1, fun a ha => List.mem_of_mem_drop ((ih _ g hg).2.2 a ha)⟩

def Early (X : Model K R) (iv : List K) (m : Mach K) (cs : List (List K)) : Prop :=
  m.drawn = false ∧ m.log.headD [] = cs ∧ m.log.tail = [] ∧ m.cap = enter X iv cs ∧
    (cs ≠ [] → m.called = true ∧ m.sq = 0 ∧ m.log = [cs] ∧
      m.buf = bufOut X (cs.headD []) (enter X iv cs.tail))

theorem Early.call {iv m cs} (h : Early X iv m cs) : Early X iv (m.call X) (m.pend :: cs) := by
  obtain ⟨a, b, c, d, -⟩ := h
  subst b
  simp [Early, Mach.call, a, c, d, enter]

theorem early_block {iv} (ws : List K) (m : Mach K) (cs) (f : ℕ) (h : Early X iv m cs)
    (hp : m.pend.length ≤ 16) (hf : (m.pend ++ ws).length ≤ f) :
    Early X iv ((m.absorbAll X ws).boundary X) ((chunks 16 f (m.pend ++ ws)).reverse ++ cs) ∧
      ((m.absorbAll X ws).boundary X).pend = [] := by
  induction ws generalizing m cs f with
  | nil =>
    rw [show m.absorbAll X [] = m from rfl, Mach.boundary]
    rw [List.append_nil] at hf ⊢
    split_ifs with c
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have ne : m.pend.isEmpty = false := by simpa using List.length_pos_iff.1 c
      rw [chunks, ne, List.take_of_length_le hp, List.drop_of_length_le hp, chunks_nil]
      exact ⟨h.call, rfl⟩
    · have z : m.pend = [] := List.length_eq_zero_iff.1 (by omega)
      rw [z, chunks_nil]; exact ⟨h, rfl⟩
  | cons w ws ih =>
    rw [show m.absorbAll X (w :: ws) = (m.absorb X w).absorbAll X ws from rfl]
    simp only [List.length_append, List.length_cons] at hf
    by_cases c : m.pend.length = 16
    · obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have e : m.absorb X w = { m.call X with pend := [w] } := by simp [Mach.absorb, c, Mach.call]
      have := ih (m.absorb X w) (m.pend :: cs) f (e ▸ h.call) (by simp [e]) (by simp [e]; omega)
      have ne : (m.pend ++ w :: ws).isEmpty = false := by simp
      rw [chunks, ne, List.take_left' c, List.drop_left' c]
      simpa [e] using this
    · have e : m.absorb X w = { m with pend := m.pend ++ [w] } := by simp [Mach.absorb, c]
      have := ih (m.absorb X w) cs f (e ▸ h) (by simp [e]; omega) (by simp [e]; omega)
      simpa [e] using this

theorem early_pieces {iv} (ps : List (List K)) (hp : ∀ w ∈ ps, w ≠ [] ∧ w.length ≤ 16) (m : Mach K) (cs)
    (h : Early X iv m cs) (z : m.pend = []) :
    let m' := ps.foldl (fun m ws => (m.absorbAll X ws).boundary X) m
    Early X iv m' (ps.reverse ++ cs) ∧ m'.pend = [] := by
  induction ps generalizing m cs with
  | nil => exact ⟨h, z⟩
  | cons w ps ih =>
    obtain ⟨a, b⟩ := hp w List.mem_cons_self
    have := early_block w m cs 16 h (by simp [z]) (by simpa [z] using b)
    rw [z, List.nil_append, chunks, show w.isEmpty = false by simpa using a, List.take_of_length_le b,
      List.drop_of_length_le b, chunks_nil] at this
    simpa using ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) _ _ this.1 this.2

theorem spelled_len {J n : ℕ} {P : Fin J → Fin n → E} {v ls} (h : Spelled X φ P v ls) (j : Fin J) :
    (ls j).length = n + 1 ∧ (∀ e ∈ ls j, e.length = 4) ∧
      (ls j).map (el X φ) = (List.ofFn (P j)).reverse ++ [v j] := by
  have := h j
  refine ⟨by simpa using this.length_eq.symm, ?_⟩
  generalize (List.ofFn (P j)).reverse ++ [v j] = l, ls j = t at this
  induction this with
  | nil => simp
  | cons a _ ih => simpa [a.1, a.2] using ih

omit [Field K] in
theorem length_flatten4 (g : List (List K)) (h : ∀ e ∈ g, e.length = 4) :
    g.flatten.length = 4 * g.length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp [h a List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    ring

theorem pieces_ok {J n : ℕ} {P : Fin J → Fin n → E} {v ls} (h : Spelled X φ P v ls) :
    ∀ w ∈ pieces ls, w ≠ [] ∧ w.length ≤ 16 := by
  intro w hw
  simp only [pieces, List.mem_flatMap, List.mem_map, List.mem_ofFn] at hw
  obtain ⟨_, ⟨j, rfl⟩, g, hg, rfl⟩ := hw
  obtain ⟨a, b, c⟩ := mem_chunks (by norm_num) _ _ g hg
  have := length_flatten4 g fun e he => (spelled_len h j).2.1 e (c e he)
  have := List.length_pos_iff.2 a
  exact ⟨List.length_pos_iff.1 (by omega), by omega⟩

theorem el_inj {e e' : List K} (h : e.length = 4) (h' : e'.length = 4) (q : el X φ e = el X φ e') :
    e = e' := by
  have q : elem X e = elem X e' := φ.toRingHom.injective q
  have := X.free (fun p => e.getD p 0 - e'.getD p 0) (by
    simp only [map_sub, sub_mul, sum_sub_distrib]; exact sub_eq_zero.2 q)
  refine List.ext_getElem (h.trans h'.symm) fun i a b => ?_
  have := this i (h ▸ a)
  rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, sub_eq_zero] at this

omit [Field K] in
theorem pieces_flatten {J : ℕ} (ls : Fin J → List (List K)) :
    (pieces ls).flatten = (List.ofFn ls).flatten.flatten := by
  unfold pieces
  induction List.ofFn ls with
  | nil => rfl
  | cons l t ih =>
    rw [List.flatMap_cons, List.flatten_append, ih, List.flatten_cons, List.flatten_append,
      ← List.flatten_flatten, chunks_flatten (by norm_num) _ _ le_rfl]

theorem fold_parse : ParseStmt := by
  intro K R E _ _ _ _ _ X φ J n P P' v v' ls ls' kk kk' h h' hk
  have a := spelled_len h
  have a' := spelled_len h'
  have l1 : (List.ofFn ls).map List.length = (List.ofFn ls').map List.length := by
    rw [List.map_ofFn, List.map_ofFn]; congr 1; funext j; exact (a j).1.trans (a' j).1.symm
  have f4 {P : Fin J → Fin n → E} {v ls} (h : Spelled X φ P v ls) :
      ∀ x ∈ (List.ofFn ls).flatten.map List.length, x = 4 := by
    simp only [List.mem_map, List.mem_flatten, List.mem_ofFn]
    rintro _ ⟨e, ⟨_, ⟨j, rfl⟩, he⟩, rfl⟩; exact (spelled_len h j).2.1 e he
  have l2 : (List.ofFn ls).flatten.map List.length = (List.ofFn ls').flatten.map List.length := by
    rw [List.eq_replicate_of_mem (f4 h), List.eq_replicate_of_mem (f4 h')]
    simp only [List.length_map, List.length_flatten, l1]
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := List.append_inj e hk
    rw [pieces_flatten, pieces_flatten] at e2
    obtain rfl : ls = ls' := List.ofFn_injective
      (List.eq_iff_flatten_eq.2 ⟨List.eq_iff_flatten_eq.2 ⟨e2, l2⟩, l1⟩)
    have (j : Fin J) := List.append_inj' ((a j).2.2.symm.trans (a' j).2.2) rfl
    exact ⟨e1, funext fun j => List.ofFn_injective (List.reverse_injective (this j).1),
      funext fun j => by simpa using (this j).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    congr 3
    funext j
    refine List.ext_getElem ((a j).1.trans (a' j).1.symm) fun i b c => ?_
    have := congrArg (·[i]?) ((a j).2.2.trans (a' j).2.2.symm)
    simp only [List.getElem?_map, List.getElem?_eq_getElem b, List.getElem?_eq_getElem c,
      Option.map_some, Option.some.injEq] at this
    exact el_inj ((a j).2.1 _ (List.getElem_mem b)) ((a' j).2.1 _ (List.getElem_mem c)) this

variable {T : Sorts}

noncomputable def played (X : Model K R) (φ : R →ₐ[K] E) (f : Fold T E) :
    List (List K × (Fin 224 → K)) → State (Fin (f.MU + f.M + 6)) E
  | [] => ⟨0, [], 0, 0⟩
  | [c] => ⟨el X φ [c.2 0, c.2 1, c.2 2, c.2 3], order f.MU f.M f.Cz,
      fill (zOf f.MU f.M f.Cz) ClaimFold.bit fun _ => 0, batch (el X φ [c.2 0, c.2 1, c.2 2, c.2 3]) f.v⟩
  | c :: d :: older =>
    let s := played X φ f (d :: older)
    let e := el X φ [c.2 0, c.2 1, c.2 2, c.2 3]
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e,
        ClaimFold.nextClaim s.claim (el X φ (c.1.take 4)) (el X φ (c.1.drop 4)) e⟩

theorem state_played {F : Reader T E} {D ch cs} (f : Fold T E) (h : Carries X φ F D ch cs) :
    ch.round + 1 = cs.length ∧
      ∀ u, D ch.last = some u → state F f ch (ch.vals D) (F.draw u) = played X φ f cs := by
  induction h with
  | first st c h => exact ⟨rfl, fun u hu => by rw [h u hu]; rfl⟩
  | @next ch older k m c _ hs hp hd ih =>
    obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.1 hs
    obtain _ | ⟨d, older⟩ := older
    · simp at ih
    refine ⟨by simp [Chain.round, ih.1], fun u hu => ?_⟩
    simp only [state, Chain.vals, played, List.tail_cons, List.headD_cons, hu0, Option.elim_some,
      ih.2 u0 hu0, hp, hd u hu]
    cases (played X φ f (d :: older)).todo <;> rfl

theorem absorb_small (ws : List K) (m : Mach K) (h : m.pend.length + ws.length ≤ 16) :
    m.absorbAll X ws = { m with pend := m.pend ++ ws } := by
  induction ws generalizing m with
  | nil => simp [Mach.absorbAll]
  | cons w ws ih =>
    simp only [List.length_cons] at h
    have e : m.absorb X w = { m with pend := m.pend ++ [w] } := by
      simp [Mach.absorb, show m.pend.length ≠ 16 by omega]
    rw [show m.absorbAll X (w :: ws) = (m.absorb X w).absorbAll X ws from rfl, ih _ (by simp [e]; omega), e]
    simp

theorem element_small (e : List K) (m : Mach K) (he : e.length = 4) (h : m.pend.length ≤ 12) :
    m.element X e = { m with pend := m.pend ++ e } := by
  rw [Mach.element, if_neg (by omega), absorb_small _ _ (by omega)]

theorem take_buf (ws cap : List K) : (bufOut X ws cap).take 4 =
    [(bufOut X ws cap).getD 0 0, (bufOut X ws cap).getD 1 0, (bufOut X ws cap).getD 2 0,
      (bufOut X ws cap).getD 3 0] := by
  simp [bufOut, List.range_succ]

theorem runs_later [Fintype E] (f : Fold T E) (iv : List K) (γ : E) (ks : List (Fin (f.MU + f.M + 6)))
    (Q c) (m : Mach K) (out m') (hp : m.pend = []) (hd : m.drawn = true) (hc : m.cap = cv X iv m.log)
    (hn : m.log ≠ []) (hs : played X φ f (cells X iv m.log).reverse = ⟨γ, ks, Q, c⟩)
    (h : Runs X (ClaimFold.rounds f.S γ f.P ks Q c) (later X φ ks.length) m out m') :
    ∃ rs, rs.length = ks.length ∧ (∀ r ∈ rs, ∃ ws, r = [ws] ∧ ws.length = 8) ∧ m'.ended = rs ++ m.log ∧
      let s := played X φ f (cells X iv m'.ended).reverse
      out.1 = s.Q ∧ out.2 * ClaimFold.weight f.S s.γ f.P s.Q = s.claim := by
  induction ks generalizing Q c m with
  | nil =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 4 := hl
      by_cases t : el X φ ws * ClaimFold.weight f.S γ f.P Q = c
      · simp only [Prot.check, if_pos t] at h
        cases h
        have e : (absorbs X [.e 1, .boundary] m ws).ended = m.log := by
          have : 0 < ws.length := by omega
          simp [absorbs, Op.run, Op.len, List.take_of_length_le hl.le, element_small ws m hl (by simp [hp]),
            Mach.boundary, hp, this, Mach.call, hd, Mach.ended]
        exact ⟨[], rfl, by simp, e, by rw [e, hs]; exact ⟨rfl, t⟩⟩
      · simp only [Prot.check, if_neg t] at h
        cases h
  | cons k ks ih =>
    cases h with
    | msg ws hl h =>
      have hl : ws.length = 8 := hl
      cases h with
      | @draw _ _ _ _ _ _ _ _ er m₁ _ _ hq h =>
        have e : absorbs X [.e 2] m ws = { m with pend := ws } := by
          simp [absorbs, Op.run, Op.len, List.range_succ, List.take_of_length_le hl.le,
            element_small (ws.take 4) m (by simp [hl]) (by simp [hp]), hp,
            List.take_of_length_le (show (ws.drop 4).length ≤ 4 by simp [hl])]
          rw [element_small _ _ (by simp [hl]) (by simp [hl])]; simp
        have p : 0 < ws.length := by omega
        simp only [e, squeezes, Mach.squeeze, p, true_or, if_true, Mach.call, hd] at hq
        simp only [show ¬¬(1 ≤ 4 ∧ 4 ≤ 7) by decide, if_false, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, List.append_nil, List.drop_zero] at hq
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨d, older, eo⟩ : ∃ d older, (cells X iv m.log).reverse = d :: older := by
          obtain ⟨a, l, hm⟩ := List.exists_cons_of_ne_nil hn
          simp [hm, cells]
        obtain ⟨rs, a, b, c', d'⟩ := ih _ _ _ rfl rfl (by simp [cv, enter, hc]) (by simp) (by
          rw [eo] at hs
          simp [cells, eo, played, hs, ahead, squeezes, take_buf, stream, enter, hc]
          congr!) h
        exact ⟨rs ++ [[ws]], by simp [a], fun r hr => (List.mem_append.1 hr).elim (b r)
          fun hr => ⟨ws, by simpa using hr, hl⟩, by simpa using c', d'⟩

theorem fold_cells : CellsStmt := by
  intro K R E _ _ _ _ _ _ X φ T f salt lv kk out m ⟨_, ls, hs, h⟩
  have e0 := early_block (X := X) (iv := ivFs X salt (lv + 1)) (X.wd (6 * f.k) :: kk)
    (.init X salt (lv + 1)) [] (kk.length + 1) (by simp [Early, Mach.init, enter]) (by simp [Mach.init])
    (by simp [Mach.init])
  obtain ⟨⟨a, -, -, d, e⟩, z⟩ := early_pieces _ (pieces_ok hs) _ _ e0.1 e0.2
  set cs := (chunks 16 (kk.length + 1) (X.wd (6 * f.k) :: kk) ++ pieces ls).reverse with hcs
  have ec : (pieces ls).reverse ++ ((chunks 16 (kk.length + 1)
      ((Mach.init X salt (lv + 1)).pend ++ X.wd (6 * f.k) :: kk)).reverse ++ []) = cs := by
    simp [hcs, Mach.init]
  rw [ec] at d e
  obtain ⟨e1, e2, e3, e4⟩ := e (by simp [hcs, chunks])
  change (opened X salt lv kk ls).drawn = _ at a
  change (opened X salt lv kk ls).cap = _ at d
  change (opened X salt lv kk ls).called = _ at e1
  change (opened X salt lv kk ls).sq = _ at e2
  change (opened X salt lv kk ls).log = _ at e3
  change (opened X salt lv kk ls).buf = _ at e4
  change (opened X salt lv kk ls).pend = _ at z
  generalize opened X salt lv kk ls = m0 at *
  cases h with
  | @draw _ _ _ _ _ _ _ _ g m₁ _ _ hq h =>
    simp only [squeezes, Mach.squeeze, z, e1, e2] at hq
    simp at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨rs, r1, r2, r3, r4⟩ := runs_later f (ivFs X salt (lv + 1)) _ _ _ _ _ _ _ rfl rfl
      (by simp [cv, d, e3]) (by simp [e3])
      (by simp [cells, e3, e4, played, ahead, squeezes, take_buf, stream, cv]) h
    refine ⟨⟨ls, rs, hs, r1, r2, by simpa [e3, hcs] using r3⟩, fun F D ch hc => ?_⟩
    obtain ⟨c1, c2⟩ := state_played f hc
    refine ⟨?_, fun u hu => by rw [c2 u hu]; exact r4⟩
    have len : ∀ l, (cells X (ivFs X salt (lv + 1)) l).length = l.length := fun l => by
      induction l <;> simp [cells, *]
    simp [len, r3, e3, r1] at c1
    exact c1

end Aggregate.Iop.Fidelity.Fold
