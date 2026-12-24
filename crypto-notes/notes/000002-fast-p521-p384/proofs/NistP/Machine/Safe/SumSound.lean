import NistP.Machine.Safe.StepSound
/-! # Soundness of applying a contract, and of runs -/
namespace Isa.Safe
open Isa.Core X86 Sym

variable {g : Cfg} {cx : Cx} {γ γ' : Nat → W} {n n' : Nat} {N : Names} {S : St} {s : State} {r0 : Loc → W} {μ : BaseMap}

theorem peekA_is (R : Rel g cx r0 γ S s) (pl : Place) :
    (peekA S g.nD μ pl).Is cx γ S.N.next (placeVal g.nD μ cx.β s pl) := by
  cases pl with
  | reg l => exact R.regs l
  | cell b k =>
    simp only [peekA, placeVal]
    split
    · rename_i b' d e
      simp only [e]
      split
      · cases q : S.cell b' (d / 8 + k) with
        | none => trivial
        | some v => rw [show d + 8 * k = 8 * (d / 8 + k) by omega]; exact (R.cells _ _ v q).2
      · trivial
    · trivial

theorem ins_is (R : Rel g cx r0 γ S s) (c : Contract) (i : Nat) :
    ((c.inPlaces.map (peekA S g.nD μ)).getD i .top).Is cx γ S.N.next ((c.ins g.nD μ cx.β s).getD i 0) := by
  simp only [Contract.ins, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c.inPlaces[i]? with
  | none => trivial
  | some pl => exact peekA_is R pl

theorem eq_of_exact (h : N.Ok cx γ) {o : Off} {v : Nat} (e : N.exact o = some v) : o.val γ = BitVec.ofNat 64 v := by
  rw [← h.exact e]; simp

theorem fixedOk_at (R : Rel g cx r0 γ S s) {e : Place × Val} {x y} (h : fixedOk S g.nD μ e = true) :
    e.2.At cx.env g.nD μ cx.β x y (placeVal g.nD μ cx.β s e.1) := by
  have i := peekA_is (μ := μ) R e.1
  unfold fixedOk at h
  split at h
  · rename_i a b
    rw [a]; rw [b] at i
    show _ = _
    rw [i.2, eq_of_exact R.names (beq_iff_eq.1 h)]; simp
  · rename_i a b
    rw [a]; rw [b] at i
    exact beq_iff_eq.1 h ▸ i
  · rename_i a b
    rw [a]; rw [b] at i
    simp only [Val.At]
    split at h
    · rename_i q
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [q]
      rw [i.2, eq_of_exact R.names h.2, h.1]; rfl
    · cases h
  · rename_i a; rw [a]; trivial
  · cases h

theorem valA_is {ins : List AV} {x y : List W} (h : ∀ i, (ins.getD i .top).Is cx γ n (x.getD i 0)) {v : Val} {w : W}
    (a : v.At cx.env g.nD μ cx.β x y w) : (valA g.nD μ ins v).Is cx γ n w := by
  cases v with
  | c v => exact ⟨trivial, a⟩
  | code j => exact a
  | ptr b off =>
    simp only [valA, Val.At] at a ⊢
    split
    · rename_i e; rw [e] at a; exact ⟨trivial, a⟩
    · trivial
  | inp i => exact (show w = x.getD i 0 from a) ▸ h i
  | _ => trivial

def Both (g : Cfg) (cx : Cx) (γ : Nat → W) (n : Nat) (t : Trie AV × Trie (Trie AV)) (s : State) : Prop :=
  RegsAre cx γ n t.1 s.reg ∧ CellsAre g cx γ n t.2 s.mem

theorem putA_both {t pl v} (h : Both g cx γ n t s) (i : AV.Is cx γ n v (placeVal g.nD μ cx.β s pl)) :
    Both g cx γ n (putA g μ t.1 t.2 pl v) s := by
  cases pl with
  | reg l =>
    refine ⟨fun y => ?_, h.2⟩
    simp only [putA, Trie.get_set]
    split
    · subst y; exact i
    · exact h.1 y
  | cell b k =>
    simp only [putA, placeVal] at i ⊢
    split
    · rename_i b' d e
      rw [e] at i
      split
      · rename_i q
        refine ⟨h.1, fun b2 k2 w c => ?_⟩
        rw [cellOf_set] at c
        split at c
        · rename_i z
          obtain ⟨rfl, rfl⟩ := z
          cases c
          rw [show 8 * (d / 8 + k) = d + 8 * k by omega]
          exact ⟨q.2.1, i⟩
        · exact h.2 b2 k2 w c
      · exact h
    · exact h

theorem putKept_both {ins : List AV} {x y : List W} (hi : ∀ i, (ins.getD i .top).Is cx γ n (x.getD i 0)) :
    ∀ (l : List (Place × Val)) {t}, Both g cx γ n t s →
      (∀ e ∈ l, e.2.At cx.env g.nD μ cx.β x y (placeVal g.nD μ cx.β s e.1)) → Both g cx γ n (putKept g μ ins l t) s
  | [], _, h, _ => h
  | e :: l, _, h, k => putKept_both hi l (putA_both h (valA_is hi (k e List.mem_cons_self)))
      fun a ha => k a (List.mem_cons_of_mem _ ha)

theorem putOuts_both {pls : List Place} : ∀ (l : List (Nat × Nat × Nat)) {γ t N}, Names.Ok cx γ N → Both g cx γ N.next t s →
    (∀ e ∈ l, ∀ pl, pls[e.1]? = some pl → e.2.1 ≤ (placeVal g.nD μ cx.β s pl).toNat ∧ (placeVal g.nD μ cx.β s pl).toNat ≤ e.2.2) →
    ∃ γ', Ext γ N.next γ' (putOuts g μ pls l t N).2.next ∧ (putOuts g μ pls l t N).2.Ok cx γ' ∧
      Both g cx γ' (putOuts g μ pls l t N).2.next (putOuts g μ pls l t N).1 s
  | [], γ, _, _, h, b, _ => ⟨γ, Ext.refl _ _, h, b⟩
  | e :: l, γ, t, N, h, b, k => by
    have k' := fun a ha => k a (List.mem_cons_of_mem _ ha)
    simp only [putOuts]
    split
    · rename_i pl q
      obtain ⟨k1, k2⟩ := k e List.mem_cons_self pl q
      obtain ⟨γ1, e1, h1, i1⟩ := res_range h (f := { lo := e.2.1, hi := e.2.2 }) (Fact.plain k1 k2 Nat.modEq_one rfl rfl rfl)
      obtain ⟨γ2, e2, r⟩ := putOuts_both l h1 (putA_both (t := t) ⟨b.1.ext e1, b.2.ext e1⟩ i1) k'
      exact ⟨γ2, e1.trans e2, r⟩
    · exact putOuts_both l h b k'

theorem foldl_erase_get : ∀ (l : List Loc) (t : Trie AV) (y : Loc),
    (l.foldl (·.erase ·) t).get y = if y ∈ l then none else t.get y
  | [], _, _ => by simp
  | a :: l, t, y => by
    rw [List.foldl_cons, foldl_erase_get l, Trie.get_erase]
    by_cases p : y ∈ l <;> by_cases q : y = a <;> simp [p, q]

theorem foldl_forget {b k v} : ∀ (l : List Region) (m : Trie (Trie AV)),
    cellOf (l.foldl (fun m r => forget m r.base r.lo r.hi) m) b k = some v → cellOf m b k = some v ∧ Clear l b (8 * k) (8 * k + 8)
  | [], _, h => ⟨h, by simp [Clear]⟩
  | a :: l, m, h => by
    obtain ⟨h1, c1⟩ := foldl_forget l _ h
    obtain ⟨h2, c2⟩ := cellOf_forget h1
    exact ⟨h2, fun r hr => by rcases List.mem_cons.1 hr with rfl | hr; exact c2; exact c1 r hr⟩

theorem applySum_sound (G : g.WF cx) {u : Sum} {S'} (R : Rel g cx r0 γ S s) (hu : u.Usable cx.env g.p)
    (tidy : u.c.tidy g.nD u.nOut = true) (hr : S.rip = .code u.c.entry) (e : applySum g u S = some S') :
    Reach cx.env g.p g.c cx.β s (OneOf g cx r0 γ S.N.next [S']) := by
  simp only [applySum] at e
  generalize guess S g.nD u.c.pre (guess S g.nD u.c.pre []) = μ at e
  split at e
  case isFalse => cases e
  rename_i k
  cases e
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4, -⟩ := k
  have hi := ins_is (μ := μ) R u.c
  have rip : s.rip = cx.env.sym (.code u.c.entry) := by have := R.rip; rw [hr] at this; exact this
  refine (Reach.apply G.outer hu u.nOut μ tidy k1 rip R.data (fun e he => fixedOk_at R (k2 e he)) fun e he => ?_).mono ?_
  · have b := k3 e he
    have i := hi e.1
    unfold boundOk at b
    split at b
    · rename_i o q
      rw [q] at i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at b
      have := (R.names.fact o).lo; have := (R.names.fact o).hi
      rw [i.2]; omega
    · cases b
  · rintro s' ⟨d, ins, y, ob, A⟩
    have b0 : Both g cx γ S.N.next (u.c.clobbered.foldl (·.erase ·) S.regs,
        (u.c.image g.nD μ).foldl (fun m r => forget m r.base r.lo r.hi) S.cells) s' := by
      refine ⟨fun l => ?_, fun b k v c => ?_⟩
      · simp only [foldl_erase_get]
        split
        · trivial
        · rw [A.regs l ‹_›]; exact R.regs l
      · obtain ⟨c, cl⟩ := foldl_forget _ _ c
        obtain ⟨a, i⟩ := R.cells b k v c
        exact ⟨a, by rw [G.outer.wd_frame A.mem ins (covered_of a) cl]; exact i⟩
    obtain ⟨γ1, e1, h1, b1⟩ := putOuts_both (μ := μ) (pls := u.c.outPlaces u.nOut) u.outB R.names (putKept_both hi _ b0 A.kept)
      fun e he pl q => by
        have := congrArg (·[e.1]?) A.outs
        simp only [List.getElem?_map, q, Option.map_some] at this
        obtain ⟨j, j1, j2⟩ := Option.map_eq_some_iff.1 this.symm
        have : j = e.1 := by
          obtain ⟨_, z⟩ := List.getElem?_eq_some_iff.1 j1
          simpa using z.symm
        rw [← j2, this]; exact ob e he
    refine ⟨_, List.mem_singleton.2 rfl, γ1, e1, h1, b1.1, b1.2, (valA_is hi A.rip).ext e1, d, fun l hl => ?_⟩
    rw [A.regs l fun m => Nat.not_le.2 (k4 l m) hl]
    exact R.high l hl

theorem stepA_sound (G : g.WF cx) {l} (R : Rel g cx r0 γ S s) (e : stepA g S = some l) :
    Reach cx.env g.p g.c cx.β s (OneOf g cx r0 γ S.N.next l) := by
  unfold stepA at e
  split at e
  case h_2 => cases e
  rename_i i hr
  split at e
  · rename_i S' q
    cases e
    obtain ⟨u, hu, q⟩ := List.exists_of_findSome?_eq_some q
    split at q
    · rename_i z
      cases w : g.sums.get i with
      | none => simp [w] at hu
      | some ls =>
        rw [w] at hu
        exact applySum_sound G R (G.sums i ls w u hu).1 (G.sums i ls w u hu).2 (z ▸ hr) q
    · cases q
  · split at e
    · rename_i m q
      obtain ⟨ins, q1, q2⟩ := Option.bind_eq_some_iff.1 (G.code i ▸ q)
      exact stepMicro_sound G R hr q1 q2 e
    · cases e

theorem runA_sound (G : g.WF cx) : ∀ (k : Nat) {γ S s l}, Rel g cx r0 γ S s → runA g k S = some l →
    Reach cx.env g.p g.c cx.β s (OneOf g cx r0 γ S.N.next l)
  | 0, γ, S, s, l, R, e => by cases e; exact Reach.done ⟨S, List.mem_singleton.2 rfl, γ, Ext.refl _ _, R⟩
  | k + 1, γ, S, s, l, R, e => by
    simp only [runA] at e
    split at e
    · rename_i S' q
      refine (stepA_sound G R q).bind ?_
      rintro s' ⟨S2, m, γ1, e1, R1⟩
      cases List.mem_singleton.1 m
      exact (runA_sound G k R1 e).mono fun _ o => o.from e1
    · rename_i q
      split at e
      · cases e; exact stepA_sound G R q
      · cases e
    · cases e

theorem splitFrom_mem (R : Rel g cx r0 γ S s) {o : Off} (i : o.In S.N.next) : ∀ (k v : Nat), v ≤ (o.val γ).toNat →
    (o.val γ).toNat < v + k → ∃ S' ∈ splitFrom S o k v, S'.N.next = S.N.next ∧ Rel g cx r0 γ S' s
  | 0, _, _, _ => by omega
  | k + 1, v, a, b => by
    by_cases e : (o.val γ).toNat = v
    · obtain ⟨N', q, ok, w⟩ := narrow_keeps R.names i (lo := v) (hi := v) (by omega) (by omega)
      exact ⟨{ S with N := N' }, List.mem_append_left _ (by simp [q]), w, ok, w ▸ R.regs, w ▸ R.cells, w ▸ R.rip, R.data, R.high⟩
    · obtain ⟨S', m, r⟩ := splitFrom_mem R i k (v + 1) (by omega) (by omega)
      exact ⟨S', List.mem_append_right _ m, r⟩

theorem splitA_mem (R : Rel g cx r0 γ S s) (l : Option Loc) : ∃ S' ∈ splitA l S, S'.N.next = S.N.next ∧ Rel g cx r0 γ S' s := by
  unfold splitA
  split
  · rename_i o q
    obtain ⟨a, _, q⟩ := Option.map_eq_some_iff.1 q
    have i := R.regs a
    rw [show (S.regs.get a).getD .top = .w o from q] at i
    have := (R.names.fact o).lo; have := (R.names.fact o).hi
    exact splitFrom_mem R i.1 _ _ (by omega) (by omega)
  · rename_i c q
    obtain ⟨a, _, q⟩ := Option.map_eq_some_iff.1 q
    have i := R.regs a
    rw [show (S.regs.get a).getD .top = .cond c from q] at i
    by_cases t : c.Holds γ
    · obtain ⟨N', e, ok, w⟩ := assume_keeps R.names i.1 t
      exact ⟨{ S with N := N' }, List.mem_append_left _ (by simp [e]), w, ok, w ▸ R.regs, w ▸ R.cells, w ▸ R.rip, R.data, R.high⟩
    · obtain ⟨N', e, ok, w⟩ := assume_keeps R.names (Cond.not_in i.1) (Cond.not_holds.2 t)
      exact ⟨{ S with N := N' }, List.mem_append_right _ (by simp [e]), w, ok, w ▸ R.regs, w ▸ R.cells, w ▸ R.rip, R.data, R.high⟩
  · exact ⟨S, List.mem_singleton.2 rfl, rfl, R⟩

end Isa.Safe
