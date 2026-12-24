import NistP.Machine.Safe.Short
import NistP.Machine.Safe.Sound
/-! # The check on short contracts is the check on full ones -/
namespace Isa.Safe
open Isa.Core X86 Sym

theorem mem_anyCells {c : Contract} {e} (h : e ∈ anyCells c) : ∃ r ∈ c.regions, ∃ k, e = (.cell r.base k, .any) := by
  obtain ⟨r, hr, m⟩ := List.mem_flatMap.1 h
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
  exact ⟨r, (List.mem_filter.1 hr).1, _, rfl⟩

theorem kept_full (u : Sum) : u.full.c.kept = u.c.kept := by
  simp only [Sum.full, Contract.kept, List.filter_append]
  conv_rhs => rw [← List.append_nil (List.filter _ u.c.post)]
  congr 1
  refine List.filter_eq_nil_iff.2 fun e he => ?_
  obtain ⟨_, _, _, rfl⟩ := mem_anyCells he
  simp

theorem clobbered_full (u : Sum) : u.full.c.clobbered = u.c.clobbered := by
  simp only [Sum.full, Contract.clobbered, List.filterMap_append]
  conv_rhs => rw [← List.append_nil (List.filterMap _ u.c.post)]
  congr 1
  refine List.filterMap_eq_nil_iff.2 fun e he => ?_
  obtain ⟨_, _, _, rfl⟩ := mem_anyCells he
  rfl

theorem outPlaces_full (u : Sum) (n : Nat) : u.full.c.outPlaces n = u.c.outPlaces n := by
  have : ∀ j, (anyCells u.c).find? (·.2 == .out j) = none := fun j => List.find?_eq_none.2 fun e he => by
    obtain ⟨_, _, _, rfl⟩ := mem_anyCells he; simp
  simp only [Sum.full, Contract.outPlaces, List.find?_append, this, Option.or_none]

theorem tidy_full {u : Sum} {nD n : Nat} (h : u.c.tidy nD n = true) : u.full.c.tidy nD n = true := by
  simp only [Contract.tidy, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e, f⟩ := h
  refine ⟨⟨⟨⟨a, ?_⟩, c⟩, ?_⟩, e, clobbered_full u ▸ f⟩
  · refine List.all_eq_true.2 fun j hj => ?_
    show (u.c.post ++ anyCells u.c).any _ = true
    rw [List.any_append, List.all_eq_true.1 b j hj, Bool.true_or]
  · show (u.c.post ++ anyCells u.c).all _ = true
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨d, List.all_eq_true.2 fun e he => by obtain ⟨_, _, _, rfl⟩ := mem_anyCells he; rfl⟩

theorem foldl_set_some {α : Type} (key : α → Nat) {k : Nat} : ∀ (l : List α) (t : Trie Unit),
    ((t.get k).isSome = true ∨ ∃ e ∈ l, key e = k) → ((l.foldl (fun t e => t.set (key e) ()) t).get k).isSome = true
  | [], _, h => by rcases h with h | ⟨_, m, _⟩; exact h; cases m
  | a :: l, t, h => foldl_set_some key l _ <| by
    rw [Trie.get_set]
    rcases h with h | ⟨e, m, r⟩
    · left; split; rfl; exact h
    · rcases List.mem_cons.1 m with rfl | m
      · left; rw [if_pos r.symm]; rfl
      · exact .inr ⟨e, m, r⟩

theorem postOk_full {u : Sum} {nD : Nat} (h : postShort u nD = true) : postOk u.full nD = true := by
  simp only [postShort, postOk, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨a, b⟩, -⟩, d⟩, rs⟩ := h
  have rs := fun r hr => Bool.and_eq_true_iff.1 (List.all_eq_true.1 rs r hr)
  refine ⟨⟨⟨a, List.all_eq_true.2 fun l hl => ?_⟩, List.all_eq_true.2 fun r hr => ?_⟩, ?_⟩
  · show (((u.c.post ++ anyCells u.c).foldl _ _ : Trie Unit).get _).isSome = true
    rw [List.foldl_append]
    exact foldl_set_some (fun e : Place × Val => pkey e.1) _ _ (.inl (List.all_eq_true.1 b l hl))
  · refine Bool.and_eq_true_iff.2 ⟨(rs r (List.mem_filter.1 hr).1).1, List.all_eq_true.2 fun k hk => ?_⟩
    exact foldl_set_some (fun e : Place × Val => pkey e.1) _ _ (.inr ⟨(.cell r.base (r.lo / 8 + k), .any),
      List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨k, hk, rfl⟩⟩), rfl⟩)
  · rw [outPlaces_full]
    show (u.c.post ++ anyCells u.c).all _ = true
    rw [List.all_append, Bool.and_eq_true]
    refine ⟨d, List.all_eq_true.2 fun e he => ?_⟩
    obtain ⟨r, hr, _, rfl⟩ := mem_anyCells he
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 (rs r hr), rfl⟩

/-! ## Steps do not read the contract to be shown, and read the others only to apply them -/

abbrev Cfg.other (g : Cfg) (c : Contract) (s : Trie (List Sum)) : Cfg := { g with c := c, sums := s }

variable {g : Cfg} {c : Contract} {s : Trie (List Sum)} {i : Nat} {S : St} {ld : List AV}

theorem evalA_other : ∀ e N, evalA (g.other c s) i S ld e N = evalA g i S ld e N
  | .src _, _ => rfl
  | .sym (.code _), _ => rfl
  | .sym (.data _), _ => rfl
  | .next, _ => rfl
  | .op _ a b d, _ => by simp only [evalA, evalA_other a, evalA_other b, evalA_other d]
  | .sel x _, _ => by simp only [evalA, evalA_other x]

theorem storeWords_other {b : Nat} : ∀ n k l m N, storeWords (g.other c s) i S ld b n k l m N = storeWords g i S ld b n k l m N
  | 0, _, _, _, _ => by simp only [storeWords]
  | _ + 1, _, [], _, _ => by simp only [storeWords]
  | n + 1, _, _ :: _, _, _ => by simp only [storeWords, evalA_other, storeWords_other n]

theorem setsA_other : ∀ l out N, setsA (g.other c s) i S ld l out N = setsA g i S ld l out N
  | [], _, _ => rfl
  | (_, _) :: r, _, _ => by simp only [setsA, evalA_other, setsA_other r, Cfg.isDeep] <;> rfl

theorem requireA_other : ∀ l N, requireA (g.other c s) i S ld l N = requireA g i S ld l N
  | [], _ => rfl
  | _ :: r, _ => by simp only [requireA, evalA_other, requireA_other r]

theorem accessA_other : ∀ x, accessA (g.other c s) i S x = accessA g i S x
  | none => rfl
  | some _ => by simp only [accessA, storeHalf, evalA_other, storeWords_other] <;> rfl

theorem nextA_other {regs m N} : ∀ x, nextA (g.other c s) i S ld regs m N x = nextA g i S ld regs m N x
  | .fall => rfl
  | .jump _ => by simp only [nextA, evalA_other]
  | .branch _ _ => by simp only [nextA, evalA_other]

theorem stepMicro_other {μ} : stepMicro (g.other c s) i μ S = stepMicro g i μ S := by
  simp only [stepMicro, accessA_other, requireA_other, setsA_other, nextA_other]

theorem putKept_other {μ ins} : ∀ l x, putKept (g.other c s) μ ins l x = putKept g μ ins l x
  | [], _ => rfl
  | _ :: r, _ => by simp only [putKept, putKept_other r] <;> rfl

theorem putOuts_other {μ pls} : ∀ l x N, putOuts (g.other c s) μ pls l x N = putOuts g μ pls l x N
  | [], _, _ => rfl
  | _ :: r, _, _ => by simp only [putOuts, putOuts_other r] <;> rfl

theorem applySum_full {u : Sum} : applySum (g.other c s) u.full S = applySum g u S := by
  simp only [applySum, kept_full, clobbered_full, outPlaces_full, putKept_other, putOuts_other] <;> rfl

theorem sumsTrie_full : ∀ (l : List Sum) (i : Nat), (sumsTrie (l.map Sum.full)).get i = ((sumsTrie l).get i).map (·.map Sum.full)
  | [], _ => rfl
  | a :: l, i => by
    simp only [List.map_cons, sumsTrie, Trie.get_set, sumsTrie_full l, show a.full.c.entry = a.c.entry from rfl]
    split
    · cases (sumsTrie l).get a.c.entry <;> rfl
    · rfl

theorem stepA_full (hs : ∀ i, s.get i = (g.sums.get i).map (·.map Sum.full)) : stepA (g.other c s) S = stepA g S := by
  unfold stepA
  cases S.rip <;> try rfl
  rename_i i
  have : (s.get i).getD [] = ((g.sums.get i).getD []).map Sum.full := by rw [hs]; cases g.sums.get i <;> rfl
  simp only [this, List.findSome?_map, Function.comp_def, applySum_full, stepMicro_other, show ∀ u : Sum, u.full.c.entry = u.c.entry from fun _ => rfl]

theorem runA_full (hs : ∀ i, s.get i = (g.sums.get i).map (·.map Sum.full)) : ∀ n S, runA (g.other c s) n S = runA g n S
  | 0, _ => rfl
  | n + 1, _ => by simp only [runA, stepA_full hs, runA_full hs n]

theorem exitOk_full (j : Job) (S : St) : exitOk j.full S = exitOk j S := by
  simp only [exitOk, show j.full.u = j.u.full from rfl, kept_full, outPlaces_full] <;> rfl

theorem nodeOk_full (t : Cfg) (j : Job) (nodes : Trie Node) : nodeOk j.full (j.full.cfg t) nodes = nodeOk j (j.cfg t) nodes := by
  funext i n
  have : ∀ k S, runA (j.full.cfg t) k S = runA (j.cfg t) k S :=
    runA_full (g := j.cfg t) (c := j.u.full.c) (s := sumsTrie (j.sums.map Sum.full)) (sumsTrie_full j.sums)
  simp only [nodeOk, this, exitOk_full] <;> rfl

theorem check1_full {t : Cfg} {j : Job} (h : check1Short t j = true) : check1 t j.full = true := by
  simp only [check1Short, check1, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, k⟩, l⟩ := h
  refine ⟨⟨⟨⟨⟨⟨a, postOk_full b⟩, List.all_eq_true.2 fun u hu => ?_⟩, e⟩, f⟩, k⟩, nodeOk_full t j _ ▸ l⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  exact tidy_full (List.all_eq_true.1 d v hv)

theorem allFrom_mono {α : Type} {f f' : Nat → α → Bool} (h : ∀ i a, f i a = true → f' i a = true) :
    ∀ {l : List α} {i}, allFrom f i l = true → allFrom f' i l = true
  | [], _, _ => rfl
  | _ :: _, _, k => by
    simp only [allFrom, Bool.and_eq_true] at k ⊢
    exact ⟨h _ _ k.1, allFrom_mono h k.2⟩

theorem case_full (j : Job) (a : Nat × Nat × Nat) (nodes : List Node) : (j.case a nodes).full = j.full.case a nodes := by
  simp only [Job.case, Job.full, Sum.full, anyCells, Contract.writable]

theorem checkWith_full {t : Cfg} {j : Job} (h : checkShort t j = true) : checkWith t j.full = true := by
  unfold checkShort at h
  unfold checkWith
  have e1 : j.full.finer = j.finer := rfl
  have e2 : j.full.u.c.aligns = j.u.c.aligns := rfl
  have e3 : j.full.cases = j.cases := rfl
  rw [e1, e2, e3]
  split
  · rw [if_pos ‹_›] at h; exact check1_full h
  · rw [if_neg ‹_›] at h
    split
    · rename_i b m r rest hh
      rw [hh] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, allFrom_mono (f' := fun i nodes => check1 t (j.full.case (b, j.finer, m * i + r) nodes))
        (fun _ _ k => case_full j _ _ ▸ check1_full k) h.2⟩
    · rename_i hh; rw [hh] at h; exact h

/-- STATUS: If the safety checker accepts a certificate with short contracts, and the contracts that it applies hold with all cells, the contract with all cells holds. -/
theorem checkShort_sound {env : Env} {p : Program} {j : Job} (hl : Loaded env p) (h : checkShort (tables p) j = true)
    (hs : ∀ u ∈ j.sums, u.full.Usable env p) : j.u.full.Holds env p :=
  check_sound (j := j.full) hl (checkWith_full h) fun u hu => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact hs v hv

theorem checkAllShort_sound {env : Env} {p : Program} (hl : Loaded env p) : ∀ (js : List Job) (done : List Sum),
    (∀ u ∈ done, u.full.Usable env p) → checkAllShort (tables p) done js = true → ∀ j ∈ js, j.u.full.Holds env p
  | [], _, _, _ => by simp
  | j :: r, done, hd, h => by
    simp only [checkAllShort, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    have hj := checkShort_sound hl h.1.2 fun u hu => hd u (h.1.1 u hu)
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hj
    · exact checkAllShort_sound hl r _ (fun u hu => by rcases List.mem_cons.1 hu with rfl | hu; exact hj.usable; exact hd u hu) h.2 k hk

end Isa.Safe
