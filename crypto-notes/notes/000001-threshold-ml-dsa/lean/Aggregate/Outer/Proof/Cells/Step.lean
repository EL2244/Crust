import Aggregate.Outer.Proof.Cells.Unique
import Aggregate.Outer.Proof.Oracle.Step
open Compressed

open Classical

namespace Aggregate.Iop.Compile

open Compressed (DB)
open Aggregate.Iop.Oracle (Less less_drop less_put put_self chance_le_of_encard chance_le_of_const chance_eq_zero encard_le_of_named encard_range)
open Aggregate.Iop.Chains

variable {T : Sorts}

namespace Chain

theorem length_pres_le {ch pre : Chain T} (h : pre ∈ ch.pres) :
    pre.pres.length ≤ ch.pres.length := by
  induction ch with
  | first c m =>
    simp only [pres, List.mem_singleton] at h
    rw [h]
  | next ch i k m ih =>
    rcases mem_pres_next.1 h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (Nat.le_succ _)

theorem ne_next {ch pre : Chain T} (h : pre ∈ ch.pres) (i : RoundNumber) (k : T.CV) (m : T.Msg) :
    pre ≠ next ch i k m := by
  rintro rfl
  have := length_pres_le h
  simp [pres] at this

theorem exists_next {ch pre : Chain T} (h : pre ∈ ch.pres) (hne : pre ≠ ch) :
    ∃ i k m, next pre i k m ∈ ch.pres := by
  induction ch with
  | first c m =>
    simp only [pres, List.mem_singleton] at h
    exact absurd h hne
  | next ch i k m ih =>
    rcases mem_pres_next.1 h with rfl | h
    · exact absurd rfl hne
    · by_cases hc : pre = ch
      · subst hc
        exact ⟨i, k, m, mem_pres_self _⟩
      · obtain ⟨i', k', m', h'⟩ := ih h hc
        exact ⟨i', k', m', mem_pres_next.2 (Or.inr h')⟩

theorem last_mem_cells_of_mem_pres {ch pre : Chain T} (h : pre ∈ ch.pres) : pre.last ∈ ch.cells :=
  cells_of_mem_pres h pre.last_mem_cells

end Chain

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val} {j : Cell T}

theorem flat_congr {ch : Chain T} (h : ∀ c, G.Reads D' ch c ↔ G.Reads D ch c) :
    G.flat D' ch = G.flat D ch := by
  have he : G.Reads D' ch = G.Reads D ch := funext fun c => propext (h c)
  exact congrArg (fun P : Cell T → Prop => (⟨ch.msg, fun t x =>
    if h : (G.V ch.cls).commits t = some ch.num ∧ ∃ row, P (.leaf t x row) then h.2.choose
    else G.fill⟩ : Flat T)) he

structure Agree (G : Game T) (D' D : DB (Cell T) T.Val) (ch : Chain T) : Prop where
  cells : ∀ pre ∈ ch.pres, pre ≠ ch → D' pre.last = D pre.last
  reads : ∀ pre ∈ ch.pres, ∀ c, G.Reads D' pre c ↔ G.Reads D pre c

theorem Agree.before {ch : Chain T} {i : RoundNumber} {k : T.CV} {m : T.Msg}
    (h : G.Agree D' D (.next ch i k m)) : G.Agree D' D ch ∧ D' ch.last = D ch.last :=
  ⟨⟨fun pre hp _ => h.cells pre (Chain.mem_pres_next.2 (Or.inr hp)) (Chain.ne_next hp i k m),
    fun pre hp => h.reads pre (Chain.mem_pres_next.2 (Or.inr hp))⟩,
    h.cells ch (Chain.mem_pres_next.2 (Or.inr ch.mem_pres_self))
      (Chain.ne_next ch.mem_pres_self i k m)⟩

theorem Agree.flat {ch : Chain T} (h : G.Agree D' D ch) : G.flat D' ch = G.flat D ch :=
  flat_congr (h.reads ch ch.mem_pres_self)

theorem Agree.past {ch : Chain T} (h : G.Agree D' D ch) : G.past D' ch = G.past D ch := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih => rw [Game.past, Game.past, ih h.before.1, h.before.2, h.before.1.flat]

theorem Agree.linked {ch : Chain T} (h : G.Agree D' D ch) : G.Linked D' ch ↔ G.Linked D ch := by
  induction ch with
  | first c m => exact Iff.rfl
  | next ch i k m ih => rw [Linked, Linked, ih h.before.1, h.before.2]

theorem Agree.ready {ch : Chain T} (h : G.Agree D' D ch) (l : T.Keys) :
    G.Ready D' ch l ↔ G.Ready D ch l := by
  rw [Ready, Ready, h.linked, h.reads ch ch.mem_pres_self]

theorem Agree.finds {ch : Chain T} (h : G.Agree D' D ch) (l : T.Keys) :
    G.Finds D' ch l ↔ G.Finds D ch l := by
  rw [Finds, Finds, flat_congr (h.reads _ ch.start_mem_pres)]

theorem Agree.bad {ch : Chain T} (h : G.Agree D' D ch) (hl : D' ch.last = D ch.last) :
    G.bad D' ch ↔ G.bad D ch := by
  simp only [Game.bad, h.ready, h.finds, h.past, h.flat, hl]

def Arrives (G : Game T) (D' D : DB (Cell T) T.Val) (j : Cell T) (ch : Chain T) : Prop :=
  ∃ c' u, G.Reads D' ch c' ∧ G.Fits ch j ∧ D j = some u ∧ G.field c' j.label = some (G.key j u)

theorem reads_less (hL : Less D' D j) {ch : Chain T} (hA : ¬ G.Arrives D' D j ch) {c : Cell T}
    (h : G.Reads D ch c) : G.Reads D' ch c := by
  induction h with
  | own hc => exact .own hc
  | @down c' c u _ hf hu hfield ih =>
    have hne : c ≠ j := by
      rintro rfl
      exact hA ⟨c', u, ih, hf, hu, hfield⟩
    exact .down ih hf ((hL.off c hne).trans hu) hfield

theorem agree (hL : Less D' D j) {ch : Chain T} (hA : ¬ G.Arrives D' D j ch)
    (hC : ∀ pre ∈ ch.pres, pre ≠ ch → pre.last ≠ j) : G.Agree D' D ch := by
  refine ⟨fun pre hp hne => hL.off _ (hC pre hp hne), fun pre hp c => ?_⟩
  refine ⟨Reads.mono hL.within, reads_less hL ?_⟩
  rintro ⟨c', u, hc', hf, hu, hfield⟩
  exact hA ⟨c', u, hc'.of_mem_pres hp, (fits_of_mem_pres hp).1 hf, hu, hfield⟩

theorem Arrives.reads (hL : Less D' D j) {ch : Chain T} (h : G.Arrives D' D j ch) :
    G.Reads D ch j := by
  obtain ⟨c', u, hc', hf, hu, hfield⟩ := h
  exact .down (hc'.mono hL.within) hf hu hfield

theorem agree_of_not_reads (hL : Less D' D j) {ch : Chain T} (h : ¬ G.Reads D ch j) :
    G.Agree D' D ch :=
  agree hL (fun hA => h (hA.reads hL)) fun _ hp _ he =>
    h (.own (he ▸ Chain.last_mem_cells_of_mem_pres hp))

theorem bad_cells {ch : Chain T} (hb : G.bad D ch) {c : Cell T} (h : G.Reads D ch c) :
    D c ≠ none := by
  obtain ⟨l, hr, -, -, u, hu, -⟩ := hb
  cases h with
  | own hc =>
    obtain ⟨pre, hp, rfl⟩ := Chain.mem_cells hc
    by_cases he : pre = ch
    · rw [he, hu]; exact Option.some_ne_none u
    · obtain ⟨v, hv⟩ := hr.1.mem hp he
      rw [hv]; exact Option.some_ne_none v
  | down _ _ hv _ => rw [hv]; exact Option.some_ne_none _

theorem bad_linked {ch : Chain T} (hb : G.bad D ch) : G.Linked D ch := by
  obtain ⟨l, hr, -⟩ := hb
  exact hr.1

theorem field_unique (hst : ¬ G.system.sys.ST D) {ch : Chain T} (hl : G.Linked D ch)
    {c c' : Cell T} (h : G.Reads D ch c) (h' : G.Reads D ch c') {L : Label}
    {k k' : T.Dig ⊕ T.CV} (hf : G.field c L = some k) (hf' : G.field c' L = some k') : k = k' := by
  obtain rfl := reads_unique hst hl h h' (holder_label h h' (field_ne_none hf) (field_ne_none hf'))
  exact Option.some.inj (hf.symm.trans hf')

theorem length_past {ch : Chain T} (hl : G.Linked D ch) : (G.past D ch).length = ch.num.val := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih =>
    obtain ⟨hl', hi, u, hu, -⟩ := hl
    rw [Game.past, hu, List.length_append, ih hl']
    exact hi.symm

theorem head_past {ch : Chain T} (hl : G.Linked D ch) :
    ((G.past D ch).map Prod.fst).headD (G.flat D ch) = G.flat D ch.start := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih =>
    obtain ⟨hl', -, u, hu, -⟩ := hl
    have hs : (Chain.next ch i k m).start = ch.start := rfl
    rw [Game.past, hu, hs, ← ih hl']
    cases G.past D ch <;> rfl

theorem last_of_bad {ch : Chain T} {u : T.Val} (hj : D ch.last = none)
    (hb : G.bad (D.put ch.last u) ch) : ∃ l, G.Ready D ch l ∧
      (G.V ch.cls).doomed l (G.past D ch) ∧ ¬ G.Finds D ch l ∧
      ¬ (G.V ch.cls).doomed l (G.past D ch ++ [(G.flat D ch, G.stream u)]) := by
  have hl := bad_linked hb
  have ha : G.Agree D (D.put ch.last u) ch := by
    refine agree (less_put hj u) ?_ fun pre hp hne he => hne ?_
    · rintro ⟨_, _, -, hf, -⟩
      exact fits_label hf _ _ ch.label_last
    · have hlab := congrArg Cell.label he
      rw [pre.label_last, ch.label_last] at hlab
      exact hl.eq_of_num hp ch.mem_pres_self (Label.round.inj hlab).2
  obtain ⟨l, hr, hd, hf, u', hu', hn⟩ := hb
  obtain rfl : u = u' := Option.some.inj ((put_self D _ u).symm.trans hu')
  rw [← ha.past] at hd
  rw [← ha.past, ← ha.flat] at hn
  exact ⟨l, (ha.ready l).2 hr, hd, fun h => hf ((ha.finds l).1 h), hn⟩

theorem not_st_of_put {u : T.Val} (hj : D j = none) (h : ¬ G.system.sys.ST (D.put j u)) :
    ¬ G.system.sys.ST D := fun hst => h (ST.mono (less_put hj u).within hst)

variable [Fintype T.Val] [Fintype T.Y] {N : NumsFR}

theorem chance_stream (hR : Rules G N) (S : Set T.Y) :
    chance {u | G.stream u ∈ S} ≤ chance S := by
  have h := chance_le_of_encard (I := S) (n := S.ncard) (Set.toFinite S).cast_ncard_eq.ge
    (fun y => {u | G.stream u = y}) (B := {u | G.stream u ∈ S}) (p := 1 / Fintype.card T.Y)
    (by positivity) (fun u hu => ⟨_, hu, rfl⟩) fun y => (hR.streams y).le
  exact h.trans_eq (by rw [chance, mul_one_div])

theorem last_line (hR : Rules G N) {ch : Chain T} {l : T.Keys} (hj : D ch.last = none)
    (hr : G.Ready D ch l) : G.system.sys.lastChance D ch.last ≤
      if G.Finds D ch l then 0 else (G.V ch.cls).line ch.num := by
  have key : ∀ u, (∃ ch' : Chain T, G.system.sys.Edge D ch.last u ch' ∧ ch'.last = ch.last) →
      (G.V ch.cls).doomed l (G.past D ch) ∧ ¬ G.Finds D ch l ∧
      ¬ (G.V ch.cls).doomed l (G.past D ch ++ [(G.flat D ch, G.stream u)]) := by
    rintro u ⟨ch', ⟨hst, hb, -⟩, he⟩
    have hst' := not_st_of_put hj hst
    have hb' : G.bad (D.put ch'.last u) ch' := he.symm ▸ hb
    obtain ⟨l', hr', h⟩ := last_of_bad (he.symm ▸ hj) hb'
    obtain rfl := chain_unique hst' hr'.1 hr.1 he
    obtain rfl := Cell.keys.inj (reads_unique hst' hr.1 hr'.2.2 hr.2.2 rfl)
    exact h
  show chance {u | ∃ ch' : Chain T, G.system.sys.Edge D ch.last u ch' ∧ ch'.last = ch.last} ≤ _
  split_ifs with hf
  · exact (chance_eq_zero fun u hu => (key u hu).2.1 hf).le
  · by_cases hd : (G.V ch.cls).doomed l (G.past D ch)
    · have hlen := length_past hr.1
      have hstep := (hR.rb ch.cls).step l (G.past D ch) (G.flat D ch) (hlen ▸ hr.2.1) hd
        (by rw [head_past hr.1]; exact hf)
      rw [hlen] at hstep
      have hs := chance_stream hR
        {y | ¬ (G.V ch.cls).doomed l (G.past D ch ++ [(G.flat D ch, y)])}
      refine le_trans (chance_mono ?_) (hs.trans hstep)
      exact fun u hu => (key u hu).2.2
    · exact (chance_eq_zero fun u hu => hd (key u hu).1).le.trans (hR.lines _ _ hr.2.1).1

theorem last_kappa (hR : Rules G N) (hN : N.Ok) (hj : D j = none) :
    G.system.sys.lastChance D j ≤ N.κ := by
  by_cases hne : ∃ u, ∃ ch : Chain T, G.system.sys.Edge D j u ch ∧ ch.last = j
  · obtain ⟨u, ch, ⟨-, hb, -⟩, rfl⟩ := hne
    obtain ⟨l, hr, -, hf, -⟩ := last_of_bad hj hb
    have h := last_line hR hj hr
    rw [if_neg hf] at h
    exact h.trans (hR.lines _ _ hr.2.1).2
  · exact (chance_eq_zero fun u hu => hne ⟨u, hu⟩).le.trans hN.1

theorem keys_count (hR : Rules G N) (hN : N.Ok) (j : Cell T) (k : T.Dig ⊕ T.CV) :
    chance {u | G.key j u = k} ≤ N.bits (G.system.lkind j.label) := by
  have hcc : 0 ≤ N.cc := hN.2.1
  have hr2 : 0 ≤ N.r2 := hcc.trans hN.2.2.1
  cases j with
  | leaf t x row =>
    exact chance_le_of_const G.dig hr2 hR.digs fun u hu u' hu' =>
      Sum.inl.inj (Eq.trans hu (Eq.symm hu'))
  | node p a b =>
    exact chance_le_of_const G.dig hr2 hR.digs fun u hu u' hu' =>
      Sum.inl.inj (Eq.trans hu (Eq.symm hu'))
  | keys l =>
    exact chance_le_of_const G.cv hcc hR.cvs fun u hu u' hu' =>
      Sum.inr.inj (Eq.trans hu (Eq.symm hu'))
  | round cl i k' m =>
    exact chance_le_of_const G.cv hcc hR.cvs fun u hu u' hu' =>
      Sum.inr.inj (Eq.trans hu (Eq.symm hu'))

theorem digest_fields (hR : Rules G N) (c : Cell T) :
    Set.encard {L : Label | G.field c L ≠ none ∧ G.system.lkind L = .digest} ≤ 2 := by
  cases c with
  | leaf t x row =>
    refine le_trans (le_of_eq (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_))) zero_le_two
    rintro L ⟨h, -⟩
    exact h (by cases L <;> rfl)
  | keys l =>
    refine le_trans (le_of_eq (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_))) zero_le_two
    rintro L ⟨h, -⟩
    exact h (by cases L <;> rfl)
  | node p0 a b =>
    refine le_trans (encard_le_of_named (I := ((Finset.range 2 : Finset ℕ) : Set ℕ))
      (fun n (L : Label) => ∃ p, L = .pos p ∧ p0.tree = p.tree ∧ p0.height.val = p.height.val + 1 ∧
        p0.index.val = p.index.val / 2 ∧ p.index.val % 2 = n) ?_ ?_) (encard_range 2).le
    · rintro L ⟨h, -⟩
      rcases field_cases h with ⟨_, _, _, p, he, rfl, ht, hh, hx⟩ | ⟨_, _, _, _, _, he, -⟩ |
        ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ <;> cases he
      exact ⟨p.index.val % 2, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ two_pos)), p, rfl, ht, hh, hx, rfl⟩
    · rintro n _ _ ⟨⟨t0, h0, x0⟩, rfl, ht, hh, hx, hn⟩ ⟨⟨t1, h1, x1⟩, rfl, ht', hh', hx', hn'⟩
      obtain rfl : t0 = t1 := ht.symm.trans ht'
      obtain rfl : h0 = h1 := Fin.ext (Nat.succ.inj (hh.symm.trans hh'))
      have hdiv : x0.val / 2 = x1.val / 2 := hx.symm.trans hx'
      have hmod : x0.val % 2 = x1.val % 2 := hn.trans hn'.symm
      obtain rfl : x0 = x1 := Fin.ext (by omega)
      rfl
  | round cl i k m =>
    refine le_trans (encard_le_of_named (I := {t | (G.V cl).commits t = some i})
      (fun t (L : Label) => L = .pos ⟨t, (G.V cl).depth t, 0⟩) ?_ ?_) (hR.roots cl i)
    · rintro L ⟨h, hk⟩
      rcases field_cases h with ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, _, ⟨t, hh, x⟩, he, rfl, hc, hd, hx⟩ |
        ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl⟩
      · cases he
      · cases he
        obtain rfl : hh = (G.V cl).depth t := hd
        obtain rfl : x = 0 := hx
        exact ⟨t, hc, rfl⟩
      · cases hk
      · cases hk
    · rintro t _ _ rfl rfl
      rfl

omit [Fintype T.Val] [Fintype T.Y] in
theorem other_fields (c : Cell T) :
    Set.encard {L : Label | G.field c L ≠ none ∧ G.system.lkind L ≠ .digest} ≤ 1 := by
  refine Set.encard_le_one_iff.2 ?_
  rintro L L' ⟨h, hk⟩ ⟨h', hk'⟩
  rcases field_cases h with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, -, rfl, -⟩ |
    ⟨cl, i, k, m, a, rfl, rfl, hi⟩ | ⟨cl, k, m, rfl, rfl⟩
  · exact absurd rfl hk
  · exact absurd rfl hk
  · rcases field_cases h' with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, -, rfl, -⟩ |
      ⟨_, _, _, _, a', he, rfl, hi'⟩ | ⟨_, _, _, he, rfl⟩
    · exact absurd rfl hk'
    · exact absurd rfl hk'
    · cases he
      rw [Fin.ext (Nat.succ.inj (hi.symm.trans hi'))]
    · cases he
      exact absurd hi.symm (Nat.succ_ne_zero _)
  · rcases field_cases h' with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, -, rfl, -⟩ |
      ⟨_, _, _, _, a', he, rfl, hi'⟩ | ⟨_, _, _, -, rfl⟩
    · exact absurd rfl hk'
    · exact absurd rfl hk'
    · cases he
      exact absurd hi'.symm (Nat.succ_ne_zero _)
    · rfl

omit [Fintype T.Val] [Fintype T.Y] in
theorem own_field (c : Cell T) : G.field c c.label = none := by
  by_contra h
  rcases field_cases h with ⟨_, _, _, _, rfl, hl, -, hh, -⟩ | ⟨_, _, _, _, _, rfl, hl, -⟩ |
    ⟨_, _, _, _, _, rfl, hl, hi⟩ | ⟨_, _, _, rfl, hl⟩ <;> cases hl
  · omega
  · omega

omit [Fintype T.Val] [Fintype T.Y] in
theorem held_field {ch : Chain T} {u : T.Val} (hb : G.bad D ch) (h : G.Reads D ch j)
    (hne : j ≠ ch.last) (hu : D j = some u) :
    ∃ c, D c ≠ none ∧ G.field c j.label = some (G.key j u) := by
  cases h with
  | own hc =>
    obtain ⟨pre, hp, rfl⟩ := Chain.mem_cells hc
    obtain ⟨i, k, m, hn⟩ := Chain.exists_next hp fun he => hne (he ▸ rfl)
    obtain ⟨-, hi, u', hu', hk⟩ := (bad_linked hb).of_mem_pres hn
    obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
    refine ⟨_, bad_cells hb (.own (Chain.last_mem_cells_of_mem_pres hn)), ?_⟩
    rw [pre.label_last, key_last, hk]
    show (if pre.cls = pre.cls ∧ i.val = pre.num.val + 1 then some (Sum.inr k) else none) = _
    exact if_pos ⟨rfl, hi⟩
  | down hc' _ hu' hfield =>
    obtain rfl := Option.some.inj (hu.symm.trans hu')
    exact ⟨_, bad_cells hb hc', hfield⟩

theorem size_count (hR : Rules G N) (hst : ¬ G.system.sys.ST D) {ch : Chain T} (hb : G.bad D ch) :
    Set.encard {c | G.Reads D ch c} ≤ N.n := by
  obtain ⟨l, hr, -⟩ := hb
  have hnum : Set.encard {i : RoundNumber | i.val < N.R} ≤ N.R := by
    refine le_trans (encard_le_of_named (I := ((Finset.range N.R : Finset ℕ) : Set ℕ))
      (fun n (i : RoundNumber) => i.val = n) ?_ ?_) (encard_range N.R).le
    · exact fun i hi => ⟨i.val, by simpa using hi, rfl⟩
    · exact fun n i i' h h' => Fin.ext (h.trans h'.symm)
  refine le_trans (encard_le_of_named (I := (Label.pos '' {p | (G.V ch.cls).Placed p} ∪
      Label.round ch.cls '' {i : RoundNumber | i.val < N.R}) ∪ {Label.keys})
    (fun L c => G.Reads D ch c ∧ c.label = L) ?_ ?_) ?_
  · intro c hc
    refine ⟨c.label, ?_, hc, rfl⟩
    cases hl : c.label with
    | pos p => exact Or.inl (Or.inl ⟨p, reads_placed hc p hl, rfl⟩)
    | keys => exact Or.inr rfl
    | round cl i =>
      obtain ⟨pre, hp, rfl⟩ := Chain.mem_cells (reads_round hc hl)
      rw [pre.label_last, Chain.cls_of_mem_pres hp] at hl
      exact Or.inl (Or.inr ⟨pre.num,
        ((hr.1.num_le hp).trans_lt hr.2.1).trans_le (hR.rounds _), hl⟩)
  · rintro L c c' ⟨hc, hl⟩ ⟨hc', hl'⟩
    exact reads_unique hst hr.1 hc hc' (hl.trans hl'.symm)
  · refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_singleton, NumsFR.n]
    push_cast
    gcongr
    exact (Set.encard_union_le _ _).trans (add_le_add
      ((Set.encard_image_le _ _).trans (hR.places _)) ((Set.encard_image_le _ _).trans hnum))

theorem removal_count (hR : Rules G N) (hN : N.Ok) {ch : Chain T} (hst : ¬ G.system.sys.ST D)
    (hb : G.bad D ch) (hj : D j = none) :
    chance {u | ¬ G.system.sys.ST (D.put j u) ∧ G.Reads (D.put j u) ch j} ≤
      if G.system.lkind j.label = .digest then N.r2 else 0 := by
  have hl := bad_linked hb
  have arrive : ∀ u, G.Reads (D.put j u) ch j →
      G.Fits ch j ∧ ∃ c', G.Reads D ch c' ∧ G.field c' j.label = some (G.key j u) := by
    intro u hu
    have hA : G.Arrives D (D.put j u) j ch := by
      by_contra hA
      exact bad_cells hb (reads_less (less_put hj u) hA hu) hj
    obtain ⟨c', u', hc', hf, hu', hfield⟩ := hA
    obtain rfl : u = u' := Option.some.inj ((put_self D j u).symm.trans hu')
    exact ⟨hf, c', hc', hfield⟩
  split_ifs with hk
  · refine chance_le_of_const (G.key j) (hN.2.1.trans hN.2.2.1) (fun k => ?_) ?_
    · have h := keys_count hR hN j k
      rw [hk] at h
      exact h
    · rintro u ⟨-, hu⟩ u' ⟨-, hu'⟩
      obtain ⟨-, c, hc, hf⟩ := arrive u hu
      obtain ⟨-, c', hc', hf'⟩ := arrive u' hu'
      exact field_unique hst hl hc hc' hf hf'
  · refine (chance_eq_zero ?_).le
    rintro u ⟨hst', hu⟩
    obtain ⟨hfit, c, hc, hf⟩ := arrive u hu
    cases j with
    | leaf t x row => exact hk rfl
    | node p a b => exact hk rfl
    | round _ _ _ _ => exact hfit
    | keys l' =>
      obtain ⟨l, ⟨-, -, hkeys⟩, -⟩ := hb
      cases hkeys with
      | own hcell =>
        obtain ⟨i, hi⟩ := round_label_of_mem hcell
        cases hi
      | down hc' _ hv hf' =>
        have hne : Cell.keys l ≠ Cell.keys l' := fun he => by
          rw [he, hj] at hv
          cases hv
        exact hst' (st_of hne ((less_put hj u).within _ _ hv) (put_self D _ u) rfl
          (field_unique hst hl hc' hc hf' hf))

theorem meets (hR : Rules G N) (hN : N.Ok) : MeetsFR G.system N where
  keys := keys_count hR hN
  fields := fun c =>
    ⟨(digest_fields hR c).trans (by exact_mod_cast hN.2.2.2), other_fields c⟩
  own := own_field
  inside := fun _ (ch : Chain T) hb =>
    ⟨.own ch.last_mem_cells, by cases ch <;> rfl, fun _ hc => bad_cells hb hc⟩
  lemmaL := fun D (ch : Chain T) j _ h =>
    have ha := agree_of_not_reads (less_drop D j) h
    ⟨ha.bad ((less_drop D j).off _ fun he => h (.own (he ▸ ch.last_mem_cells))),
      Set.ext (ha.reads ch ch.mem_pres_self)⟩
  last := fun _ _ hj => last_kappa hR hN hj
  held := fun _ _ _ _ _ hb h hne hu => held_field hb h hne hu
  labels := fun _ _ hst hb _ hc _ hc' hl => reads_unique hst (bad_linked hb) hc hc' hl
  size := fun _ _ hst hb => size_count hR hst hb
  removal := fun _ _ _ hst hb hj => removal_count hR hN hst hb hj

end Game

theorem root_step : StepStmt := fun _ _ _ _ _ hR hN =>
  ⟨Game.meets hR hN, fun _ _ _ hj hr => Game.last_line hR hj hr⟩

end Aggregate.Iop.Compile
