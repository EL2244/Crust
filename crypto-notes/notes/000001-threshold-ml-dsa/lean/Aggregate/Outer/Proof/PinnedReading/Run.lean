import Aggregate.Outer.Statement.PinnedReading
open Aggregate.Iop.Compile Aggregate.Iop.WordReading

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

section Base
variable {T : Sorts}

def chainOf (b : Cls) (M : ℕ → T.Msg) : ℕ → Chain T
  | 0 => .first b (M 0)
  | n + 1 => .next (chainOf b M n) (Fin.ofNat (2 ^ 16) (n + 1)) T.zero (M (n + 1))

variable (b : Cls) (M : ℕ → T.Msg)

theorem chainOf_cls : ∀ n, (chainOf b M n).cls = b
  | 0 => rfl
  | n + 1 => chainOf_cls n

theorem chainOf_start : ∀ n, (chainOf b M n).start = .first b (M 0)
  | 0 => rfl
  | n + 1 => chainOf_start n

theorem chainOf_msg : ∀ n, (chainOf b M n).msg = M n
  | 0 => rfl
  | _ + 1 => rfl

theorem chainOf_num : ∀ n, (chainOf b M n).num = Fin.ofNat (2 ^ 16) n
  | 0 => rfl
  | _ + 1 => rfl

theorem chainOf_last : ∀ n, (chainOf b M n).last = .round b (Fin.ofNat (2 ^ 16) n) T.zero (M n)
  | 0 => rfl
  | n + 1 => by rw [chainOf, Chain.last, chainOf_cls]

theorem mem_chainOf : ∀ n r, r ≤ n →
    Cell.round b (Fin.ofNat (2 ^ 16) r) T.zero (M r) ∈ (chainOf b M n).cells
  | 0, r, h => by
      obtain rfl : r = 0 := by omega
      exact List.mem_singleton.2 rfl
  | n + 1, r, h => by
      by_cases e : r = n + 1
      · rw [e, ← chainOf_last]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_chainOf n r (by omega))

theorem ofNat_val {n : ℕ} (h : n < 2 ^ 16) : (Fin.ofNat (2 ^ 16) n).val = n := Nat.mod_eq_of_lt h

theorem accepted_of (G : Game T) (Y : ℕ → T.Y) (R : ℕ) (rows : Compile.Tree → Index → Option T.Row)
    (l₀ : T.Keys) (rest : T.Msg) (d₀ : T.Dig) (hval : ∀ k y, ∃ u, G.cv u = k ∧ G.stream u = y)
    (hdig : ∀ d, ∃ u, G.dig u = d) (hR : (G.V b).rounds = R + 1) (hR' : R < 2 ^ 16)
    (hc : ∀ t i, (G.V b).commits t = some i → i.val ≤ R)
    (hrows : ∀ t x row, rows t x = some row →
      (G.V b).Placed ⟨t, 0, x⟩ ∧ G.len row = (G.V b).rowLen (M 0) t)
    (hchk : (G.V b).checks l₀ ((List.range (R + 1)).map fun r => (M r, Y r)) rest rows) :
    ∃ D r, r.chain.cls = b ∧ G.Accepted D r ∧ ¬ G.system.sys.ST D ∧ G.Ready D r.chain l₀ ∧
      r.chain.start = .first b (M 0) ∧ ∀ t x row, (G.V b).commits t = some 0 →
        (G.Reads D (.first b (M 0)) (.leaf t x row) ↔ rows t x = some row) := by
  choose val hcv hst using hval
  choose vd hvd using hdig
  let dg : Pos → T.Dig := fun p => if p.height = (G.V b).depth p.tree then
    ((G.V b).commits p.tree).elim d₀ fun i => (G.V b).root i (M i) p.tree else d₀
  let nodes : Pos → Option (T.Dig × T.Dig) := fun p =>
    if p.height ≠ 0 ∧ (G.V b).Placed p then some (d₀, d₀) else none
  let D : DB (Cell T) T.Val := fun c => match c with
    | .leaf t x row => if rows t x = some row then some (vd (dg ⟨t, 0, x⟩)) else none
    | .node p a a' => if nodes p = some (a, a') then some (vd (dg p)) else none
    | .keys l => if l = l₀ then some (val ((G.V b).kd (M 0)) (Y 0)) else none
    | .round c i k m => if c = b ∧ k = T.zero ∧ m = M i then some (val T.zero (Y i)) else none
  have hlast : ∀ n, n < 2 ^ 16 → D (chainOf b M n).last = some (val T.zero (Y n)) := fun n hn => by
    rw [chainOf_last]
    simp only [D, ofNat_val hn, and_self, if_true]
  have hlink : ∀ n, n < 2 ^ 16 → G.Linked D (chainOf b M n) := fun n => by
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih =>
        intro hn
        refine ⟨ih (by omega), ?_, _, hlast n (by omega), hcv _ _⟩
        rw [chainOf_num, ofNat_val hn, ofNat_val (by omega)]
  have hpast : ∀ n, n ≤ 2 ^ 16 → ((G.past D (chainOf b M n)).map fun a => (a.1.msg, a.2)) =
      (List.range n).map fun r => (M r, Y r) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
        intro hn
        rw [chainOf, Game.past, List.map_append, ih (by omega), hlast n (by omega), List.range_succ,
          List.map_append]
        simp [Game.flat, chainOf_msg, hst]
  let r : Run T := ⟨chainOf b M R, rest, l₀, rows, nodes⟩
  have top : ∀ p i, (G.V b).Placed p → p.height = (G.V b).depth p.tree →
      (G.V b).commits p.tree = some i →
      G.field (.round b i T.zero (M i)) (.pos p) = some (.inl (dg p)) := fun p i ⟨_, _, h3⟩ e hi => by
    have hx : p.index = 0 := by
      rw [e, Nat.sub_self, pow_zero] at h3
      exact Fin.ext (by simpa using h3)
    simp only [Game.field, dg, hi, e, hx, and_self, if_true, Option.elim_some]
  have parent : ∀ p, (G.V b).Placed p → p.height ≠ (G.V b).depth p.tree → ∃ p' : Pos,
      p'.tree = p.tree ∧ p'.height.val = p.height.val + 1 ∧ p'.height ≠ 0 ∧ (G.V b).Placed p' ∧
      nodes p' = some (d₀, d₀) ∧ G.field (.node p' d₀ d₀) (.pos p) = some (.inl (dg p)) :=
    fun p ⟨h1, h2, h3⟩ e => by
      have hlt : p.height.val < ((G.V b).depth p.tree).val :=
        lt_of_le_of_ne h2 fun h => e (Fin.ext h)
      let p' : Pos := ⟨p.tree, ⟨p.height.val + 1, by have := ((G.V b).depth p.tree).2; omega⟩,
        ⟨p.index.val / 2, by have := p.index.2; omega⟩⟩
      have hp' : (G.V b).Placed p' := by
        refine ⟨h1, hlt, ?_⟩
        show p.index.val / 2 < 2 ^ (((G.V b).depth p.tree).val - (p.height.val + 1))
        have e2 : ((G.V b).depth p.tree).val - p.height.val =
            ((G.V b).depth p.tree).val - (p.height.val + 1) + 1 := by omega
        have h4 := pow_succ 2 (((G.V b).depth p.tree).val - (p.height.val + 1))
        rw [e2] at h3
        omega
      have hne : p'.height ≠ 0 := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
      refine ⟨p', rfl, rfl, hne, hp', if_pos ⟨hne, hp'⟩, ?_⟩
      simp only [Game.field, dg, p', e, and_self, if_true, if_false, ite_self]
  have up : ∀ p, (G.V b).Placed p → ∃ c', (r.Hashes c' ∨ c' ∈ r.chain.cells) ∧
      G.field c' (.pos p) = some (.inl (dg p)) := fun p hp => by
    by_cases e : p.height = (G.V b).depth p.tree
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hp.1
      have hi' : Fin.ofNat (2 ^ 16) i.val = i := Fin.ext (ofNat_val i.2)
      refine ⟨_, Or.inr ?_, top p i hp e hi⟩
      have := mem_chainOf b M R i (hc _ _ hi)
      rwa [hi'] at this
    · obtain ⟨p', -, -, -, -, hn, hf⟩ := parent p hp e
      exact ⟨.node p' d₀ d₀, Or.inl hn, hf⟩
  have down : ∀ k p, (G.V b).Placed p → (G.V b).commits p.tree = some 0 →
      ((G.V b).depth p.tree).val = p.height.val + k → ∃ c', G.Reads D (.first b (M 0)) c' ∧
        G.field c' (.pos p) = some (.inl (dg p)) := fun k => by
    induction k with
    | zero =>
        exact fun p hp hi e => ⟨_, .own (List.mem_singleton.2 rfl), top p 0 hp (Fin.ext e.symm) hi⟩
    | succ k ih =>
        intro p hp hi e
        obtain ⟨p', h1, h2, h3, h4, hn, hf⟩ := parent p hp fun h => by rw [← h] at e; omega
        obtain ⟨c', h5, h6⟩ := ih p' h4 (by rw [h1, hi]) (by rw [h1]; omega)
        exact ⟨.node p' d₀ d₀, .down (c := .node p' d₀ d₀) h5 h3 (if_pos hn)
          (by rw [Game.key, hvd]; exact h6), hf⟩
  have hkd : G.field (.round b 0 T.zero (M 0)) (Cell.keys l₀).label =
      some (G.key (.keys l₀) (val ((G.V b).kd (M 0)) (Y 0))) := by
    simp [Game.field, Game.key, Cell.label, hcv]
  refine ⟨D, r, chainOf_cls b M R, ⟨⟨hlink R hR', ?_, fun c hc' => ?_⟩, _, hlast R hR', ?_⟩, ?_,
    ⟨hlink R hR', ?_, .down (.own (mem_chainOf b M R 0 (Nat.zero_le _))) trivial (if_pos rfl) hkd⟩,
    chainOf_start b M R, fun t x row ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show (chainOf b M R).num.val + 1 = (G.V (chainOf b M R).cls).rounds
    rw [chainOf_num, chainOf_cls, ofNat_val hR', hR]
  · cases c with
    | leaf t x row =>
        obtain ⟨h1, h2⟩ := hrows t x row hc'
        obtain ⟨c', h3, h4⟩ := up _ h1
        refine ⟨?_, _, c', if_pos hc', h3, by rw [Game.key, hvd]; exact h4⟩
        show G.len row = (G.V (chainOf b M R).cls).rowLen (chainOf b M R).start.msg t
        rw [chainOf_cls, chainOf_start]
        exact h2
    | node p a a' =>
        have h0 : nodes p = some (a, a') := hc'
        have h1 : p.height ≠ 0 ∧ (G.V b).Placed p := by
          by_contra hn
          simp only [nodes, if_neg hn] at h0
          cases h0
        obtain ⟨c', h3, h4⟩ := up _ h1.2
        exact ⟨h1.1, _, c', if_pos h0, h3, by rw [Game.key, hvd]; exact h4⟩
    | keys l =>
        obtain rfl : l = l₀ := hc'
        exact ⟨trivial, _, .round b 0 T.zero (M 0), if_pos rfl,
          Or.inr (mem_chainOf b M R 0 (Nat.zero_le _)), hkd⟩
    | round _ _ _ _ => exact hc'.elim
  · show (G.V (chainOf b M R).cls).checks l₀ _ rest rows
    rw [chainOf_cls, hpast R hR'.le, chainOf_msg, hst]
    rw [List.range_succ, List.map_append] at hchk
    exact hchk
  · rintro ⟨c, c', u, u', hne, hu, hu', hl, -⟩
    have hl' : c.label = c'.label := hl
    apply hne
    cases c <;> cases c' <;> simp only [Cell.label, Label.pos.injEq, Label.round.injEq,
      Pos.mk.injEq, reduceCtorEq] at hl' <;>
      simp only [D, Option.ite_none_right_eq_some] at hu hu'
    · obtain ⟨rfl, -, rfl⟩ := hl'
      rw [Option.some.inj (hu.1.symm.trans hu'.1)]
    · have h := hu'.1
      rw [← hl'] at h
      simp [nodes] at h
    · have h := hu.1
      rw [hl'] at h
      simp [nodes] at h
    · subst hl'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hu.1.symm.trans hu'.1))
      rfl
    · rw [hu.1, hu'.1]
    · obtain ⟨rfl, rfl⟩ := hl'
      rw [hu.1.2.1, hu.1.2.2, hu'.1.2.1, hu'.1.2.2]
  · show (chainOf b M R).num.val < (G.V (chainOf b M R).cls).rounds
    rw [chainOf_num, chainOf_cls, ofNat_val hR', hR]
    omega
  · cases h with
    | own hm => cases List.mem_singleton.1 hm
    | down _ _ hu _ => exact (Option.ite_none_right_eq_some.1 hu).1
  · obtain ⟨h1, h2⟩ := hrows t x row h
    obtain ⟨c', h3, h4⟩ := down ((G.V b).depth t).val ⟨t, 0, x⟩ h1 ht (Nat.zero_add _).symm
    exact .down h3 h2 (if_pos h) (by rw [Game.key, hvd]; exact h4)

end Base

section Local
variable {U Y E S : Type}

def One : FlatQ U Y (ℕ → E) S → Bool → Prop
  | .done _, _ => True
  | .send _ _ k, b => b = true ∧ ∀ m, One (k m) false
  | .commit _ _ _ k, b => b = true ∧ ∀ m, One (k m) false
  | .chal _ _ _ k, _ => ∀ x, One (k x) true
  | .read _ _ _ k, b => ∀ rows, One (k rows) b

variable (w n : ℕ → ℕ)

def NarrowI : Iop (ℕ → E) S → Prop
  | .done _ => True
  | .send _ k => ∀ m, NarrowI (k m)
  | .commit _ _ k => ∀ m, NarrowI (k m)
  | .chal _ _ k => ∀ x, NarrowI (k x)
  | .read i _ xs k => (∀ h, xs h < n i) ∧
      (∀ rows rows', (∀ h, ∀ j < w i, rows' h j = rows h j) → k rows' = k rows) ∧
      ∀ rows, NarrowI (k rows)

def NarrowQ : FlatQ U Y (ℕ → E) S → Prop
  | .done _ => True
  | .send _ _ k => ∀ m, NarrowQ (k m)
  | .commit _ _ _ k => ∀ m, NarrowQ (k m)
  | .chal _ _ _ k => ∀ x, NarrowQ (k x)
  | .read i _ xs k => (∀ h, xs h < n i) ∧
      (∀ rows rows', (∀ h, ∀ j < w i, rows' h j = rows h j) → k rows' = k rows) ∧
      ∀ rows, NarrowQ (k rows)

variable {w n}

theorem round_local {ws ws' : ℕ → ℕ → ℕ → E}
    (h : ∀ i, ∀ x < n i, ∀ j < w i, ws' i x j = ws i x j) (q : FlatQ U Y (ℕ → E) S) :
    ∀ b m m', One q b → NarrowQ w n q → (b = true → m' 0 = m 0) →
      (∀ y, q.step ws' y m' = q.step ws y m ∧ One (q.step ws y m) true ∧
        NarrowQ w n (q.step ws y m)) ∧ q.ends ws' m' = q.ends ws m ∧
      ∀ p ∈ q.reads ws' m', p.2 < n p.1 := by
  induction q with
  | done o => exact fun _ _ _ _ _ _ => ⟨fun _ => ⟨rfl, trivial, trivial⟩, rfl, fun _ h => h.elim⟩
  | send M parse k ih =>
      intro b m m' h1 h2 h3
      simp only [FlatQ.step, FlatQ.ends, FlatQ.reads, h3 h1.1]
      exact ih _ false _ _ (h1.2 _) (h2 _) nofun
  | commit i M parse k ih =>
      intro b m m' h1 h2 h3
      simp only [FlatQ.step, FlatQ.ends, FlatQ.reads, h3 h1.1]
      exact ih _ false _ _ (h1.2 _) (h2 _) nofun
  | chal C μ take k ih =>
      exact fun _ _ _ h1 h2 _ => ⟨fun _ => ⟨rfl, h1 _, h2 _⟩, rfl, fun _ h => h.elim⟩
  | read i t xs k ih =>
      intro b m m' h1 h2 h3
      have e : (k fun x => ws' i (xs x)) = k fun x => ws i (xs x) :=
        h2.2.1 _ _ fun x j hj => h i _ (h2.1 x) j hj
      obtain ⟨h4, h5, h6⟩ := ih (fun x => ws i (xs x)) b m m' (h1 _) (h2.2.2 _) h3
      simp only [FlatQ.step, FlatQ.ends, FlatQ.reads, e]
      refine ⟨h4, h5, ?_⟩
      rintro p (⟨x, rfl⟩ | hp)
      · exact h2.1 x
      · exact h6 p hp

theorem run_local {ws ws' : ℕ → ℕ → ℕ → E}
    (h : ∀ i, ∀ x < n i, ∀ j < w i, ws' i x j = ws i x j) (m : ℕ → U) :
    ∀ (tr : List ((ℕ → U) × Y)) (q : FlatQ U Y (ℕ → E) S), One q true → NarrowQ w n q →
      q.Accepts ws tr m → q.Accepts ws' (tr.map fun a => (fun _ => a.1 0, a.2)) (fun _ => m 0) ∧
        ∀ p ∈ q.places ws' (tr.map fun a => (fun _ => a.1 0, a.2)) (fun _ => m 0), p.2 < n p.1
  | [], q, h1, h2, ha => by
      obtain ⟨-, h4, h5⟩ := round_local h q true m (fun _ => m 0) h1 h2 fun _ => rfl
      exact ⟨by show (q.ends ws' _).isSome; rw [h4]; exact ha, h5⟩
  | a :: tr, q, h1, h2, ha => by
      obtain ⟨h3, -, h5⟩ := round_local h q true a.1 (fun _ => a.1 0) h1 h2 fun _ => rfl
      obtain ⟨h6, h7, h8⟩ := h3 a.2
      obtain ⟨h9, h10⟩ := run_local h m tr _ h7 h8 ha
      rw [← h6] at h9 h10
      exact ⟨h9, fun p hp => hp.elim (h5 p) (h10 p)⟩

def NoMsg : List Step → Prop
  | .msg _ :: _ => False
  | _ => True

theorem single_msg {M : Type} {d : Decode M} : ∀ {ss : List Step},
    Single (.msg d :: ss) → Single ss ∧ NoMsg ss
  | [], _ => ⟨trivial, trivial⟩
  | .msg _ :: _, h => h.elim
  | .draw _ :: _, h => ⟨h, trivial⟩

theorem single_draw' {C : Type} {d : Decode C} {ss : List Step}
    (h : Single (.draw d :: ss)) : Single ss := by
  simpa only [Single] using h

theorem readQ_local {L W : ℕ} (p : Iop (ℕ → E) S) : ∀ ss b, Single ss → (b = false → NoMsg ss) →
    NarrowI w n p → One (readQ L W p ss) b ∧ NarrowQ w n (readQ L W p ss) := by
  induction p with
  | done o => exact fun ss _ _ _ _ => by rw [readQ]; exact ⟨trivial, trivial⟩
  | send M k ih =>
      intro ss b h1 h2 h3
      rcases ss with _ | ⟨_ | _, ss⟩ <;> simp only [readQ]
      · exact ⟨trivial, trivial⟩
      · split
        · have h4 := fun m => ih m ss false (single_msg h1).1 (fun _ => (single_msg h1).2) (h3 m)
          exact ⟨⟨by cases b; exact (h2 rfl).elim; rfl, fun m => (h4 m).1⟩, fun m => (h4 m).2⟩
        · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
  | commit i M k ih =>
      intro ss b h1 h2 h3
      rcases ss with _ | ⟨_ | _, ss⟩ <;> simp only [readQ]
      · exact ⟨trivial, trivial⟩
      · split
        · have h4 := fun m => ih m ss false (single_msg h1).1 (fun _ => (single_msg h1).2) (h3 m)
          exact ⟨⟨by cases b; exact (h2 rfl).elim; rfl, fun m => (h4 m).1⟩, fun m => (h4 m).2⟩
        · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
  | chal C μ k ih =>
      intro ss b h1 h2 h3
      rcases ss with _ | ⟨_ | _, ss⟩ <;> simp only [readQ]
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · split
        · have h4 := fun x => ih x ss true (single_draw' h1) nofun (h3 x)
          exact ⟨fun x => (h4 x).1, fun x => (h4 x).2⟩
        · exact ⟨trivial, trivial⟩
  | read i t xs k ih =>
      intro ss b h1 h2 h3
      rw [readQ]
      have h4 := fun rows => ih rows ss b h1 h2 (h3.2.2 rows)
      exact ⟨fun rows => (h4 rows).1, h3.1, fun rows rows' hr =>
        congrArg (fun p => readQ L W p ss) (h3.2.1 rows rows' hr),
        fun rows => (h4 rows).2⟩

theorem narrow_after {S' : Type} {g : S' → Iop (ℕ → E) S} (h : ∀ s, NarrowI w n (g s)) :
    ∀ p : Prot S', NarrowI w n (Iop.after p g)
  | .done none => trivial
  | .done (some s) => h s
  | .send _ k => fun m => narrow_after h (k m)
  | .chal _ _ k => fun x => narrow_after h (k x)

theorem check_congr {b b' : Prop} {i : Decidable b} {i' : Decidable b'} {k : Prot S} (h : b ↔ b') :
    @check S b i k = @check S b' i' k := by
  obtain rfl := propext h
  congr

variable [Field E] [Fintype E] {nz : ℕ}

theorem narrow_levelsQ (cm : ℕ → E) (om0 : (ℕ → E) → E) :
    ∀ (ls : List Lv) (i before : ℕ) (st : St E nz), (∀ j l, ls[j]? = some l → w (i + j) = 2 ^ l.k ∧
      n (i + j) = 2 ^ (lastVars before (ls.take (j + 1)) + l.rate)) →
      NarrowI w n (levelsQ cm om0 i before ls st)
  | [], _, _, _, _ => trivial
  | [lv], i, before, st, h => by
      obtain ⟨hw, hn⟩ : w i = 2 ^ lv.k ∧ n i = 2 ^ (before - lv.k + lv.rate) := h 0 lv rfl
      rw [levelsQ]
      refine narrow_after (fun s Go => ?_) _
      refine narrow_after (fun d => ?_) _
      refine ⟨fun x => lt_of_lt_of_eq (d.1 x).2 hn.symm, fun rows rows' hr => ?_, fun rows => ?_⟩
      · rw [hw] at hr
        refine congrArg (fun p => Iop.after p _) (check_congr (forall_congr' fun x => ?_))
        rw [hr x 0 (Nat.two_pow_pos _),
          Finset.sum_congr rfl fun j hj => by rw [hr x j (Finset.mem_Ico.1 hj).2]]
      · refine narrow_after (fun u => ?_) _
        trivial
  | lv :: lv' :: rest, i, before, st, h => by
      obtain ⟨hw, hn⟩ : w i = 2 ^ lv.k ∧ n i = 2 ^ (before - lv.k + lv.rate) := h 0 lv rfl
      rw [levelsQ]
      refine narrow_after (fun s o => ?_) _
      refine narrow_after (fun pt hv => ?_) _
      refine narrow_after (fun d => ?_) _
      refine ⟨fun x => lt_of_lt_of_eq (d.1 x).2 hn.symm, fun rows rows' hr => ?_, fun rows => ?_⟩
      · rw [hw] at hr
        have e : ∀ cf z x, ∑ j ∈ range (2 ^ lv.k), cj lv.k cf z j * rows' x j =
            ∑ j ∈ range (2 ^ lv.k), cj lv.k cf z j * rows x j := fun cf z x =>
          Finset.sum_congr rfl fun j hj => by rw [hr x j (Finset.mem_range.1 hj)]
        simp only [e]
      · refine narrow_levelsQ cm om0 (lv' :: rest) _ _ _ fun j l hl => ?_
        have := h (j + 1) l hl
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this

theorem narrow_outerCheckQ (cm : ℕ → E) (kd : Kind) (front : Prot (E × (ℕ → E)))
    (h : ∀ j l, kd.levels[j]? = some l → w j = 2 ^ l.k ∧ n j = 2 ^ depthAt kd j) :
    NarrowI w n (outerCheckQ nz cm kd front) := by
  rw [outerCheckQ]
  refine narrow_after (fun pt hv => ?_) _
  refine narrow_after (fun o => narrow_levelsQ _ _ _ _ _ _ fun j l hl => ?_) _
  have := h j l hl
  rw [depthAt, hl] at this
  rw [Nat.zero_add]
  exact this

end Local

theorem finite_cells (T : Sorts) [Finite T.Row] [Finite T.Msg] [Finite T.Keys] [Finite T.Dig]
    [Finite T.CV] : Finite (Cell T) := by
  refine Finite.of_surjective (α := (Compile.Tree × Index × T.Row) ⊕
      ((Compile.Tree × Fin 256 × Index) × T.Dig × T.Dig) ⊕ T.Keys ⊕ (Cls × RoundNumber × T.CV × T.Msg))
    (Sum.elim (fun a => .leaf a.1 a.2.1 a.2.2) (Sum.elim
      (fun a => .node ⟨a.1.1, a.1.2.1, a.1.2.2⟩ a.2.1 a.2.2)
      (Sum.elim .keys fun a => .round a.1 a.2.1 a.2.2.1 a.2.2.2))) ?_
  rintro (⟨t, x, r⟩ | ⟨⟨t, h, x⟩, a, b⟩ | l | ⟨c, i, k, m⟩)
  · exact ⟨.inl (t, x, r), rfl⟩
  · exact ⟨.inr (.inl ((t, h, x), a, b)), rfl⟩
  · exact ⟨.inr (.inr (.inl l)), rfl⟩
  · exact ⟨.inr (.inr (.inr (c, i, k, m))), rfl⟩

instance (N : ℕ) : Finite (Words N) := (List.finite_length_le Word N).to_subtype

def Words.mk' {N : ℕ} (n : ℕ) (h : n ≤ N) (g : ℕ → Word) : Words N :=
  ⟨List.ofFn fun i : Fin n => g i, by rw [List.length_ofFn]; exact h⟩

theorem Words.at_mk' {N n i : ℕ} (h : n ≤ N) (g : ℕ → Word) (hi : i < n) :
    (Words.mk' n h g).at i = g i := by
  simp [Words.at, Words.mk', hi]

theorem exists_cut {L N : ℕ} (h : L ≤ N) :
    ∃ cut : (Fin L → Word) → Words N, ∀ a (j : Fin L), (cut a).at j = a j :=
  ⟨fun a => Words.mk' L h fun j => if hj : j < L then a ⟨j, hj⟩ else 0,
    fun _ j => (Words.at_mk' h _ j.2).trans (dif_pos j.2)⟩

end Aggregate.Iop.CompileOuter
