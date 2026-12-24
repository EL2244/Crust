import RecursiveNode.SpreadQuorum
import WordProgramProof.LinkedCellRefinement
import WordProgramProof.AccountFactSoundness
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
/-! L with the spread quorum is natural, and sound over a bundle (by a ring argument and a descent). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
include h
theorem times_hom (x) : ∀ n, f.n (times A x n) = times A' (f.n x) n
  | 0 => h.cN _ | 1 => rfl | n + 2 => by rw [times, times, h.add, times_hom x (n + 1)]
theorem riseX_hom (e t kr b l) : ∀ j p, (riseX A e t kr b j p l).map (fun c => (c.1, c.2.map f)) = riseX A' (f.b e) (f.n t) (f.w kr) (f.n b) (f.n j) (f.n p) (l.map (rowMap f)) := by
  induction l with
  | nil => intros; hom h [riseX]
  | cons r l ih => intros; simp only [riseX, List.map_cons, ih, ← e_up h, q_place h]; hom h []
theorem xMet_hom (P r d x w l) : xMet A' P r d (x.map f) (w.map f) (l.map (rowMap f)) = mapC f (xMet A P r d x w l) := by
  rcases l with _ | ⟨⟨_ | ⟨kr, _ | ⟨hv, _ | ⟨z, _ | ⟨zP, _ | _⟩⟩⟩⟩, _ | ⟨t, _ | ⟨b, _ | ⟨bP, _ | _⟩⟩⟩, e, g⟩, _ | ⟨y, l⟩⟩ <;>
    first
    | (simp only [xMet, List.map_cons, List.map_nil, rowMap]; hom h []; done)
    | skip
  have u := fun g => e_up h y g kr; have v := q_place h y
  rw [List.map_cons, List.map_cons]; generalize rowMap f y = y' at u v
  simp only [xMet, rowMap, List.map_cons, List.map_nil, mapC, riseX_hom h, ← u, v]
  hom h [auOf, sqz, openA, cellOf_hom h, rkOf_hom h, owOf_hom h, times_hom h, SPub.map, LW.map, List.map_map, Function.comp_def]
theorem OIn.cksX_hom (P r d) (i : OIn W N B) : OIn.cksX A' P r d (Tr.oin.map f i) = mapC f (OIn.cksX A P r d i) := by
  rw [OIn.cksX, OIn.cksX, mapC_app]
  refine congr (congrArg _ ?_) (xMet_hom h ..)
  show Lcore A' P (i.1.map f) (i.2.1.map f) ++ [(_, .eqN (f.b _) (f.n _) (f.n _)), (_, .isT _ (A'.lt (f.n _) _))] = _
  hom h [List.cons_append, List.nil_append, Lcore, openA, cellOf_hom h, rkOf_hom h, List.map_map, Function.comp_def, owOf_hom h, LW.map, SPub.map]
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)} {r d : Nat} {Row : SPub W U → W → W → Prop}
theorem times_val (x : U) : ∀ n, times (val o) x n = .ofNat (x.toNat * n)
  | 0 => rfl | 1 => by simp [times]
  | n + 2 => by rw [times, times_val x (n + 1), vadd, Nat.mul_succ x.toNat (n + 1), UInt64.ofNat_add, UInt64.ofNat_toNat]
theorem ltN {j} {t : U} (a : j < 2 ^ 64) : (UInt64.ofNat j < t) ↔ j < t.toNat := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt a]
theorem riseX_ok (t b : U) (kr : W) (z : Ro W) (l : List (Ro W)) : ∀ (j : Nat) (y : Ro W), j + l.length < 2 ^ 64 → allOk (riseX (val o) true t kr b (.ofNat j) (y.place (val o)) l) →
    (∀ i < l.length, j + i < t.toNat → (((y :: l).getD (i + 1) z).up (val o) true kr).2.ok ∧ ((y :: l).getD i z).place (val o) < ((y :: l).getD (i + 1) z).place (val o)) ∧ (j + l.length < t.toNat → ((y :: l).getD l.length z).place (val o) ≤ b) := by
  induction l with
  | nil => intro j y a k; exact ⟨nofun, fun g => by have := k _ (.head _); simpa [Chk.ok, ltN (show j < _ from a), show j < t.toNat from g] using this⟩
  | cons u l ih =>
    intro j y a k
    have e : (val o).inc (.ofNat j) = .ofNat (j + 1) := by rw [vinc, UInt64.ofNat_add]; rfl
    simp only [length_cons] at a
    simp only [allOk, riseX, forall_mem_cons, e] at k
    obtain ⟨p, q⟩ := ih (j + 1) u (by omega) k.2.2
    refine ⟨fun i n g => ?_, fun g => q (by simp only [length_cons] at g; omega)⟩
    cases i with
    | zero => rw [vlt, decide_eq_true ((ltN (j := j) (by omega)).2 g)] at k; exact ⟨k.1, by simpa [Chk.ok] using k.2.1⟩
    | succ i => exact p i (by simpa using n) (by omega)
/-- max(1, t) distinct places of p have Q on their word tk -/
def MetE (p : Quo W) (Q : W → Prop) : Prop := ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ Q k.2
theorem MetE.imp {p : Quo W} {Q Q'} (h : MetE p Q) (g : ∀ k, Q k → Q' k) : MetE p Q' := let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, g _ x.2⟩⟩
theorem met_of {p : Quo W} {Q : W → Prop} (g : Nat → Nat) (a : ∀ n < max p.t.toNat 1, ∃ y, p.ks[g n]? = some y ∧ Q y.2)
    (s : ∀ n, n + 1 < p.t.toNat → (UInt64.ofNat (g n)) < .ofNat (g (n + 1))) : MetE p Q := by
  have mono : ∀ n m, m < n → n < p.t.toNat → (UInt64.ofNat (g m)) < .ofNat (g n) := fun n => by
    induction n with
    | zero => nofun
    | succ n ih => intro m u t; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => UInt64.lt_trans (ih m u (by omega)) (s n t)) fun u => u ▸ s n t
  refine ⟨(range (max p.t.toNat 1)).map g, pairwise_map.2 (pairwise_lt_range.imp_of_mem fun {m n} _ hn u e => ?_), by simp, by simp; omega,
    fun i m => by obtain ⟨n, hn, rfl⟩ := mem_map.1 m; exact a n (mem_range.1 hn)⟩
  have := mono n m u (by have := mem_range.1 hn; omega); rw [e] at this; exact UInt64.lt_irrefl _ this
def pre (k hi : U) : U := (if 0 < k then k else hi) - 1
variable (o r) in
def sqC (z : W) (k b : U) : Call W := (DomainTagNumber.sq, [z, (val o).pk k b (.ofNat r) 0])
variable (o r d) in
def xC (k hi : U) : List (Ro W) → List (Call W)
  | ⟨[kr, hv, z, zP], [t, b, bP], _, _⟩ :: l => (DomainTagNumber.au, [(val o).pk t 1 (.ofNat d) 0, kr, hv]) :: sqC o r z k b :: sqC o r zP (pre k hi) bP :: rowCE o l
  | _ => []
variable (o P D r d Row) in
/-- L holds for the cell x, with a record on each row; its calls are in D -/
structure XOk (x : SPub W U) (w : Lw W) (l : List (Ro W)) : Prop where
  ok : okL o P x w = true
  hd : w.hd = true → x.k = w.lo
  sh : l.tail.map ChainCircuits.Row.shape = replicate r (3, 0, 0, d)
  met : allOk (xMet (val o) P r d x w l)
  rw : ∀ y ∈ l.tail, Row x (y.al (val o)) (y.tk (val o))
  cs : callsE o P x w ⊆ D ∧ xC o r d x.k w.hi l ⊆ D
  it : factC o (.s x) ⊆ D
variable (o D r) in
def Sq (z : W) (k b : U) : Prop := ∃ y, sqC o r y k b ∈ D ∧ z = sqz (val o) r y k b
variable (o P D r Row) in
structure Cel (p : Quo W) (k : Nat) (x : SPub W U) (w : Lw W) (v : U × U × (Nat → Nat)) : Prop where
  key : ∀ i < r, (if r < p.t.toNat then k * r else 0) + i < max p.t.toNat 1 → ∃ y, p.ks[v.2.2 i]? = some y ∧ ∃ a, Row x a y.2
  step : ∀ i, i + 1 < r → (if r < p.t.toNat then k * r else 0) + 1 + i < p.t.toNat → (UInt64.ofNat (v.2.2 i)) < .ofNat (v.2.2 (i + 1))
  ends : r < p.t.toNat → (0 < k → k * r < p.t.toNat → v.2.1 < .ofNat (v.2.2 0)) ∧ (k * r + r < p.t.toNat → .ofNat (v.2.2 (r - 1)) ≤ v.1)
  own : r < p.t.toNat → Sq o D r w.z x.k v.1 ∧ p.t ≤ .ofNat (w.hi.toNat * r) ∧ Sq o D r w.zP (pre x.k w.hi) v.2.1 ∧ x.Ap = openA (val o) P w.au w.zP w.restP w.blindsP w.lo w.hi
variable (c : Cx o P D)
include c
theorem XOk.cel (rl : r < 2 ^ 32) {x w l k} (h : XOk o P D r d Row x w l) (xk : x.k = .ofNat k) (kl : k < 2 ^ 16) {p : Quo W}
    (pc : polQ o d 1 p ⊆ D) (e : p.au o d = w.au) : 0 < r ∧ (w.hd = true ∨ r < p.t.toNat → ∃ v, Cel o P D r Row p k x w v) := by
  obtain ⟨-, -, sh, m, v, ⟨-, cs⟩, -⟩ := h
  unfold xMet at m; split at m
  case h_2 => simp [allOk, Chk.ok] at m
  rename_i kr hv z zP t b bP f g y l
  simp only [xC, cons_subset, tail_cons] at cs sh v
  simp only [polQ, cons_subset, append_subset] at pc
  have ln : l.length + 1 = r := by simpa using congrArg length sh
  simp only [allOk, forall_mem_cons] at m
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := m
  have q := (c.nc.args pc.1 cs.1 (e.trans (eq_of_beq m1))).2
  simp only [cons.injEq, and_true] at q
  obtain rfl := (c.num.pk q.1).1
  obtain ⟨-, rfl, rfl⟩ := q
  refine ⟨by omega, fun on => ?_⟩
  have mu : k * r < 2 ^ 48 := Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' kl rl) (by decide)
  have kn : x.k.toNat = k := by rw [xk, UInt64.toNat_ofNat']; omega
  have up : (0 : U) < x.k ↔ 0 < k := by rw [UInt64.lt_iff_toNat_lt, kn]; rfl
  obtain ⟨j, ej, jl⟩ : ∃ j, j = (if r < p.t.toNat then k * r else 0) ∧ j < 2 ^ 48 := ⟨_, rfl, by split <;> omega⟩
  have e1 : (if r < p.t.toNat then UInt64.ofNat (k * r) else 0) = .ofNat j := by rw [ej]; split <;> rfl
  have e2 : UInt64.ofNat j + 1 = .ofNat (j + 1) := by rw [UInt64.ofNat_add]; rfl
  simp only [vlt, vcN, vselN, times_val, kn, ltN (show r < 2 ^ 64 by omega), decide_eq_true_eq, e1, vinc, e2, vsub, vand, vle, ltN (show j < 2 ^ 64 by omega)] at m2 m3 m4 m5 m6 m7 m8
  rw [show (val o).or w.hd (decide (r < p.t.toNat)) = true by rcases on with a | a <;> simp [a]] at m8
  obtain ⟨n1, n2⟩ := riseX_ok _ _ _ y l (j + 1) y (by omega) m8
  have pl : ∀ u : Ro W, u.place (val o) = .ofNat (AppendTrees.idx u.path) := fun u => by simp only [ChainCircuits.Row.place, val, ofBits_idx]
  simp only [pl] at n1 n2 m6
  refine ⟨(b, bP, fun i => AppendTrees.idx ((y :: l).getD i y).path), fun i u t => ?_, fun i u t => (n1 i (by omega) (by omega)).2,
    fun s => by rw [if_pos s] at ej; exact ⟨fun u t => by simpa [Chk.ok, s, up.2 u, ej, t] using m6, fun t => (show l.length = r - 1 by omega) ▸ n2 (by omega)⟩,
    fun s => ⟨⟨z, cs.2.1, by simpa [Chk.ok, s] using m2⟩, by simpa [Chk.ok, s] using m5, ⟨zP, cs.2.2.1, by simpa [Chk.ok, s, pre] using m3⟩, by simpa [Chk.ok, s] using m4⟩⟩
  have mu : (y :: l).getD i y ∈ y :: l := by
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem (show i < (y :: l).length by rw [length_cons, ln]; exact u)]; exact getElem_mem _
  have un : (((y :: l).getD i y).up (val o) true (root o DomainTagNumber.kn d (p.lv o))).2.ok := by
    cases i with
    | zero => rwa [show (val o).or w.hd (decide (r < p.t.toNat) && decide (j < p.t.toNat)) = true by rcases on with a | a; simp [a]; simp [a, show j < p.t.toNat by omega]] at m7
    | succ i => exact (n1 i (by omega) (by omega)).1
  simp only; generalize (y :: l).getD i y = u at mu un
  have pl : u.path.length = d := by
    have := mem_map_of_mem (f := ChainCircuits.Row.shape) mu; rw [sh] at this
    simpa [ChainCircuits.Row.shape] using congrArg (·.2.2.2) (eq_of_mem_replicate this)
  have z := c.nc.climb (fun _ z => cs.2.2.2 (mem_flatMap.2 ⟨u, mu, .tail _ z⟩)) pc.2.1 pl (by rw [← climb_val, ← root_tr]; simpa [ChainCircuits.Row.up, Chk.ok] using un)
  rw [getD_eq_getElem?_getD] at z
  have g := cs.2.2.2 (mem_flatMap.2 ⟨u, mu, .head _⟩)
  cases w : p.ks[AppendTrees.idx u.path]? with
  | none => simp [Quo.lv, w] at z; exact (c.nc.ne g z).elim
  | some s =>
    simp [Quo.lv, w] at z
    exact ⟨s, rfl, _, (cons.inj (cons.inj (c.nc.args g (pc.2.2 (mem_map_of_mem (mem_of_getElem? w))) z).2).2).1 ▸ v u mu⟩
/-- the cell before, opened twice -/
theorem XOk.back {x w l y v m} (h : XOk o P D r d Row x w l) (g : XOk o P D r d Row y v m) (e : y.A = openA (val o) P w.au w.zP w.restP w.blindsP w.lo w.hi) : w.au = v.au ∧ w.zP = v.z ∧ w.lo = v.lo ∧ w.hi = v.hi := by
  have cs := h.cs.1; have cv := g.cs.1; simp only [callsE, append_subset] at cs; simp only [callsE, oaC, append_subset, cons_subset] at cv
  obtain ⟨e1, e2⟩ := c.oa cs.1.2 cv.1.1.2.2 cv.1.1.2.1 (okL_ok c.ok.on h.ok).2.1 (e.symm.trans (okL_ok c.ok.on g.ok).2.2.1)
  refine ⟨e1, ?_, c.al (cs.1.2 (.head _)) cv.1.1.1 e2⟩
  simp only [alOf, u_on c.ok.on] at e2; exact (c.two (cs.1.2 (.head _)) cv.1.1.1 e2).1
/-- SOUND over a bundle: max(1, t) places have a record on a cell with the same range -/
theorem x_sound (rl : r < 2 ^ 32) {b : Hd W} (bl : b.As.length < 2 ^ 16) {sw : Nat → Lw W} {sl : Nat → List (Ro W)} (h : ∀ k < b.As.length, XOk o P D r d Row (b.spub o P k) (sw k) (sl k)) {p : Quo W} (pc : polQ o d 1 p ⊆ D) :
    ∀ k < b.As.length, p.au o d = (sw k).au → MetE p fun y => ∃ j < b.As.length, (sw j).lo = (sw k).lo ∧ (sw j).hi = (sw k).hi ∧ ∃ a, Row (b.spub o P j) a y := by
  classical
  by_cases s : r < p.t.toNat; swap
  · intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro lt e
      cases hd : (sw k).hd with
      | true =>
        obtain ⟨r0, v⟩ := (h k lt).cel c rl rfl (by omega) pc e; obtain ⟨v, g⟩ := v (.inl hd)
        exact met_of v.2.2 (fun n u => (g.key n (by omega) (by rw [if_neg s]; omega)).imp fun _ z => ⟨z.1, k, lt, rfl, rfl, z.2⟩) fun n u => g.step n (by omega) (by rw [if_neg s]; omega)
      | false =>
        obtain ⟨l, ap⟩ := (okL_ok c.ok.on (h k lt).ok).2.2.2.2 hd
        cases k with
        | zero => exact absurd l UInt64.not_lt_zero
        | succ j => obtain ⟨a, -, a3, a4⟩ := (h _ lt).back c (h j (by omega)) ap; rw [a3, a4]; exact ih j (by omega) (by omega) (e.trans a)
  intro k lt e
  have r0 := ((h k lt).cel c rl rfl (by omega) pc e).1
  have ex : ∀ j, ∃ v, j < b.As.length → p.au o d = (sw j).au → Cel o P D r Row p j (b.spub o P j) (sw j) v := fun j =>
    if u : j < b.As.length ∧ p.au o d = (sw j).au then (((h j u.1).cel c rl rfl (by omega) pc u.2).2 (.inr s)).imp fun _ t _ _ => t
    else ⟨(0, 0, id), fun a b => (u ⟨a, b⟩).elim⟩
  choose v hv using ex
  let G (j : Nat) := p.au o d = (sw j).au ∧ (sw j).lo = (sw k).lo ∧ (sw j).hi = (sw k).hi
  have back : ∀ j i, j < b.As.length → i = (if j = 0 then b.As.length else j) - 1 → G j → G i ∧ pre (.ofNat j) (sw k).hi = .ofNat i ∧ (v j).2.1 = (v i).1 := fun j i l ei g => by
    have li : i < b.As.length := by split at ei <;> omega
    obtain ⟨-, -, ⟨y, y1, y2⟩, q⟩ := (hv j l g.1).own s
    obtain ⟨a, a2, a3, a4⟩ := (h j l).back c (h i li) (by rw [← q, ei]; rfl)
    obtain ⟨z, z1, z2⟩ := ((hv i li (g.1.trans a)).own s).1
    have := c.num.pk (c.two y1 z1 (y2.symm.trans (a2.trans z2))).2
    exact ⟨⟨g.1.trans a, a3 ▸ g.2.1, a4 ▸ g.2.2⟩, g.2.2 ▸ this.1, this.2.1⟩
  have down : ∀ n j, j + n < b.As.length → G (j + n) → G j := fun n => by
    induction n with
    | zero => exact fun _ _ => id
    | succ n ih => exact fun j l g => ih j (by omega) (back (j + (n + 1)) (j + n) l (by simp) g).1
  obtain ⟨gl, hi, -⟩ := back 0 (b.As.length - 1) (by omega) rfl (down k 0 (by omega) (by rw [Nat.zero_add]; exact ⟨e, rfl, rfl⟩))
  have all : ∀ j < b.As.length, G j := fun j l => down (b.As.length - 1 - j) j (by omega) (by rwa [show j + (b.As.length - 1 - j) = b.As.length - 1 by omega])
  have hn : (sw k).hi.toNat = b.As.length := by
    have := congrArg UInt64.toNat hi; have := (sw k).hi.toNat_lt
    simp only [pre, show ¬ (0 : U) < UInt64.ofNat 0 by decide, ite_false, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one] at *; omega
  have cap : p.t.toNat ≤ b.As.length * r := by
    have := ((hv k lt e).own s).2.1
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', hn] at this; exact Nat.le_trans this (Nat.mod_le ..)
  have dv : ∀ n < p.t.toNat, n / r < b.As.length := fun n u => (Nat.div_lt_iff_lt_mul r0).2 (by omega)
  refine met_of (fun n => (v (n / r)).2.2 (n % r)) (fun n u => ?_) fun n u => ?_
  · have l := dv n (by omega); have g := all _ l
    exact ((hv _ l g.1).key _ (Nat.mod_lt n r0) (by rw [if_pos s, Nat.div_add_mod']; exact u)).imp fun _ z => ⟨z.1, _, l, g.2.1, g.2.2, z.2⟩
  · have l := dv n (by omega); have l' := dv _ u
    have := Nat.div_add_mod' n r; have := Nat.mod_lt n r0
    by_cases z : n % r + 1 < r
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / r) (c := n % r + 1) r0).2 ⟨by rw [Nat.mul_comm]; omega, z⟩
      simp only [e1, e2]; exact (hv _ l (all _ l).1).step _ z (by rw [if_pos s]; omega)
    · obtain ⟨e1, e2⟩ := (Nat.div_mod_unique (a := n + 1) (d := n / r + 1) (c := 0) r0).2 ⟨by rw [Nat.mul_succ, Nat.mul_comm]; omega, r0⟩
      rw [e1] at l'
      have a := ((hv _ l (all _ l).1).ends s).2 (by omega)
      have q := ((hv _ l' (all _ l').1).ends s).1 (Nat.succ_pos _) (by rw [Nat.succ_mul]; omega)
      rw [(back _ (n / r) l' (by simp) (all _ l')).2.2] at q
      simp only [e1, e2, show n % r = r - 1 by omega]; exact UInt64.lt_of_le_of_lt a q
variable (o P) in
/-- the cells that the run q may sign -/
def cov (q : SReq W) : List (SPub W U) := (range q.cells.length).map fun i => q.hd.spub o P (q.lo + i)
variable (o P D d Row) in
def AtX (m : W) (z : W × W) : Prop := ∀ p : Quo W, polQ o d 1 p ⊆ D → p.au o d = z.1 → MetE p fun k => ∃ x a, x.m = m ∧ factC o (.s x) ⊆ D ∧ Row x a k ∧ ∀ q, RunE o P D q → x ∈ cov o P q → z.2 = q.msg o P
variable (o P D d Row) in
def SgX (x : W × W) : Prop := ∃ m r, (DomainTagNumber.msg, [m, r]) ∈ D ∧ x.2 = o.H DomainTagNumber.msg [m, r] ∧ AtX o P D d Row m x
theorem SgX.of {x : SPub W U} {w : SWit W U Bool} (cs : callsS o P x w ⊆ D) : SgX o P D d Row (w.au, w.msg (val o) P x) ↔ AtX o P D d Row x.m (w.au, w.msg (val o) P x) :=
  have e : w.msg (val o) P x = o.H DomainTagNumber.msg [x.m, (val o).n2 w.lo w.hi] := by simp only [SWit.msg, msgOf, u_on c.ok.on]; rfl
  have m := cs (.tail _ (.tail _ (.head _)))
  ⟨fun ⟨_, _, a, b, g⟩ => (c.two m a (e.symm.trans b)).1 ▸ g, fun g => ⟨_, _, m, e, g⟩⟩
theorem boxX (rl : r < 2 ^ 32) {b : Hd W} (bl : b.short = true) (h : ∀ k < b.As.length, ∃ w l, XOk o P D r d Row (b.spub o P k) w l) {k} (lt : k < b.As.length) :
    ∃ w, True1 o P Hs box (SgX o P D d Row) (.s (b.spub o P k), .s w) ∧ callsS o P (b.spub o P k) w ⊆ D := by
  obtain ⟨w0, l0, -⟩ := h k lt
  have ex : ∀ j, ∃ w l, j < b.As.length → XOk o P D r d Row (b.spub o P j) w l := fun j => if u : j < b.As.length then (h j u).imp fun _ => Exists.imp fun _ t _ => t else ⟨w0, l0, fun a => (u a).elim⟩
  choose sw sl h using ex
  have g := h k lt
  obtain ⟨l1, _, a1, a2, a3⟩ := okL_ok c.ok.on g.ok
  have cs : callsS o P (b.spub o P k) (dS o P (b.spub o P k) (sw k)) ⊆ D := by
    have cs := g.cs.1; simp only [callsE, oaC, rkC, append_subset, cons_subset] at cs
    exact append_subset.2 ⟨cons_subset.2 ⟨cs.1.1.2.2.1, cons_subset.2 ⟨cs.1.1.2.1, cons_subset.2 cs.2⟩⟩, cs.1.1.2.2.2⟩
  refine ⟨dS o P (b.spub o P k) (sw k), ⟨R_box l1 rfl ⟨a1, ⟨?_, a2⟩, rfl⟩, ?_⟩, cs⟩
  · cases hd : (sw k).hd <;> simp only [dS, hd]; exact UInt64.le_of_lt (a3 hd).1; exact UInt64.le_refl _
  · rintro _ _ ⟨⟩ ⟨⟩
    refine (SgX.of c cs).2 fun p pc e => (x_sound c rl (by simp [Hd.short] at bl; omega) h pc k lt e).imp fun _ ⟨j, lj, lo, hi, a, z⟩ => ⟨b.spub o P j, a, rfl, (h j lj).it, z, fun q ⟨⟨_, _, dv⟩, _⟩ x => ?_⟩
    obtain ⟨i, li, x⟩ := mem_map.1 x; replace li := mem_range.1 li
    obtain ⟨l1, -, a1, -⟩ := okL_ok c.ok.on (h j lj).ok
    have y := c.dev_open dv li (append_subset.1 (append_subset.1 (h j lj).cs.1).1).1 l1 ((congrArg SPub.A x).trans a1)
    show msgOf (val o) P (b.m o P) (if (sw k).hd then .ofNat k else (sw k).lo) (sw k).hi = _
    rw [SReq.msg, show q.hd.m o P = b.m o P from congrArg SPub.m x, ← y.1, ← y.2, lo, hi]; congr 1; split; exact g.hd ‹_›; rfl
/-- BINDING: a cell word that a run rebuilt under the word of p stands only beside records of p on this txid -/
theorem bindX (rl : r < 2 ^ 32) {b : Hd W} (bl : b.short = true) (h : ∀ k < b.As.length, ∃ w l, XOk o P D r d Row (b.spub o P k) w l) {p : Quo W} {q ks} (pc : polQ o d 1 p ⊆ D) (dv : Dev o P D (p.au o d) q ks) :
    ∀ y ∈ cov o P q, y.A ∈ b.As → MetE p fun k => ∃ z a, z.m = b.m o P ∧ Row z a k := forall_mem_map.2 fun i li m => by
  obtain ⟨k, lt, e⟩ := mem_iff_getElem.1 m
  obtain ⟨w0, l0, -⟩ := h k lt
  have ex : ∀ j, ∃ w l, j < b.As.length → XOk o P D r d Row (b.spub o P j) w l := fun j => if u : j < b.As.length then (h j u).imp fun _ => Exists.imp fun _ t _ => t else ⟨w0, l0, fun a => (u a).elim⟩
  choose sw sl h using ex
  obtain ⟨l1, -, a1, -⟩ := okL_ok c.ok.on (h k lt).ok
  obtain ⟨⟨lk, q1, q2, q3, _⟩, q4, -⟩ := dv.cell i _ (getElem?_eq_getElem (mem_range.1 li))
  simp only [Hd.spub, getD_eq_getElem?_getD, q1, getElem?_eq_getElem lt, Option.getD_some] at e a1
  exact (x_sound c rl (by simp [Hd.short] at bl; omega) h pc k lt (c.oa (append_subset.1 (append_subset.1 (h k lt).cs.1).1).1 q4 (q3 ▸ q2.1 (.tail _ (.head _))) l1 (a1.symm.trans (e.trans (by rw [← q3]; rfl)))).1.symm).imp
    fun _ ⟨j, _, _, _, a, z⟩ => ⟨b.spub o P j, a, rfl, z⟩
variable {F : Fam o P Hs}
theorem SgX.up {t x} (h : SgX o (F.at' t) D d Row x) : SgX o P D d Row x := let ⟨m, s, i, j, h⟩ := h
  ⟨m, s, i, j, fun p a b => (h p a b).imp fun _ ⟨y, n, e, f, u, v⟩ => ⟨y, n, e, f, u, fun q ⟨⟨u, k, d⟩, g⟩ => v q ⟨⟨u, k, (cx c t).dev c d⟩, g⟩⟩⟩
omit c
theorem WitS.wordsX {J ch} {Hn : List (HN W)} {Lg : List (W × SReq W)} (w : WitS F (SgX o P D d Row) D ch) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, Ran o P D p) (hJ : P.x ch.length < J) : Words o P Hs (fun _ => True) J ch Hn Lg ∧
    ∀ x ∈ Hn, x.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.hit o P Hs J g = true → Signed o P (AtX o P D d Row (b.m o P)) Lg x x.2.v b := by
  refine ⟨(w.words hn lg hJ).imp fun _ _ _ _ => trivial, fun x m l b mb g mg e => ?_⟩
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h, an⟩ := H.body z mz
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
  obtain ⟨s, _, n⟩ := Fam.hit c h (hn x m).1 (hn x m).2 ma e
  obtain ⟨_, _, u, mu, _, _, v, f, _⟩ := H.birth c h an s
  obtain ⟨_, a1, a2⟩ := mem_flatten.1 l
  obtain ⟨_, u', mu', _, f', v', _⟩ := H.leaf_made c (fun _ t => (hn x m).2 (mem_append_left _ (mem_append_left _ t))) a1 a2
  cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
  have h' : F.B (AtX o P D d Row (z.b.m o P)) D z := { h with s := fun k l => let ⟨a, b, g⟩ := h.s k l; ⟨a, b, (SgX.of (x := z.b.spub o P k) c b).1 g⟩ }
  exact v' ▸ v ▸ Fam.theft c h' (hn x m).1 (hn x m).2 lg ma e
end LedgerRules.Safe
#print axioms LedgerRules.Safe.boxX
#print axioms LedgerRules.Safe.WitS.wordsX
