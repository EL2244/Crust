import LedgerRules.SafeDevice
/-! Built plans: the device sees the whole bundle; a note of a plan is made only by a bundle that consumes the plan's root. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U}

theorem bind_ex {α β} {a : Option α} {f : α → Option β} {y} (h : (a >>= f) = some y) : ∃ x, a = some x ∧ f x = some y :=
  Option.bind_eq_some_iff.1 h
theorem range_join {α} (l : List (Option α)) : (range l.length).filterMap (fun i => (l[i]?).join) = l.filterMap id := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [length_cons, range_succ_eq_map, filterMap_cons, filterMap_map, filterMap_cons, ← ih]; rfl
theorem kept_len {α β} (p : α → Bool) (f : α × Nat → Option β) (h : ∀ y, p y.1 = true → f y = none) (l : List α) (k : Nat) :
    (((l.zipIdx k).map f).filterMap id).length ≤ (l.filter (!p ·)).length := by
  induction l generalizing k with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := ih (k + 1)
    rw [zipIdx_cons, map_cons, filterMap_cons, filter_cons]
    cases e : p a
    · split <;> simp only [Bool.not_false, ite_true, length_cons] <;> omega
    · rw [h (a, k) e]; exact this
theorem sort_mem {α} {f : α → W} {l : List α} {a} (h : a ∈ l.foldr (insBy o f) []) : a ∈ l := by
  have : ∀ x (l : List α), a ∈ insBy o f x l → a ∈ x :: l := fun x l h => by
    induction l with
    | nil => exact h
    | cons y r ih => unfold insBy at h; split at h <;> grind
  induction l with
  | nil => exact h
  | cons y r ih => exact (mem_cons.1 (this _ _ h)).elim (· ▸ .head _) fun m => .tail _ (ih m)
theorem mkCells_acts (co rho x1 fee j s ow) (ls : List (List (Act W × W × HX W))) :
    (mkCells P co rho x1 fee j s ow ls).flatMap (·.acts) = ls.flatten.map (·.1) ∧
    ∀ c ∈ mkCells P co rho x1 fee j s ow ls, c.rho = rho := by
  induction ls generalizing j s ow with
  | nil => exact ⟨rfl, nofun⟩
  | cons l r ih => exact ⟨by simp only [mkCells, flatMap_cons, (ih ..).1, flatten_cons, map_append],
      fun c m => (mem_cons.1 m).elim (fun e => e ▸ rfl) ((ih ..).2 c)⟩

variable (o) in
/-- the host's calls behind rho, u and the pads -/
def draftC (d : Draft W) : List (Call W) := (DomainTagNumber.r, [d.tr, d.gr]) :: (if d.hd.coin = 0 then [] else [(DomainTagNumber.u, [o.num d.hd.coin])]) ++
  d.acts.filterMap (·.bind fun y => if y.1.sp || y.1.vr.isSome then none else some (DomainTagNumber.pad, [d.rho, y.2.2.1]))
variable (o) in
structure Drafted (rq : Req (Note W) W) (d : Draft W) : Prop where
  len : (d.acts.filterMap id).length ≤ d.hd.n.toNat
  pad : ∀ y, some y ∈ d.acts → (y.1.sp || y.1.vr.isSome) = false → y.1.nt.psi = o.H DomainTagNumber.pad [d.rho, y.2.2.1]
  rho : d.rho = o.H DomainTagNumber.r [d.tr, d.gr]
  root : (d.hd.coin = rq.ext.coin ∧ d.hd.coin < 2 ^ 256) ∧ if d.hd.coin = 0 then ∃ y ∈ rq.ins, d.gr = y.2.cm o else d.gr = d.hd.u o
theorem guard_ok {p : Prop} [Decidable p] {u} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h; split at h; assumption; cases h
theorem drafted (ok : P.Ok) {lv ks x rq z vs d} (h : draft o P lv ks x rq z vs = some d) : Drafted o rq d ∧ d.hd.memo = rq.memo := by
  unfold draft at h
  extract_lets A k0 M view ck co tot fold outs v n hd z0 vts jp at h
  obtain ⟨_, g, h⟩ := bind_ex h
  have g := guard_ok g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  have : ∃ gr, jp gr = some d ∧ if hd.coin = 0 then ∃ y ∈ rq.ins, gr = y.2.cm o else gr = hd.u o := by
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
    split at h <;> obtain ⟨gr, a, b⟩ := bind_ex h <;> refine ⟨gr, b, ?_⟩ <;> simp only [*, ite_true, ite_false]
    · obtain ⟨y, m, e⟩ := Option.map_eq_some_iff.1 a
      exact ⟨y, mem_of_mem_head? m, e.symm⟩
    · cases a; rfl
  obtain ⟨gr, h, rt⟩ := this
  cases h
  refine ⟨⟨?_, fun y m t => ?_, rfl, ⟨rfl, g.1.1.2⟩, rt⟩, rfl⟩
  · have := g.1.1.1.1.1.1.1.2; have := ok.sum.2; have : outs.length ≤ _ := length_filter_le ..
    simp only [filterMap_append, length_append, hd, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (length_filterMap_le ..) (by simp))
      (kept_len fold _ (fun y e => by simp only [e, ite_true]) _ 0)) (Nat.le_trans (length_filterMap_le ..) (by simp [vts]))
  · simp only [mem_append, mem_map, vts] at m
    rcases m with (⟨_, _, e⟩ | ⟨_, _, e⟩) | ⟨_, _, e⟩
    · cases e; cases t
    · split at e <;> cases e; simp only [A, u_on ok.on]
    · cases e; cases t
variable (o P) in
structure Built (rq : Req (Note W) W) (d : Draft W) (p : Plan W) : Prop where
  rng : rng p.q = range p.q.hd.As.length
  memo : p.q.hd.memo = rq.memo
  outs : p.q.acts false ~ d.outs
  chg : p.prev.rho = d.rho ∧ ∀ m, p.q.chg o P = some m → m.psi = p.prev.cell (val o) P
theorem Built.made {rq p} (b : Built o P rq p.dr p) : p.outs ~ p.dr.outs := by
  unfold Plan.outs; split; exact b.outs; exact .refl _
theorem closed (ok : P.Ok) {Au rq d ord p} (b : Drafted o rq d) (m : d.hd.memo = rq.memo) (h : d.close o P Au low ord = some p) :
    Built o P rq d p ∧ p.dr = { d with hd.memo := [] } := by
  obtain ⟨_, g, h⟩ := bind_ex h
  obtain ⟨pv, lk, h⟩ := bind_ex h
  cases h
  have pm : (ord.filterMap fun i => (d.acts[i]?).join) ~ d.acts.filterMap id := range_join _ ▸ (isPerm_iff.1 (guard_ok g)).filterMap _
  have := Nat.div_add_mod (d.hd.n.toNat + P.C - 1) P.C; have := Nat.mod_lt (d.hd.n.toNat + P.C - 1) ok.C.1; have := b.len
  refine ⟨⟨by simp [Safe.rng, range_eq_range'], m, ?_, ?_, fun m e => ?_⟩, rfl⟩
  · simp only [SReq.acts, (mkCells_acts ..).1, chunks_flat]
    rw [take_of_length_le (by rw [pm.length_eq, Par.cells, Nat.mul_comm]; omega)]
    refine (((pm.map _).filter _).map _).trans (.of_eq ?_)
    simp only [Draft.outs, map_filterMap, filter_filterMap]
    congr 1; funext y; cases y with
    | none => rfl
    | some y => cases a : y.1.sp <;> cases v : y.1.vr <;> simp [a, v, Option.filter]
  · obtain ⟨c, m, rfl⟩ := mem_map.1 (mem_of_getLast? lk); exact (mkCells_acts ..).2 c m
  · obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [getLast?_eq_getElem?, length_map] at lk
    simp only [u_on ok.on, SReq.hi, Nat.zero_add, getD_eq_getElem?_getD]
    rw [getElem?_map, lk]; rfl

variable {D : List (Call W)} (c : Cx o P D) {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W}
include c
/-- No graft. A body that makes a note of a plan (an output, or the change under link l) spends one of the plan's
    inputs or uses its coin. -/
theorem Cx.graft (h : BOk Au N Sg D z) {rq d m} (b : Drafted o rq d) (pc : draftC o d ⊆ D) (ic : ∀ y ∈ rq.ins, noteC o y.2 ⊆ D)
    (mc : noteC o m ⊆ D) (src : m ∈ d.outs ∨ ∃ l : Lk W, linkC o P l ⊆ D ∧ l.rho = d.rho ∧ m.psi = l.cell (val o) P)
    {n} (mn : n ∈ z.mks o P) (e : n.cm o = m.cm o) :
    (∃ y ∈ rq.ins, y.2 ∈ (z.mv o P).ins) ∨ rq.ext.coin ≠ 0 ∧ z.b.coin = rq.ext.coin := by
  obtain ⟨nc, _, _, _, k, lt, ps⟩ := h.made c mn
  rw [(c.cm nc (mc (.head _)) e).2.1] at ps
  have rho : (z.vw k).rho = d.rho := by
    rcases src with s | ⟨l, lc, s, q⟩
    · obtain ⟨_, my, s⟩ := mem_filterMap.1 s
      obtain ⟨y, rfl, s2⟩ := Option.bind_eq_some_iff.1 s
      split at s2; · cases s2
      rename_i t; cases s2
      have q := b.pad y my (Bool.eq_false_iff.2 t)
      have a := pc (mem_append_right _ (mem_filterMap.2 ⟨_, my, by simp only [Option.bind_some, t]; rfl⟩))
      rcases ps with r | ⟨s', a', r⟩
      · cases c.tag (h.AT c lt) ⟨_, a, r ▸ q⟩
      · exact (c.two a' a (r.symm.trans q)).1
    · rcases ps with r | ⟨s', a', r⟩
      · exact (congrArg (·.rho) (c.link (h.lkC lt).2.1 lc ((h.lkC lt).2.2 ▸ r ▸ q))).trans s
      · cases (c.nc.args a' (lc (.tail _ (.head _))) (r.symm.trans q)).1
  obtain ⟨t, g, a, q, r⟩ := h.rho c lt
  cases (c.two a (pc (.head _)) (q.symm.trans (rho.trans b.rho))).2
  obtain ⟨cn, rt⟩ := b.root
  have u : ∀ {b : Hd W}, (if b.coin = 0 then [] else [(DomainTagNumber.u, [o.num b.coin])]) ⊆ D → b.coin ≠ 0 →
      (DomainTagNumber.u, [o.num b.coin]) ∈ D ∧ b.u o = o.H DomainTagNumber.u [o.num b.coin] := fun s n => ⟨s (by simp [n]), by simp [Hd.u, n]⟩
  have hc := (cons_subset.1 (append_subset.1 pc).1).2
  have hz := (append_subset.1 h.hd).2
  rcases mem_append.1 r with r | r
  · obtain ⟨a, ma, ea⟩ := mem_map.1 r
    obtain ⟨_, _, y⟩ := h.ap (mem_filter.1 ma).1
    split at rt
    · obtain ⟨i, mi, rt⟩ := rt
      exact .inl ⟨i, mi, c.note (c.ap_note y.pos (mem_filter.1 ma).2) (ic i mi)
        ((note_cm (mem_filter.1 ma).2).trans (ea.trans rt)) ▸ mem_map_of_mem ma⟩
    · next n => cases c.tag y.cmT ⟨_, (u hc n).1, ea.trans (rt.trans (u hc n).2)⟩
  · unfold WB.us at r; split at r
    · cases r
    · next n =>
      have r := (mem_singleton.1 r).trans (u hz n).2
      split at rt
      · obtain ⟨i, mi, rt⟩ := rt
        cases (c.nc.args (u hz n).1 (ic i mi (.head _)) (r.symm.trans rt)).1
      · next n' =>
        have := (c.nc.args (u hz n).1 (u hc n').1 (r.symm.trans (rt.trans (u hc n').2))).2
        have s := h.short
        simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s
        exact .inr ⟨cn.1 ▸ n', (c.num _ _ s.2 cn.2 (cons.inj this).1).trans cn.1⟩
end LedgerRules.Safe
