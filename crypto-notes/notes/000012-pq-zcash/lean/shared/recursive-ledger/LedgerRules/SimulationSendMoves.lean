import LedgerRules.SimulationShowMoves
/-! The simulation proof: bags, owed notes, anchors; ask, job, send. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def BG (R : α → β → Prop) (l : List α) (m : List β) : Prop := ∃ k, All2 R l k ∧ k.Perm m
theorem BG.app {R : α → β → Prop} {l m l' m'} (h : BG R l m) (k : BG R l' m') : BG R (l ++ l') (m ++ m') :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := k; ⟨_, all2_app a c, b.append d⟩
theorem BG.perm {R : α → β → Prop} {l m m'} (h : BG R l m) (p : m.Perm m') : BG R l m' := let ⟨_, a, b⟩ := h; ⟨_, a, b.trans p⟩
theorem BG.flat {R : α → β → Prop} {S : γ → δ → Prop} {f g l m} (h : BG R l m) (k : ∀ a b, R a b → BG S (f a) (g b)) : BG S (l.flatMap f) (m.flatMap g) := by
  obtain ⟨u, a, b⟩ := h; refine BG.perm ?_ (b.flatMap_right g); clear b
  induction a with | nil => exact ⟨[], .nil, .nil⟩ | cons p _ ih => exact (k _ _ p).app ih
theorem BG.fmap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ} {l m} (h : BG R l m)
    (k : ∀ a b, R a b → All2 S (f a).toList (g b).toList) : BG S (l.filterMap f) (m.filterMap g) := by
  have e : ∀ {α γ : Type} (f : α → Option γ) (l : List α), l.filterMap f = l.flatMap fun a => (f a).toList := fun f l => by
    induction l with | nil => rfl | cons a r ih => cases q : f a <;> simp [q, ih]
  rw [e, e]; exact h.flat fun a b r => ⟨_, k a b r, .refl _⟩
theorem BG.filter {α β : Type} {R : α → β → Prop} {p q l m} (h : BG R l m) (k : ∀ a b, R a b → p a = q b) : BG R (l.filter p) (m.filter q) := by
  rw [← List.filterMap_eq_filter, ← List.filterMap_eq_filter]
  refine h.fmap fun a b r => ?_
  simp only [Option.guard, k a b r]; split
  · exact .cons r .nil
  · exact .nil
theorem BG.map {R : α → β → Prop} {S : γ → δ → Prop} {f g l m} (h : BG R l m) (k : ∀ a b, R a b → S (f a) (g b)) : BG S (l.map f) (m.map g) := by
  rw [List.map_eq_flatMap, List.map_eq_flatMap]; exact h.flat fun a b r => ⟨_, .cons (k a b r) .nil, .refl _⟩
theorem BG.l {R : α → β → Prop} {l m} (h : BG R l m) : ∀ a ∈ l, ∃ b ∈ m, R a b :=
  fun a u => let ⟨_, p, q⟩ := h; let ⟨b, x, y⟩ := all2_l p a u; ⟨b, q.mem_iff.1 x, y⟩
theorem BG.r {R : α → β → Prop} {l m} (h : BG R l m) : ∀ b ∈ m, ∃ a ∈ l, R a b := fun b u => let ⟨_, p, q⟩ := h; all2_r p b (q.mem_iff.2 u)
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts roles}
theorem with_shape {Hs an find hist live nk p sg fee k st} (e : proveWith (symOps lt) P Hs an find hist live nk p sg fee = some (k, st)) :
    fee < 2 ^ 64 ∧ ∃ b : Body Term, k = [(b, an.n, an.word (symOps lt) P)] ∧ b.toHd = p.q.hd ∧ b.fee = .ofNat fee ∧ b.x = .ofNat (P.x an.n) := by
  unfold proveWith at e
  obtain ⟨ws, _, e⟩ := bind_some e; obtain ⟨_, a, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e
  cases e; have := guard_some.1 a; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, _, rfl, rfl, rfl, rfl⟩
theorem Prv.hd {x : PlanRec (cD lt P two Kc)} {e f b st} (h : Prv x e f b st) : b.toHd = x.plan.q.hd ∧ b.fee.toNat = f ∧ b.x.toNat = e := by
  obtain ⟨an, _, _, _, p, rfl, l, _⟩ := h; obtain ⟨a, b', q, r1, r2, r3⟩ := with_shape p
  cases q; exact ⟨r1, by rw [r2]; simp; omega, by rw [r3]; simp; omega⟩
theorem fm_made (p : SimP E w s) (u : Uq E w s) {y e} (h : FM w s y e) : BG (NM w s) (made y.1) (madeBy w ((cD lt P two Kc).head e.1)) := by
  obtain ⟨r, x, st, c, _, f, k, _⟩ := h; have m := u.made r x y.1.e y.1.fee c; have hd := k.hd
  have id : x.id = some ((cD lt P two Kc).head e.1).txid := by rw [(p.yes r x c.1).id, if_pos c.2, ← hd.1]; rfl
  have fe : ((cD lt P two Kc).head e.1).fee = y.1.fee := hd.2.1
  rw [f]; refine BG.perm m.1 ((List.perm_ext_iff_of_nodup m.2 (nodup_erase (α := (cD lt P two Kc).Note) _)).2 fun n => ?_)
  refine Iff.trans ⟨fun z => ⟨r, x, c.1, id, fe ▸ z⟩, fun ⟨r', x', a, b, z⟩ => ?_⟩ mem_madeBy.symm
  have c' : Cl w r' x' := ⟨a, by have := (p.yes r' x' a).id; rw [b] at this; split at this; assumption; cases this⟩
  obtain rfl := u.as _ _ _ _ c c' (.inr (id.trans b.symm)); cases c.1.symm.trans a; exact fe ▸ z
theorem owed_nb (p : SimP E w s) (u : Uq E w s) {l k} (h : PM w s l k) :
    NB w s (((l.map (·.1)).flatMap made).filter fun n => n.key.all (s.t.bad.contains ·.1)) (owed E w (k.map (·.1))) := by
  unfold owed; rw [← List.filter_flatMap, List.flatMap_map]; erw [List.flatMap_map]
  refine (BG.flat h fun _ _ => fm_made p u).filter fun n m r => ?_
  have := u.key n m r
  show _ = (w.hkeys.contains m.pk || (acctOf _ E m.pk).any _)
  rw [this.1, this.2, p.bad]; cases n.key <;> simp
theorem anc_hgt (k : SimK w s τ) {a y} (e : anc w a = some y) : y.1 = CoreLeakView.ht s a := by
  obtain ⟨n, p, q⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q
  have := k.node a n p; simp [CoreLeakView.ht, this.1, this.2.1.len.2.2]
theorem anc_at (k : SimK w s τ) {tip d a : Nat} {n an} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) (e : (ar n).ancs[n.chain.length - d]? = some an) :
    anc w (CoreLeakView.cls s a) = some (an.n, an.word (symOps lt) P) ∧ anc w a = anc w (CoreLeakView.cls s a) ∧ CoreLeakView.cls s a < w.nodes.length ∧ an.n = n.chain.length - d := by
  have o := (k.node tip n t).2.1; have u := o.up d a p; have c := (k.node a _ (List.getElem?_eq_getElem u.1)).2.2
  exact ⟨by rw [c.2, u.2, e, o.idx _ _ e]; rfl, c.2.symm, c.1, o.idx _ _ e⟩
theorem x_small (hP : P.Ok) {mde} (f : fair mde v = true) {tip : Nat} {n} (t : v.nodes[tip]? = some n) {j} (l : j ≤ n.chain.length) : P.x j + 1 < 2 ^ 64 := by
  simp only [fair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at f
  have a : n.chain.length / P.E < min ((hGap P two Kc).cap + 1) (2 ^ (P.dH - P.lgE) - 2) - 1 ∨ n.chain.length / P.E < 2 ^ 24 := by
    have a : _ < max (P.E * _) _ := f.2 n (List.mem_of_getElem? t)
    rcases Nat.le_total (P.E * (min ((hGap P two Kc).cap + 1) (2 ^ (P.dH - P.lgE) - 2) - 1)) (2 ^ 24) with q | q
    · exact .inr (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.max_eq_right q ▸ a :))
    · exact .inl (Nat.div_lt_of_lt_mul (Nat.max_eq_left q ▸ a :))
  have b : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by have := hP.d; omega)
  have c : P.x j ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
  omega
theorem prove_out (k : SimK w s τ) {tip d a : Nat} {n} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) (sm : ∀ j ≤ n.chain.length, P.x j + 1 < 2 ^ 64)
    {x : PlanRec (cD lt P two Kc)} {fee pk st} (c : fee ≤ x.req.cap)
    (e : prove (symOps lt) P (hGap P two Kc) (ar n) (keyT x.p 2) x.plan [] fee (n.chain.length - d) = some (pk, st)) :
    ∃ b y, pk = [(b, y)] ∧ anc w (CoreLeakView.cls s a) = some y ∧ anc w a = some y ∧ CoreLeakView.cls s a < w.nodes.length ∧ Prv x (P.x y.1) fee b st := by
  obtain ⟨an, u, e⟩ := Option.bind_eq_some_iff.1 e; have q := anc_at k t p u
  obtain ⟨_, b, rfl, _⟩ := with_shape e
  exact ⟨b, _, rfl, q.1, q.2.1.trans q.1, q.2.2.1, an, _, _, _, e, rfl, sm _ (by have := q.2.2.2; dsimp only; omega), c⟩
theorem provable_cap (p : SimP E w s) {r x fee tip a} (c : w.plan? r = some x) (e : CoreLeakView.provable g s r fee tip a = 0) : fee ≤ x.req.cap := by
  have := (why_zero.1 e).1 _ (.head _); rw [(p.yes r x c).hd.2.2.2.2.2.1] at this; simpa using this
theorem post_send {u to} (h : Pre g w s accts roles τ (.send u to) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; split at st; · cases st
  simp only [Option.some.injEq] at st; split at st <;> rename_i e
  · cases st; refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    rw [if_neg (h.sim.k.no u e)]; exact .no2 to
  · rename_i k; obtain ⟨a, b, c⟩ := h.sim.k.yes u k e
    have o := owed_nb h.sim.p h.uq b.2.2.2.2; rw [← b.1] at o
    rw [c] at st
    split at st <;> cases st <;> refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ <;> rw [if_pos a] <;> exact .send to b o
theorem post_job {r tip fee d to} (h : Pre g w s accts roles τ (.job r tip fee d to) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨a, p, st⟩ := bind_some st
  generalize hk : Option.getD _ _ = k at st; obtain ⟨D, ss⟩ := k; simp only [pure, Option.some.injEq] at st
  have F : v.ev = .job r tip fee a to :: w.ev ∧ (v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) ∧ (v.t = w.t + 1 ∧ v.taint = w.taint ∧
      v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) ∧ v.view = shown (symEnv accts roles lt) to (.cons D (docSigs ss)) :: w.view := by
    split at st <;> cases st <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  cases e : (w.plan? r).filter (·.closed) with
  | none =>
    have z : ¬why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] = 0 := fun z => by obtain ⟨x, c⟩ := (cl_iff h.sim.p r).1 z; rw [cl_filter.2 c] at e; cases e
    rw [e] at hk; cases hk
    refine post_put h.sim h.eq F.1 (if_neg fun q => z ?_) F.2.1 F.2.2.1 F.2.2.2 (by rw [if_neg z]; exact .no3 to)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q; simp [why_zero, q.1]
  | some x =>
    have c := cl_filter.1 e; have m := (h.sim.p.yes r x c.1).st; have ob := h.ob.1 n a x t p c
    rw [e] at hk; have hD := (core_job (lt := lt) (P := P) (Hs := hGap P two Kc) (p := x.plan) (fun _ => 0) (keys (cD lt P two Kc) (symEnv accts roles lt) x.p) n.chain x.sigs fee d).symm.trans (congrArg Prod.fst hk)
    obtain rfl : [] = ss := congrArg Prod.snd hk
    cases q : prove (symOps lt) P (hGap P two Kc) (ar n) (keyT x.p 2) x.plan [] fee (n.chain.length - d) with
    | none =>
      rw [q] at ob; erw [q] at hD; cases hD
      refine post_put (k := 1) (z := .job to default 0) (no := 1) (ex := .nil) (ok := none) h.sim h.eq F.1 (if_pos ?_) F.2.1 F.2.2.1 F.2.2.2 (.no1 to)
      simpa [m.1, m.2.2.1, c.2] using ob
    | some y =>
      rw [q] at ob; erw [q] at hD; cases hD; have ob := ob.2 rfl
      obtain ⟨b, y', _, a1, _, a3, pv⟩ := prove_out h.sim.k t p (fun _ => x_small h.d.ok h.pas.2 (F.2.2.1.2.2.2.1 ▸ t)) (provable_cap h.sim.p c.1 ob) q
      refine post_put h.sim h.eq F.1 (if_neg (by simp [ob])) F.2.1 F.2.2.1 F.2.2.2 ?_
      rw [if_pos ((cl_iff h.sim.p r).2 ⟨x, c⟩)]; exact .job to c a3 (anc_hgt h.sim.k a1 ▸ pv)
theorem post_ask {a i d tip pol to} (h : Pre g w s accts roles τ (.ask a i d tip pol to) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨_, md, st⟩ := bind_some st
  simp only [pure, Option.some.injEq] at st; have ag := h.ob.2; have ob := h.ob.1 n
  cases st
  have ag := agree_last (w := w) (k := some (s.t.credited tip a (CoreLeakView.ref s i))) (r := s.ok) rfl ag rfl (by rw [← h.eq]; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> rfl)
  refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  cases e : (noteAt w i).filter (credited w n a) <;> rw [e] at ag <;> injection ag with ag
  · rw [if_neg (by simp [why_zero, ag])]; exact .no2 to
  · rename_i m; rw [Option.filter_eq_some_iff] at e
    have ag : s.t.credited tip a (CoreLeakView.ref s i) = true := ag
    have rf : (CoreLeakView.ref s i).2 = true := by rw [h.sim.p.ref, e.1]; rfl
    rw [if_pos (by simp [why_zero, ag])]
    suffices q : ∀ D D' z ex, Show (symEnv accts roles lt) g w s τ z ex (shown _ to D) → D = D' → Show (symEnv accts roles lt) g w s τ z ex (shown _ to D') by
      refine q _ _ _ _ (.ask _ _ _ _ _ _ _ _ _ fun y u k z => ⟨i, Prod.ext ?_ rf⟩) ?_
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at u
        rcases u with u | ⟨_, u | ⟨_, _, rfl⟩, _, _, rfl⟩
        · split at u; obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; exact (List.mem_singleton.1 z).symm; cases u
        · split at u; cases List.mem_singleton.1 u; exact (List.mem_singleton.1 z).symm; cases u
        · dsimp only at z; split at z; exact (List.mem_singleton.1 z).symm; cases z
      · have d1 : ∀ j, (3 * j + 1) / 3 = j := by omega
        have d2 : ∀ j, (3 * j + 2) / 3 = j := by omega
        refine congrArg (fun l => dl (fun j : Nat => (.n j : Doc Term)) (List.mergeSort l)) ?_
        simp only [wants, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, d1, d2, List.map_id', ← ob m t e.1 e.2]
        congr 1
        · congr 1; cases pol.birth; rfl; cases s.t.born tip (CoreLeakView.ref s i).1 <;> simp
        · by_cases lo : pol.lo < pol.hi
          · rw [if_pos lo]; congr 1; cases pol.real <;> simp [Function.comp_def, List.map_const', List.replicate_succ]
          · have : (hGap P two Kc).asks (if pol.birth then pol.lo else pol.lo + 2 - (hGap P two Kc).kept) pol.hi = [] := by
              simp only [hGap, reads, List.filter_eq_nil_iff, List.mem_range]; intro j l; cases pol.birth <;> cases two <;> simp at l ⊢ <;> omega
            simp [this]
    intro D D' z ex k e; exact e ▸ k
end LedgerRules.Priv.DeliverySim
