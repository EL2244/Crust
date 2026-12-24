import LedgerRules.SimulationFollowsLeak
import LedgerRules.PassiveAssembly
import LedgerRules.WordMapNaturality
import LedgerRules.SortTxidBlocks
/-! Passive plays, anchors: under orders that agree on C2 S the anchor words at equal block numbers are related, so all entries are. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial} {E : Env Term}
theorem nos_wire : ∀ {d : Doc Term}, nos d = true → d.wire lt = d
  | .w _, _ | .n _, _ | .nil, _ => rfl
  | .cons _ _, h => by simp only [nos, Bool.and_eq_true] at h; rw [Doc.wire, nos_wire h.1, nos_wire h.2]
theorem prove_one {X} {a : Arch Term X} {Hs nk p sg f n z} (e : prove (symOps lt) P Hs a nk p sg f n = some z) : ∃ y, z.1 = [y] := by
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e
  cases e; exact ⟨_, rfl⟩
theorem forM_ok {α} {f : α → Except Ck Unit} : ∀ {l : List α} {r}, l.forM f = .ok r → ∀ a ∈ l, f a = .ok ()
  | b :: l, _, e, a, m => by
    rw [List.forM_eq_forM, List.forM_cons] at e
    cases q : f b with
    | error => rw [q] at e; cases e
    | ok => rw [q] at e; exact (List.mem_cons.1 m).elim (· ▸ q) (forM_ok e a)
theorem apply_anc (hP : P.Ok) {Hs} {a b : St Term (Hist.S Hs Term)} {k} (e : apply (symOps lt) P Hs a k = .ok b) :
    (∀ y ∈ k.flatten, y.2 ∈ a.ancs) ∧ ∀ y ∈ b.ancs, y.1 = a.n + 1 ∨ y ∈ a.ancs := by
  unfold apply at e; simp only [bind, Except.bind] at e; (repeat' split at e) <;> cases e
  all_goals
    refine ⟨fun y m => ?_, fun y m => (List.mem_cons.1 m).imp (congrArg Prod.fst) fun m => (List.mem_filter.1 m).1⟩
    have := forM_ok ‹List.forM _ _ = _› (Ck.known, a.ancs.contains y.2) (List.mem_flatMap.2 ⟨y, m, by simp only [St.cks, List.mem_cons, true_or, or_true]⟩)
    simp only [need, hP.on, Bool.false_or] at this; split at this
    · exact List.contains_iff_mem.1 ‹_›
    · cases this
variable {w v : World (cD lt P two Kc)}
def Keep (w v : World (cD lt P two Kc)) : Prop := ∃ d, v.view = d :: w.view ∧ isB d = false ∧ v.nodes = w.nodes ∧
  ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ KSrt lt P k.pack
theorem keep {u : World (cD lt P two Kc)} {e d} (i : isB d = false := by rfl) (a : u.view = w.view ∧ u.nodes = w.nodes := by exact ⟨rfl, rfl⟩)
    (p : ∀ k, some k ∈ u.packs → some k ∈ w.packs ∨ KSrt lt P k.pack := by exact fun _ => .inl) : Keep w (u.emit e d) := ⟨d, congrArg _ a.1, i, a.2, p⟩
theorem isB_ite {c : Prop} [Decidable c] {a b} (p : isB a = false) (q : isB b = false) : isB (if c then a else b) = false := by split <;> assumption
theorem fold_nm {α} {f : World (cD lt P two Kc) → α → World (cD lt P two Kc)} (k : ∀ u x, ∃ s, f u x = { u with names := s }) :
    ∀ {xs : List α} {u z}, xs.foldl f u = z → ∃ s, z = { u with names := s }
  | [], _, _, e => ⟨_, e.symm⟩ | x :: _, u, _, e => by obtain ⟨_, a⟩ := k u x; rw [List.foldl_cons, a] at e; exact (fold_nm k e).imp fun _ => id
local macro "nx" h:ident : tactic => `(tactic| (replace $h := bind_some $h; obtain ⟨_, _, $h:ident⟩ := $h))
theorem step_keep (t : StrictTotal lt) {m} (h : step E w m = some v) (pa : pasv v.ev = true) :
    Keep w v ∨ ∃ tip vs ks tab held, vs.mapM w.pack? = some ks ∧ addBlock E w tip (srtB lt P (ks.map (·.pack))) tab held vs true = v := by
  have sn {x : Option (PackRec (cD lt P two Kc))} (q : ∀ k, x = some k → KSrt lt P k.pack) : ∀ k, some k ∈ w.packs ++ [x] → some k ∈ w.packs ∨ KSrt lt P k.pack :=
    fun k m => (List.mem_append.1 m).imp_right fun m => q k (List.mem_singleton.1 m).symm
  cases m with
  | mine => nx h; nx h; split at h <;> cases h; exact .inl keep; exact .inr ⟨_, _, _, _, _, ‹_›, rfl⟩
  | forge => nx h; nx h; cases h; unfold addBlock at pa; split at pa <;> cases pa
  | offer => nx h; nx h; cases h; cases pa
  | deliver => nx h; cases h; cases pa
  | answer => nx h; nx h; nx h; nx h; nx h; cases h; cases pa
  | pressX => nx h; split at h <;> cases h <;> cases pa
  | part => cases h
  | plan =>
    left; nx h; nx h; nx h; nx h; dsimp only at h
    split at h
    · cases h; exact keep
    · split at h <;> cases h
      · exact keep
      · generalize e : List.foldl _ _ _ = u; obtain ⟨_, rfl⟩ := fold_nm (fun _ _ => ⟨_, rfl⟩) e; exact keep
  | join _ _ hos =>
    left; nx h; cases h; generalize e : List.foldl _ _ _ = u; obtain ⟨_, rfl⟩ := fold_nm (fun _ _ => ⟨_, rfl⟩) e
    exact keep (by cases hos <;> rfl)
  | press => left; cases (ite_none h).2; split; exact keep isB_shown; dsimp only; split <;> exact keep isB_shown
  | prove =>
    left; nx h; nx h; nx h; nx h; cases h
    generalize e : (Option.filter _ (w.plan? _) >>= _ : Option (World _ × PackRec _)) = y
    rcases y with _ | y; exact keep rfl ⟨rfl, rfl⟩ (sn nofun)
    nx e; nx e; obtain ⟨_, q, e⟩ := bind_some e; nx e; nx e; cases e
    refine keep rfl ⟨rfl, rfl⟩ (sn fun _ z => ?_)
    cases z; obtain ⟨x, q1, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨y, q2⟩ := prove_one q1
    show KSrt lt P x.1; rw [q2]; exact List.pairwise_singleton ..
  | job _ _ _ _ to => left; nx h; nx h; cases h; refine keep isB_shown ?_ ?_ <;> split <;> first | exact ⟨rfl, rfl⟩ | exact fun _ => .inl
  | send _ to => left; cases ite_none' h; split; exact keep isB_shown; refine keep isB_shown ?_ ?_ <;> split <;> first | exact ⟨rfl, rfl⟩ | exact fun _ => .inl
  | agg _ _ op =>
    left; nx h; nx h; cases h; refine keep rfl ⟨rfl, rfl⟩ (sn fun _ e => ?_)
    nx e; cases op <;> (dsimp only at e; nx e; obtain ⟨_, q, e⟩ := bind_some e; nx e; nx e; cases e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q; exact ksrt_sort t _)
  | ask => left; nx h; nx h; cases h; exact keep isB_shown
  | serve => left; obtain ⟨⟨_, q⟩, _, h⟩ := bind_some h; nx h; cases q <;> cases h <;> exact keep rfl ⟨rfl, rfl⟩ (sn nofun)
  | credit => left; nx h; cases h; refine keep (isB_ite rfl rfl) ?_ ?_ <;> (unfold World.save; dsimp only; split <;> first | exact ⟨rfl, rfl⟩ | exact fun _ => .inl)
  | reveal x =>
    left; replace h := (ite_none h).2
    cases x <;> cases h <;> first | exact keep | (cases pa; done) | (split <;> exact keep) | exact keep (by cases noteAt w _ <;> rfl)
  | nop => cases h; exact .inl keep
def BE (w : World (cD lt P two Kc)) (d : Doc Term) (n : LedgerRules.Node (cD lt P two Kc)) : Prop := ∃ (par : Nat) (r : Doc Term) (b : Blk Term) (o : Doc Term) (n0 : LedgerRules.Node (cD lt P two Kc)),
  d = .list [.n par, r, dBlk b, .set o] ∧ w.nodes[par]? = some n0 ∧ n.chain = b :: n0.chain ∧ (BSrt lt P b ∧ ∀ k ∈ b, KSrt lt P k) ∧ ∀ y ∈ b.flatten, y.2.1 ≤ n0.chain.length
/-- nodes are the block entries, in order -/
structure NL (w : World (cD lt P two Kc)) : Prop where
  srt : ∀ k, some k ∈ w.packs → KSrt lt P k.pack
  anc : ∀ n ∈ w.nodes, n.st.n = n.chain.length ∧ ∀ y ∈ n.st.ancs, y.1 ≤ n.st.n
  blk : ∃ n l, w.nodes = n :: l ∧ n.chain = [] ∧ All2 (BE w) (w.view.reverse.filter isB) l
theorem nl_step (hP : P.Ok) (t : StrictTotal lt) {G m} (i : Inv E w G) (a : NL w) (h : step E w m = some v) (pa : pasv v.ev = true) : NL v := by
  have kp : Keep w v → NL v := fun ⟨d, e, b, n, p⟩ => ⟨fun k m => (p k m).elim (a.srt k) id, n ▸ a.anc, by
    unfold BE; simp only [e, n, List.reverse_cons, List.filter_append, List.filter_cons, b, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]; exact a.blk⟩
  rcases step_keep t h pa with k | ⟨tip, vs, ks, _, _, mk, e⟩; exact kp k
  rcases block_ok i e with ⟨_, rfl⟩ | ⟨n, st, _, _, n', tn, ap, _, n2, n3, _, _, _, _, a3, a4, _, vw⟩; exact kp keep
  have an := a.anc n (List.mem_of_getElem? tn); have q := apply_anc hP ap; have sn := apply_n ap
  obtain ⟨n0, l, e0, c0, bl⟩ := a.blk
  have up : ∀ {j : Nat} {x}, w.nodes[j]? = some x → v.nodes[j]? = some x := fun e => by rw [a4, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  refine ⟨a3 ▸ a.srt, fun x m => ?_, n0, l ++ [n'], by rw [a4, e0]; rfl, c0, ?_⟩
  · rw [a4] at m; rcases List.mem_append.1 m with m | m; exact a.anc x m
    rw [List.mem_singleton.1 m, n2, n3, sn]
    exact ⟨congrArg (· + 1) an.1, fun y m => (q.2 y m).elim Nat.le_of_eq fun m => Nat.le_succ_of_le (an.2 y m)⟩
  · rw [vw, List.reverse_cons, List.filter_append]
    refine all2_snoc (TallyMatch.MoveVerdicts.imp bl fun _ _ _ _ ⟨p, r, b, o, x, u1, u2, u3⟩ => ⟨p, r, b, o, x, u1, up u2, u3⟩)
      ⟨tip, _, _, _, n, rfl, up tn, n2, ⟨bsrt_sort t _, fun k m => ?_⟩, fun y m => an.1 ▸ an.2 _ (q.1 y m)⟩
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 ((srtB_perm _).subset m); obtain ⟨j, _, e⟩ := TallyMatch.MoveVerdicts.mem (TallyMatch.MoveVerdicts.flip (all2_mapM mk)) y u
    exact a.srt y (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
theorem nl_run (hP : P.Ok) (t : StrictTotal lt) (pa : pasv v.ev = true) : ∀ {ms w G}, Inv E w G → NL w → run E w ms = some v → NL v
  | [], _, _, _, a, e => by cases e; exact a
  | m :: ms, w, _, i, a, e => by
    obtain ⟨u, st, e⟩ := LedgerRules.run_cons e
    have j := (run_ok (ms := [m]) i (by simpa [run] using st)).1.inv
    exact nl_run hP t pa j (nl_step hP t i a st (List.all_eq_true.2 fun x m => List.all_eq_true.1 pa x ((run_ok j e).1.le.ev.subset m))) e
theorem One.nl (hP : P.Ok) (t : StrictTotal lt) (a : One accts roles g w) : NL w :=
  let ⟨_, r⟩ := a.reach; nl_run hP t a.pas inv_start ⟨nofun, fun n m => by
    cases List.mem_singleton.1 m; exact ⟨rfl, fun y m => by cases List.mem_singleton.1 m; exact Nat.le_refl _⟩, _, [], rfl, rfl, .nil⟩ r
theorem dp_isB {Q : Term → Term → Prop} {d d'} (h : DP Q d d') : isB d = isB d' := by
  cases h with
  | cons a b =>
    cases a <;> try rfl
    cases b with | cons _ b => (cases b with | cons _ b => (cases b with | cons a b => cases a <;> cases b <;> rfl | _ => rfl) | _ => rfl) | _ => rfl
  | _ => rfl
theorem a2_get {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ {j : Nat} {b}, m[j]? = some b → ∃ a, l[j]? = some a ∧ R a b := by
  induction h with
  | nil => nofun
  | cons p _ ih => intro j b e; cases j; cases e; exact ⟨_, rfl, p⟩; exact ih e
variable {w' : World (cD lt' P two Kc)} {S : Term → Term → Prop} (u : BiU S) (o : OrdPair lt lt' (C2 S))
def ChR (S : Term → Term → Prop) (a b : List (Blk Term)) : Prop := ∃ ch : List (Blk (Criterion.W2 S)), a = ch.map (mapBlk Criterion.W2.l) ∧ b = ch.map (mapBlk Criterion.W2.r)
include u o
theorem anc_rel {a y y'} (e : anc w a = some y) (e' : anc w' a = some y')
    (c : ∀ n n', w.nodes[a]? = some n → w'.nodes[a]? = some n' → n.chain.length = y.1 → ChR S n.chain n'.chain) : C2 S y.2 y'.2 := by
  obtain ⟨n, p, q0⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨z, q, rfl⟩ := Option.map_eq_some_iff.1 q0
  obtain ⟨n', p', q1⟩ := Option.bind_eq_some_iff.1 e'; obtain ⟨z', q', rfl⟩ := Option.map_eq_some_iff.1 q1
  obtain ⟨ch, a, b⟩ := c n n' p p' rfl
  have la : n.chain.length = ch.length := (congrArg List.length a).trans (List.length_map _)
  have lb : n'.chain.length = ch.length := (congrArg List.length b).trans (List.length_map _)
  rw [la, a, arch_nat (oh_l u lt)] at q; rw [lb, b, arch_nat (oh_r u o)] at q'
  simp only [mapAr, List.getElem?_map, Option.map_eq_some_iff] at q q'
  obtain ⟨x, r, rfl⟩ := q; obtain ⟨x', r', rfl⟩ := q'; cases r.symm.trans r'
  exact (x.word (Criterion.ops2 lt) P).2
theorem fill (t : StrictTotal lt') (a : NL w) (a' : NL w') (e : All2 (Ent S w w') w.view w'.view) :
    (∀ x y, AncP w w' x y → C2 S x y) ∧ All2 (DP (C2 S)) w.view w'.view := by
  obtain ⟨n0, l, e0, c0, bl⟩ := a.blk; obtain ⟨n0', l', e0', c0', bl'⟩ := a'.blk
  have f := TallyMatch.MoveVerdicts.filter (all2_rev e) fun _ _ k => dp_isB (k (fun _ _ => True) (fun _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial)
  have ch : ∀ h (j : Nat) n n', w.nodes[j]? = some n → w'.nodes[j]? = some n' → n.chain.length < h → ChR S n.chain n'.chain := fun h => by
    induction h with
    | zero => nofun
    | succ h ih =>
      intro j n n' p p' b; rw [e0] at p; rw [e0'] at p'
      cases j; cases p; cases p'; exact ⟨[], c0, c0'⟩
      obtain ⟨_, q, par, _, k, _, m, rfl, r, c, s, z⟩ := a2_get bl p; obtain ⟨_, q', par', _, k', _, m', rfl, r', c', s', _⟩ := a2_get bl' p'
      obtain ⟨_, q2, en⟩ := a2_get f q'; cases q.symm.trans q2
      replace b : m.chain.length + 1 < h + 1 := by rw [c] at b; exact b
      have d := en (C2 S) (fun _ _ => id) fun i _ _ _ x x' ib => anc_rel u o x x' fun n n' p p' g => ih i n n' p p' (by
        obtain ⟨_, y⟩ := ib _ _ _ _ rfl; have := z _ y; rw [g]; exact Nat.lt_of_le_of_lt this (Nat.lt_of_succ_lt_succ b))
      have d := wire_pr t o d
      simp only [Doc.list, Doc.wire] at d
      obtain ⟨d1, d2⟩ : par = par' ∧ PR (C2 S) ((dBlk k).wire lt) ((dBlk k').wire lt') := by
        cases d with | cons a b => cases b with | cons _ b => cases b with | cons b _ => exact ⟨by have := (pr_iff.1 a).1; simpa [Doc.skel, Int.natCast_inj] using this, b⟩
      replace d2 : PR (C2 S) (dl dPack k) (dl dPack k') := s.1.pr t o s'.1 s.2 s'.2 d2
      obtain ⟨y, rfl, rfl⟩ := lift_blk u d2; obtain ⟨cs, x, x'⟩ := ih par m m' r (d1 ▸ r') (Nat.lt_of_succ_lt_succ b)
      exact ⟨y :: cs, by rw [c, x]; rfl, by rw [c', x']; rfl⟩
  have an : ∀ x y, AncP w w' x y → C2 S x y := fun _ _ ⟨j, _, p, q⟩ => anc_rel u o p q fun n n' a b _ => ch _ j n n' a b (Nat.lt_succ_self _)
  exact ⟨an, TallyMatch.MoveVerdicts.imp e fun _ _ _ _ k => k _ (fun _ _ => id) fun j h _ _ p q _ => an _ _ ⟨j, h, p, q⟩⟩
omit u o in
/-- On Fol: one S for all reruns; with agreeing orders every entry is matched by C2 S. -/
theorem pasF (D : DialOk g P) (a : Fol accts roles g w) (b : Fol accts roles g w')
    (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k) (H : HK g roles w.ev.reverse w'.ev.reverse) :
    ∃ S, BiU S ∧ ∀ l l' (u : World (cD l P two Kc)) (u' : World (cD l' P two Kc)), Fol accts roles g u → Fol accts roles g u' →
      u.ev = w.ev → u'.ev = w'.ev → Same u w → Same u' w' → All2 (DP fun x y => C2 S x y ∨ AncP u u' x y) u.view u'.view ∧
      (StrictTotal l → StrictTotal l' → OrdPair l l' (C2 S) → (∀ x y, AncP u u' x y → C2 S x y) ∧ All2 (DP (C2 S)) u.view u'.view) := by
  have one : ∀ {l} {u : World (cD l P two Kc)}, Fol accts roles g u → One accts roles g u := fun a => ⟨a.reach, a.pas, a.agr, _, a.sim⟩
  obtain ⟨S, bu, k⟩ := pasU D (one a) (one b) a.sim b.sim hk H
  refine ⟨S, bu, fun l l' u u' x x' e e' m m' => ?_⟩
  have z := (k l l' u u' e e' m m' (e ▸ x.sim) (e' ▸ x'.sim)).2
  exact ⟨TallyMatch.MoveVerdicts.imp z fun _ _ _ _ => Ent.anc, fun t t' o => fill bu o t' ((one x).nl D.ok t) ((one x').nl D.ok t') z⟩
#print axioms pasF
end LedgerRules.Priv.DeliverySim
