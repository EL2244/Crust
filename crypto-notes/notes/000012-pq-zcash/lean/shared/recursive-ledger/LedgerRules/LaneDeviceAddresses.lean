import LedgerRules.LaneDeviceSigns
/-! The addresses that the lane's device shows: an input at one of them moves only with th of the text's keys. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List LedgerRules.ChainCircuits.TransparentLane _root_.Lane
variable {net : Prim} {o : Ops W4} {P : ChainCircuits.Par} {c : Cf W4 Bytes} {B : List (Cl Nat)} {f : Nat} {l : List (Nat × Nat)}
def tb : Nat → List (Nat × Nat) → Tree (Nat × Nat)
  | f + 1, l@(_ :: _ :: _) => .node (tb f (l.take ((l.length + 1) / 2))) (tb f (l.drop ((l.length + 1) / 2))) | _, l => .leaf (l.headD (0, 0))
variable (net) in
def tval : Tree (Nat × Nat) → Nat | .leaf a => hN net 4 [a.1, a.2] | .node l r => hN net 5 [tval l, tval r]
variable (net) in
def tcl : Tree (Nat × Nat) → List (Cl Nat) | .leaf a => [(4, [a.1, a.2])] | .node l r => (5, [tval net l, tval net r]) :: (tcl l ++ tcl r)
theorem halves {α} (a b : α) (r) : (a :: b :: r).take (((a :: b :: r).length + 1) / 2) ≠ [] ∧ (a :: b :: r).drop (((a :: b :: r).length + 1) / 2) ≠ [] := by
  simp only [ne_eq, take_eq_nil_iff, drop_eq_nil_iff, length_cons, reduceCtorEq, or_false]; omega
theorem tb_val (n : l ≠ []) : tval net (tb f l) = troot net 5 f (l.map fun a => hN net 4 [a.1, a.2]) := by
  induction f generalizing l with
  | zero => cases l; exact absurd rfl n; rfl
  | succ f ih => match l, n with
    | [_], _ => rfl
    | a :: b :: r, _ => rw [tb, tval, ih (halves a b r).1, ih (halves a b r).2, map_take, map_drop, ← length_map (fun a : Nat × Nat => hN net 4 [a.1, a.2])]; rfl
theorem tb_get (n : l ≠ []) {p a} (h : (tb f l).get p = some a) : a ∈ l ∧ (l.Nodup → ∀ q, (tb f l).get q = some a → q = p) := by
  have lf : ∀ {x : Nat × Nat} {p a}, (Tree.leaf x).get p = some a → p = [] ∧ a = x := fun {_ p _} h => by cases p <;> cases h; exact ⟨rfl, rfl⟩
  induction f generalizing l p with
  | zero => cases l; exact absurd rfl n; exact ⟨(lf h).2 ▸ .head _, fun _ _ g => (lf g).1.trans (lf h).1.symm⟩
  | succ f ih => match l, n, h with
    | [_], _, h => exact ⟨(lf h).2 ▸ .head _, fun _ _ g => (lf g).1.trans (lf h).1.symm⟩
    | x :: y :: r, _, h =>
      have u := fun p => ih (p := p) (halves x y r).1; have v := fun p => ih (p := p) (halves x y r).2
      have d := fun (n : (x :: y :: r).Nodup) => nodup_append.1 (show (List.take (((x :: y :: r).length + 1) / 2) (x :: y :: r) ++ drop _ _).Nodup by rwa [take_append_drop])
      match p, h with
      | false :: p, h => exact ⟨mem_of_mem_take (u p h).1, fun n q g => match q, g with
          | false :: q, g => congrArg _ ((u p h).2 (d n).1 q g) | true :: q, g => ((d n).2.2 _ (u p h).1 _ (v q g).1 rfl).elim⟩
      | true :: p, h => exact ⟨mem_of_mem_drop (v p h).1, fun n q g => match q, g with
          | true :: q, g => congrArg _ ((v p h).2 (d n).2.1 q g) | false :: q, g => ((d n).2.2 _ (u q g).1 _ (v p h).1 rfl).elim⟩
variable (net o) in
def memQuad (z : Text) (vr : W4) : List (Nat × Nat) := z.keys.map (1, ·) ++ if z.keys.length = 1 then [] else [(255, hN net 89 [(key o vr 7 0).toNat])]
variable (net o) in
/-- the calls behind address j of the view -/
def viewC (z : Text) (vr : W4) (j : Nat) : List (Cl Nat) := let t := tb 7 (memQuad net o z vr); let k := tval net t; let v := view net o z vr
  (1, [v.rho, v.t net j]) :: (2, [z.th, k, 0]) :: (2, [z.th', k, z.abs]) :: (3, [hN net 2 [z.th, k, 0], hN net 2 [z.th', k, z.abs]]) :: tcl net t
variable (hh : c.P.h = hB net.H fun _ => true) (nm : c.P.num = id)
include hh in
theorem lim_hN {t x} (m : (t, x) ∈ B) (r : ∀ a ∈ x, a < 2 ^ 256) : (c.lim B).P.h t x = some (hN net t x) :=
  (lim_h m).trans (by rw [hh]; exact ite_eq_left (by simpa using r))
theorem hN_lt {t x} : hN net t x < 2 ^ 256 := W4.toNat_lt _
theorem tval_lt {t} : tval net t < 2 ^ 256 := by cases t <;> exact hN_lt
theorem lt2 {a b n : Nat} (x : a < n) (y : b < n) : ∀ u ∈ [a, b], u < n := forall_mem_cons.2 ⟨x, forall_mem_singleton.2 y⟩
theorem sm_view {z vr j} : Sm (viewC net o z vr j) := by
  refine Sm_pair (Sm_pair (Sm_pair (Sm_pair ?_)))
  induction tb 7 (memQuad net o z vr) with
  | leaf => exact Sm_pair Sm_nil
  | node _ _ i j => exact Sm_pair (Sm_app i j)
include hh nm
theorem key_root {t} (k : tcl net t ⊆ B) (r : ∀ p a, t.get p = some a → a.1 < 2 ^ 256 ∧ a.2 < 2 ^ 256) : keyRoot (c.lim B).P t = some (tval net t) := by
  induction t with
  | leaf a => show (c.lim B).P.h 4 [c.P.num a.1, a.2] = _; rw [nm]; exact lim_hN hh (k (.head _)) (lt2 (r [] a rfl).1 (r [] a rfl).2)
  | node l r' i j =>
    simp only [tcl, cons_subset, append_subset] at k
    have i := i k.2.1 fun p => r (false :: p); have j := j k.2.2 fun p => r (true :: p)
    unfold keyRoot at i j ⊢; rw [_root_.Lane.root, i, j]
    exact lim_hN hh k.1 (lt2 tval_lt tval_lt)
/-- Own address. th distinct keys of the text (th' from height abs on) pass vf on H(mu, leaf); the view leaf is under type 255. -/
theorem LaneSafe.own {Sh ls ch st z vr j y x e} (h : LaneSafe o P c (c.lim B) Sh ls ch st) (k : viewC net o z vr j ⊆ B) (n : z.keys ≠ [])
    (nd : z.keys.Nodup) (r : ∀ a ∈ z.less ++ z.keys, a < 2 ^ 256) (my : y ∈ lblks o P ls ch) (mx : x ∈ (reads (c.lim B)).secs y)
    (fe : Fil (c.lim B).P e) (ie : e.id ∈ (reads (c.lim B)).ids x.1) (w : e.w = ((view net o z vr).addr net j 0).w) :
    ∃ t mu f q, LeftBy c (c.lim B) (lblks o P ls ch) e.id x.2.1 t mu f q ∧ ∃ a ∈ (view net o z vr).leaves, ∃ msg,
      (c.lim B).P.h tMsg [mu, lw net a] = some msg ∧ a.abs ≤ t ∧ (q.tris.length = a.th ∧ q.tris ≠ []) ∧ (q.tris.map fun u => (u.alg, u.key)).Nodup ∧
      (∀ u ∈ q.tris, (u.alg = 1 ∧ u.key ∈ z.keys ∨ u.alg = 255) ∧ c.P.vf t u.alg u.key msg u.ev = true) ∧
      ∀ s ∈ Sh, Gives c (c.lim B) s msg → s.2.1 = x.2.1 ∧ s.eff c = f.eff := by
  obtain ⟨t, mu, f, q, a, b, g⟩ := h.auth y my x mx e fe ie
  simp only [viewC, cons_subset] at k
  simp only [Text.less, cons_append, nil_append, forall_mem_cons] at r
  have ne : memQuad net o z vr ≠ [] := by simp [memQuad, n]
  have mm : ∀ u ∈ memQuad net o z vr, u.1 = 1 ∧ u.2 ∈ z.keys ∨ u.1 = 255 ∧ u.2 < 2 ^ 256 := fun u m => (mem_append.1 m).imp
    (fun m => let ⟨_, p, s⟩ := mem_map.1 m; s ▸ ⟨rfl, p⟩) fun m => by split at m; cases m; cases mem_singleton.1 m; exact ⟨rfl, hN_lt⟩
  have kr := key_root hh nm k.2.2.2.2 fun p u s => (mm u (tb_get ne s).1).elim (fun v => ⟨by omega, r.2.2.2.2.2 _ v.2⟩) fun v => ⟨by omega, v.2⟩
  have ev : troot net 5 7 (view net o z vr).ws = tval net (tb 7 (memQuad net o z vr)) := by
    rw [tb_val ne]; simp only [view, memQuad, map_append, map_map]; split <;> rfl
  have lh : ∀ th ab, (2, [th, tval net (tb 7 (memQuad net o z vr)), ab]) ∈ B → th < 2 ^ 256 → ab < 2 ^ 256 →
      leafHash (c.lim B).P ⟨th, tb 7 (memQuad net o z vr), ab⟩ = some (hN net 2 [th, tval net (tb 7 (memQuad net o z vr)), ab]) := fun th ab m p s => by
    rw [leafHash, kr]; show (c.lim B).P.h 2 [c.P.num th, _, c.P.num ab] = _; rw [nm]; exact lim_hN hh m (forall_mem_cons.2 ⟨p, lt2 tval_lt s⟩)
  have l1 := lh _ _ k.2.1 r.2.1 (by decide); have l2 := lh _ _ k.2.2.1 r.2.2.1 r.2.2.2.1
  obtain ⟨e', lf, lam, msg, u1, u2, V⟩ := g.2 (if z.th' = 0 then .leaf ⟨z.th, tb 7 (memQuad net o z vr), 0⟩ else
      .node (.leaf ⟨z.th, tb 7 (memQuad net o z vr), 0⟩) (.leaf ⟨z.th', tb 7 (memQuad net o z vr), z.abs⟩)) (view net o z vr).rho _
    (by simp only [view] at ev ⊢; split
        · exact l1.trans (by rw [ev]; rfl)
        · simp only [polRoot, _root_.Lane.root, l1, l2, Option.bind_some]; exact (lim_hN hh k.2.2.2.1 (lt2 hN_lt hN_lt)).trans (by rw [ev]; simp [troot, lw]))
    ((lim_hN hh k.1 (lt2 (by by_cases z0 : z.th' = 0 <;> simp only [view, z0, ite_true, ite_false] <;> exact hN_lt) hN_lt)).trans (congrArg some w.symm))
  have : lf.keys = tb 7 (memQuad net o z vr) ∧ ∃ a ∈ (view net o z vr).leaves, lam = lw net a ∧ a.abs = lf.abs ∧ a.th = lf.th := by
    have m := V.mem; simp only [view] at ev ⊢
    generalize bits q.path = p at m
    split at m
    · match p, m with | [], m => cases m; exact ⟨rfl, _, .head _, by rw [ev]; exact Option.some.inj (u1.symm.trans l1), rfl, rfl⟩
    · next z0 => match p, m with
      | [false], m => cases m; exact ⟨rfl, _, .head _, by rw [ev]; exact Option.some.inj (u1.symm.trans l1), rfl, rfl⟩
      | [true], m => cases m; exact ⟨rfl, _, .tail _ (by rw [ite_eq_right z0]; exact .head _), by rw [ev]; exact Option.some.inj (u1.symm.trans l2), rfl, rfl⟩
      | false :: _ :: _, m | true :: _ :: _, m => cases m
  obtain ⟨ek, a0, ma, rfl, e1, e2⟩ := this
  have K := fun u m => tb_get ne (ek ▸ (V.keys u m).1)
  refine ⟨t, mu, f, q, a, a0, ma, msg, u2, e1 ▸ V.time.1, ⟨e2 ▸ V.len, fun z0 => by have := g.1; rw [z0] at this; cases this⟩, pairwise_map.2 ((pairwise_map.1 V.nd).imp_of_mem fun p s d i => d ((K _ s).2 ?_ _ (i ▸ ek ▸ (V.keys _ p).1))),
    fun u m => ⟨(mm _ (K u m).1).imp_right (·.1), (V.keys u m).2⟩, b _ _ u2⟩
  refine nodup_append.2 ⟨pairwise_map.2 (nd.imp fun d i => d (congrArg Prod.snd i)), by split <;> simp, fun _ p _ s i => ?_⟩
  obtain ⟨_, _, rfl⟩ := mem_map.1 p; split at s; cases s; cases i ▸ mem_singleton.1 s
omit hh nm
/-- on the built lane vf is the signature test, and nothing passes under 255, the type of the view leaf -/
theorem vf_net {sub must y a k m e} (h : (cfNet net sub must).P.vf y a k m e = true) (g : a = 1 ∨ a = 255) :
    a = 1 ∧ net.verify (Codec.toLE 32 k) (lctx net) (Codec.toLE 32 m) e = true := by
  rcases g with rfl | rfl <;> simpa [cfNet] using h
/-- The built lane: th distinct keys of the text (th' from abs on) verify on msg = H(mu, leaf), and a logged signature on msg
    was made under this leaf on a screen of this txid and effect. -/
theorem lane_owned {sub must Sh ls ch st z vr j y x e}
    (h : LaneSafe o P (cfNet net sub must) ((cfNet net sub must).lim B) Sh ls ch st) (k : viewC net o z vr j ⊆ B) (n : z.keys ≠ [])
    (nd : z.keys.Nodup) (r : ∀ a ∈ z.less ++ z.keys, a < 2 ^ 256) (my : y ∈ lblks o P ls ch) (mx : x ∈ (reads ((cfNet net sub must).lim B)).secs y)
    (fe : Fil ((cfNet net sub must).lim B).P e) (ie : e.id ∈ (reads ((cfNet net sub must).lim B)).ids x.1) (w : e.w = ((view net o z vr).addr net j 0).w)
    {L : List (Nat × Sec Bytes × W4 × Int × TransparentLane.Scr × List ((Nat × Nat) × Bytes))} (lg : ∀ p ∈ L, ((p.1, false, p.2.1), p.2.2.1, p.2.2.2.1) ∈ Sh ∧
      ∀ e ∈ p.2.2.2.2.2, ∀ mu ∈ hMu (cfNet net sub must).P (p.2.1.tx (cfNet net sub must) p.1 p.2.2.1 p.2.2.2.1 0).eff, (tMsg, [mu, e.1.2]) ∈ B) :
    ∃ t mu f q msg a, LeftBy (cfNet net sub must) ((cfNet net sub must).lim B) (lblks o P ls ch) e.id x.2.1 t mu f q ∧
      (a ∈ (view net o z vr).leaves ∧ ((cfNet net sub must).lim B).P.h tMsg [mu, lw net a] = some msg ∧ q.tris.length = a.th) ∧
      (q.tris.length = z.th ∨ z.th' ≠ 0 ∧ z.abs ≤ t ∧ q.tris.length = z.th') ∧ (q.tris.map (·.key)).Nodup ∧
      (∀ u ∈ q.tris, u.key ∈ z.keys ∧ net.verify (Codec.toLE 32 u.key) (lctx net) (Codec.toLE 32 msg) u.ev = true) ∧
      ∀ p ∈ L, ∀ s ∈ p.2.2.2.2.2, laneMsg (cfNet net sub must) p.1 p.2.1 p.2.2.1 p.2.2.2.1 s.1.2 = some msg →
        s.1.2 = lw net a ∧ p.2.2.1 = x.2.1 ∧ (p.2.1.tx (cfNet net sub must) p.1 p.2.2.1 p.2.2.2.1 0).eff = f.eff := by
  obtain ⟨t, mu, f, q, a, l, ml, msg, hm0, ab, ⟨ln, _⟩, d, v, g⟩ := h.own rfl rfl k n nd r my mx fe ie w
  have v' := fun u m => vf_net (v u m).2 ((v u m).1.imp_left (·.1))
  refine ⟨t, mu, f, q, msg, l, a, ⟨ml, hm0, ln⟩, ?_, ?_, fun u m => ⟨((v u m).1.resolve_right (by have := (v' u m).1; omega)).2, (v' u m).2⟩,
    fun p m s ms hm => ⟨?_, g _ (lg p m).1 (gives_of hm ((lg p m).2 s ms))⟩⟩
  · simp only [view, mem_cons] at ml
    rcases ml with rfl | ml
    · exact .inl ln
    · split at ml
      · cases ml
      · cases mem_singleton.1 ml; exact .inr ⟨‹_›, ab, ln⟩
  · exact pairwise_map.2 ((pairwise_map.1 d).imp_of_mem fun p s d i => d (Prod.ext ((v' _ p).1.trans (v' _ s).1.symm) i))
  · simp only [laneMsg, Option.bind_eq_some_iff] at hm
    obtain ⟨_, _, _, _, u, b, i⟩ := hm
    exact (cons.inj (cons.inj (h.clean.h ((lim_h ((lg p m).2 s ms u b)).trans i) hm0).2).2).1
/-- the text under which a shared card shows and signs is the enrolled one, and meets the premises above -/
theorem text_eq {d seed seed' KL z sd R k en z' t} (hh : c.P.h = hB net.H fun _ => true) (dn : c.dn = W4.ofNat)
    (rd : lzRead net o c seed' KL z sd R = true) (lz : k.lz = R.lz) (s : k.single = false) (h : text net o P d seed k en z' = some t)
    (nc : NC net.H (zero o) ([(19, t.less ++ t.keys), (19, z.less ++ z.keys)].map toW)) :
    t = z ∧ z.wf ∧ z.keys ≠ [] ∧ z.keys.Nodup ∧ ∀ a ∈ z.less ++ z.keys, a < 2 ^ 256 := by
  unfold text at h; split at h; · cases h
  simp only [s, Bool.false_eq_true, ite_false, Option.filter_eq_some_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  simp only [lzRead, lzOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hh, dn, Option.map_eq_some_iff, hB, Option.ite_none_right_eq_some, Option.some.injEq, all_eq_true] at rd
  obtain ⟨wf, ⟨⟨⟨⟨⟨_, ⟨⟨r, _⟩, rfl⟩, e⟩, _⟩, _⟩, _⟩, nd⟩, pl⟩ := rd
  obtain ⟨_, ⟨a, b⟩, _⟩ := h
  unfold Text.lz at a; split at a; swap; · exact absurd a.symm b
  rename_i r'; simp only [all_eq_true, decide_eq_true_eq] at r'
  rw [lz, ← e, hN, W4.ofNat_toNat, W4.ofNat_toNat] at a
  have i := (Prod.mk.inj (nc.inj _ (.head _) _ (.tail _ (.head _)) a)).2
  have g : ∀ {l : List Nat}, (∀ a ∈ l, a < 2 ^ 256) → (l.map W4.ofNat).map W4.toNat = l := fun r => by
    rw [map_map]; exact (map_congr_left fun a m => W4.toNat_ofNat (r a m)).trans (map_id _)
  have : t.less ++ t.keys = z.less ++ z.keys := (g r').symm.trans ((congrArg _ i).trans (g r))
  refine ⟨?_, wf, fun n => by simp [n] at pl, nd, r⟩
  cases t; cases z; simp only [Text.less, cons_append, nil_append, cons.injEq] at this; simp [this]
end LedgerRules.Safe
#print axioms LedgerRules.Safe.lane_owned
#print axioms LedgerRules.Safe.text_eq
#print axioms LedgerRules.Safe.LaneSafe.own
