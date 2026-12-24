import LedgerRules.PoolPackHonestMoves
import LedgerRules.NoPackSimulation
/-! The recursive design's model against the games' core on honest runs, pool packs shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.DroppedParts List PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
local notation "cP" => pf (symOps lt) (cG P two R lt) (fS P two R lt)
local notation "cK" => WireForms.alt (cG P two R lt) (fG P two R lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => DroppedParts.reM (o := symOps lt) (F := fS P two R lt) (fG P two R lt)
abbrev NoC := No fun _ _ => True
def pasM {c : Core Term} : Move c → Prop
  | .offer .. | .pressX .. | .answer .. | .forge .. | .deliver .. => False
  | .plan _ _ _ q tape => tape = 0 ∧ ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → NoC x | _ => True
theorem pasM.bas {c : Core Term} {m : Move c} (h : pasM m) : basM m := by cases m <;> first | exact h | exact h.1 | trivial
def hon (x : List Ev) : Bool := Priv.DeliverySim.pasv x && noHk x
theorem hon_moves {c : Core Term} (pk : ∀ a, NoC (pkOf c EE a)) : ∀ (ms : List (Move c)) {w}, run EE (World.start c) ms.reverse = some w →
    (∀ e ∈ w.ev, hon [e] = true) → ∀ m ∈ ms, pasM m
  | [], _, _, _ => nofun
  | m :: ms, w, r, o => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a] at o; have o1 := o e (.head _)
    refine forall_mem_cons.2 ⟨?_, hon_moves pk ms ru fun e q => o e (.tail _ q)⟩
    cases m with
    | offer | pressX | deliver => cases e <;> cases t; cases o1
    | forge => cases e with
      | block _ _ _ _ _ b => cases b; cases o1; cases t
      | _ => cases t
    | answer =>
      obtain ⟨_, t⟩ := t
      cases e with
      | absorb _ _ _ b => cases b; cases o1; cases t
      | _ => cases t
    | plan =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, q, k⟩ := plan_pk s
      rw [a] at q; cases q; simp only [hon, Priv.DeliverySim.pasv, noHk, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at o1
      exact ⟨o1.1, fun x m => let ⟨a, e⟩ := k o1.2 x m; e ▸ pk a⟩
    | _ => trivial
theorem hon_all {x : List Ev} (h : hon x.reverse = true) : ∀ e ∈ x, hon [e] = true := fun e m => by
  simp only [hon, Priv.DeliverySim.pasv, noHk, Bool.and_eq_true, all_eq_true, mem_reverse, forall_mem_singleton] at h ⊢
  exact ⟨h.1 e m, h.2 e m⟩
def KQ (k k' : List Term) : Prop := k ⊆ k' ∧ ∀ a ∈ k', a ∈ k ∨ Term.known k a = true ∨ ∃ i j, a = .coin i j
theorem KQ.kn {k k' x} (h : KQ k k') (n : NoC x) : Term.known k x = Term.known k' x := Bool.eq_iff_iff.2
  ⟨mono_sym (accts := []) (roles := []) (lt := Term.lt) _ _ x h.1, known_via (fun y m ny p => (h.2 y m).elim (known_mem · p) fun q => q.elim id
    fun ⟨_, _, e⟩ => by subst e; exact absurd trivial ny) x _ n⟩
/-- the part of a wallet proof -/
def piece (lt : Term → Term → Bool) (P : Par) (t : Nat) (z : Body Term × Nat × Term) : Piece Term := ⟨0, z.2.1, .coin (3 * t) 63, [z.1.m (symOps lt) P], []⟩
def Leaf (pv : List Bool) (w : World cP) (u : Nat) : Prop := ∃ k z, w.pack? u = some k ∧ k.pack = ([z], [piece lt P k.rel z]) ∧ Idle pv (3 * k.rel) 63
def pc (w : World cP) (u : Nat) : List (Piece Term) := ((w.pack? u).map (·.pack.2)).getD []
def Keeps (keep : Nat → Nat → Bool) (w : World cP) : Prop := ∀ v u k ku z, w.pack? v = some k → w.pack? u = some ku → ku.pack.1 = [z] →
  (idT lt P k.pack.1).contains (z.1.m (symOps lt) P) = keep v u
def PI (keep : Nat → Nat → Bool) (pv : List Bool) (x : List Ev) (w z : World cP) : Prop := ∀ v k, w.pack? v = some k →
  k.pack.2 ~ (Pool.lvs keep x v).flatMap (pc z) ∧ ∀ u ∈ Pool.lvs keep x v, Leaf pv z u
theorem pack_lt {c : Core Term} {w : World c} {v k} (h : w.pack? v = some k) : v < w.packs.length :=
  let ⟨_, a, _⟩ := Option.bind_eq_some_iff.1 h; (List.getElem?_eq_some_iff.1 a).1
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt)
include hP hv hl t
theorem run_pi {keep} (pv : List Bool) {z : World cP} (H : Keeps keep z) : ∀ (ms : List (Move cP)) {w}, ms.reverse.map isProve <+: pv → (∀ m ∈ ms, basM m) →
    run EE (World.start _) ms.reverse = some w → Le w z → PI keep pv w.ev w z
  | [], _, _, _, r, _ => by cases r; exact nofun
  | m :: ms, v, p, g, r, lz => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    rw [reverse_cons, map_append] at p
    have le := (step_ok (run_inv ru) s).le
    have ih := run_pi pv H ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru (le.trans lz)
    have cn := run_can t pv ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru
    obtain ⟨e, ev, h⟩ := step_new (fun _ _ _ => rfl) (g m (.head _)) s
    intro i k q; rw [ev]
    have nw : ∀ {y}, v.packs = w.packs ++ [y] → ¬ i < w.packs.length → i = w.packs.length ∧ y = some k := fun p l => by
      obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 q; rw [p, getElem?_append_right (by omega)] at a
      have := (List.getElem?_eq_some_iff.1 a).1; cases mem_singleton.1 (mem_of_getElem? a); exact ⟨by simp at this; omega, b⟩
    have qz : z.pack? i = some k := (lz.pack? (pack_lt q)).trans q
    by_cases l : i < w.packs.length
    · rw [show Pool.lvs keep (e :: w.ev) i = Pool.lvs keep w.ev i from ?_]; exact ih i k (le.pack? l ▸ q)
      rcases h with ⟨h, _⟩ | ⟨_, _, ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ | ⟨_, _, _, _, rfl, _⟩⟩
      · cases e <;> first | rfl | cases h
      all_goals exact if_neg (Nat.ne_of_lt l)
    rcases h with ⟨_, h⟩ | ⟨y, pk, ⟨pm, ⟨_, _, _, _, _, _, rfl⟩, h⟩ | ⟨_, _, op, args, rfl, h⟩⟩
    · rcases (h k (pack?_mem q)).2 with a | a
      · exact absurd (a ▸ pack_lt q) l
      · exact nomatch (nw a l).2
    · obtain ⟨rfl, rfl⟩ := nw pk l
      obtain ⟨rl, _, _, ch, _, _, _, _, _, _, h⟩ := h k rfl
      obtain ⟨_, q1, e⟩ := Option.map_eq_some_iff.1 h; obtain ⟨⟨x, st⟩, q2, rfl⟩ := Option.map_eq_some_iff.1 q1
      obtain ⟨an, _, ea, _, _, rfl, _⟩ := prove_inv _ _ _ q2
      have n := ((archOk hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl) ch).spec.anc.opn _ _ ea).1
      simp only [Pool.lvs, ite_true, Option.isSome_some, flatMap_singleton, forall_mem_singleton]
      refine ⟨by rw [pc, qz]; rfl, k, _, qz, (Prod.mk.inj e).1.symm.trans (Prod.ext rfl (congrArg (· :: []) ?_)), Nat.mul_mod_right .., by
        obtain ⟨_, rfl⟩ := p; simp [rl, run_t ms ru, pm]⟩
      rw [piece, rl]; erw [← n]; exact congrArg (Piece.mk _ _ _ · _) (mergeSort_singleton _)
    · obtain ⟨rfl, rfl⟩ := nw pk l
      obtain ⟨_, _, _, ks, u, h⟩ := h k rfl
      obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.1 h
      have c : ∀ x ∈ ks.map (·.pack), Can lt P (Idle pv) x := forall_mem_map.2 fun y a => let ⟨_, _, e⟩ := LedgerRules.mapM_mem u y a; cn y (pack?_mem e)
      have e2 : k.pack.2 = pT lt P op (ks.map (·.pack)) k.pack.1 := by rw [← (Prod.mk.inj e).1]; rfl
      have lr : LR (fun a (b : PP) => b.2 ~ (Pool.lvs keep w.ev a).flatMap (pc z) ∧ ∀ u ∈ Pool.lvs keep w.ev a, Leaf pv z u)
          (if op = .merge then args else args.take 1) (if op = .merge then ks.map (·.pack) else (ks.map (·.pack)).take 1) := by
        have := (mapM_at u).map (f := id) (g := fun k : PackRec cP => (k.pack : PP)) (S := fun a (b : PP) => b.2 ~ (Pool.lvs keep w.ev a).flatMap (pc z) ∧ ∀ u ∈ Pool.lvs keep w.ev a, Leaf pv z u) ih
        rw [map_id] at this; split; exact this; exact (this.cut 1).1
      have A := lr.ind (M := fun a b => b.flatMap (·.2) ~ (a.flatMap (Pool.lvs keep w.ev)).flatMap (pc z) ∧ ∀ u ∈ a.flatMap (Pool.lvs keep w.ev), Leaf pv z u)
        ⟨.nil, nofun⟩ fun _ _ _ _ a _ b => ⟨by rw [flatMap_cons, flatMap_cons, flatMap_append]; exact a.1.append b.1, all_app a.2 b.2⟩
      simp only [Pool.lvs, ite_true, Option.isSome_some]
      refine ⟨?_, fun u m => A.2 u (mem_filter.1 m).1⟩
      rw [e2]; erw [parts_eq c]; refine (sortOn_perm ..).trans ((A.1.filter _).trans (.of_eq ?_))
      have B := A.2; generalize flatMap (Pool.lvs keep w.ev) _ = L at B
      induction L with
      | nil => rfl
      | cons a L i =>
        obtain ⟨ka, y, a1, a2, _⟩ := B a (.head _)
        have pa : pc z a = [piece lt P ka.rel y] := by rw [pc, a1]; exact congrArg Prod.snd a2
        rw [flatMap_cons, filter_append, i fun u m => B u (.tail _ m), filter_cons (p := keep _), ← H _ a k ka y qz a1 (congrArg Prod.fst a2), pa, filter_cons]
        simp only [piece, any_cons, any_nil, Bool.or_false]
        split <;> simp [pa, piece]
omit hP hv hl t
inductive VT (z : World cP) : List (Move cK) → List Ev → List (Doc Term) → List (Doc Term) → List (Doc Term) → Prop
  | nil : VT z [] [] [] [] []
  | cons {m e d s d' ms x a b c} : DE (fG P two R lt) (fS P two R lt) m.input e d s → EP EE z.pack? e s d' → VT z ms x a b c → VT z (m :: ms) (e :: x) (d :: a) (s :: b) (d' :: c)
theorem VT.both {z : World cP} {ms x a b c} (h : VT (accts := accts) (roles := roles) z ms x a b c) : WireForms.VT _ (fS P two R lt) ms x a b ∧
    LR (fun (y : Ev × Doc Term) d => EP EE z.pack? y.1 y.2 d) (x.zip b) c := by
  induction h with | nil => exact ⟨.nil, lr_nil⟩ | cons p q _ i => exact ⟨.cons p i.1, lr_cons.2 ⟨q, i.2⟩⟩
include hP hv hl t
theorem goK (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, basM m) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cK) (ms.map dn).reverse = some (DroppedParts.put (fG P two R lt) w X)) {m Y} (k : Kn EE Y.1 w.K m) (o : oneM EE m) : DroppedParts.Goal (fG P two R lt) EE w Y m :=
  DroppedParts.w_step' (wdS hP hv hl t) (fun n u a b => (((owes hP hv hl t).at' _ _ r').1 _ (mem_map_of_mem u) a b).symm) (agg_ok hP hv hl t ms g r r') (fun _ _ _ => rfl) k o
theorem runs : ∀ ms : List (Move cP), (∀ m ∈ ms, pasM m) → OR (fun w w' => ∃ X, w' = DroppedParts.put (fG P two R lt) w X ∧ KQ X.1 w.K ∧ (∀ a ∈ w.K, ∃ d ∈ w.view, a ∈ d.words) ∧
      ∃ sv, ∀ z, Le w z → VT (accts := accts) (roles := roles) z (ms.map dn) w.ev X.2 sv w.view)
    (run EE (World.start cP) ms.reverse) (run EE (World.start cK) (ms.map dn).reverse)
  | [], _ => .some ⟨([], []), rfl, ⟨nofun, nofun⟩, nofun, [], fun _ _ => .nil⟩
  | m :: ms, o => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms fun m q => o m (.tail _ q)).bind fun w _ r r' ⟨X, e, k, kv, sv, v⟩ => ?_
    subst e
    have bs : ∀ m ∈ ms, basM m := fun m q => (o m (.tail _ q)).bas
    have o := o m (.head _)
    have : OR (PoQ (fG P two R lt) EE w X (dn m).input) (step EE w m) (step EE (DroppedParts.put _ w X) (dn m)) := by
      by_cases sn : ∃ v l, m = .send v l ∧ sees EE l = true
      · obtain ⟨_, _, rfl, g⟩ := sn; exact q_send _ _ g
      refine (goK hP hv hl t ms bs r r' (m := m) (Y := X) ?_ ?_).imp fun _ _ s _ ⟨u, e, d, d', a, b, g, z⟩ => ⟨u, e, d, d', d, a, b, g, z, fun _ _ => .same ?_⟩
      · cases m <;> first | trivial | exact o.elim | exact fun _ => rfl | exact fun x m => k.kn (o.2 x m)
      · cases m <;> first | trivial | exact o | exact o.1 | exact Bool.of_not_eq_true fun g => sn ⟨_, _, rfl, g⟩
      · obtain ⟨_, _, p, _, y⟩ := step_said s; subst a; cases (cons.inj p).1
        cases e with
        | send => have k := y.kind; cases m <;> cases k; cases y; exact Bool.of_not_eq_true fun g => sn ⟨_, _, rfl, g⟩
        | _ => rfl
    refine this.imp fun _ _ s s' ⟨u, e, d, d', s0, a, b, g, z, ep⟩ => ?_
    obtain ⟨_, _, p, ⟨q, _⟩, _⟩ := step_said s; obtain ⟨_, _, _, ⟨q', y⟩, _⟩ := step_said s'
    have le := (step_ok (run_inv r) s).le
    subst a b; injection p with _ p; injection q with q0 q; injection q' with q1; subst q0 q1
    have kr := ((owes hP hv hl t).at' ((m :: ms).map dn).reverse _ (by rw [map_cons, TwoOrders.run_snoc, r']; exact s')).2 _ _ _ _ X.1 X.1 g y ⟨fun _ => id, fun _ => .inl⟩
    have ws : s0.words ⊆ d.words ∧ ∀ a ∈ d.words, a ∈ s0.words ∨ ∃ i j, a = .coin i j := by
      cases ep w {} with
      | same | none => exact ⟨fun _ => id, fun _ => .inl⟩
      | @some _ _ k _ _ _ _ pk =>
        refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [Doc.list, Doc.words, mem_append]
        · exact .imp_right (.imp_right (.imp_right (.imp_left .inl)))
        · rintro (h | h | h | (h | h) | h); exact .inl (.inl h); cases h; exact .inl (.inr (.inr (.inl h))); exact .inl (.inr (.inr (.inr (.inl h))))
          · obtain ⟨_, s0, v⟩ := words_list.1 h; obtain ⟨s, b, rfl⟩ := mem_map.1 s0
            obtain ⟨⟨j, mj, e1⟩, e2, _, _, e3, _⟩ := (run_can t _ ms prefix_rfl bs r k (pack?_mem pk)).1 s b
            simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
            rcases v with rfl | rfl
            · exact .inr ⟨_, _, rfl⟩
            · exact .inl (.inr (.inr (.inr (.inl (words_list.2 ⟨_, mem_map_of_mem mj, .head _⟩)))))
          · exact .inl (.inr (.inr (.inr (.inr h))))
    refine ⟨(add d' X.1, d' :: X.2), rfl, (show KQ (add d' X.1) (add d u.K) from z ▸ ⟨fun a m => add_mem.2 ((add_mem.1 (kr.1 m)).imp (ws.1 ·) (k.1 ·)), fun a m => ?_⟩),
      fun a m => (add_mem.1 m).elim (⟨_, .head _, ·⟩) fun m => let ⟨d, x, y⟩ := kv a (z ▸ m); ⟨d, .tail _ (q ▸ x), y⟩,
      s0 :: sv, fun z lz => .cons g (ep z (le.trans lz)) (p ▸ q ▸ v z (le.trans lz))⟩
    rcases add_mem.1 m with m | m
    · exact (ws.2 a m).elim (fun m => (kr.2 a (add_mem.2 (.inl m))).imp_right .inl) fun c => .inr (.inr c)
    · exact (k.2 a m).imp (fun u => add_mem.2 (.inr u)) (.imp_left (mono_sym (accts := accts) (roles := roles) (lt := lt) _ _ a fun _ u => add_mem.2 (.inr u)))
omit hP hv hl t
abbrev ext (u : KP P two R accts roles) (k : List Term) : World (KC P two R u.lt) := { u.w with K := u.w.K ++ k, view := u.w.view ++ k.map .w }
abbrev PW (p : SP P two R accts roles) : World (pf (symOps p.lt) (cG P two R p.lt) (fS P two R p.lt)) := p.w
structure Pair (u : KP P two R accts roles) (p : SP P two R accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.w.view.length = u.ms.length
  inp : p.ms.map Move.input = u.ms.map Move.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → ∃ s, TE u.lt P (Criterion.inp u k) e (Criterion.ent u k) s ∧ EP (symEnv accts roles p.lt) (PW p).pack? e s d
  pk : ∀ v k, (PW p).pack? v = some k → ∃ k', u.w.pack? v = some k' ∧ k'.pack = k.pack.1
  pi : ∀ keep, Keeps keep (PW p) → PI keep (u.x.map prvE) u.x.reverse (PW p) (PW p)
  no : ∀ a ∈ (u.seen 0).words, No (Idle (u.x.map prvE)) a
  kq : KQ u.w.K p.w.K ∧ ∀ a, a ∈ p.w.K ↔ ∃ d ∈ p.w.view, a ∈ d.words
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n x, TJ u.lt P n.input m.input x ∧ n.formed (symEnv accts roles u.lt) (ext u p.w.K) = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = ((step (symEnv accts roles u.lt) (ext u p.w.K) n).isSome && can (symEnv accts roles u.lt) (ext u p.w.K).K x)
variable (P two R) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P two R accts roles, hon p.x = true → ∃ u, Pair u p) ∧ ∀ u : KP P two R accts roles, hon u.x = true → ∃ p, Pair u p
theorem no_mono {N} : ∀ {x}, NoC x → No N x
  | .coin .., h => absurd trivial h | .cons .., h => ⟨no_mono h.1, no_mono h.2⟩ | .h _ a, h => no_mono (x := a) h
  | .nil, _ | .num _, _ | .adv _, _ | .seed _, _ => trivial
theorem pas_inp {m : Move cP} (h : pasM m) : (dn m).input = m.input ∧ ∀ a ∈ m.input.words, NoC a := by
  cases m
  case plan q _ =>
    refine ⟨rfl, fun a m => h.2 a ?_⟩
    obtain ⟨_, u, v⟩ := words_list.1 m; obtain ⟨y, b, c⟩ := mem_filterMap.1 u
    cases y <;> cases c; cases mem_singleton.1 v
    simp only [mem_append, mem_cons, not_mem_nil, or_false] at b ⊢; exact b.symm
  case join => exact ⟨rfl, fun a m => by obtain ⟨_, u, v⟩ := words_list.1 m; obtain ⟨_, _, rfl⟩ := mem_map.1 u; cases v⟩
  all_goals first | exact h.elim | exact ⟨rfl, nofun⟩
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (pf (symOps lt) (cG P two R lt) (fS P two R lt)))) (w : World (pf (symOps lt) (cG P two R lt) (fS P two R lt))) X sv r r',
      (∀ m ∈ ms, pasM m) → KQ X.1 w.K → (∀ a ∈ w.K, ∃ d ∈ w.view, a ∈ d.words) → VT (accts := accts) (roles := roles) w (ms.reverse.map (DroppedParts.reM (fG P two R lt))) w.ev X.2 sv w.view →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms.map (DroppedParts.reM (fG P two R lt)), DroppedParts.put (fG P two R lt) w X, r'⟩ ⟨lt, t, ms, w, r⟩ := fun {lt} t ms w X sv r r' g k kv v => by
    have r0 : run (symEnv accts roles lt) (World.start _) ms.reverse.reverse = some w := by rw [reverse_reverse]; exact r
    have r1 : run (symEnv accts roles lt) (World.start (WireForms.alt _ (fG P two R lt))) (ms.reverse.map (DroppedParts.reM (fG P two R lt))).reverse = some (DroppedParts.put _ w X) := by
      rw [← map_reverse, reverse_reverse]; exact r'
    have bs : ∀ m ∈ ms.reverse, basM m := fun m u => (g m (mem_reverse.1 u)).bas
    have ⟨v1, v2⟩ := v.both; have n := v1.get.1
    have ip : ms.map Move.input = (ms.map (DroppedParts.reM (fG P two R lt))).map Move.input := by rw [map_map]; exact map_congr_left fun m u => (pas_inp (g m u)).1.symm
    refine ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)).symm, fun mde => (DroppedParts.fair_put (w := w) mde).symm⟩,
      v2.1.symm.trans (by rw [length_zip, n.1, n.2.2, Nat.min_self]; exact (length_map _).trans (length_reverse.trans (length_map _).symm)), ip, fun j e d x y => ?_,
      fun i a h => ⟨_, (DroppedParts.put_pack (w := w) i).trans (congrArg _ h), rfl⟩, fun keep H => ?_, fun a m => ?_, ⟨k, fun a => ⟨kv a, fun ⟨d, x, y⟩ => view_K _ r0 d x y⟩⟩,
      fun (m : Move (pf (symOps lt) (cG P two R lt) (fS P two R lt))) f => ?_⟩
    · have l : j < sv.reverse.length := by have := (List.getElem?_eq_some_iff.1 x).1; rw [length_reverse, n.2.2, ← n.1, ← length_reverse]; exact this
      have z := List.getElem?_eq_getElem l; generalize sv.reverse[j] = s at z
      refine ⟨s, ?_, v2.rev.2 j (e, s) d (by rw [zip, reverse_zipWith (n.1.trans n.2.2.symm)]; exact getElem?_zip_eq_some.2 ⟨x, z⟩) y⟩
      have := v1.get.2 j e s x z; rw [← map_reverse, reverse_reverse] at this; clear z
      change TE _ _ (((ms.map (DroppedParts.reM (fG P two R lt))).map Move.input).getD j .nil) e (X.2.reverse.getD j .nil) s
      generalize getD _ j _ = i at this; generalize getD _ j _ = d0 at this
      cases this with
      | same z => exact .same z
      | mine => exact .mine ..
      | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
      | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..
    · have := run_pi hP hv hl t _ H ms.reverse prefix_rfl bs r0 {}
      rw [map_reverse, pv_ev _ r0, ← map_reverse] at this; rw [Play.x, reverse_reverse]; exact this
    · rcases mem_append.1 m with m | m
      · rw [append_nil] at m; erw [← ip] at m; obtain ⟨_, x0, y⟩ := words_list.1 m; obtain ⟨z, x, rfl⟩ := mem_map.1 x0; exact no_mono ((pas_inp (g z x)).2 a y)
      · have := run_no hP hv hl t _ _ prefix_rfl (forall_mem_map.2 fun m u => by have := bs m u; cases m <;> exact this) r1
        rw [map_reverse, pv_ev _ r1, ← map_reverse] at this
        obtain ⟨_, x0, y⟩ := words_list.1 m; obtain ⟨z, x, rfl⟩ := mem_map.1 x0
        exact this.K a (view_K _ r1 z x (mem_wire.1 y))
    · change Move.formed (c := pf (symOps lt) (cG P two R lt) (fS P two R lt)) (symEnv accts roles lt) w m = true at f
      have kn : (symEnv accts roles lt).knows (X.1 ++ w.K) = (symEnv accts roles lt).knows w.K := KR.kn ⟨subset_append_right .., fun a m => .inl ((mem_append.1 m).elim (k.1 ·) id)⟩
      have a : (step (symEnv accts roles lt) w m).isSome = ((step (symEnv accts roles lt) (DroppedParts.put (fG P two R lt) w (X.1 ++ w.K, X.2 ++ w.K.map Doc.w)) (DroppedParts.reM _ m)).isSome &&
          can (symEnv accts roles lt) (X.1 ++ w.K) (extra m)) := (Classical.em _).elim (fun o => by
        rw [(goK hP hv hl t ms.reverse bs r0 r1 (Y := (X.1 ++ w.K, X.2 ++ w.K.map Doc.w)) (kn_of kn _) o).isSome]
        cases m <;> first | exact (Bool.and_true _).symm | cases o) (DroppedParts.w_adm (w := w) (m := m) (X := (X.1 ++ w.K, X.2 ++ w.K.map Doc.w)) (wdS hP hv hl t) kn)
      refine ⟨_, _, (tj (accts := accts) (roles := roles) m).1, Eq.trans ?_ f, a⟩
      change Move.formed (c := WireForms.alt _ (fG P two R lt)) _ (DroppedParts.put _ w (X.1 ++ w.K, X.2 ++ w.K.map Doc.w)) (DroppedParts.reM _ m) = m.formed _ w
      cases m <;> first | exact (a.trans (Bool.and_true _)).symm | rfl | (simp only [DroppedParts.reM, Move.formed, DroppedParts.put_len]; try rfl)
  have pk : ∀ lt a, NoC (pkOf (cG P two R lt) (symEnv accts roles lt) a) := fun lt a =>
    have c := no_closed (lt := lt) (N := fun _ _ => True)
    have ks : let k := pak (symOps lt) box (.seed a.1) a.2; NoC k.au ∧ NoC k.bl ∧ NoC k.nk := by simp [pak, pakV, key, box, symOps, NoC, No, Term.ofList]
    c.h2 (c.u (c.h2 ks.1 ks.2.1)) (c.h1 ks.2.2)
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o => ?_⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    have g := hon_moves (c := designPS P two R none Term (symOps lt)) (pk lt) _ r0 (hon_all o)
    obtain ⟨_, r', X, rfl, k, kv, sv, v⟩ := (runs hP hv hl t ms.reverse g).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X sv r r' (fun m u => g m (mem_reverse.2 u)) k kv (v _ {})⟩
  · have e : (ms.map up).map (DroppedParts.reM (fG P two R lt)) = ms := map_map.trans ((map_congr_left fun m _ => by cases m <;> rfl).trans (map_id' _))
    have g : ∀ m ∈ ms.map up, pasM m := forall_mem_map.2 fun y u => by
      have := hon_moves (pk lt) ms.reverse (by rw [reverse_reverse]; exact r) (hon_all o) y (mem_reverse.2 u); cases y <;> exact this
    have := runs (accts := accts) (roles := roles) hP hv hl t (ms.map up).reverse fun m q => g m (mem_reverse.1 q)
    generalize ms.map up = ns at e g this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, kv, sv, v⟩ := q; exact ⟨_, pair t ns _ X sv z r g k kv (v _ {})⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer
