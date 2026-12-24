import DevicePrivacy.LedgerRules.PlanCuts
import LedgerRules.NodeCore
import DevicePrivacy.LedgerRules.TwoWireFormsStep
import DevicePrivacy.LedgerRules.WireOrderPrivacy
import DevicePrivacy.LedgerRules.WireOrderSimLemmas
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The core that also REFUSES what is out of txid order, as the node on bytes does, against the games' core. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.BlockCheck List
def designU (P : Par) (two : Bool) (K : Nat) (em : Bool) : Design := fun W _ o => let c := designT P two K W o
  { c with apply := fun s b => if Blk.pass o P em b then c.apply s b else none
           claims := fun k => (if Pack.door o P em k.1 then (c.claims k).1 else [noFact o P], (c.claims k).2) }
theorem designU_eq (P two K em) : node P (hGap P two K) em none = designU P two K em := by
  funext W _ o
  simp only [node, prof, coreV, coreS, coreAt, Option.map_map]; rfl
theorem prove_one {lt P X} {a : Arch Term X} {Hs nk p sg f n z} (e : prove (symOps lt) P Hs a nk p sg f n = some z) : ∃ y, z.1 = [y] := by
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e
  cases e; exact ⟨_, rfl⟩
theorem forM_hd {α} {f : α → Except Ck Unit} {b l r} (e : List.forM (b :: l) f = .ok r) : f b = .ok () := by
  rw [List.forM_eq_forM, List.forM_cons] at e
  cases q : f b with | error => rw [q] at e; cases e | ok => rfl
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool}
def junk : Pack Term := [(⟨⟨0, [], 0, 0, 0, 0, .num 0, []⟩, 0, [], 0, .num 0⟩, 0, .num 0)]
abbrev srt (lt : Term → Term → Bool) (P : Par) (em : Bool) (b : Blk Term) : Bool := Blk.pass (symOps lt) P em b
abbrev dor (lt : Term → Term → Bool) (P : Par) (em : Bool) (k : Pack Term) : Bool := Pack.door (symOps lt) P em k
variable (P two em R lt) in
abbrev fV : AltR (cG P two R lt) := { fS P two R lt with
  chk := srt lt P em, junk := (junk :: ·), un := fun b => if srt lt P em b then b else List.tail b, door := fun k => dor lt P em k.1, bad := noFact (symOps lt) P }
local notation "cV" => rj (cG P two R lt) (fV P two em R lt)
local notation "cK" => WireForms.alt (cG P two R lt) (fG P two R lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => BlockCheck.reM (F := fG P two R lt) (fV P two em R lt)
theorem srt_junk {b} (h : srt lt P em b = false) : srt lt P em (junk :: b) = false := by
  rw [← Bool.not_eq_true] at h ⊢; refine fun g => h ?_
  simp only [srt, Blk.pass, Blk.sorted, Bool.or_eq_true, Bool.and_eq_true, all_cons] at g ⊢
  refine ⟨g.1.imp_right fun ⟨a, c⟩ => ⟨a.2, ?_⟩, g.2.imp_right (·.2)⟩
  change rises _ (_ :: filterMap _ b) = true at c; generalize filterMap _ b = l at c; cases l; rfl; exact (Bool.and_eq_true_iff.1 c).2
theorem junk_w {x} (m : x ∈ (dPack junk).words) : x = .num 0 := by
  have : (dPack junk).words = [.num 0, .num 0, .num 0] := rfl
  rw [this] at m; simpa using m
theorem jk (hP : P.Ok) : Jk (fG P two R lt) (fV P two em R lt) EE := by
  refine ⟨fun b => ⟨fun h => if_pos h, fun h => ⟨if_neg (by rw [srt_junk h]; exact nofun), srt_junk h⟩⟩, fun s b => ?_, fun K b => ?_,
    fun _ _ _ _ _ _ _ _ _ z q => ?_, fun _ _ _ => rfl⟩
  · show Option.map _ (Except.toOption _) = none
    cases e : apply (symOps lt) P (hGap P two R) s (junk :: b); rfl
    unfold apply at e; simp only [bind, Except.bind] at e; (repeat' split at e) <;> cases e
    all_goals
      have := forM_hd ‹List.forM _ _ = _›
      change ChainCircuits.need P .count false = _ at this; rw [ChainCircuits.need, hP.on] at this; cases this
  · exact all_append.trans (by rw [all_eq_true.2 fun x m => by rw [junk_w m]; rfl]; rfl)
  · obtain ⟨x, q2, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨y, q⟩ := prove_one q2
    show dor lt P em x.1 = true; rw [q]; exact Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (mergeSort_singleton _), Bool.or_true _⟩
theorem nb (x) : (cG P two R lt).R (noFact (symOps lt) P) x = none := by
  cases x <;> try rfl
  exact Option.bind_eq_none_iff.2 fun _ _ => if_neg (by simp)
theorem dor_iff (t : StrictTotal lt) {k} : dor lt P em k = true ↔ KSrt lt P k ∧ (em = true → k ≠ []) := by
  rw [dor, Pack.door, Bool.and_eq_true, beq_iff_eq]
  exact and_congr ⟨fun e => e ▸ ksrt_sort t k, mergeSort_of_pairwise⟩ (by cases em <;> simp)
/-- where empty stamps are refused, every honest cut keeps a payment -/
def uncut (em : Bool) (x : List Ev) : Bool := !em || Cut.keeps (x.reverse.map Cut.sgE)
theorem cut_moves {c : Core Term} (ms : List (Move c)) {w} (r : run EE (World.start c) ms.reverse = some w) (o : uncut em w.ev.reverse = true) : Cut.CutL em ms := by
  rintro rfl; rw [uncut, reverse_reverse, Cut.sg_run ms r] at o; exact o
theorem door_moves : ∀ (ms : List (Move cV)) {w}, run EE (World.start cV) ms.reverse = some w → ∀ k st, .offer k st ∈ ms → dor lt P em k.1 = true
  | [], _, _ => fun _ _ => nofun
  | m :: ms, w, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    exact fun k st q => (mem_cons.1 q).elim (fun e => door_offer nb (run_inv ru) (e ▸ s)) (door_moves ms ru k st)
def okF (lt : Term → Term → Bool) (P : Par) (em : Bool) (i : Doc Term) : Prop :=
  (∀ u b st, i = .tup 3 [u, dBlk b, st] → srt lt P em b = true ∨ ∃ a, srt lt P em a = false ∧ b = junk :: a) ∧ ∀ k x st, i = .tup 4 [.cons (dPack k) x, st] → dor lt P em k = true
def KR2 (k k' : List Term) : Prop := (∀ a ∈ k, a ∈ k' ∨ Term.known k' a = true) ∧ ∀ a ∈ k', a ∈ k ∨ Term.known k a = true
theorem KR2.kn {k k'} (h : KR2 k k') : Term.known k' = Term.known k :=
  (KR.kn (k' := k ++ k') ⟨subset_append_right .., fun a m => (mem_append.1 m).elim (h.1 a) .inl⟩).symm.trans
    (KR.kn ⟨subset_append_left .., fun a m => (mem_append.1 m).elim .inl (h.2 a)⟩)
variable (em) in
inductive VT : List (Move cK) → List Ev → List (Doc Term) → List (Doc Term) → Prop
  | nil : VT [] [] [] []
  | cons {m e d d' ms x a b} : D2 (fG P two R lt) (fV P two em R lt) m.input e d d' (isJ (fV P two em R lt) m) → VT ms x a b → VT (m :: ms) (e :: x) (d :: a) (d' :: b)
theorem VT.get {ms : List (Move cK)} {x a b} (h : VT em ms x a b) : (x.length = ms.length ∧ a.length = ms.length ∧ b.length = ms.length) ∧ ∀ (j : Nat) m e d', ms.reverse[j]? = some m →
    x.reverse[j]? = some e → b.reverse[j]? = some d' → D2 (fG P two R lt) (fV P two em R lt) m.input e (a.reverse.getD j .nil) d' (isJ (fV P two em R lt) m) := by
  induction h with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ h => by cases h⟩
  | @cons m e d d' ms x a b p _ ih =>
    refine ⟨by simp [ih.1], fun j n y z s u v => ?_⟩
    simp only [reverse_cons, getD_eq_getElem?_getD, getElem?_append, length_reverse, ih.1] at s u v ih ⊢
    split at u
    · simp only [‹j < ms.length›, ite_true] at s v ⊢; exact ih.2 j n y z s u v
    · have q : j - ms.length = 0 := by simpa using (List.getElem?_eq_some_iff.1 u).1
      simp only [‹¬j < ms.length›, q, ite_false] at s u v ⊢; cases s; cases u; cases v; exact p
theorem snoc {c : Core Term} {E} {ms : List (Move c)} {w m v} (r : run E (World.start c) ms.reverse = some w) (s : step E w m = some v) :
    run E (World.start c) (m :: ms).reverse = some v := by rw [TwoOrders.run_snoc, r]; exact s
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt)
include t
theorem rises_srt : ∀ {k : Pack Term}, KSrt lt P k → (k.ids (symOps lt) P).Nodup → rises (symOps lt) (k.ids (symOps lt) P) = true
  | [], _, _ | [_], _, _ => rfl
  | a :: b :: k, s, n => by
    refine Bool.and_eq_true_iff.2 ⟨?_, rises_srt (k := b :: k) s.of_cons n.of_cons⟩
    have s := rel_of_pairwise_cons s (.head _); have n := rel_of_pairwise_cons n (.head _)
    rcases t.2.2 (a.1.m (symOps lt) P) (b.1.m (symOps lt) P) with e | e | e
    · exact absurd e n
    · exact e
    · cases u : lt (a.1.m (symOps lt) P) (b.1.m (symOps lt) P); simp [Doc.cmp, u, e] at s; exact u
omit t in
theorem rises_of : ∀ {l : List Term}, l.Pairwise (lt · · = true) → rises (symOps lt) l = true
  | [], _ | [_], _ => rfl
  | _ :: _ :: _, h => Bool.and_eq_true_iff.2 ⟨rel_of_pairwise_cons h (.head _), rises_of h.of_cons⟩
theorem pass_of {b : Blk Term} (s : BSrt lt P b) (d : ∀ k ∈ b, dor lt P em k = true) (n : (b.flatten.map (·.1.m (symOps lt) P)).Nodup) : srt lt P em b = true := by
  rw [map_flatten] at n; obtain ⟨n1, n2⟩ := pairwise_flatten.1 n
  refine Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun k m => rises_srt t ((dor_iff t).1 (d k m)).1 (n1 _ (mem_map_of_mem m)),
    rises_of (pairwise_filterMap.2 ((s.and (pairwise_map.1 n2)).imp fun {x y} ⟨h, g⟩ u mu v mv => ?a))⟩)), ?b⟩
  case a =>
    cases x; cases mu; cases y; cases mv; cases mu; cases mv
    refine (t.2.2 _ _).elim (absurd · (g _ (.head _) _ (.head _))) fun e => e.elim id fun e => Bool.of_not_eq_false fun z => ?_
    simp [kP, kS, Doc.bag, Doc.list, Doc.cmp, e, z, Ordering.then] at h
  case b => cases em; rfl; exact all_eq_true.2 fun k m => by simpa using ((dor_iff t).1 (d k m)).2 rfl
include hP hv hl
theorem ok_of {ms : List (Move cK)} {w : World cK} {m} (r : run EE (World.start cK) ms.reverse = some w) (dr : ∀ k, some k ∈ w.packs → dor lt P em k.pack.1 = true)
    (f : okF lt P em m.input) (k : Cut.CutL em (m :: ms)) : okM (fV P two em R lt) EE w m := by
  cases m with
  | forge => exact f.1 _ _ _ rfl
  | offer => exact f.2 _ _ _ rfl
  | agg _ _ op =>
    intro _ _ ks y u mk ne e0
    replace k : em = true → op = .cut → (y.1.1 : Pack Term) ≠ [] := fun q c n => by
      subst c; exact Cut.cut_ne (co := fun _ => .nil) (⟨fun a j p => by obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 p; exact Cut.provK (d := ()) (low := fun _ => 0) (ar := arch _ P _) a j q, fun e => by
      obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 e; exact (map_map ▸ Cut.aggK q (mergeSort_perm ..) :)⟩ : Cut.Law cK Cut.markK) r (k q) u e0 (congrArg (map Prod.fst) n)
    obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    refine (dor_iff t).2 ⟨ksrt_sort t _, fun q n0 => ?_⟩
    have n : z.1 = [] := ((sortOn_perm ..).symm.trans (.of_eq n0)).eq_nil
    clear n0 e0
    have d := fun y u => ((dor_iff t).1 (dr y (mk y u))).2 q
    match op, ks, ne, k, d, e with
    | .cut, _, _, k, _, _ => exact k q rfl (by rw [n]; exact mergeSort_nil)
    | .merge, [], ne, _, _, _ => exact ne rfl rfl
    | .merge, y :: _, _, _, d, e => cases (ite_some e).2; exact d y (.head _) (append_eq_nil_iff.1 n).1
    | .lift _, [y], _, _, d, e =>
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
      exact d y (.head _) (map_eq_nil_iff.1 n)
  | mine tip vs =>
    intro ks _ _ _ z u st e
    have r' : run EE (World.start cK) (.mine tip vs :: ms).reverse = some _ := snoc r st
    have n := (Safe.leds (N := .plain (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl) (by rw [hv]; rfl)) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (Subset.refl _)
      (run_inv r') z.1 (by rw [TwoOrders.addBlock_eq, e]; exact mem_append_right _ (.head _))).tN
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extend_inv e
    erw [map_append, map_map] at n; replace n := (nodup_append.1 n).2.1
    refine pass_of t (bsrt_sort t _) (fun k m => ?_) (by erw [map_map] at n; exact n)
    obtain ⟨_, m1, rfl⟩ := mem_map.1 (mem_mergeSort.1 m); obtain ⟨y, my, rfl⟩ := mem_map.1 m1; exact let ⟨_, _, e⟩ := LedgerRules.mapM_mem u y my; dr y (pack?_mem e)
  | _ => trivial
abbrev Rel (ms : List (Move cK)) (w : World cK) (w' : World cV) : Prop := ∃ X, w' = BlockCheck.put (fV P two em R lt) w X ∧ KR2 w.K X.1 ∧ VT em ms w.ev w.view X.2
theorem go {ms} {w : World cK} {X} (r : run EE (World.start cK) ms = some w) (k : KR2 w.K X.1) {m} (o : okM (fV P two em R lt) EE w m) : BlockCheck.Goal (fV P two em R lt) EE w X m :=
  have h := owes (accts := accts) (roles := roles) (R := R) hP hv hl t; BlockCheck.w_step (F' := fV P two em R lt) h.wd k.kn (h.at' _ _ r).1 (h.ag _ _ r) (jk hP) o
theorem next {ms : List (Move cK)} {w w' m} (r : run EE (World.start cK) ms.reverse = some w) (h : Rel ms w w') (o : okM (fV P two em R lt) EE w m) :
    OR (Rel (m :: ms)) (step EE w m) (step EE w' (dn m)) := by
  obtain ⟨X, rfl, k, v⟩ := h
  refine (go hP hv hl t r k o).imp fun _ _ s _ ⟨u, e, d, d', a, b, g, z⟩ => ?_
  obtain ⟨_, _, p, ⟨q, y⟩, _⟩ := step_said s
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt)
  have cl := (run_clean (n.duty (hGap_pub two R) (virtPub_empty hv) hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym _) hl))
    (ms := (m :: ms).reverse) (snoc r s) fun _ _ => trivial).K
  subst a b; injection p with _ p; injection q with q0 q; subst q0
  refine ⟨(add d' X.1, d' :: X.2), rfl, ?_, .cons g (p ▸ q ▸ v)⟩
  obtain ⟨i, e0, d0, g, s0, s1⟩ : ∃ i e d0, DE (fG P two R lt) (fS P two R lt) i e d0 d' ∧ d0.words ⊆ d.words ∧ ∀ x ∈ d.words, x ∈ d0.words ∨ x = .num 0 := by
    unfold D2 at g; split at g
    · obtain ⟨a, b, st, _, _, rfl, rfl⟩ := g
      refine ⟨_, .block 0 0 0 [] [] false false, _, .forgeNo a b st rfl, fun x => ?_, fun x => ?_⟩ <;> simp only [dBlk, dl, Doc.list, Doc.words, mem_append]
      · exact .imp_right (.imp_left (mem_append_right _))
      · rintro (c | c | c); exact .inl (.inl c); exact (mem_append.1 c).elim (fun c => .inr (junk_w c)) fun c => .inl (.inr (.inl c)); cases c
    · exact ⟨_, _, _, g, fun _ => id, fun _ => .inl⟩
  have mo : ∀ {d k x}, x ∈ k ∨ Term.known k x = true → x ∈ add d k ∨ Term.known (add d k) x = true := fun h =>
    h.imp (fun u => add_mem.2 (.inr u)) (mono_sym (accts := accts) (roles := roles) (lt := lt) _ _ _ fun _ u => add_mem.2 (.inr u))
  show KR2 (add d u.K) (add d' X.1); rw [z]
  exact ⟨fun x m => (add_mem.1 m).elim (fun m => (s1 x m).imp (fun m => add_mem.2 (.inl ((de_dq g).1 (fun _ => id) x m))) fun e => by rw [e]; rfl) fun m => mo (k.1 x m),
    fun x m => (add_mem.1 m).elim (fun m => .inr ((de_dq g).2 (n.cl _) (fun j p => n.mem _ j (add_mem.2 (.inl (s0 p))) (cl j (y (s0 p)))) x m)) fun m => mo (k.2 x m)⟩
omit hP hv hl t in
theorem put_door {ms} {w : World cK} {X} (r : run EE (World.start cV) ms = some (BlockCheck.put (fV P two em R lt) w X)) (k) (m : some k ∈ w.packs) : dor lt P em k.pack.1 = true :=
  doors nb (run_inv r) (mem_map_of_mem (f := Option.map (BlockCheck.reK _)) m)
theorem runs : ∀ ms : List (Move cK), (∀ m ∈ ms, okF lt P em m.input) → Cut.CutL em ms →
    OR (Rel ms) (run EE (World.start cK) ms.reverse) (run EE (World.start cV) (ms.map dn).reverse)
  | [], _, _ => .some ⟨([], []), rfl, ⟨nofun, nofun⟩, .nil⟩
  | m :: ms, o, ct => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    exact (runs ms (fun m q => o m (.tail _ q)) ct.tail).bind fun w _ r r' h => next hP hv hl t r h
      (ok_of hP hv hl t r (by obtain ⟨_, rfl, _⟩ := h; exact put_door r') (o m (.head _)) ct)
omit hP hv hl t
abbrev SP (P two R em accts roles) := Play (designU P two R em) accts roles
def Srt (lt : Term → Term → Bool) (P : Par) (em : Bool) (i : Doc Term) : Prop := (∀ r, i ≠ .cons (.n 3) r ∧ i ≠ .cons (.n 4) r) ∨
  (∃ u b st, i = .tup 3 [u, dBlk b, st] ∧ srt lt P em b = true) ∨ ∃ k x st, i = .tup 4 [.cons (dPack k) x, st] ∧ dor lt P em k = true
def TISort (lt : Term → Term → Bool) (P : Par) (em : Bool) (a s : Doc Term) : Prop := TI lt P a s ∧ Srt lt P em a ∨
  ∃ u b st, srt lt P em b = false ∧ a = .tup 3 [u, dBlk (junk :: b), st] ∧ s = .tup 3 [u, bS lt P b, st]
def TESort (lt : Term → Term → Bool) (P : Par) (em : Bool) (i : Doc Term) (e : Ev) (d s : Doc Term) : Prop := TE lt P i e d s ∧ Srt lt P em i ∨
  ∃ u b st, srt lt P em b = false ∧ i = .tup 3 [u, dBlk (junk :: b), st] ∧ d = .list [u, dBlk (junk :: b)] ∧ s = .list [u, bS lt P b]
structure Pair (u : KP P two R accts roles) (p : SP P two R em accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TISort u.lt P em a.input b.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TESort u.lt P em (Criterion.inp u k) e (Criterion.ent u k) d
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → (∃ n, TISort u.lt P em n.input m.input ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles u.lt) u.w n).isSome = (step (symEnv accts roles p.lt) p.w m).isSome) ∨
    (step (symEnv accts roles p.lt) p.w m).isSome = false ∧ ∃ k x st, m.input = .tup 4 [.cons (pS u.lt P k) x, st] ∧ dor u.lt P em k = false
  tx : ∀ v, txD p v = txD u v
variable (P two em R) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P two R em accts roles, uncut em p.x = true → ∃ u, Pair u p) ∧
  ∀ u : KP P two R accts roles, uncut em u.x = true → (∀ m ∈ u.ms, okF u.lt P em m.input) → ∃ p : SP P two R em accts roles, Pair u p
def up : Move cV → Move cK
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a (if srt lt P em b then b else junk :: b) d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem notT (m : Move cK) {k : Nat} (h : mtag m ≠ k) (r) : m.input ≠ .cons (.n k) r := fun e => h ((tag_eq m).symm.trans (by erw [e]; rfl))
theorem blk_inj {a b : Blk Term} (e : dBlk a = dBlk b) : a = b := (map_inj_right fun _ _ => (Laws.pack ..).1).1 (TwoOrders.list_inj (Doc.set.inj e))
theorem dn_up (m : Move cV) : dn (up m) = m ∧ ((∀ k st, m = .offer k st → dor lt P em k.1 = true) → okF lt P em (up m).input) := by
  cases m
  case forge _ b _ =>
    rw [up]; cases h : srt lt P em b
    · exact ⟨congrArg (Move.forge _ · _) (if_neg (by erw [srt_junk h]; exact nofun)), fun _ => ⟨fun _ _ _ e => .inr ⟨b, h, (blk_inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).2).1).symm⟩,
        fun _ _ _ e => absurd e (notT _ (k := 4) (by exact nofun) _)⟩⟩
    · exact ⟨congrArg (Move.forge _ · _) (if_pos h), fun _ => ⟨fun _ _ _ e => .inl (blk_inj (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).2).1 ▸ h),
        fun _ _ _ e => absurd e (notT _ (k := 4) (by exact nofun) _)⟩⟩
  case offer => exact ⟨rfl, fun d => ⟨fun _ _ _ e => absurd e (notT _ (k := 3) (by exact nofun) _), fun _ _ _ e => (Laws.pack ..).1 (Doc.cons.inj (Doc.cons.inj (Doc.cons.inj e).2).1).1 ▸ d _ _ rfl⟩⟩
  all_goals exact ⟨rfl, fun _ => ⟨fun _ _ _ e => absurd e (notT _ (k := 3) (by exact nofun) _), fun _ _ _ e => absurd e (notT _ (k := 4) (by exact nofun) _)⟩⟩
theorem ti2 (m : Move cK) (f : okF lt P em m.input) : TISort lt P em m.input (dn m).input ∧ (isJ (fV P two em R lt) m = false → Srt lt P em m.input) := by
  have s : ∀ st, docSteps (c := cV) st = docSteps (c := WireForms.alt _ (fS P two R lt)) st := fun _ => by krfl
  have a := ti m
  have n : mtag m ≠ 3 → mtag m ≠ 4 → Srt lt P em m.input := fun x y => .inl fun r => ⟨notT m x r, notT m y r⟩
  cases m
  case forge =>
    rcases f.1 _ _ _ rfl with h | ⟨b, h, rfl⟩ <;> simp only [BlockCheck.reM, Move.input, s, isJ]
    · erw [if_pos h]; exact ⟨.inl ⟨a, .inr (.inl ⟨_, _, _, rfl, h⟩)⟩, fun _ => .inr (.inl ⟨_, _, _, rfl, h⟩)⟩
    · rw [srt_junk h, steps_re (F := fG P two R lt) (F' := fS P two R lt)]; exact ⟨.inr ⟨_, b, _, h, rfl, rfl⟩, nofun⟩
  case offer =>
    refine ⟨.inl ⟨?_, .inr (.inr ⟨_, _, _, rfl, f.2 _ _ _ rfl⟩)⟩, fun _ => .inr (.inr ⟨_, _, _, rfl, f.2 _ _ _ rfl⟩)⟩; simp only [BlockCheck.reM, Move.input, s]; exact a
  all_goals (refine ⟨.inl ⟨?_, n nofun nofun⟩, fun _ => n nofun nofun⟩; simp only [BlockCheck.reM, Move.input, s]; exact a)
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two em R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (WireForms.alt _ (fG P two R lt)))) (w : World (WireForms.alt _ (fG P two R lt))) X r r',
      (∀ m ∈ ms, okF lt P em m.input) → KR2 w.K X.1 → VT em ms.reverse w.ev w.view X.2 →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (BlockCheck.reM (fV P two em R lt)), BlockCheck.put (fV P two em R lt) w X, r'⟩ := fun {lt} t ms w X r r' g k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)), BlockCheck.fair_put (w := w)⟩, ⟨length_map _, v.get.1.2.2.trans length_reverse⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ x)).symm.trans y) : BlockCheck.reM (F := fG P two R lt) (fV P two em R lt) a = b) ▸ (ti2 a (g a (mem_of_getElem? x))).1,
      fun j e d x y => by
        have l : j < ms.length := by have := (List.getElem?_eq_some_iff.1 x).1; rw [lens.1] at this; exact this
        have z := List.getElem?_eq_getElem l; generalize ms[j] = m at z
        have := v.get.2 j m e d (by rw [reverse_reverse]; exact z) x y
        rw [inp_at (p := ⟨lt, t, ms, w, r⟩) z]
        change TESort _ _ em m.input e (w.view.reverse.getD j .nil) d
        unfold D2 at this; split at this; exact .inr this
        refine .inl ⟨?_, (ti2 m (g m (mem_of_getElem? z))).2 (Bool.not_eq_true _ ▸ ‹_›)⟩
        generalize m.input = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (rj _ (fV P two em R lt))) f => by
        refine (Classical.em (∀ k st, m = .offer k st → dor lt P em k.1 = true)).imp (fun d => ?_) fun d => by
          simp only [Classical.not_forall] at d; obtain ⟨k, st, rfl, d⟩ := d
          exact ⟨Bool.of_not_eq_true fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q; d (door_offer nb (run_inv r') q), k.1, _, _, rfl, Bool.of_not_eq_true d⟩
        obtain ⟨e, o⟩ := dn_up m; replace o := o d; clear d; generalize up m = n at e o; subst e
        have a : (step (symEnv accts roles lt) (BlockCheck.put (fV P two em R lt) w X) (BlockCheck.reM _ n)).isSome = (step (symEnv accts roles lt) w n).isSome := by
          cases n
          case mine => exact BlockCheck.w_adm
          case forge => exact (go hP hv hl t r k (m := .forge ..) (o.1 _ _ _ rfl)).isSome
          case agg => exact BlockCheck.w_admA
          case offer => exact (go hP hv hl t r k (m := .offer ..) (o.2 _ _ _ rfl)).isSome
          all_goals exact (go hP hv hl t r k (by trivial)).isSome
        refine ⟨n, (ti2 n o).1, Eq.trans ?_ f, a.symm⟩
        change n.formed _ w = Move.formed (c := rj _ (fV P two em R lt)) _ (BlockCheck.put _ w X) (BlockCheck.reM _ n)
        cases n <;> first | exact a.symm | rfl | (simp only [BlockCheck.reM, Move.formed, BlockCheck.put_len]; try rfl), fun v => by
        unfold txD; erw [BlockCheck.put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o g => ?_⟩ <;> have r0 := r <;> rw [← reverse_reverse ms] at r0
  · have e : (ms.map up).map (BlockCheck.reM (fV P two em R lt)) = ms := map_map.trans ((map_congr_left fun m _ => (dn_up m).1).trans (map_id' _))
    have g : ∀ m ∈ ms.map (up (lt := lt)), okF lt P em m.input := forall_mem_map.2 fun y u =>
      (dn_up y).2 fun k st e => door_moves _ r0 k st (mem_reverse.2 (e ▸ u))
    have := runs (accts := accts) (roles := roles) hP hv hl t (ms.map up).reverse (fun m q => g m (mem_reverse.1 q))
      (map_reverse ▸ (cut_moves _ r0 o).map (f := up (lt := lt)) fun m => by cases m <;> rfl :)
    clear r0; generalize ms.map up = ns at e g this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r g k v⟩
  · obtain ⟨_, r', X, rfl, k, v⟩ := (runs hP hv hl t ms.reverse (fun m q => g m (mem_reverse.1 q)) (cut_moves _ r0 o)).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' g k v⟩
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
