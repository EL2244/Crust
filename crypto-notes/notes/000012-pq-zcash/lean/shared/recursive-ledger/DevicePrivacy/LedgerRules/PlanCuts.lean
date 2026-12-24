import LedgerRules.PaymentCuts
import DevicePrivacy.LedgerRules.TwoOrderRuns
import LedgerRules.SafeTry
import LedgerRules.CoreGame
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! A cut that keeps a plan leaves a pack that is not empty. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Cut
open List LedgerRules.Criterion
variable {c : Core Term} {E : Env Term} {w v : World c}
def sgM : Move c → Sg
  | .prove r .. => .prv r | .agg _ _ op a => .agg op a | .offer .. | .serve .. => .own | .plan _ _ _ _ tape => if tape = 0 then .oth else .tape | _ => .oth
theorem sg_req (e : Ev) : sgE e.req = sgE e := by cases e <;> first | rfl | (rename_i h; cases h <;> rfl)
theorem sg_run : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → w.ev.map sgE = ms.map sgM
  | [], _, r => by cases r; rfl
  | m :: ms, w, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := TwoOrders.step_said s
    rw [a, map_cons, map_cons, sg_run ms ru, ← sg_req]; generalize e.req = e at t
    cases m <;> first | (cases t; rfl) | (obtain ⟨_, rfl⟩ := t; rfl) | (obtain ⟨_, _, _, _, rfl⟩ := t; rfl) | (obtain ⟨_, _, _, _, _, rfl⟩ := t; rfl)
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
-- the pack, if any, that a step from w to v adds
def IsNew (w v : World c) : Sg → Prop
  | .prv r => ∃ z, v.packs = w.packs ++ [z] ∧ ∀ k, z = some k → k.plan = some r
  | .agg op a => ∃ z, v.packs = w.packs ++ [z] ∧ ∀ k, z = some k → ∃ ks ch co st, a.mapM w.pack? = some ks ∧ c.agg ch op (ks.map (·.pack)) co = some (k.pack, st)
  | .own => ∃ z, v.packs = w.packs ++ [z] | _ => v.packs = w.packs
theorem step_new {m} (h : step E w m = some v) : IsNew w v (sgM m) := by
  have bl : ∀ {tip b tab held vs hon}, (addBlock E w tip b tab held vs hon).packs = w.packs := by
    intros; rw [TwoOrders.addBlock_eq]; cases TwoOrders.btry E w _ _ _ _ _ _ <;> rfl
  have fd : ∀ {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) (u : World c),
      (a.foldl (fun u x => u.name (f x) (g x) (k x)) u).packs = u.packs := fun f g k a => by
    induction a with | nil => exact fun _ => rfl | cons _ _ i => exact fun _ => i _
  cases m with
  | plan | join =>
    have : v.packs = w.packs := by
      steps h <;> cases h <;> try rfl
      all_goals
        generalize hw : List.foldl _ _ _ = w1
        exact (show w1.packs = w.packs from hw ▸ fd ..)
    first | exact this | (rw [sgM]; split <;> exact this)
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
    cases h; refine ⟨_, rfl, fun k hr => ?_⟩
    replace hr := Option.map_eq_some_iff.1 hr; obtain ⟨_, hr, rfl⟩ := hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, q, hr⟩ := bind_some hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; rfl
  | agg _ _ op =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h
    refine ⟨_, rfl, fun k hr => ?_⟩
    obtain ⟨ks, u, hr⟩ := bind_some hr
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; exact ⟨ks, _, _, _, u, gg⟩)
  | serve => obtain ⟨⟨_, q⟩, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; exact ⟨_, rfl⟩
  | offer => steps h; cases h; exact ⟨_, rfl⟩
  | mine | forge => steps h <;> cases h <;> first | rfl | exact bl
  | deliver _ n => steps h; cases h; obtain ⟨_, e⟩ := TwoOrders.chg_eq w [sv n]; rw [e]; rfl
  | _ => steps h <;> cases h <;> rfl
def AggL {α} (op : AggOp) (ks : List (List α)) (k : List α) : Prop := match op, ks with
  | .cut, a :: r => ∀ b, b ∈ k ↔ b ∈ a ∧ b ∉ r.flatten | _, l => ∀ b, b ∈ k ↔ b ∈ l.flatten
/-- what is used of the core -/
structure Law (c : Core Term) (mark : c.Tx → Term) : Prop where
  prove : ∀ {ks d ch q co y ps od pl ks' d' ch' ss hs f dp co' z}, c.part ks d ch q co = some y → c.join y.1 ps od = some pl →
    c.prove ks' d' ch' pl ss hs f dp co' = some z → ∃ b, c.packTxs z.1 = [b] ∧ mark b = co 0
  agg : ∀ {ch op ks co z}, c.agg ch op ks co = some z → AggL op (ks.map c.packTxs) (c.packTxs z.1)
def Is (w : World c) (r : Nat) (b : c.Tx) : Prop := ∃ k, some k ∈ w.packs ∧ k.plan = some r ∧ c.packTxs k.pack = [b]
def Fit (w : World c) (x : Row) (l : List c.Tx) : Prop := (∀ r ∈ x.1, ∃ b ∈ l, Is w r b) ∧ ∀ U, x.2 = some U → ∀ b ∈ l, ∃ r ∈ U, Is w r b
theorem Fit.ups {xs} {ls : List (List c.Tx)} (h : TwoOrders.F2 (Fit w) xs ls) : (∀ r ∈ xs.flatMap (·.1), ∃ b ∈ ls.flatten, Is w r b) ∧
    ∀ U, ups xs = some U → ∀ b ∈ ls.flatten, ∃ r ∈ U, Is w r b := by
  induction h with
  | nil => exact ⟨nofun, fun _ _ => nofun⟩
  | cons a _ i =>
    refine ⟨fun r m => (mem_append.1 m).elim (fun m => (a.1 r m).imp fun _ q => ⟨mem_append_left _ q.1, q.2⟩) fun m => (i.1 r m).imp fun _ q => ⟨mem_append_right _ q.1, q.2⟩, fun U e b m => ?_⟩
    replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; rw [mapM_cons] at e
    obtain ⟨_, p, e⟩ := bind_some e; obtain ⟨_, q, e⟩ := bind_some e; cases e
    exact (mem_append.1 m).elim (fun m => (a.2 _ p b m).imp fun _ q => ⟨mem_append_left _ q.1, q.2⟩)
      fun m => (i.2 _ (congrArg (Option.map flatten) q) b m).imp fun _ q => ⟨mem_append_right _ q.1, q.2⟩
theorem Fit.row (u : ∀ r r' b, Is w r b → Is w r' b → r = r') {op xs ls k} (h : TwoOrders.F2 (Fit w) xs ls) (g : AggL op ls k) : Fit w (row op xs) k := by
  have n : (∀ b, b ∈ k ↔ b ∈ ls.flatten) → Fit w (xs.flatMap (·.1), Cut.ups xs) k := fun g =>
    ⟨fun r m => ((Fit.ups h).1 r m).imp fun b q => ⟨(g b).2 q.1, q.2⟩, fun U e b m => (Fit.ups h).2 U e b ((g b).1 m)⟩
  cases op with
  | cut => cases h with
    | nil => exact n g
    | cons a t =>
      refine ⟨fun r m => ?_, fun U e b m => a.2 U e b ((g b).1 m).1⟩
      obtain ⟨U, e, m⟩ := mem_flatMap.1 m; obtain ⟨m, q⟩ := mem_filter.1 m; obtain ⟨b, x, y⟩ := a.1 r m
      refine ⟨b, (g b).2 ⟨x, fun z => ?_⟩, y⟩
      obtain ⟨r', s, y'⟩ := (Fit.ups t).2 U (Option.mem_toList.1 e) b z
      rw [u _ _ _ y y', contains_iff_mem.2 s] at q; cases q
  | _ => exact n g
variable {mark} (L : Law c mark) {accts roles lt}
include L
theorem is_mark {G} (i : Inv E w G) {k r} (m : some k ∈ w.packs) (h : k.plan = some r) : ∃ y ∈ G.B, y.r = r ∧ ∃ b, c.packTxs k.pack = [b] ∧ mark b = y.co E 0 := by
  obtain ⟨x, _, _, _, _, _, _, _, _, hx, tx, _, _, _, pv, _⟩ := (i.pack k m).made r h
  obtain ⟨y, my, e, p⟩ := i.plan r x hx; obtain ⟨_, tx⟩ := Option.isSome_iff_exists.1 tx
  obtain ⟨_, _, _, j, _⟩ := p.join (p.press _ tx).1; obtain ⟨_, _, _, _, _, pt⟩ := (i.born y my).made
  exact ⟨y, my, e, L.prove pt j pv⟩
theorem is_inj {ms : List (Move c)} (r : run (symEnv accts roles lt) (World.start c) ms.reverse = some w) (n : .tape ∉ ms.map sgM) : ∀ a a' b, Is w a b → Is w a' b → a = a' := by
  rintro _ _ b ⟨k, m, h, e⟩ ⟨k', m', h', e'⟩
  have i := run_inv r
  have t : taped w = false := any_eq_false.2 fun e m q => n (sg_run ms r ▸ mem_map.2 ⟨e, m, by
    cases e <;> first | (cases q; done) | exact if_neg (by simpa using q)⟩)
  obtain ⟨y, u, rfl, _, p, q⟩ := is_mark L i m h; obtain ⟨y', u', rfl, _, p', q'⟩ := is_mark L i m' h'
  cases e.symm.trans p; cases e'.symm.trans p'
  rw [i.co t y u] at q; rw [i.co t y' u'] at q'; have z : 3 * y.t = 3 * y'.t := (Term.coin.inj (q.symm.trans q')).1
  obtain ⟨j, lj, rfl⟩ := getElem_of_mem u; obtain ⟨k, lk, rfl⟩ := getElem_of_mem u'
  have := pairwise_iff_getElem.1 i.rise
  rcases Nat.lt_trichotomy j k with l | rfl | l
  · have := this j k lj lk l; omega
  · rfl
  · have := this k j lk lj l; omega
omit L in
theorem args_fit {T : List Row} (f : ∀ j k, w.pack? j = some k → Fit w (T.getD j ([], none)) (c.packTxs k.pack)) : ∀ {a : List Nat} {ks}, a.mapM w.pack? = some ks →
    TwoOrders.F2 (Fit w) (a.map (T.getD · ([], none))) ((ks.map (·.pack)).map c.packTxs)
  | [], _, e => by cases e; exact .nil
  | _ :: _, _, e => by rw [mapM_cons] at e; obtain ⟨_, p, e⟩ := bind_some e; obtain ⟨_, q, e⟩ := bind_some e; cases e; exact .cons (f _ _ p) (args_fit f q)
theorem fits : ∀ (ms : List (Move c)) {w}, run (symEnv accts roles lt) (World.start c) ms.reverse = some w → .tape ∉ ms.map sgM →
    (rows (ms.map sgM)).length = w.packs.length ∧ ∀ j k, w.pack? j = some k → Fit w ((rows (ms.map sgM)).getD j ([], none)) (c.packTxs k.pack)
  | [], _, r, _ => by cases r; exact ⟨rfl, nofun⟩
  | m :: ms, v, r0, n => by
    have r := r0; rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    have n' := fun q => n (mem_cons_of_mem _ q); obtain ⟨l, f⟩ := fits ms ru n'
    have le := (step_ok (run_inv ru) s).le
    have mo : ∀ {x t}, Fit w x t → Fit v x t := fun h => have q : ∀ {r b}, Is w r b → Is v r b := fun ⟨k, a, b⟩ => ⟨k, le.packs.subset a, b⟩
      ⟨fun r m => (h.1 r m).imp fun _ z => ⟨z.1, q z.2⟩, fun U e b m => (h.2 U e b m).imp fun _ z => ⟨z.1, q z.2⟩⟩
    have ad : ∀ {z x}, v.packs = w.packs ++ [z] → (∀ k, z = some k → Fit v x (c.packTxs k.pack)) → (rows (ms.map sgM) ++ [x]).length = v.packs.length ∧
        ∀ j k, v.pack? j = some k → Fit v ((rows (ms.map sgM) ++ [x]).getD j ([], none)) (c.packTxs k.pack) := fun p g => ⟨by simp [p, l], fun j k e => by
      rw [getD_eq_getElem?_getD]
      by_cases q : j < w.packs.length
      · rw [getElem?_append_left (l ▸ q), ← getD_eq_getElem?_getD]; exact mo (f j k (le.pack? q ▸ e))
      · obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 e; rw [p, getElem?_append_right (by omega)] at a
        have := (List.getElem?_eq_some_iff.1 a).1; cases mem_singleton.1 (mem_of_getElem? a)
        rw [getElem?_append_right (by omega), show j - (rows (ms.map sgM)).length = 0 by simp at this; omega]; exact g k b⟩
    have nw := step_new s; rw [map_cons]; generalize sgM m = x at nw
    cases x with
    | prv r =>
      obtain ⟨_, p, g⟩ := nw; refine ad p ?_; rintro k rfl
      have mk : some k ∈ v.packs := p ▸ mem_append_right _ (.head _)
      obtain ⟨_, _, _, b, e, _⟩ := is_mark L (run_inv r0) mk (g k rfl); have y : Is v r b := ⟨k, mk, g k rfl, e⟩
      rw [e]; exact ⟨forall_mem_singleton.2 ⟨b, .head _, y⟩, fun _ q => by cases q; exact forall_mem_singleton.2 ⟨r, .head _, y⟩⟩
    | agg => obtain ⟨_, p, g⟩ := nw; exact ad p fun k e => let ⟨_, _, _, _, u, a⟩ := g k e; mo (Fit.row (is_inj L ru n') (args_fit f u) (L.agg a))
    | own => obtain ⟨_, p⟩ := nw; exact ad p fun _ _ => ⟨nofun, nofun⟩
    | _ => exact ⟨l.trans (congrArg length nw).symm, fun j k e => mo (f j k (by rw [← e, World.pack?, World.pack?, show v.packs = w.packs from nw]))⟩
theorem cut_ne {ms : List (Move c)} (r : run (symEnv accts roles lt) (World.start c) ms.reverse = some w) {a ks ch co z} (k : keeps (.agg .cut a :: ms.map sgM) = true)
    (u : a.mapM w.pack? = some ks) (e : c.agg ch .cut (ks.map (·.pack)) co = some z) : c.packTxs z.1 ≠ [] := fun q => by
  simp only [keeps, Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not, bne_iff_ne] at k
  obtain ⟨x, m⟩ := exists_mem_of_ne_nil _ k.1.2
  obtain ⟨_, y, _⟩ := (Fit.row (is_inj L r k.1.1) (args_fit (fits L ms r k.1.1).2 u) (L.agg e)).1 x m
  rw [q] at y; cases y
omit L
/-- newest move first -/
def CutL (em : Bool) (ms : List (Move c)) : Prop := em = true → keeps (ms.map sgM) = true
theorem CutL.tail {em m} {ms : List (Move c)} (h : CutL em (m :: ms)) : CutL em ms := fun q => (Bool.and_eq_true_iff.1 (h q)).2
theorem CutL.map {em c'} {ms : List (Move c)} {f : Move c → Move c'} (h : CutL em ms) (e : ∀ m, sgM (f m) = sgM m) : CutL em (ms.map f) := fun q => by
  rw [map_map, show sgM ∘ f = sgM from funext e]; exact h q
open LedgerRules.ChainCircuits
def markK (b : Body Term) : Term := match b.cmF with | .h _ (.cons (.h _ (.cons (.h _ (.cons (.h _ (.cons _ (.cons z _))) _)) _)) _) => z | z => z
variable {P : Par} {Hs : Hist}
theorem aggK {X} {a : Arch Term X} {op ks z k} (e : ChainCircuits.agg (symOps lt) P a op ks = some z) (p : k ~ z.1) : AggL op (ks.map (·.map (·.1))) (k.map (·.1)) := by
  unfold ChainCircuits.agg at e; split at e
  · split at e <;> cases e; exact fun b => by rw [(p.map _).mem_iff, map_flatten]
  · cases e; intro b; rw [(p.map _).mem_iff, ← map_flatten]; simp only [mem_map, mem_filter, Bool.not_eq_true', any_eq_false, beq_iff_eq]
    exact ⟨fun ⟨y, ⟨m, q⟩, e⟩ => ⟨⟨y, m, e⟩, fun ⟨x, u, v⟩ => q x u (v.trans e.symm)⟩, fun ⟨⟨y, m, e⟩, q⟩ => ⟨y, ⟨m, fun x u v => q ⟨x, u, v.trans e⟩⟩, e⟩⟩
  · obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; cases e; intro b; rw [(p.map _).mem_iff]; simp
  · cases e
theorem last_fee {co rho x1 fee} : ∀ (ls : List (List (Act Term × Term × HX Term))) j s ow, ls ≠ [] → (mkCells P co rho x1 fee j s ow ls).getLast?.bind (·.fee) = fee
  | [], _, _, _, h => absurd rfl h
  | [_], _, _, _, _ => rfl
  | _ :: a :: l, _, _, _, _ => by rw [mkCells]; exact (congrArg (Option.bind · _) getLast?_cons_cons).trans (last_fee (a :: l) _ _ _ nofun)
theorem provK {low ar ks d ch q co y ps od pl X} {A : Arch Term X} {nk sg f n z} (a0 : (coreAt (symOps lt) P Hs low ar).part ks d ch q co = some y)
    (j0 : (coreAt (symOps lt) P Hs low ar).join y.1 ps od = some pl) (p : ChainCircuits.prove (symOps lt) P Hs A nk pl sg f n = some z) : ∃ b, z.1.map (·.1) = [b] ∧ markK b = co 0 := by
  obtain ⟨p0, a, rfl⟩ := Option.map_eq_some_iff.1 a0; clear a0; replace a := Option.bind_eq_some_iff.1 a; obtain ⟨d, a, c0⟩ := a
  obtain ⟨p1, j, rfl⟩ := Option.map_eq_some_iff.1 (ite_some j0).2; clear j0
  obtain ⟨_, _, p⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨_, _, p⟩ := bind_some p; obtain ⟨_, _, p⟩ := bind_some p; obtain ⟨_, _, p⟩ := bind_some p; cases p
  refine ⟨_, rfl, ?_⟩
  obtain ⟨_, _, c0⟩ := bind_some c0; obtain ⟨_, _, c0⟩ := bind_some c0; cases c0
  obtain ⟨_, _, j⟩ := bind_some j; obtain ⟨_, g, j⟩ := bind_some j; cases j
  simp only [markK, Plan.body, Plan.shut, SReq.chg, SReq.fee]
  rw [last_fee _ _ _ _ fun q => by rw [q] at g; cases g]
  replace a := bind_some a; obtain ⟨_, _, a⟩ := a; dsimp only at a
  (repeat' split at a) <;> replace a := bind_some a <;> obtain ⟨_, _, a⟩ := a <;> cases a <;> rfl
theorem lawK {low ar} : Law (coreAt (symOps lt) P Hs low ar) markK :=
  ⟨fun a j p => by obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 p; exact provK a j q, fun e => by obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 e; exact aggK q (mergeSort_perm ..)⟩
end DevicePrivacy.LedgerRules.Cut
