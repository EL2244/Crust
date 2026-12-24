import LedgerRules.SortTxidBlocks
import LedgerRules.RecursiveGames
import LedgerRules.SimulationPackMoves
import LedgerRules.NamedPlans
import LedgerRules.RefeeGame
import LedgerRules.SafeTry
import LedgerRules.LiveBorn
import LedgerRules.LiveChains
import LedgerRules.LiveLaw
/-! The ledger's blocks, credits and mail follow the machine's (SimL); names are words (WM). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
structure Dials (g : CoreLeakView.Dial) (lt : Term → Term → Bool) (P : Par) (two : Bool) (Kc : Nat) : Prop where
  ep : g.E = P.E ∧ g.lag = P.lag ∧ g.L = P.L ∧ g.two = two ∧ g.K = Kc
  cap : g.room = P.room ∧ g.len = 2 ^ P.dH ∧ g.MAX = P.MAX.toNat ∧ g.maxN = P.maxN ∧ g.pend = P.pend ∧ g.one = P.one
  lag : two = true → P.lag = 0
  ord : StrictTotal lt
  win : P.win.toNat < 2 ^ 63
  life : 2 ^ 24 ≤ life (cD lt P two Kc)
theorem Dials.young {g lt P two Kc mde} (d : Dials g lt P two Kc) {w : World (cD lt P two Kc)} (f : fair mde w = true) :
    ∀ n ∈ w.nodes, nextEpoch (cD lt P two Kc) n + 1 < (cD lt P two Kc).maxEpoch := fun n m =>
  Nat.add_lt_of_lt_sub (Nat.div_lt_of_lt_mul (Nat.max_eq_left d.life ▸ (fair_fair0 f).2 n m :))
/-- index and change note of each form of a pack's names -/
def hds : List AllowedLeakage.Nm → List (Nat × AllowedLeakage.Nm)
  | [] => []
  | x :: r => match x with | .fresh e => (e, r.headD default) :: hds r | _ => hds r
def exact (a b : List (List AllowedLeakage.Nm)) : Bool := a.length = b.length && (a.zip b).all fun x => (hds x.1).isPerm (hds x.2)
/-- twins are exact: blocks on parents of one class that carry the same plans at the same fees carry them in the same
    packs at the same indices (empty siblings and repeats of a block pass) -/
def noTwin (s : CoreLeakView.S) : Bool := s.t.nodes.tail.Pairwise fun a b => a.sig.1 = b.sig.1 →
  sameSet (a.fs.map fun f => .cm f.chg.id) (b.fs.map fun f => .cm f.chg.id) = true → exact a.sig.2.2 b.sig.2.2 = true
def nmL (l : List (Form × Nat)) : List AllowedLeakage.Nm := (l.map (·.1)).flatMap fun f => .fresh f.e :: tags f
abbrev kB (lt : Term → Term → Bool) (P : Par) (a : Body Term) : Doc Term := .cons (.w (a.m (symOps lt) P)) (dBody a)
abbrev leB (P : Par) (lt : Term → Term → Bool) (a b : Body Term) : Prop := (Doc.cmp lt (kB lt P a) (kB lt P b) != .gt) = true
abbrev bodies (ch : List (Blk Term)) : List (List (Body Term)) := ch.map fun b => b.flatten.map (·.1)
abbrev rts (lt : Term → Term → Bool) (P : Par) (ch : List (Blk Term)) : List Term := ch.map fun b => root (symOps lt) DomainTagNumber.nd P.dI b.leaves
variable (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) (s : CoreLeakView.S)
/-- ledger node k stands for the newest block of the chain -/
def BlkM (k : AllowedLeakage.Node) : List (Blk Term) → Prop
  | [] => k.fs = []
  | b :: r => k.ep = r.length / P.E ∧ (∃ ls, BG (PM w s) ls b ∧ k.fs = ls.flatten.map (·.1)) ∧
      (∃ ls, BG (PM w s) ls b ∧ k.fs = ls.flatten.map (·.1) ∧ k.sig.2.2 = (ls.map nmL).filter (· != [])) ∧
      (∀ p ∈ b, (p.map (·.1)).Pairwise (leB P lt)) ∧ Criterion.BSrt lt P b
/-- classes of blocks are classes of chains of bodies -/
structure Tw : Prop where
  par : ∀ a < w.nodes.length, ∀ p, (s.t.node a).path[1]? = some p → (s.t.node a).sig.1 = CoreLeakView.cls s p
  view : ∀ (a b : Nat) n m, w.nodes[a]? = some n → w.nodes[b]? = some m → CoreLeakView.cls s a = CoreLeakView.cls s b → bodies n.chain = bodies m.chain
  back : ∀ (a b : Nat) n m, w.nodes[a]? = some n → w.nodes[b]? = some m → rts lt P n.chain = rts lt P m.chain → CoreLeakView.cls s a = CoreLeakView.cls s b
/-- a form's index is not above its anchor's, and the anchor names its class -/
abbrev Ix (y : Form × Nat) : Prop := y.1.e ≤ g.x (CoreLeakView.ht s y.2) ∧ CoreLeakView.cls s y.2 = y.2
structure SimL : Prop where
  blk : ∀ a n, w.nodes[a]? = some n → BlkM w s (s.t.node a) n.chain
  cr : (∀ y ∈ s.t.credits, ∃ n m, NM w s n m ∧ n.id = y.2.1 ∧ (y.1, m, y.2.2) ∈ w.credits) ∧
    ∀ z ∈ w.credits, ∃ n, NM w s n z.2.1 ∧ (z.1, n.id, z.2.2) ∈ s.t.credits
  bx : (∀ y ∈ s.t.inbox, ∃ m, NM w s y.2.1 m ∧ (y.1, m, y.2.2) ∈ w.inbox) ∧
    ∀ z ∈ w.inbox, ∃ n, NM w s n z.2.1 ∧ (z.1, n, z.2.2) ∈ s.t.inbox
  tw : Tw w s
  idx : ∀ u, (s.t.pack u).2 = 0 → ∀ y ∈ CoreLeakView.ents s u, Ix g s y
variable (accts roles) in
/-- what holds before a move -/
structure Cv (τ : List Nat) (G : Ghost (cD lt P two Kc)) : Prop where
  d : DialOk g P
  dl : Dials g lt P two Kc
  inv : Inv EE w G
  sim : Sim EE g w s τ
  uq : Uq EE w s
  tape : ∀ e ∈ w.ev, e.tape = 0
  ep : ∀ n ∈ w.nodes, nextEpoch (cD lt P two Kc) n + 1 < (cD lt P two Kc).maxEpoch
  xp : ∀ a ∈ s.aux, a.xp < 2 ^ 62
  l : SimL g w s
  got : w.got = []
/-- the ledger's verdict on e is the recursive design's -/
def Vd (e : Ev) : Prop := ∀ c, okOf e = some c → (CoreLeakView.lowerEv g s e).ok.head? = some (some c)
/-- what each move must give -/
def Out (τ : List Nat) (m : Move (cD lt P two Kc)) (v : World (cD lt P two Kc)) : Prop := ∃ e, v.ev = e :: w.ev ∧ Vd g s e ∧
  (noTwin (CoreLeakView.lowerEv g s e) = true →
    Obey g w s v (CoreLeakView.lowerEv g s e) m ∧ ∀ τ', Ext w s τ v (CoreLeakView.lowerEv g s e) τ' → SimL g v (CoreLeakView.lowerEv g s e))
def nm0 (e : Nat) (a : AllowedLeakage.Act) : AllowedLeakage.Nm := if a.spend then .nf a.n.key (2 * a.n.cls) 0 e else .cm a.n.id
def nm1 (e : Nat) (a : AllowedLeakage.Act) : AllowedLeakage.Nm := if a.spend then .nf a.n.key (2 * a.n.cls) 0 (e + 1) else .pad a.n.id
abbrev mkA (lt : Term → Term → Bool) (P : Par) (a : Acct) (m : Note Term) : Term := (pak (symOps lt) box (.seed a.1) a.2).mkk (symOps lt) P m
/-- a name and its word -/
inductive WM : AllowedLeakage.Nm → Term → Prop
  | cm {n m} : NM w s n m → WM (.cm n.id) (m.cm oo)
  | pad {n m} : NM w s n m → n.cls % 4 = 1 → WM (.pad n.id) m.psi
  | nf {n m a e} : NM w s n m → n.key = some a → e < 2 ^ 64 → WM (.nf n.key (2 * n.cls) 0 e) (nfOf P (val oo) (mkA lt P a m) (uu e))
/-- an action by name and as the wallet holds it -/
def IM (au : Term) (a : AllowedLeakage.Act) (y : Item Term) : Prop := a.spend = y.1.sp ∧ NM w s a.n y.1.nt ∧
  if a.spend then ∃ k, a.n.key = some k ∧ y.key oo P au = mkA lt P k y.1.nt else a.n.cls % 4 = 1
/-- actions in wire order -/
def wireQ (q : AllowedLeakage.Plan) : List AllowedLeakage.Act := q.ord.filterMap (q.acts[·]?)
/-- blocks, oldest first -/
def blks (n : LedgerRules.Node (cD lt P two Kc)) : List (Blk Term) := n.chain.reverse
/-- form f names body b -/
structure BodyM (f : Form) (b : Body Term) : Prop where
  num : b.x.toNat = f.e ∧ b.fee.toNat = f.fee ∧ f.e + 1 < 2 ^ 64
  chg : ∃ m, NM w s f.chg m ∧ b.cmF = m.cm oo
  perm : (wireQ f.p).Perm f.p.acts
  pairs : All2 (fun a (y : Term × Term) => WM w s (nm0 f.e a) y.1 ∧ WM w s (nm1 f.e a) y.2) (wireQ f.p) b.pairs
variable {g w s} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)} {v : World (cD lt P two Kc)} {s' : CoreLeakView.S}

theorem pair_0 (a : AllowedLeakage.Act) (e) : ((pair onCore a e).flatMap fun d => d.words.map (·.2)) = [nm0 e a, nm1 e a] := by
  have : nfc onCore a.n = 2 * a.n.cls := by unfold nfc; split <;> rfl
  unfold pair nm0 nm1; rw [this]; split <;> rfl
theorem words_eq (f : Form) : CoreLeakView.words f = f.p.acts.map fun a => (f.e, nm0 f.e a, nm1 f.e a) := by
  simp only [CoreLeakView.words, pair_0]; rfl
theorem tags_eq (f : Form) : tags f = .cm f.chg.id :: f.p.acts.flatMap fun a => [nm0 f.e a, nm1 f.e a] := by
  simp only [tags, pair_0]
theorem nodup_iff {α} [BEq α] [LawfulBEq α] {l : List α} : AllowedLeakage.nodup l = true ↔ l.Nodup := by
  have : ∀ n (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length ↔ l.Nodup) := by
    intro n; induction n with
    | zero => intro l h; cases l; simp; cases h
    | succ n ih =>
      intro l h
      cases l with
      | nil => simp
      | cons a r =>
        have f := List.length_filter_le (fun b => !b == a) r
        obtain ⟨p, q⟩ := ih (r.filter fun b => !b == a) (by simp at h; omega)
        rw [List.eraseDups_cons, List.length_cons, List.length_cons, List.nodup_cons]
        refine ⟨by omega, fun e => ?_, fun e => ?_⟩
        · have u := List.length_filter_eq_length_iff.1 (Nat.le_antisymm f (by omega))
          rw [List.filter_eq_self.2 u] at q e
          exact ⟨fun m => by simpa using u a m, q.1 (by omega)⟩
        · rw [List.filter_eq_self.2 fun b m => by simpa using fun k : b = a => e.1 (k ▸ m)] at q ⊢
          rw [q.2 e.2]
  exact decide_eq_true_iff.trans (this _ l (Nat.le_refl _)).2
theorem PM.mono (x : Ext w s τ v s' τ') {l k} (h : PM w s l k) : PM v s' l k := let ⟨u, a, b⟩ := h; ⟨u, all2_imp a fun _ _ => FM.mono x, b⟩
theorem BlkM.mono (x : Ext w s τ v s' τ') {k} : ∀ {ch}, BlkM w s k ch → BlkM v s' k ch
  | [], h => h
  | _ :: _, ⟨a, ⟨ls, ⟨_, b, b'⟩, d⟩, ⟨l2, ⟨_, e, e'⟩, f⟩, k⟩ => ⟨a, ⟨ls, ⟨_, all2_imp b fun _ _ => PM.mono x, b'⟩, d⟩, ⟨l2, ⟨_, all2_imp e fun _ _ => PM.mono x, e'⟩, f⟩, k⟩
theorem item_in {ks d y} {q : Req (Note Term) Term} {i : Nat} (h : q.ins[i]? = some y) : (items lt ks q d)[i]? = some (spI lt ks d y i) := by
  rw [items, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, List.getElem?_zipIdx, h,
    Nat.zero_add]; rfl
theorem item_out {ks d j} {q : Req (Note Term) Term} : (items lt ks q d)[q.ins.length + j]? = (q.outs[j]?).map (ouI d · j) := by
  rw [items, List.getElem?_append_right (by simp), List.getElem?_map, List.getElem?_zipIdx]; simp [Function.comp_def]
theorem all2_first {α β} {p : α → Bool} {q : β → Bool} {f : α → Nat} {E} : ∀ {bs : List β} {ks j},
    All2 (fun k (b : β × Nat) => f k = b.2 / E ∧ p k = q b.1) ks (bs.zipIdx j) → ((ks.filter p).map f ≠ [] ↔ ∃ b ∈ bs, q b = true) ∧
      ((ks.filter p).map f ≠ [] → ((ks.filter p).map f).headD 0 = (j + bs.findIdx q) / E)
  | [], _, _, h => by cases h; simp
  | b :: bs, _, j, h => by
    cases h with
    | cons a h =>
      have := all2_first h
      rw [List.filter_cons, List.findIdx_cons, a.2]
      cases e : q b
      · simpa [e, Nat.add_assoc, Nat.add_comm 1] using this
      · simp [e, a.1]
theorem pm_flat {ls} {b : Blk Term} (h : BG (PM w s) ls b) : BG (FM w s) ls.flatten b.flatten := by
  obtain ⟨_, h, p⟩ := h; refine BG.perm ?_ p.flatten; clear p
  induction h with
  | nil => exact ⟨_, .nil, .refl _⟩
  | cons a _ ih => exact BG.app a ih
theorem all2_pick {α β} {R : α → β → Prop} {l : List α} {m : List β} (h : ∀ i : Nat, All2 R (l[i]?).toList (m[i]?).toList) :
    ∀ o : List Nat, All2 R (o.filterMap (l[·]?)) (o.filterMap (m[·]?))
  | [] => .nil
  | i :: o => by
    have := all2_app (h i) (all2_pick h o)
    rw [List.filterMap_cons, List.filterMap_cons]
    cases p : l[i]? <;> cases q : m[i]? <;> rw [p, q] at this <;> exact this
theorem all2_mapR {α β γ} {R : α → γ → Prop} {f : β → γ} {l m} (h : All2 (fun a b => R a (f b)) l m) : All2 R l (m.map f) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih
/-- moves that leave blocks, credits and mail alone -/
theorem SimL.frame (h : SimL g w s) (x : Ext w s τ v s' τ') (a : v.nodes = w.nodes ∧ v.credits = w.credits ∧ v.inbox = w.inbox)
    (b : s'.t.nodes = s.t.nodes ∧ s'.t.credits = s.t.credits ∧ s'.t.inbox = s.t.inbox)
    (k : ∀ u, (s'.t.pack u).2 = 0 → ∀ y ∈ CoreLeakView.ents s' u, Ix g s y) : SimL g v s' := by
  have n : s'.t.node = s.t.node := by funext i; simp only [Tab.node, b.1]
  refine ⟨fun i m q => n ▸ (h.blk i m (a.1 ▸ q)).mono x, ?_, ?_, ?_, by simpa only [Ix, CoreLeakView.ht, CoreLeakView.cls, n] using k⟩
  · rw [a.2.1, b.2.1]
    exact ⟨fun y m => let ⟨_, _, p, q⟩ := h.cr.1 y m; ⟨_, _, x.nm _ _ p, q⟩, fun y m => let ⟨_, p, q⟩ := h.cr.2 y m; ⟨_, x.nm _ _ p, q⟩⟩
  · rw [a.2.2, b.2.2]
    exact ⟨fun y m => let ⟨_, p, q⟩ := h.bx.1 y m; ⟨_, x.nm _ _ p, q⟩, fun y m => let ⟨_, p, q⟩ := h.bx.2 y m; ⟨_, x.nm _ _ p, q⟩⟩
  · exact ⟨by simpa only [CoreLeakView.cls, n, a.1] using h.tw.par, by simpa only [CoreLeakView.cls, n, a.1] using h.tw.view,
      by simpa only [CoreLeakView.cls, n, a.1] using h.tw.back⟩
/-- a new pack at the end -/
theorem idx_add (h : SimL g w s) (n : s.anc.length = s.t.packs.length) {l rel own no} (k : no = 0 → ∀ y ∈ l, Ix g s y) :
    ∀ u, ((CoreLeakView.addPack s l rel own no).t.pack u).2 = 0 → ∀ y ∈ CoreLeakView.ents (CoreLeakView.addPack s l rel own no) u, Ix g s y := by
  intro u
  have := h.idx u
  simp only [CoreLeakView.ents, CoreLeakView.addPack, Tab.pack, List.getD_eq_getElem?_getD, get_snoc, n] at this ⊢
  split
  · simpa only [Option.getD_some, List.zip_map', List.map_id'] using k
  · exact this
namespace Cv
variable (c : Cv accts roles g w s τ G)
include c
theorem x_eq : g.x = P.x := by funext n; simp only [CoreLeakView.Dial.x, Par.x, c.dl.ep.1, c.dl.ep.2.1]
def law : Law oo P HH :=
  hGap_law oo two c.d.ok Kc ⟨c.dl.ord.1, c.dl.ord.2.1, fun a b n => (c.dl.ord.2.2 a b).resolve_left n⟩ (numInj_sym lt) c.dl.lag
theorem node {a n} (h : w.nodes[a]? = some n) : ArchOk oo P HH (ar n) ∧ Chain oo P HH n.chain n.st ∧ CoreLeakView.ht s a = n.chain.length ∧
    n.chain.length + 1 < 2 ^ P.dH := by
  obtain ⟨ls, k⟩ := c.inv.node a n h
  have q := c.sim.k.node a n h
  refine ⟨archOk c.d.ok c.law.toSound _, ?_, by rw [CoreLeakView.ht, q.1, q.2.1.len.2.2]; rfl, ?_⟩
  · clear h q
    induction k with
    | nil => exact .nil
    | cons _ _ _ ap _ _ _ _ _ _ ih =>
      obtain ⟨_, e, u⟩ := Option.map_eq_some_iff.1 ap
      cases u; exact .cons ih (Key.ok_of e)
  · have e : n.chain.length / P.E + 1 < min _ (2 ^ (P.dH - P.lgE) - 2) := c.ep n (List.mem_of_getElem? h)
    have p : 0 < P.E := Nat.two_pow_pos _
    have := Nat.lt_mul_div_succ n.chain.length p
    have : P.E * (n.chain.length / P.E + 1 + 1) ≤ P.E * 2 ^ (P.dH - P.lgE) := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.lt_of_lt_of_le e (Nat.min_le_right ..)) (Nat.sub_le ..))
    rw [show P.E * 2 ^ (P.dH - P.lgE) = 2 ^ P.dH by rw [Par.E, ← Nat.pow_add, Nat.add_sub_cancel' c.d.ok.d.1], Nat.mul_succ] at this
    omega
/-- an anchor word fixes the subtree roots of its chain -/
theorem anc_rts {ch ch' : List (Blk Term)} {st st' an an'} (a : Chain oo P HH ch st) (a' : Chain oo P HH ch' st') (l : ch.length = ch'.length)
    (e : (arch oo P HH ch).ancs[ch.length]? = some an) (e' : (arch oo P HH ch').ancs[ch'.length]? = some an')
    (q : an.word oo P = an'.word oo P) : rts lt P ch = rts lt P ch' := by
  have k := a.spec c.d.ok c.law.toSound; have k' := a'.spec c.d.ok c.law.toSound
  have q := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq (Key.H_inj lt q))
  rw [(k.anc.opn _ _ e).2.1, (k'.anc.opn _ _ e').2.1, List.take_of_length_le (by simp), List.take_of_length_le (by simp),
    views_root, views_root, root_eq, root_eq] at q
  have := Safe.NC.root (nc_sym lt _) (List.subset_append_left ..) (List.subset_append_right ..) (by simp [l])
    (by have := k.room; have := k.n; simp at *; omega) q
  simpa [leaves, Function.comp_def] using this
/-- one anchor, one class -/
theorem one_cls {a b y} (p : anc w a = some y) (q : anc w b = some y) : CoreLeakView.cls s a = CoreLeakView.cls s b := by
  obtain ⟨n, t, p⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨m, u, q⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨_, p0, rfl⟩ := Option.map_eq_some_iff.1 p; obtain ⟨_, q0, r⟩ := Option.map_eq_some_iff.1 q
  exact c.l.tw.back a b n m t u (c.anc_rts (c.node t).2.1 (c.node u).2.1 (congrArg Prod.fst r).symm p0 q0 (congrArg Prod.snd r).symm)
theorem rep {a} (l : a < w.nodes.length) : anc w (CoreLeakView.cls s a) = anc w a ∧ CoreLeakView.cls s (CoreLeakView.cls s a) = CoreLeakView.cls s a ∧
    CoreLeakView.ht s (CoreLeakView.cls s a) = CoreLeakView.ht s a := by
  have t := List.getElem?_eq_getElem l
  have k := c.sim.k.node a _ t
  obtain ⟨y, e⟩ : ∃ y, anc w a = some y := by
    rw [anc, t, Option.bind_some, List.getElem?_eq_getElem (Nat.lt_of_succ_le (Nat.le_of_eq k.2.1.len.1.symm))]; exact ⟨_, rfl⟩
  exact ⟨k.2.2.2, c.one_cls (k.2.2.2.trans e) e, (anc_hgt c.sim.k (k.2.2.2.trans e)).symm.trans (anc_hgt c.sim.k e)⟩
theorem pok {r x} (h : w.plan? r = some x) : PassiveNames.POkO s r (s.t.plan r) (PassiveNames.ax s r) := c.sim.p.ok.plan r (c.sim.p.yes r x h).st.1
/-- plans have coin keys of their own -/
theorem ck_inj {r x t d od r' x' t' d' od'} (h : w.plan? r = some x) (f : PlanLayout.From x t d od) (h' : w.plan? r' = some x')
    (f' : PlanLayout.From x' t' d' od') (e : d.ck = d'.ck) : r = r' := by
  have k : ∀ {x x' : PlanRec (cD lt P two Kc)} {t d od t' d' od'}, PlanLayout.From x t d od → PlanLayout.From x' t' d' od' → d.ck = d'.ck → t = t' := fun f f' e => by
    obtain ⟨_, a⟩ := f.run.D.ck; obtain ⟨_, b⟩ := f'.run.D.ck
    have := a.symm.trans (e.trans b)
    simp only [Priv.H_inj, List.cons.injEq, Term.coin.injEq] at this; omega
  have u : ∀ {x : PlanRec (cD lt P two Kc)} {t d od t' d' od'}, PlanLayout.From x t d od → PlanLayout.From x t' d' od' → d.ck = d'.ck := fun f f' => by
    have := f.run.lay.q.2.2.2.symm.trans f'.run.lay.q.2.2.2
    simp only [coC, Priv.H_inj, List.cons.injEq] at this; exact this.2.1
  obtain ⟨b, mb, rfl, _, _, g⟩ := plan_from c.d.ok c.inv h
  obtain ⟨b', mb', rfl, _, _, g'⟩ := plan_from c.d.ok c.inv h'
  exact untaped c.inv c.tape b mb b' mb' (k g g' ((u g f).trans (e.trans (u f' g'))))
theorem nm_cases {n m} (h : NM w s n m) : ∃ r x t d o, w.plan? r = some x ∧ PlanLayout.From x t d o ∧
    ((∃ i y, x.req.outs[i]? = some y ∧ x.outs[i]? = some (some m) ∧ m = (ouI d y i).1.nt ∧ (n.v = y.2.1 ∧ y.2.1 ≤ P.MAX.toNat) ∧ n.cls = 4 * cp (2 * r) i + 1) ∨
    ∃ f k, x.plan.q.chg oo P = some k ∧ m = atFee k f ∧ n.v = (wR P x.req).toNat - f ∧ n.cls = 4 * (2 * r) + 2 ∧ k.v = d.w ∧
      ∃ (y : Cell Term) (au : Term) (lo hi : U) (j : Nat), k.psi = (y.link oo P au lo hi).cell (ChainCircuits.val oo) P ∧ y.z = coC d.ck (ordT d o) j) := by
  obtain ⟨i, a, b⟩ := h
  cases i with
  | got k => rw [noteAt, c.got] at b; cases b
  | out r i =>
    obtain ⟨x, hx, b⟩ := Option.bind_eq_some_iff.1 b
    have N := c.sim.p.more.plan r x hx; have K := c.pok hx
    obtain ⟨t, d, o, L⟩ := N.frm; obtain ⟨D, ou⟩ := from_O c.d.ok L.f
    obtain ⟨_, j, y, sj, hy, rfl⟩ := (PassiveNames.ref_outO c.sim.p.ok).1 a
    obtain ⟨z, hz, it⟩ := out_item c.d.ok c.sim.p hx L (N.len.1 ▸ sj)
    obtain ⟨_, _, _, _, s', u, _⟩ := (K.act _ y hy).2.2.2.2 (K.ge sj); cases Nat.add_left_cancel (PassiveNames.sl_inj K.slot.1.1 s' sj)
    have fo := (D.out i).symm.trans it; rw [show (x.req.outs : List (Term × Nat × Term))[i]? = _ from hz, Option.bind_some] at fo
    exact ⟨r, x, t, d, o, hx, L.f, .inl ⟨i, z, hz, Option.join_eq_some_iff.1 b, Option.some.inj (b.symm.trans ((ou i).trans (congrArg (Option.map _) it))),
      ⟨(N.outs i z j y hz (N.len.1 ▸ sj) hy).1, D.v z (List.mem_of_getElem? hz) (Bool.eq_false_iff.2 fun k => by rw [if_pos k] at fo; cases fo)⟩, by rw [u]; rfl⟩⟩
  | chg r f =>
    obtain ⟨x, hx, b⟩ := Option.bind_eq_some_iff.1 b
    obtain ⟨t, d, o, fr, _⟩ := (c.sim.p.more.plan r x hx).frm
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 (List.mem_of_head? (LedgerRules.ite_some b).2)
    have mk := Option.mem_toList.1 mk
    obtain rfl : CoreLeakView.chgAt (s.t.plan r).q f = n := congrArg Prod.fst a
    obtain ⟨_, _, u⟩ := (c.pok hx).chg
    refine ⟨r, x, t, d, o, hx, fr, .inr ⟨f, k, mk, rfl, by rw [← (c.sim.p.more.plan r x hx).cap]; rfl, by rw [CoreLeakView.chgAt, AllowedLeakage.atFee, u]; rfl, ?_⟩⟩
    obtain ⟨fe, e, rfl⟩ := Option.map_eq_some_iff.1 mk
    obtain ⟨y, l, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, _, _, _, _, q⟩ := Key.mkCells_mem (fr.run.lay.cells ▸ List.mem_of_getLast? l)
    cases q _ e
    have p := List.length_pos_of_mem (List.mem_of_getLast? l)
    obtain ⟨_, mz, ez⟩ := List.mem_map.1 (Key.getD_mem (k := x.plan.q.hi - 1) (zero oo) fr.run.own.1
      (by rw [fr.run.own.1, SReq.hi, fr.hd.1]; simp only [lks, List.length_map]; omega))
    obtain ⟨z, m2, rfl⟩ := List.mem_map.1 mz
    obtain ⟨_, _, _, _, ⟨j, q⟩, _⟩ := Key.mkCells_mem (fr.run.lay.cells ▸ m2)
    exact ⟨rfl, z, _, _, _, _, (ChainCircuits.u_on oo c.d.ok.on ..).trans ez.symm, q⟩
theorem val {n m} (h : NM w s n m) : n.v = m.v.toNat ∧ m.v ≤ P.MAX := by
  obtain ⟨r, x, t, d, _, _, f, k⟩ := c.nm_cases h
  have D := (from_O c.d.ok f).1
  have := P.MAX.toNat_lt
  rw [UInt64.le_iff_toNat_le]
  rcases k with ⟨i, y, a, _, rfl, e, _⟩ | ⟨fe, k, _, rfl, e, _, u, _⟩
  · simp only [ouI, UInt64.toNat_ofNat']; omega
  · have := D.w.2.2
    simp only [ChainCircuits.atFee, u, D.w.1, uu, UInt64.toNat_ofNat']; omega
theorem cls_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') : (m.psi = m'.psi → n.cls = n'.cls) ∧
    (n.cls = n'.cls → m.psi = m'.psi ∧ (m.rcm = m'.rcm ∧ m.pk = m'.pk) ∧ (n.cls % 4 = 1 → m = m')) ∧ (n.cls % 4 = 1 → ∃ l, m.psi = H DomainTagNumber.pad l) := by
  obtain ⟨r, x, t, d, _, a, f, k⟩ := c.nm_cases h
  obtain ⟨r', x', t', d', _, a', f', k'⟩ := c.nm_cases h'
  have mx := c.d.ok.sum.2
  rcases k with ⟨i, y, p, q, rfl, _, e⟩ | ⟨fe, k, p, rfl, _, e, _, y, _, _, _, j, ps, z⟩ <;>
    rcases k' with ⟨i', y', p', q', rfl, _, e'⟩ | ⟨fe', k', p', rfl, _, e', _, y', _, _, _, j', ps', z'⟩ <;> rw [e, e']
  · refine ⟨fun u => ?_, fun u => ?_, fun _ => ⟨_, rfl⟩⟩
    · simp only [ouI, coD, Priv.H_inj, List.cons.injEq, n2_inj, and_true, true_and] at u
      cases c.ck_inj a f a' f' u.2.1
      have := congrArg UInt64.toNat u.2.2
      have := f.run.D.len; have := f'.run.D.len
      have := (List.getElem?_eq_some_iff.1 p).1; have := (List.getElem?_eq_some_iff.1 p').1
      simp only [uu, UInt64.toNat_ofNat'] at *
      rw [show i = i' by omega]
    · obtain ⟨u, rfl⟩ := PassiveNames.cp_inj (show cp (2 * r) i = cp (2 * r') i' by omega)
      obtain rfl : r = r' := by omega
      cases a.symm.trans a'
      rw [Option.some.inj (Option.some.inj (q.symm.trans q'))]; exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun u => (by cases u.trans ps'), by omega, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun u => (by cases u.symm.trans ps), by omega, by omega⟩
  · refine ⟨fun u => ?_, fun u => ?_, by omega⟩
    · have := z.symm.trans ((Key.cell_z (ps.symm.trans (Eq.trans u ps'))).trans z')
      simp only [coC, Priv.H_inj, List.cons.injEq] at this
      rw [c.ck_inj a f a' f' this.2.1]
    · obtain rfl : r = r' := by omega
      cases a.symm.trans a'; cases p.symm.trans p'; exact ⟨rfl, ⟨rfl, rfl⟩, by omega⟩
theorem id_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') : n.id = n'.id ↔ m = m' := by
  refine ⟨fun e => ?_, fun e => (c.uq.nm _ _ _ _ h h').2 e ▸ rfl⟩
  have ⟨_, a, _⟩ := h; have ⟨_, b, _⟩ := h'
  have k := PassiveNames.id_key c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok a) (PassiveNames.ref_sc c.sim.p.ok b) e
  have p := (c.cls_iff h h').2.1 k.1
  have q : m.v = m'.v := UInt64.toNat_inj.1 ((c.val h).1.symm.trans (k.2.1.trans (c.val h').1))
  cases m; cases m'; simp only [ChainCircuits.Note.mk.injEq]; exact ⟨p.2.1.2, p.1, p.2.1.1, q⟩
theorem mk_inj {a m a' m'} : mkA lt P a m = mkA lt P a' m' ↔ a = a' ∧ m.rcm = m'.rcm ∧ m.psi = m'.psi := by
  refine ⟨fun e => ?_, fun ⟨a, b, d⟩ => by simp only [mkA, PK.mkk, a, b, d]⟩
  have e := Key.H_inj lt e
  simp only [ChainCircuits.u_on oo c.d.ok.on, List.cons.injEq, and_true] at e
  have k := Key.H_inj lt e.1
  simp only [List.cons.injEq, and_true, symOps, Term.num.injEq, Int.natCast_inj] at k
  exact ⟨Prod.ext (Term.seed.inj (List.head_eq_of_cons_eq (Key.H_inj lt k.1))) k.2.2, e.2.2⟩
theorem wm_iff {x y x' y'} (h : WM w s x y) (h' : WM w s x' y') : x = x' ↔ y = y' := by
  cases h with
  | cm a =>
    cases h' with
    | cm b => exact (AllowedLeakage.Nm.cm.injEq .. ▸ c.id_iff a b).trans ⟨fun e => e ▸ rfl, Key.cm_inj⟩
    | pad b k => obtain ⟨_, e⟩ := (c.cls_iff b b).2.2 k; exact ⟨nofun, fun u => by cases u.trans e⟩
    | nf => exact ⟨nofun, nofun⟩
  | pad a k =>
    obtain ⟨_, e⟩ := (c.cls_iff a a).2.2 k
    cases h' with
    | pad b => exact (AllowedLeakage.Nm.pad.injEq .. ▸ c.id_iff a b).trans ⟨fun e => e ▸ rfl, fun e => ((c.cls_iff a b).2.1 ((c.cls_iff a b).1 e)).2.2 k⟩
    | _ => exact ⟨nofun, fun u => by cases e.symm.trans u⟩
  | nf a k l =>
    cases h' with
    | cm => exact ⟨nofun, nofun⟩
    | pad b k => obtain ⟨_, e⟩ := (c.cls_iff b b).2.2 k; exact ⟨nofun, fun u => by cases u.trans e⟩
    | nf b k' l' =>
      rw [AllowedLeakage.Nm.nf.injEq, k, k']
      refine ⟨fun ⟨p, q, _, r⟩ => ?_, fun e => ?_⟩
      · have := (c.cls_iff a b).2.1 (by omega)
        rw [c.mk_inj.2 ⟨Option.some.inj p, this.2.1.1, this.1⟩, r]
      · have e := Key.H_inj lt e
        simp only [ChainCircuits.uN_on oo c.d.ok.on, List.cons.injEq, and_true, true_and] at e
        have p := c.mk_inj.1 e.1
        have q := congrArg UInt64.toNat ((numInj_sym lt).n e.2)
        simp only [uu, UInt64.toNat_ofNat'] at q
        exact ⟨by rw [p.1], by rw [(c.cls_iff a b).1 p.2.2], rfl, by omega⟩
theorem pk_T (p j) : (pak oo box (.seed p) j).pk oo P = pkT p j := by simp only [PK.pk, ChainCircuits.u_on oo c.d.ok.on]; rfl
theorem key_pk {n m a} (h : NM w s n m) (e : n.key = some a) : a ∈ accts ∧ m.pk = pkT a.1 a.2 :=
  let k := acctOf_some ((c.uq.key n m h).1.trans e); ⟨k.1, k.2.symm.trans (c.pk_T ..)⟩
/-- a closed plan: built, in range, its actions named in wire order -/
theorem built {r x} (h : Cl w r x) : ∃ X ck all f, Built oo P box (ksOf oo EE x.p) (nkOf oo EE x.p) X x.req ck x.plan all f ∧
    All2 (IM w s x.plan.au) (wireQ (s.t.plan r).q) all ∧ (wireQ (s.t.plan r).q).Perm (s.t.plan r).q.acts ∧
    (∀ fee, NM w s (CoreLeakView.chgAt (s.t.plan r).q fee) (atFee (x.plan.change oo f) fee)) ∧ bX1 P X x.req.ext.till = PassiveNames.x1K s P.win.toNat r := by
  obtain ⟨hx, cl⟩ := h
  have N := c.sim.p.more.plan r x hx
  have M := c.sim.p.yes r x hx
  have K := c.pok hx
  obtain ⟨t, d, o0, L⟩ := N.frm; have f := L.f
  obtain ⟨_, _, _, m⟩ := c.inv.made hx
  obtain ⟨_, X, d0, _, od, p, e1, _, e2, _, sh, _⟩ := Key.made_K m
  have pi : ∀ {a b : Acct}, pkT a.1 a.2 = pkT b.1 b.2 → a = b := fun e => Key.pk_inj (lt := lt) (P := {}) e
  have tm := f.run.lay.q.2.2.2
  rw [sh cl] at tm
  have tm := Key.H_inj lt ((Key.close_dr e2).2.2.1.symm.trans tm)
  simp only [List.cons.injEq, and_true] at tm
  obtain ⟨_, _, e0⟩ := f.call
  cases Key.draft_inj c.d.ok e1 e0 tm.1 fun y a y' b e => pi (by
    rw [(f.ins y a).1, (f.ins y' b).1, ← (f.ins y a).2, ← (f.ins y' b).2, e])
  have o : PassiveNames.ordK s r = (s.t.plan r).q.ord := by simp only [PassiveNames.ordK, M.st.2.2.1, cl, ite_true]
  cases Key.map_inj (List.tail_eq_of_cons_eq (Key.H_inj lt tm.2.1)) fun a _ b _ e => by injection e with e; omega
  have has : ∀ {i}, i < x.req.ins.length → ∃ a, (s.t.plan r).q.acts[i]? = some a :=
    fun l => ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (N.len.1 ▸ l) K.slot.2.1)⟩
  have B := (build_ok' (nk := nkOf oo EE x.p) (rg := True) c.d.ok e1 e2
    (fun y a => ⟨(f.ins y a).2.trans (c.pk_T ..).symm, rfl, rfl⟩) fun _ y a => by
      obtain ⟨i, q⟩ := List.getElem?_of_mem a
      obtain ⟨z, u⟩ := has (List.getElem?_eq_some_iff.1 q).1
      exact (c.val (N.ins i y z q u)).2).shut
  rw [← sh cl] at B
  have D := (from_O c.d.ok f).1; have wi : wire d _ = (PassiveNames.ordK s r).filterMap ((d.acts.filterMap id)[·]?) := List.ext_getElem? fun j => (wire_pt c.d.ok c.sim.p hx L j).trans
    (fm_get _ _ (fun i m => its_len c.d.ok c.sim.p hx L ▸ List.mem_range.1 ((PassiveNames.ord_perm c.sim.p.ok M.st.1).mem_iff.1 m)) j).symm
  refine ⟨X, _, _, _, B, all2_mapR ?_, ?_, fun fee => ⟨.chg r fee, by simp only [CoreLeakView.ref, M.st.1, M.st.2.2.1, cl]; rfl, ?_⟩,
    (draft_x1 e1).symm.trans ((from_x1 f).symm.trans N.x1)⟩
  · rw [wireQ, ← o]; show All2 _ _ (wire d _); rw [wi]; refine all2_pick (fun i => ?_) _
    by_cases l : i < x.req.ins.length
    · obtain ⟨a, u⟩ := has l
      have q := List.getElem?_eq_getElem l
      obtain ⟨_, _, sp, k, _⟩ := K.act i a u
      rw [N.len.1] at sp k
      obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (k l).2
      have nm := N.ins i _ a q u
      have fi := f.ins _ (List.getElem_mem l)
      cases pi (a := k) (b := (x.p, _)) ((c.key_pk nm ek).2.symm.trans fi.2)
      rw [u, its_at c.d.ok c.sim.p hx L (K.slot.1.2 i (N.len.1 ▸ l)), D.inp q]
      refine .cons ⟨by rw [sp]; exact decide_eq_true l, nm, ?_⟩ .nil
      rw [sp, decide_eq_true l, ite_eq_left rfl, (B.au.resolve_right fun z => by rw [z.1] at l; cases l).2.2]
      exact ⟨_, ek, rfl⟩
    · cases u : (s.t.plan r).q.acts[i]? with
      | none => rw [List.getElem?_eq_none (its_len c.d.ok c.sim.p hx L ▸ List.getElem?_eq_none_iff.1 u)]; exact .nil
      | some a =>
        obtain ⟨_, _, sp, _, k⟩ := K.act _ a u
        obtain ⟨j, _, _, _, sj, k, _⟩ := k (N.len.1 ▸ Nat.le_of_not_lt l); rw [N.len.1] at sp
        obtain ⟨y, _, it⟩ := out_item c.d.ok c.sim.p hx L (N.len.1 ▸ sj)
        rw [its_at c.d.ok c.sim.p hx L (N.len.1 ▸ sj), it]
        refine .cons ⟨by rw [sp]; exact decide_eq_false l, ⟨.out r j, (PassiveNames.ref_outO c.sim.p.ok).2 ⟨M.st.1, i, a, sj, u, rfl⟩, ?_⟩, ?_⟩ .nil
        · rw [out_at c.d.ok hx f, it]; rfl
        · rw [sp, decide_eq_false l, k]; simp only [mkNote, Bool.false_eq_true, ite_false]; omega
  · have := K.ord
    rw [M.st.2.2.1, cl, ite_eq_left rfl] at this
    refine (this.filterMap _).trans (.of_eq ?_)
    have := range_join ((s.t.plan r).q.acts.map some)
    have e : ∀ o : Option AllowedLeakage.Act, (o.map some).join = o := fun o => by cases o <;> rfl
    simpa [List.filterMap_map, Function.comp_def, e] using this
  · rw [noteAt, hx, Option.bind_some, ite_eq_left cl]
    show List.head? (List.map _ (Option.toList _)) = _
    rw [B.ok.chg c.d.ok]; rfl
theorem body {y e} (h : FM w s y e) : BodyM w s y.1 e.1 := by
  obtain ⟨r, x, st, cl, _, f, k, _⟩ := h
  obtain ⟨_, _, all, fe, B, im, pm, ch, _⟩ := c.built cl
  have hd := k.hd
  obtain ⟨an, _, _, _, p, xe, l, _⟩ := k
  obtain ⟨ws, a, p⟩ := bind_some p
  obtain ⟨_, _, p⟩ := bind_some p
  obtain ⟨_, _, p⟩ := bind_some p
  have b : _ = e.1 := (Prod.mk.inj (List.head_eq_of_cons_eq (Prod.mk.inj (Option.some.inj p)).1)).1
  have q : y.1.p = (s.t.plan r).q := congrArg Form.p f
  refine ⟨⟨hd.2.2, hd.2.1, l⟩, ⟨_, by rw [f]; exact ch y.1.fee, b ▸ B.ok.cmF c.d.ok ..⟩, q ▸ pm, ?_⟩
  rw [q, ← b, B.ok.pairs c.d.ok a, xe]
  refine all2_mapR (all2_imp im fun z it ⟨u, nm, k⟩ => ?_)
  unfold nm0 nm1 Item.pair; rw [← u]
  cases sp : z.spend <;> rw [sp] at k
  · exact ⟨.cm nm, .pad nm k⟩
  · obtain ⟨k, e1, e2⟩ := k
    rw [e2, ← show uu (y.1.e + 1) = .ofNat y.1.e + 1 from UInt64.ofNat_add ..]
    exact ⟨.nf nm e1 (by omega), .nf nm e1 l⟩
/-- the ledger's chain, block by block; the first entry is genesis -/
theorem chain {a n} (h : w.nodes[a]? = some n) : ∃ k0 ks, s.t.chain a = k0 :: ks ∧ k0.fs = [] ∧
    All2 (fun (k : AllowedLeakage.Node) (b : Blk Term × Nat) => k.ep = b.2 / P.E ∧ ∃ ls, BG (PM w s) ls b.1 ∧ k.fs = ls.flatten.map (·.1))
      ks n.chain.reverse.zipIdx := by
  obtain ⟨ls, k⟩ := c.inv.node a n h
  rw [Tab.chain, (c.sim.k.node a n h).1]
  clear h
  induction k with
  | nil h => exact ⟨_, [], rfl, c.l.blk 0 _ h, .nil⟩
  | cons _ _ _ _ _ _ _ _ _ h ih =>
    obtain ⟨k0, ks, e, z, q⟩ := ih
    have := c.l.blk _ _ h
    refine ⟨k0, ks ++ [_], by rw [List.reverse_cons, List.map_append, e]; rfl, z, ?_⟩
    rw [List.reverse_cons, List.zipIdx_append]
    exact all2_app q (.cons ⟨this.1.trans (by rw [Nat.zero_add, List.length_reverse]; rfl), this.2.1⟩ .nil)
/-- the forms on the ledger's chain name the bodies on the machine's -/
theorem forms {a n} (h : w.nodes[a]? = some n) :
    BG (fun f (y : Body Term × Nat × Term) => BodyM w s f y.1) ((s.t.chain a).flatMap (·.fs)) ((blks n).flatMap List.flatten) := by
  obtain ⟨k0, ks, e, z, q⟩ := c.chain h
  rw [e, List.flatMap_cons, z, List.nil_append, ← List.zipIdx_map_fst 0 (blks n), List.flatMap_map]
  refine BG.flat ⟨_, q, .refl _⟩ fun k b ⟨_, ls, p, u⟩ => ?_
  simpa only [u, List.map_id] using (pm_flat p).map (f := (·.1)) (g := id) fun _ _ => c.body
theorem leaf {f b k m} (B : BodyM w s f b) (q : NM w s k m) : .cm k.id ∈ tags f ↔ m.cm oo ∈ b.leaves := by
  obtain ⟨u, p, e⟩ := B.chg
  simp only [tags_eq, Body.leaves, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false, e]
  rw [or_comm, c.wm_iff (.cm q) (.cm p)]
  refine or_congr_left ⟨fun ⟨a, m, x⟩ => ?_, fun ⟨y, m, x⟩ => ?_⟩
  · obtain ⟨y, my, z⟩ := all2_l B.pairs a (B.perm.mem_iff.2 m)
    refine ⟨y, my, ((c.wm_iff (.cm q) z.1).1 (x.resolve_right ?_)).symm⟩
    unfold nm1; split <;> nofun
  · obtain ⟨a, ma, z⟩ := all2_r B.pairs y m
    exact ⟨a, B.perm.mem_iff.1 ma, .inl ((c.wm_iff (.cm q) z.1).2 x.symm)⟩
theorem born {a n k m} (h : w.nodes[a]? = some n) (q : NM w s k m) :
    (s.t.born a k ≠ [] ↔ ∃ l ∈ (ar n).leaves, m.cm oo ∈ l) ∧ (s.t.born a k ≠ [] → (s.t.born a k).headD 0 = (ar n).born P (m.cm oo)) := by
  obtain ⟨k0, ks, e, z, u⟩ := c.chain h
  have := all2_first (bs := blks n) (p := fun y => y.fs.any fun f => (tags f).contains (.cm k.id)) (q := fun b : Blk Term => b.leaves.contains (m.cm oo))
    (all2_imp u fun y b ⟨p, ls, x, r⟩ => ⟨p, by
      rw [Bool.eq_iff_iff]
      simp only [r, Blk.leaves, List.any_map, List.any_eq_true, List.contains_iff_mem, List.mem_flatMap, Function.comp]
      exact ⟨fun ⟨f, mf, t⟩ => let ⟨y, my, o⟩ := (pm_flat x).l f mf; ⟨y, my, (c.leaf (c.body o) q).1 t⟩,
        fun ⟨y, my, t⟩ => let ⟨f, mf, o⟩ := (pm_flat x).r y my; ⟨f, mf, (c.leaf (c.body o) q).2 t⟩⟩⟩)
  rw [Tab.born, e, List.filter_cons_of_neg (by simp [z]), Arch.born,
    show (ar n).leaves = (blks n).map (·.leaves) from (c.node h).2.1.arch.2.2, List.findIdx_map]
  simpa only [List.mem_map, exists_exists_and_eq_and, List.contains_iff_mem, Nat.zero_add, Function.comp_def] using this
theorem spent {a n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) :
    CoreLeakView.spent s a k = !(ar n).live oo P HH (mkA lt P p m) ∧ (CoreLeakView.spent s a k = false → ∀ j < 2 ^ 64,
      (j, nfOf P (ChainCircuits.val oo) (mkA lt P p m) (uu j)) ∉ ChainCircuits.shown (ChainCircuits.acts (ar n).views)) := by
  have F := c.forms h
  have mem : ∀ y, y ∈ ChainCircuits.acts (ar n).views ↔ ∃ z ∈ (blks n).flatMap List.flatten, ∃ u ∈ z.1.pairs, (z.1.x.toNat, u) = y := fun y => by
    rw [show (ar n).views = (blks n).map (·.view oo P) from (c.node h).2.1.arch.2.1]
    simp only [ChainCircuits.acts, List.flatMap_map, Blk.view, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨b, x, z, t, r⟩ => ⟨z, ⟨b, x, t⟩, r⟩, fun ⟨z, ⟨b, x, t⟩, r⟩ => ⟨b, x, z, t, r⟩⟩
  have sp : CoreLeakView.spent s a k = true ↔ ∃ f ∈ (s.t.chain a).flatMap (·.fs), ∃ z ∈ f.p.acts, (z.spend = true ∧ z.n.key = k.key) ∧ z.n.cls = k.cls := by
    simp only [CoreLeakView.spent, List.any_eq_true, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨b, x, z, t, r⟩ => ⟨z, ⟨b, x, t⟩, r⟩, fun ⟨z, ⟨b, x, t⟩, r⟩ => ⟨b, x, z, t, r⟩⟩
  have back : ∀ y ∈ ChainCircuits.acts (ar n).views, y.1 < 2 ^ 64 ∧ ∀ j < 2 ^ 64,
      nfOf P (ChainCircuits.val oo) (mkA lt P p m) (uu j) ∈ [y.2.1, y.2.2] → CoreLeakView.spent s a k = true := fun y my => by
    obtain ⟨z, mz, u, mu, rfl⟩ := (mem y).1 my
    obtain ⟨f, mf, B⟩ := F.r z mz
    obtain ⟨x, mx, W⟩ := all2_r B.pairs u mu
    refine ⟨z.1.x.toNat_lt, fun j l t => sp.2 ⟨f, mf, x, B.perm.mem_iff.1 mx, ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, ← c.wm_iff (.nf q e l) W.1, ← c.wm_iff (.nf q e l) W.2, nm0, nm1] at t
    cases v : x.spend <;> simp [v] at t ⊢
    exact t.elim (fun t => ⟨t.1.symm, by omega⟩) fun t => ⟨t.1.symm, by omega⟩
  refine ⟨?_, fun f j l t => ?_⟩
  · rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, (c.node h).1.live]
    refine ⟨fun t all => ?_, fun t => Classical.byContradiction fun f => t fun y my x => f ((back y my).2 _ (back y my).1 (x ▸ .head _))⟩
    obtain ⟨f, mf, x, mx, ⟨t1, t2⟩, t3⟩ := sp.1 t
    obtain ⟨z, mz, B⟩ := F.l f mf
    obtain ⟨u, mu, W⟩ := all2_l B.pairs x (B.perm.mem_iff.2 mx)
    exact all _ ((mem _).2 ⟨z, mz, u, mu, rfl⟩) ((c.wm_iff W.1 (.nf q e z.1.x.toNat_lt)).1 (by rw [nm0, t1, t2, t3, B.num.1]; rfl))
  · obtain ⟨y, my, t⟩ := List.mem_flatMap.1 t
    refine nomatch f.symm.trans ((back y my).2 j l ?_)
    simp only [dated, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at t ⊢
    exact t.imp (·.2) (·.2)
theorem credited {a n p i} (h : w.nodes[a]? = some n) :
    s.t.credited a p (CoreLeakView.ref s i) = ((noteAt w i).filter (LedgerRules.credited w n p)).isSome := by
  have r := c.sim.p.ref i
  unfold Tab.credited
  cases e : noteAt w i with
  | none => rw [r, e]; rfl
  | some m =>
    have q : NM w s (CoreLeakView.ref s i).1 m := ⟨i, Prod.ext rfl (by rw [r, e]; rfl), e⟩
    rw [r, e, (c.sim.k.node a n h).1, Bool.eq_iff_iff]
    simp only [Option.isSome_some, Bool.true_and, Option.filter_some, LedgerRules.credited, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Option.isSome_ite]
    exact ⟨fun ⟨y, my, ⟨a, b⟩, d⟩ => let ⟨_, _, t, u, z⟩ := c.l.cr.1 y my; ⟨_, z, ⟨a, (c.id_iff t q).1 (u.trans b)⟩, d⟩,
      fun ⟨y, my, ⟨a, b⟩, d⟩ => let ⟨_, t, z⟩ := c.l.cr.2 y my; ⟨_, z, ⟨a, (c.id_iff t q).2 b⟩, d⟩⟩
end Cv
end LedgerRules.Priv.DeliverySim
