import LedgerRules.TwoOrderRuns
/-! What the two orders owe (Blind), the relation between the worlds (Tight), and what one move leaves (Post). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.BlindTight
open List
variable {W : Type} [DecidableEq W] {c : Core W}
/-- CP, CB, CW: packs, blocks, witnesses on whose compared words the orders agree; T: offers are played; PR: one pack under the two orders; adv: advice; Ok: a chain and its state -/
structure ParOrders (c : Core W) where
  CP : c.Pack → Prop
  CB : c.Blk → Prop
  CW : c.Wit → Prop
  T : Prop
  PR : c.Pack → c.Pack → Prop
  adv : c.Fact → Prop
  Ok : List c.Blk → c.St → Prop
def Ch (B : ParOrders c) (ch : List c.Blk) : Prop := ∀ b ∈ ch, B.CB b
def Ps (B : ParOrders c) (l : List c.Pack) : Prop := ∀ k ∈ l, B.CP k
def CD (B : ParOrders c) : Ev → Doc W → Prop
  | .send .., d => ∀ r a b k s, d = .cons r (.list [a, b, c.docPack k, s]) → B.CP k
  | .block _ _ _ _ _ true true, d => ∀ u r ks s, d = .list [u, r, .bag (ks.map c.docPack), s] → Ps B ks
  | _, _ => True
def CS (B : ParOrders c) (st : List (Step c.Fact c.Wit c.Op)) : Prop := ∀ f x, .own f x ∈ st → B.CW x
def OwnR (F F' : Alt c) (s s' : Step c.Fact c.Wit c.Op) : Prop := ∃ f x x', s = .own f x ∧ s' = .own f x' ∧ F'.R f x' = F.R f x
abbrev clm (ks : List c.Pack) : List c.Fact := ks.flatMap fun k => (c.claims k).1
structure Blind (F F' : Alt c) (E : Env W) (B : ParOrders c) : Prop where
  mono : Mono E
  disk : ∀ a b : c.Disk, a = b
  law : PostLaw (alt c F) ∧ PostLaw (alt c F')
  same : ∀ {ch}, Ch B ch → (∀ ks d, F'.accept ks d ch = F.accept ks d ch ∧ F'.part ks d ch = F.part ks d ch ∧
    F'.ask ks d ch = F.ask ks d ch) ∧ ∀ ks, F'.job ks ch = F.job ks ch
  R : ∀ f x, B.CW x → F'.R f x = F.R f x
  prove : ∀ {ch}, Ch B ch → ∀ ks d d' pl ss hs hs' f dp co, OR (fun z z' => z'.1 = z.1 ∧ B.PR z.1 z.1 ∧ F2 (OwnR F F') z.2.1 z'.2.1)
    (F.prove ks d ch pl ss hs f dp co) (F'.prove ks d' ch pl ss hs' f dp co)
  claims : ∀ k, (c.claims k).2 = [] ∧ ∀ f ∈ (c.claims k).1, ¬ B.adv f
  row : ∀ f, (c.rowKey f).isSome = true → B.adv f
  serve : ∀ ch q co, c.serve ch q co = ([], none)
  pr : ∀ {k k'}, B.PR k k' → (c.claims k).1 ~ (c.claims k').1 ∧ c.packTxs k ~ c.packTxs k' ∧ WEq (c.docPack k) (c.docPack k') ∧
    (c.docPack k).words ~ (c.docPack k').words ∧ (c.docPack k').size = (c.docPack k).size ∧ (B.CP k → k' = k)
  refl : ∀ k, B.CP k → B.PR k k
  cancel : ∀ {a a' k k'}, B.PR a a' → B.PR k k' → (c.docPack a' == c.docPack k') = (c.docPack a == c.docPack k)
  agg : ∀ {ch}, Ch B ch → ∀ op {ks ks'} co, F2 B.PR ks ks' → OR (fun z z' => B.PR z.1 z'.1 ∧ z.2 ~ z'.2 ∧
    (∀ s ∈ z.2, ∃ o ps, s = .via o ps ∧ ps ⊆ clm ks) ∧ (B.T → Ps B ks → B.CP z.1)) (F.agg ch op ks co) (F'.agg ch op ks' co)
  apply : ∀ {ch st b}, B.Ok ch st → Ch B ch → B.CB b → F'.apply st b = F.apply st b
  applyP : ∀ ch st {ks ks'}, F2 B.PR ks ks' → OR (fun z z' => (z.2.1 ~ clm ks ∧ z.2.2 = []) ∧ z'.2.1 ~ clm ks' ∧ z'.2.2 = [])
    (F.apply st (F.mkBlk ch ks)) (F'.apply st (F'.mkBlk ch ks'))
  blk : ∀ ch ks, ∀ b ∈ [F.mkBlk ch ks, F'.mkBlk ch ks], ∃ s, s ~ ks ∧ c.txs b = s.flatMap c.packTxs ∧ c.docBlk b = .bag (s.map c.docPack)
  mk' : ∀ ch ks, Ps B ks → ((c.txs (F.mkBlk ch ks)).map (c.head · |>.txid)).Nodup → F'.mkBlk ch ks = F.mkBlk ch ks
  cb : ∀ ch ks, Ps B ks → B.CB (F.mkBlk ch ks)
  tag : ∀ ch b b' t, c.tagOf ch b' t = c.tagOf ch b t
  moves : ∀ b t (tb : Tab (alt c F)) (tb' : Tab (alt c F')), Valid tb → Valid tb' → fcts tb' = fcts tb →
    c.moves b (look tb') t = c.moves b (look tb) t
variable {F F' : Alt c} (B : ParOrders c)
structure KR (k : PackRec (alt c F)) (k' : PackRec (alt c F')) : Prop where
  pr : B.PR k.pack k'.pack
  plan : k'.plan = k.plan
  oks : k'.oks = k.oks
  rel : k'.rel = k.rel
  eq : k.plan.isSome = true → k'.pack = k.pack
def DR (d : Tab (alt c F)) (d' : Tab (alt c F')) : Prop := ∀ f, ¬ B.adv f → (f ∈ fcts d ↔ f ∈ fcts d')
def PI (packs : List (Option (PackRec (alt c F)))) (taint sent : List Nat) : Prop := (∀ j ∈ sent, j < packs.length) ∧ (∀ j ∈ taint, j < packs.length) ∧
  ∀ (j : Nat) k, packs[j]? = some (some k) → (j ∈ taint ∨ j ∈ sent → B.CP k.pack) ∧ (j ∉ taint → k.hon = true)
structure Tight (w : World (alt c F)) (X : Loose (alt c F')) : Prop where
  nodes : X.nodes = w.nodes.map (reN F')
  K : X.K = w.K
  view : X.view = w.view
  KC : X.KC = w.KC
  inbox : X.inbox = w.inbox
  names : X.names = w.names.map (reA F')
  KF : FEq w.KF X.KF
  packs : F2 (OR (KR B)) w.packs X.packs
  disks : F2 (fun d d' => d'.1 = d.1 ∧ DR B d.2.2 d'.2.2) w.disks X.disks
  qK : w.taint ≠ [] → B.T
  qN : ∀ n ∈ w.nodes, Ch B n.chain
  pi : PI B w.packs w.taint w.sent
def Sim (w : World (alt c F)) (w' : World (alt c F')) : Prop := ∃ X, w' = put w X ∧ Tight B w X
structure Post (v : World (alt c F)) (v' : World (alt c F')) : Prop where
  ev : v'.ev = v.ev
  tail : v'.view.tail = v.view.tail
  view : F2 WEq v.view v'.view
  fair : ∀ mde, fair mde v' = fair mde v
  sim : (∀ e ∈ v.ev.head?, ∀ d ∈ v.view.head?, CD B e d) → Sim B v v'
variable {B} {w : World (alt c F)} {X : Loose (alt c F')} {E : Env W} {l : W → W → Bool}

theorem dups_len {α} [DecidableEq α] : ∀ (n) (a : List α), a.length ≤ n → a.eraseDups.length ≤ a.length ∧ (a.eraseDups.length = a.length ↔ a.Nodup)
  | _, [], _ => by simp
  | n + 1, x :: a, h => by
    have f := length_filter_le (fun b => !b == x) a
    have := dups_len n (a.filter fun b => !b == x) (by simp at h; omega)
    rw [eraseDups_cons, length_cons, length_cons, nodup_cons]
    refine ⟨by omega, fun e => ?_, fun e => ?_⟩
    · have g : ∀ y ∈ a, (!y == x) = true := length_filter_eq_length_iff.1 (by omega)
      rw [filter_eq_self.2 g] at this e
      exact ⟨fun m => by simpa using g x m, this.2.1 (by omega)⟩
    · rw [filter_eq_self.2 fun y m => by simp; rintro rfl; exact e.1 m] at this ⊢
      rw [this.2.2 e.2]
def NR (n : Node (alt c F)) (n' : Node (alt c F')) : Prop :=
  n'.chain.length = n.chain.length ∧ n.exec.map (·.head.txid) ~ n'.exec.map (·.head.txid)
theorem nr_re (l : List (Node (alt c F))) : F2 NR l (l.map (reN F')) := by
  induction l with | nil => exact .nil | cons a _ i => exact .cons ⟨rfl, by simp [Function.comp_def]⟩ i
theorem all_eq {α β} {R : α → β → Prop} {a b} (h : F2 R a b) {p : α → Bool} {q : β → Bool} (k : ∀ x y, R x y → q y = p x) : b.all q = a.all p := by
  induction h with | nil => rfl | cons r _ i => rw [all_cons, all_cons, k _ _ r, i]
theorem fair_put (h : F2 NR w.nodes X.nodes) (mde) : fair mde (put w X) = fair mde w := by
  unfold fair fair0; congr 1; rotate_left
  · exact all_eq h fun n n' r => by rw [r.1]; rfl
  · refine congrArg (_ && ·) (congrArg (_ || ·) (congrArg (_ && ·) ?_))
    refine all_eq h fun n n' r => Bool.eq_iff_iff.2 ?_
    have : seedsOn w n ~ seedsOn (put w X) n' := by
      have := r.2.flatMap_right fun i => (plansOf w i).flatMap (·.1.seeds)
      simp only [flatMap_map] at this; simp only [seedsOn, put_plansOf, flatMap_map]; exact this
    rw [beq_iff_eq, beq_iff_eq, (dups_len _ _ (Nat.le_refl _)).2, (dups_len _ _ (Nat.le_refl _)).2, this.nodup_iff]
theorem post_emit {e d d'} (vw : X.view = w.view) (nr : F2 NR w.nodes X.nodes) (wd : WEq d d') (t : CD B e d → d' = d ∧ Tight B w X) :
    Post B (w.emit e d) ((put w X).emit e d') where
  ev := rfl
  tail := vw
  view := .cons wd (by show F2 _ w.view X.view; rw [vw]; exact F2.refl fun _ _ => WEq.refl _)
  fair := fair_put (w := w.emit e d) (X := { X with K := _, view := _ }) nr
  sim h := by
    replace t := t (h _ rfl _ rfl); obtain ⟨rfl, t⟩ := t
    refine ⟨{ X with K := _, view := _ }, rfl, ?_⟩
    exact ⟨t.nodes, congrArg (fun k => d'.words.foldl _ k) t.K, congrArg _ t.view, t.KC, t.inbox, t.names, t.KF, t.packs, t.disks, t.qK, t.qN, t.pi⟩
theorem Sim.emit {w'} (h : Sim B w w') (e d) : Post (F' := F') B (w.emit e d) (w'.emit e d) := by
  obtain ⟨X, rfl, t⟩ := h; exact post_emit t.view (t.nodes ▸ nr_re _) (.refl _) fun _ => ⟨rfl, t⟩
theorem Post.cast {v} {a b : World (alt c F')} (h : Post (F := F) B v a) (e : b = a) : Post B v b := e ▸ h
theorem Tight.sim (t : Tight B w X) : Sim B w (put w X) := ⟨X, rfl, t⟩
theorem Sim.nameS {w'} (h : Sim (F' := F') B w w') (xs) : Sim B (w.nameS xs) (w'.nameS (xs.map (reA F'))) := by
  obtain ⟨X, rfl, t⟩ := h; exact ⟨{ X with names := _ }, rfl, { t with names := names_re xs t.names }⟩
theorem Sim.name {w'} (h : Sim (F' := F') B w w') (ns a b) : Sim B (w.name ns a b) (w'.name ns a b) := by
  have := h.nameS (ns.map fun n => ⟨c.nid n, some n, a, b⟩); rw [map_map] at this; exact this
theorem Sim.fold {α β} {R : α → β → Prop} {f g} (k : ∀ u u' x y, R x y → Sim (F := F) (F' := F') B u u' → Sim B (f u x) (g u' y)) :
    ∀ {a b}, F2 R a b → ∀ {w w'}, Sim B w w' → Sim B (a.foldl f w) (b.foldl g w')
  | _, _, .nil, _, _, h => h
  | _, _, .cons r s, _, _, h => Sim.fold k s (k _ _ _ _ r h)
theorem Sim.note {w'} (h : Sim (F' := F') B w w') : noteAt w' = noteAt w := by obtain ⟨X, rfl, _⟩ := h; exact funext put_note
theorem Sim.nameChg {w'} (h : Sim (F' := F') B w w') (ss) : Sim B (w.nameChg ss) (w'.nameChg ss) := by
  unfold World.nameChg; rw [show w'.plans.length = w.plans.length by obtain ⟨X, rfl, _⟩ := h; exact length_map _]
  exact Sim.fold (R := fun a b => b = a) (fun _ _ _ _ e s => e ▸ Sim.fold (R := fun a b => b = a) (fun _ _ _ _ e s => by
    subst e; dsimp only; rw [s.note]; exact s.name _ _ _) (F2.refl fun _ _ => rfl) s) (F2.refl fun _ _ => rfl) h
theorem chg_eq {c : Core W} (w : World c) (ss) : ∃ s, w.nameChg ss = { w with names := s } := fold_inv (P := fun u => ∃ s, u = { w with names := s }) _ _
  (fun u x _ a => fold_inv (P := fun u => ∃ s, u = { w with names := s }) _ _ (fun u x _ ⟨s, a⟩ => by subst a; exact ⟨_, rfl⟩) a) ⟨_, rfl⟩
theorem Sim.save {w'} (h : Sim (F' := F') B w w') (p d d') {t t'} (r : DR B t t') : Sim B (w.save p d t) (w'.save p d' t') := by
  obtain ⟨X, rfl, t⟩ := h; exact ⟨{ X with disks := _ }, rfl, { t with disks := t.disks.snoc ⟨rfl, r⟩ }⟩
theorem Sim.plans {w'} (h : Sim (F' := F') B w w') {pl pl'} (e : pl' = pl.map (·.map (reP F'))) (rf) :
    Sim B { w with plans := pl, refused := rf } { w' with plans := pl', refused := rf } := by
  obtain ⟨X, rfl, t⟩ := h; subst e; exact ⟨X, rfl, { t with }⟩
theorem DR.app {a b : Tab (alt c F)} {a' b' : Tab (alt c F')} (x : DR B a a') (y : DR B b b') : DR B (a ++ b) (a' ++ b') := fun f n => by
  simp only [fcts, map_append, mem_append]; exact or_congr (x f n) (y f n)
theorem PI.snoc {packs : List (Option (PackRec (alt c F)))} {ta se} (h : PI B packs ta se) {o} {b : Bool}
    (g : ∀ k, o = some k → if b then B.CP k.pack else k.hon = true) :
    PI B (packs ++ [o]) ((if b then [packs.length] else []) ++ ta) se := by
  refine ⟨fun j m => by have := h.1 j m; simp; omega, fun j m => ?_, fun j k e => ?_⟩
  · rcases mem_append.1 m with m | m
    · cases b <;> simp at m ⊢; omega
    · have := h.2.1 j m; simp; omega
  · by_cases q : j < packs.length
    · rw [getElem?_append_left q] at e
      have : j ∈ (if b then [packs.length] else []) ++ ta ↔ j ∈ ta := by cases b <;> simp; omega
      rw [this]; exact h.2.2 j k e
    · have u : j ∉ ta := fun m => q (h.2.1 j m)
      have v : j ∉ se := fun m => q (h.1 j m)
      rw [getElem?_append_right (by omega)] at e
      have z := (List.getElem?_eq_some_iff.1 e).1
      obtain rfl : j = packs.length := by simp at z; omega
      have := g k (by simpa using e)
      cases b <;> simp_all
@[reducible] def tl (w : World (alt c F)) (kf : Tab (alt c F')) (pk : List (Option (PackRec (alt c F'))))
    (dk : List (Nat × c.Disk × Tab (alt c F'))) : Loose (alt c F') :=
  ⟨w.nodes.map (reN F'), w.K, kf, w.view, pk, w.KC, dk, w.inbox, w.names.map (reA F')⟩
theorem Tight.tl (t : Tight B w X) : X = TwoOrders.tl w X.KF X.packs X.disks := by
  cases X; obtain ⟨a, b, d, e, f, g, _⟩ := t; dsimp only at a b d e f g; subst a b d e f g; rfl
theorem Sim.of {u : World (alt c F)} {w'} {kf : Tab (alt c F')} {pk dk} (e : w' = put u (tl u kf pk dk)) (a : FEq u.KF kf) (b : F2 (OR (KR B)) u.packs pk)
    (d : F2 (fun d d' => d'.1 = d.1 ∧ DR B d.2.2 d'.2.2) u.disks dk) (f : u.taint ≠ [] → B.T) (g : ∀ n ∈ u.nodes, Ch B n.chain)
    (i : PI B u.packs u.taint u.sent) : Sim B u w' := ⟨_, e, rfl, rfl, rfl, rfl, rfl, rfl, a, b, d, f, g, i⟩
theorem Sim.emit' {w'} (h : Sim B w w') {e e' d d'} (a : e' = e) (b : d' = d) : Post (F' := F') B (w.emit e d) (w'.emit e' d') :=
  by subst a b; exact h.emit _ _
namespace Tight
variable (t : Tight B w X)
include t
theorem node (i : Nat) : (put w X).nodes[i]? = (w.nodes[i]?).map (reN F') := by simp only [put, t.nodes, getElem?_map]
theorem nlen : (put w X).nodes.length = w.nodes.length := by simp only [put, t.nodes, length_map]
theorem plen : (put w X).packs.length = w.packs.length := t.packs.len
theorem chain {i : Nat} {n} (e : w.nodes[i]? = some n) : Ch B n.chain := t.qN n (mem_of_getElem? e)
theorem pack (v) : OR (KR B) (w.pack? v) ((put w X).pack? v) := by
  have := OR.get t.packs v
  unfold World.pack?; show OR _ _ (X.packs[v]?).join
  generalize w.packs[v]? = a at this; generalize X.packs[v]? = b at this
  cases this with | none => exact .none | some r => exact r
theorem packs? (vs : List Nat) : OR (F2 (KR B)) (vs.mapM w.pack?) (vs.mapM (put w X).pack?) :=
  OR.mapM (T := fun a b => b = a) (F2.refl fun _ _ => rfl) fun v _ _ e => e ▸ t.pack v
theorem disk (p d) : DR B (diskOf w p d).2 (diskOf (put w X) p d).2 := by
  unfold diskOf; split
  · exact fun _ _ => .rfl
  · have := OR.get (t.disks.filter (p := (·.1 == p)) (q := (·.1 == p)) fun _ _ r => by rw [r.1]) (d - 1)
    rw [show (put w X).disks = X.disks from rfl]
    generalize (w.disks.filter _)[d - 1]? = a at this; generalize (X.disks.filter _)[d - 1]? = b at this
    cases this with | none => exact fun _ _ => .rfl | some r => exact r.2
theorem verOf (x) : verOf (put w X) x = verOf w x := by
  have : F2 (fun a b => KR B a.1 b.1 ∧ b.2 = a.2) w.packL (put w X).packL := by
    have := t.packs.zipIdx 0
    unfold World.packL; show F2 _ _ (X.packs.zipIdx.filterMap _)
    generalize w.packs.zipIdx = a at this; generalize X.packs.zipIdx = b at this
    induction this with
    | nil => exact .nil
    | @cons a b _ _ r _ i =>
      obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b; obtain ⟨r, e⟩ := r; cases e
      cases r with | none => exact i | some r => exact .cons ⟨r, rfl⟩ i
  unfold LedgerRules.verOf
  generalize w.packL = a at this; generalize (put w X).packL = b at this
  induction this with
  | nil => rfl
  | @cons a b _ _ r _ i =>
    rw [find?_cons, find?_cons, r.1.plan]
    cases e : a.1.plan.isSome with
    | false => exact i
    | true =>
      rw [r.1.eq e]
      cases (c.packTxs a.1.pack).any fun y => c.docTx y == c.docTx x with
      | false => exact i | true => exact congrArg some r.2
end Tight
end LedgerRules.Criterion.TwoOrders.BlindTight
