import LedgerRules.SyncServiceNode
import LedgerRules.NodeAsCore
/-! The node with a service is a core like the recursive design's. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W}
variable (o P em Hs low ar) in
def extL : Ext o P Hs := let c := coreL o P em Hs low ar
  { extV o P em Hs low ar with Ask := c.Ask, docAsk := c.docAsk, want := c.want, ask := c.ask, serve := c.serve }
theorem extL_core : coreX (extL o P em Hs low ar) = coreL o P em Hs low ar := rfl
theorem likeL (a : Faithful o P Hs ar) : Like (extL o P em Hs low ar) := have l := likeV (em := em) (low := low) a
  ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem wireL (h : Wire (coreV o P em Hs low ar)) : Wire (coreL o P em Hs low ar) :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun ch ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ co e => by
    have e := Doc.cons.inj (Doc.cons.inj e).2; have f := Doc.cons.inj e.2
    cases Int.natCast_inj.1 (Doc.n.inj e.1); cases Int.natCast_inj.1 (Doc.n.inj f.1)
    have g := (Laws.dl_iff Laws.ancs _ _).1 (Doc.set.inj (Doc.cons.inj f.2).1)
    simp only [coreL, Lst.items, g]⟩
theorem serve_sub {ch q co s} (m : s ∈ ((coreL o P em Hs low ar).serve ch q co).1) : s ∈ (ar ch).store o P Hs :=
  let ⟨_, _, e⟩ := mem_filterMap.1 m; mem_of_find?_eq_some e
/-- an ask shows tags only -/
theorem cl_ask {k n b pl co} (h : ∀ m j, m = PK.mkk o P k n ∨ (∃ i, m = o.H DomainTagNumber.co [PK.mkk o P k n, o.num i]) ∨ (∃ i, m = co i) → Q (Hs.Nf (val o) m j)) :
    ((listAsk o P Hs k n b pl co).doc o).Cl Q := by
  refine cl_cons.2 ⟨cl_dl.2 fun _ _ => cl_n, cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_map.2 fun l m => ?_, cl_nil⟩⟩⟩⟩
  replace m := mem_mergeSort.1 m
  unfold listAsk at m; dsimp only at m; split at m
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 m
    refine cl_dl.2 (forall_mem_map.2 fun j _ => cl_cons.2 ⟨cl_n, cl_w.2 (h _ _ ?_)⟩)
    rcases mem_append.1 mx with a | a
    · exact .inl ((mem_ite a).elim mem_singleton.1 nofun)
    · obtain ⟨i, _, rfl⟩ := mem_map.1 a
      split; exact .inr (.inl ⟨_, rfl⟩); exact .inr (.inr ⟨_, rfl⟩)
  · cases m
theorem dutyL (nf : ∀ p (a : Acct) n t m j, (dNote n).Cl Q → let k := pak o box (E.seed p) a.2
      m = PK.mkk o P k n ∨ (∃ i, m = o.H DomainTagNumber.co [PK.mkk o P k n, o.num i]) ∨ (∃ i, m = E.coin t i) → Q (Hs.Nf (val o) m j))
    (D : Duty (coreV o P em Hs low ar) E Q) : Duty (coreL o P em Hs low ar) E Q :=
  { D with
    prove := fun _ k _ _ _ _ _ _ t _ a b p q r e => have u := D.prove _ k _ _ _ _ _ _ t _ a b p q r e; ⟨u.1, steps% u.2.1, u.2.2⟩
    ask := fun p _ _ y _ _ t _ _ _ g _ e => by cases e; exact ⟨cl_ask fun m j => nf p y.1 y.2 t m j g, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
theorem sealL {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreL o P em Hs low ar) E Q O :=
  have V := sealV (em := em) h hv S
  have s := fun {k} => cl_S (k := k) h; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  have md := fun {x τ} => madeK (E := E) (X := extL o P em Hs low ar) (x := x) (τ := τ)
  { V with
    made := fun x τ m => S.made _ τ (md m)
    prove := fun x τ dk _ _ _ _ co _ m q a b r e => have u := S.prove _ τ dk _ _ _ _ co _ (md m) q a (c b) (fun k m => s.1 (r k m)) e
      ⟨s.2 u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q g s => have u := S.shown _ τ (md m) q g s; ⟨u.1, u.2.1, fun _ f d a => u.2.2 _ f d (c a)⟩
    steps := fun _ _ _ a _ s m => by have := S.store _ (c a) s (serve_sub m); cases s <;> exact this
    store := fun _ a => steps% (S.store _ (c a))
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ e => by cases e; exact ⟨cl_ask fun m j _ => h.nf m j, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extL)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U}
def lvL : Lv (extL o P em Hs low (arch o P Hs)) := let L := lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)
  { pk := id, emb := .v, embW := id, keys _ := [], like := Safe.X.likeL (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 := L.mk1, inv := @L.inv, wit := L.wit, sign := L.sign, few := L.few, agg := @L.agg, mk0 := L.mk0, again := L.again, goes := @L.goes }
end LedgerRules.ChainCircuits.Variants
