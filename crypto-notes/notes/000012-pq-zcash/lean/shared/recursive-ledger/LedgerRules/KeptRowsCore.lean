import LedgerRules.SyncServiceGame
import LedgerRules.KeptLiveness
import LedgerRules.ServiceCoreKind
/-! The kept-rows design as a value of Core. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W} {full : Bool}
variable (o P em Hs e low ar full) in
def extBE : Ext o P Hs := let c := coreBE o P em Hs e low ar full
  { extEK o P em Hs e low ar full with Ask := c.Ask, docAsk := c.docAsk, want := c.want, ask := c.ask, serve := c.serve }
theorem extBE_core : coreX (extBE o P em Hs e low ar full) = coreBE o P em Hs e low ar full := rfl
theorem likeBE (a : Faithful o P Hs ar) : Like (extBE o P em Hs e low ar full) := have l := likeEK (em := em) (e := e) (low := low) (full := full) a
  ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem wireBE (h : Wire (coreV o P em Hs low ar)) : Wire (coreBE o P em Hs e low ar full) :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _⟩ := wireEK (e := e) (full := full) h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun ch a b co q =>
    Prod.ext (congrArg (List.map liftK) (congrArg Prod.fst ((wireL h).2.2.2.2.2.2.2.2.2.2.2.2.2 (List.map Prod.fst ch) a b co q))) rfl⟩
theorem serve_subB {ch q co s} (m : s ∈ ((coreBE o P em Hs e low ar full).serve ch q co).1) : s ∈ (coreEK o P em Hs e low ar full).store ch :=
  let ⟨_, a, b⟩ := mem_map.1 m; mem_map.2 ⟨_, serve_sub (low := low) (co := co) a, b⟩
theorem dutyBE (nf : ∀ p (a : Acct) n t m j, (dNote n).Cl Q → let k := pak o box (E.seed p) a.2
      m = PK.mkk o P k n ∨ (∃ i, m = o.H DomainTagNumber.co [PK.mkk o P k n, o.num i]) ∨ (∃ i, m = E.coin t i) → Q (Hs.Nf (val o) m j))
    (D : Duty (coreEK o P em Hs e low ar full) E Q) : Duty (coreBE o P em Hs e low ar full) E Q :=
  { D with
    prove := fun _ k _ _ _ _ _ _ t _ a b p q r e => have u := D.prove _ k _ _ _ _ _ _ t _ a b p q r e; ⟨u.1, steps% u.2.1, u.2.2⟩
    ask := fun p _ _ y _ _ t _ _ _ g _ e => by cases e; exact ⟨cl_ask fun m j => nf p y.1 y.2 t m j g, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
theorem sealBE {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreBE o P em Hs e low ar full) E Q O :=
  have V := sealEK (em := em) (e := e) (full := full) h hv S
  have md := fun {x τ} => madeK (E := E) (X := extBE o P em Hs e low ar full) (x := x) (τ := τ)
  { V with
    made := fun _ τ m => S.made _ τ (md m)
    prove := fun _ _ _ _ _ _ _ _ _ m q _ b _ g => have u := proveH (hs := []) (em := em) (e := e) (full := full) h hv S (md m) q b g; ⟨u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t; ⟨u.1, cl_auxK (em := em) (e := e) (low := low) (ar := ar) (full := full) u.1 (h.co ..) x.p, fun _ _ _ _ =>
      ⟨jobE (em := em) (e := e) (low := low) (ar := ar) (full := full) (ride := true) (ss := x.sigs) h u.1 fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _)), nofun⟩⟩
    steps := fun _ _ _ a _ s m => by have := V.store _ a s (serve_subB m); cases s <;> exact this
    store := fun _ a => steps% (V.store _ a)
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ e => by cases e; exact ⟨cl_ask fun m j _ => h.nf m j, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
def embBE : Emb (extBE o P em Hs e low ar full) := let M := embEK (o := o) (P := P) (em := em) (Hs := Hs) (e := e) (low := low) (ar := ar) (full := full)
  ⟨M.f, M.w, @M.need, @M.rel, @M.doc, @M.prove, fun m => M.store (serve_subB m), @M.store, @M.agg, @M.post⟩
theorem refee_B {lt P em Hs low ar accts roles mde} {w : World (coreX (extBE (symOps lt) P em Hs e low ar full))} (fa : Faithful (symOps lt) P Hs ar) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : win mde (symEnv accts roles lt) w .refee = false :=
  refee_X (likeBE fa) embBE (fun _ _ _ h S => sealBE h hv S) hP hv nf st r
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extBE)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {full : Bool}
def lvBE : Lv (extBE o P em Hs e low (arch o P Hs) full) := let L := lvEK (o := o) (P := P) (em := em) (Hs := Hs) (e := e) (low := low) (full := full)
  { pk := (·.1), emb x := .k (.v x), embW := .k, keys := keysE o P, like := Safe.X.likeBE (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 := L.mk1, inv := @L.inv, wit := L.wit, sign := L.sign, few := L.few, agg := @L.agg, mk0 := L.mk0, again := L.again, goes := @L.goes }
end LedgerRules.ChainCircuits.Variants
