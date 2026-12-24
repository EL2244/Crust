import LedgerRules.ProfileBoxPrune
import LedgerRules.ProfilePostLaw
import LedgerRules.EitherOrderOwn
/-! The either-order node (coreO) is a core of the recursive kind: what it owes integrity, liveness and the closure games. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W} {full : Bool}
variable (o P Hs low ar full) in
def extO : Ext o P Hs := let c := coreO o P Hs low ar full
  { extKw o P Hs low ar full with prove := c.prove, claims := c.claims, rq := ⟨c.SReq, (·.1), (c.sreq · 0), c.docSReq, fun _ => rfl⟩ }
theorem extO_core : coreX (extO o P Hs low ar full) = coreO o P Hs low ar full := rfl
theorem likeO (a : Faithful o P Hs ar) : Like (extO o P Hs low ar full) := have l := likeKw (low := low) a full
  ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem wireO (h : Wire (coreAt o P Hs low ar)) : Wire (coreO o P Hs low ar full) :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, r⟩ := wireKw h full
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun _ _ e => Prod.ext (a9 _ _ (Doc.cons.inj e).1) ((Laws.ws _ _).1 (Doc.cons.inj e).2), r⟩
def embO : Emb (extO o P Hs low ar full) := let M := embKw (low := low) (ar := ar) full
  ⟨M.f, M.w, M.need, M.rel, M.doc, fun e m => by obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact M.prove (hs := []) e' (mem_filter.1 m).1,
    nofun, M.store, M.agg, M.post⟩
theorem cl_aux {p : Plan W} (a : (dPlan p).Cl Q) (th : ∀ c ∈ p.q.cells, Q (o.H DomainTagNumber.co [p.tmp, c.z])) (i) :
    ((coreO o P Hs low ar full).docSReq ((coreO o P Hs low ar full).sreq p i)).Cl Q :=
  cl_cons.2 ⟨(cl_plan.1 a).2.1, cl_ws.2 (forall_mem_cons.2 ⟨(cl_plan.1 a).2.2.1.1, forall_mem_map.2 fun c m => th c (mem_of_mem_take m)⟩)⟩
theorem dutyO (V : Duty (coreW o P Hs low ar full true) E Q) (th : ∀ p : Plan W, (dPlan p).Cl Q → ∀ c ∈ p.q.cells, Q (o.H DomainTagNumber.co [p.tmp, c.z])) :
    Duty (coreO o P Hs low ar full) E Q :=
  have c : ∀ {ch}, ClChain (c := coreO o P Hs low ar full) Q ch → ClChain (c := coreW o P Hs low ar full true) Q (ch.map (·.1)) :=
    fun a => forall_mem_map.2 fun b m => (cl_cons.1 (a b m)).1
  { V with
    part := fun _ _ _ _ _ _ a b => V.part _ () _ _ _ _ a (c b), sreq := fun p i a => cl_aux a (th p a) i
    sign := fun p s z a => V.sign p s.1 z (cl_cons.1 a).1, claims := fun k a f m => V.claims k a f (mem_filter.1 m).1
    prove := fun _ _ _ _ _ _ _ _ _ _ a b p q r e => by
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have u := V.prove _ _ _ _ _ _ _ _ _ _ a (c b) p q r e'
      exact ⟨u.1, steps% (fun s m => u.2.1 s (mem_filter.1 m).1), u.2.2⟩
    job := fun _ _ _ _ _ _ b => V.job _ _ _ _ _ _ (c b), agg := fun _ _ _ _ _ b => V.agg _ _ _ _ _ (c b)
    ask := fun _ _ _ _ _ _ _ _ a b => V.ask _ () _ _ _ _ _ _ a (c b), serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil, accept := fun _ _ _ _ _ _ _ _ _ => cl_nil
    mkBlk := fun l _ _ => blkKw (ch := l) }
theorem sealO {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreO o P Hs low ar full) E Q O :=
  have V := sealKw h hv S full
  have md := fun {x τ} => madeK (E := E) (X := extO o P Hs low ar full) (x := x) (τ := τ)
  have c : ∀ {ch}, ClChain (c := coreO o P Hs low ar full) Q ch → ClChain (c := coreAt o P Hs low ar) Q (ch.map (·.1)) :=
    fun a => chainS h (List.forall_mem_map.2 fun b m => (cl_cons.1 (a b m)).1)
  { V with
    sign := fun p s => V.sign p s.1, claims := fun k a f m => V.claims k a f (mem_filter.1 m).1, made := fun _ τ m => S.made _ τ (md m)
    prove := fun _ _ _ _ _ _ _ _ _ m q _ b _ e => by
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have u := proveV (full := full) (ride := true) (hs := []) h hv S (md m) q (c b) e' rfl
      exact ⟨u.1, steps% (fun s m => u.2.1 s (mem_filter.1 m).1), u.2.2⟩
    shown := fun x τ m q c t => have u := S.shown _ τ (md m) q c t
      ⟨u.1, cl_aux u.1 (fun _ _ => h.co ..) _, fun _ _ _ _ => ⟨jobW (full := full) (ride := true) h u.1 fun j => cl_ws.1 (S.pak (x.p, j)) _ (.tail _ (.head _)), nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun, store := fun _ a => steps% (V.store _ a) }
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extO extKw)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U}
/-- steps that only make facts outside g can be left out -/
theorem runS_drop {F V Op : Type} [DecidableEq F] {R postF post ok} (g : F → Bool) (fl : Step F V Op → Bool) (f1 : ∀ f x, fl (.own f x) = true)
    (f2 : ∀ a b, fl (.via a b) = false) : ∀ (st : List (Step F V Op)) {tab tab' tb : List (F × V)},
    (∀ op ps f, .via op ps ∈ st → postF op ps = some f → g f = false) → (∀ f, g f = true → tab.find? (·.1 == f) = tab'.find? (·.1 == f)) →
    runS (W := W) R postF post ok tab st = some tb →
    ∃ tb', runS R postF post ok tab' (st.filter fl) = some tb' ∧ ∀ f, g f = true → tb.find? (·.1 == f) = tb'.find? (·.1 == f)
  | [], _, _, _, _, b, e => by cases e; exact ⟨_, rfl, b⟩
  | .own f x :: r, _, tab', _, a, b, e => by
    obtain ⟨s, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨e2, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨tb', u, v⟩ := runS_drop g fl f1 f2 r (tab' := (f, x) :: tab') (fun op ps f m => a op ps f (.tail _ m))
      (fun y q => by simp only [find?_cons, b y q]) e
    exact ⟨tb', by simp only [filter_cons, f1, if_true, runS, e1, Option.bind_some, e2, u], v⟩
  | .via op ps :: r, _, tab', _, a, b, e => by
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨e2, e⟩ := Option.ite_none_right_eq_some.1 e
    have n := a op ps _ (.head _) (beq_iff_eq.1 (Bool.and_eq_true_iff.1 e2).1)
    obtain ⟨tb', u, v⟩ := runS_drop g fl f1 f2 r (tab' := tab') (fun op ps f m => a op ps f (.tail _ m))
      (fun z q => by rw [find?_cons_of_neg (by rintro h; rw [beq_iff_eq.1 h, q] at n; cases n), b z q]) e
    exact ⟨tb', by simp only [filter_cons, f2, u]; simpa using u, v⟩
theorem keyed_noS : ∀ {l : List (FactW W)} {r fs}, keyed l r = some fs → ∀ f ∈ fs, f.kept = true := by
  intro l r
  fun_induction keyed l r with
  | case1 x l v r ih => intro fs h; obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact forall_mem_cons.2 ⟨rfl, forall_mem_cons.2 ⟨rfl, ih a⟩⟩
  | case2 => nofun
  | case3 f l r n1 n2 ih =>
    intro fs h; obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h
    refine forall_mem_cons.2 ⟨?_, ih a⟩
    rcases f with (_ | x | _) | _ | _ <;> try rfl
    cases r; exact (n2 _ rfl rfl).elim; exact (n1 _ _ _ rfl rfl).elim
  | case4 => intro _ h; cases h; nofun
  | case5 => nofun
def lvO (full) : Lv (extO o P Hs low (arch o P Hs) full) := let L := lvKw (o := o) (P := P) (Hs := Hs) (low := low) full
  { pk := (·.1), emb x := .k (.v x), embW := .k, keys := keysW o, like := Safe.X.likeO (Safe.X.arch_faithful o P Hs), ar := rfl
    txs _ := rfl, mk1 := L.mk1, mk0 := L.mk0, again := L.again, agg := L.agg, wit := L.wit, sign := L.sign, few := L.few
    inv h := by
      obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 h
      exact let ⟨st, a, b⟩ := L.inv (hs := []) e; ⟨st, a, fun x v m => mem_filter.2 ⟨b x v m, rfl⟩⟩
    goes := fun hP _ ch p _ _ _ an ws fee dp _ _ _ ss co tab ok h e eb pv hR nd sg fk ap => by
      obtain ⟨k, st, tb, fs, a, b, c, d, u, v, z⟩ := L.goes hP ss co tab ok h e eb pv hR nd sg fk ap
      have n : ∀ f ∈ fs, FactW.kept f = true := by
        obtain ⟨_, _, q⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨_, q, y⟩ := Option.map_eq_some_iff.1 q
        cases (Prod.mk.inj (Prod.mk.inj y).2).1; exact keyed_noS q
      obtain ⟨tb', r1, r2⟩ := runS_drop (tab' := tab) FactW.kept isOwn (fun _ _ => rfl) (fun _ _ => rfl) st (fun op ps f m q => by
        rw [← length_map (as := ch) (·.1)] at pv
        cases a.symm.trans (congrArg (Option.map _) (congrArg (Option.map _) pv))
        rcases mem_append.1 m with m | m
        · obtain ⟨_, m, y⟩ := mem_map.1 m; obtain ⟨_, _, rfl⟩ := mem_map.1 (mem_filter.1 m).1; cases y
        · obtain ⟨_, _, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ := mem_flatMap.1 m
          cases (Option.ite_none_right_eq_some.1 q).2; rfl) (fun _ _ => rfl) c
      refine ⟨k, _, tb', fs, congrArg (Option.map _) a, b, r1, fun f m => ?_, u, fun f m => mem_filter.2 ⟨v m, n f m⟩,
        fun lk q => z lk fun g m => (q g m).trans (congrArg (Option.map _) (r2 g (n g m)).symm)⟩
      obtain ⟨x, q⟩ := look_mem (c := coreX (extKw o P Hs low (arch o P Hs) full)) (d (mem_filter.1 m).1)
      exact mem_map_of_mem (f := (·.1)) (LedgerRules.look_mem (c := coreX (extKw o P Hs low (arch o P Hs) full))
        ((congrArg (Option.map _) (r2 f (mem_filter.1 m).2).symm).trans q)) }
end LedgerRules.ChainCircuits.Variants
