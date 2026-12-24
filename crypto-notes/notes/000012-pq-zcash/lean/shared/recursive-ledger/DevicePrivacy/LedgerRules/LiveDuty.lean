import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.LedgerRules.WalletDerivability
import LedgerRules.SafeKnow
import LedgerRules.SafeMeets
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! What honest code writes stays inside any closed set of words; knowledge on terms and the full coalition. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W}

theorem mem_sortOn {α} {lt : W → W → Bool} {f : α → Doc W} {l a} : a ∈ Doc.sortOn lt f l ↔ a ∈ l := (mergeSort_perm _ _).mem_iff
theorem ite_some {α} {p : Prop} [Decidable p] {a : Option α} {y} (h : (if p then a else none) = some y) : p ∧ a = some y := by
  split at h; exact ⟨‹_›, h⟩; cases h
theorem postQ {op : W × LWit W U Bool} {ps f} (h : Q op.1) (k : ∀ f ∈ ps, DQ Q (dFact f)) (e : postF o P op ps = some f) :
    DQ Q (dFact f) := by
  unfold postF at e; split at e
  · cases (ite_some e).2
    have := dq_vfact.1 (k _ (.head _))
    exact dq_vfact.2 ⟨forall_mem_cons.2 ⟨h, (forall_mem_cons.1 this.1).2⟩, this.2⟩
  · cases e
theorem aggQ {a : Arch W (Hs.S W)} {op} {l : List (Pack W)} {y} (h : ∀ an ∈ a.ancs, Q (an.word o P)) (k : ∀ x ∈ l, DQ Q (dPack x))
    (e : agg o P a op l = some y) : DQ Q (dPack y.1) := by
  refine dq_pack.2 fun t m => ?_
  unfold agg at e; split at e
  · cases (ite_some e).2
    obtain ⟨x, mx, m⟩ := mem_flatten.1 m; exact dq_pack.1 (k x mx) t m
  · cases e; exact dq_pack.1 (k _ (.head _)) t (mem_filter.1 m).1
  · obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨u, q, rfl⟩ := mem_map.1 m
    exact ⟨(dq_pack.1 (k _ (.head _)) u q).1, h _ (mem_of_getElem? ea)⟩
  · cases e
theorem DQ.shut (c : Closed o Q) {p : Plan W} (h : DQ Q (dPlan p)) : DQ Q (dPlan (p.shut o)) := by
  obtain ⟨d, r⟩ := dq_plan.1 h; obtain ⟨a, b, e, _⟩ := dq_draft.1 d
  exact dq_plan.2 ⟨dq_draft.2 ⟨a, forall_mem_cons.2 ⟨c.zero, forall_mem_cons.2 ⟨r.2.1.1, (forall_mem_cons.1 (forall_mem_cons.1 b).2).2⟩⟩, e, nofun⟩, r⟩
section
variable (c : Closed o Q) (pl : PubLaw o P Hs) (vp : VirtPub o P)
include c vp
theorem joinQ {p : Plan W} {l od p'} (h : DQ Q (dPlan p)) (e0 : (coreR o P Hs low).join p l od = some p') : DQ Q (dPlan p') := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 (ite_some e0).2
  obtain ⟨d, r, _⟩ := dq_plan.1 h; obtain ⟨a, b⟩ := dq_draft.1 d; have a := dq_hd.1 a
  exact (c.close vp e (dq_draft.2 ⟨dq_hd.2 ⟨a.1, a.2.1, (dq_hd.1 r.req.1).2.2⟩, b⟩)).shut c
theorem partQ {ks : Acct → PK W} {dk ch} {q : Req (Note W) W} {co z} (e0 : (coreR o P Hs low).part ks dk ch q co = some z) (hz : Q (co 0))
    (k : Q (ks (0, 0)).au ∧ Q (ks (0, 0)).hk) (i : ∀ y ∈ q.ins, DQ Q (dNote y.2) ∧ Q (ks y.1).bl)
    (t : ∀ y ∈ q.outs, Q y.1 ∧ Q y.2.2) (g : Q q.chg) (m : AllQ Q q.memo) : DQ Q (dPlan z.1) := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  obtain ⟨d, e1, e⟩ := Option.bind_eq_some_iff.1 e
  exact c.close vp e (c.draft e1 hz k i t g m)
include pl
/-- the job is written from the plan and the nullifier keys of its spends -/
theorem jobQ {ks : Acct → PK W} {ch : List (Blk W)} {p : Plan W} {ss f d} (h : DQ Q (dPlan p)) (k : ∀ j, p.Key j → Q (ks (0, j)).nk) :
    DQ Q ((coreR o P Hs low).job ks ch p ss f d).1 := by
  refine dq_dl.2 fun s m => ?_
  cases e : prove o P Hs (arch o P Hs ch) (fun j => (ks (0, j)).nk) p [] f (ch.length - d) with
  | none => erw [e] at m; cases m
  | some y =>
    obtain ⟨an, ws, _, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    obtain ⟨w, mw, i, _, _, rfl | rfl⟩ := st s (by erw [e] at m; exact m)
    · exact (dq_job c).2 ⟨c.vfact (bodyQ c pl vp hw h k _ _) c.zero i, ((wits_mem hw w mw).2.2.2 c vp h).2 k⟩
    · exact dq_nil
theorem core_duty (hP : P.Ok) (law : Sound o P Hs) (kn : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x)
    (co : ∀ t i, Q (E.coin t i)) (me : ∀ t i, Q (E.memo t i)) (ns : ∀ k, Q (E.nseed k))
    (ks : ∀ p j, let k := pak o box (E.seed p) j; Q k.au ∧ Q k.bl ∧ Q k.nk ∧ Q k.hk) : Duty (coreR o P Hs low) E Q where
  knows := kn
  coin := co
  memo := me
  nseed := ns
  pk a := c.h2 (c.u (c.h2 (ks a.1 a.2).1 (ks _ _).2.1)) (c.h1 (ks _ _).2.2.1)
  pak a := dq_ws.2 (forall_mem_cons.2 ⟨c.h2 (ks a.1 a.2).1 (ks _ _).2.1, forall_mem_singleton.2 (ks _ _).2.2.1⟩)
  host a := dq_ws.2 (by simp only [forall_mem_cons]; exact let ⟨x, y, z, v⟩ := ks a.1 a.2; ⟨x, y, z, v, nofun⟩)
  disk0 := dq_nil
  part p _ _ q _ _ _ _ r k e := ⟨partQ c vp e (k 0) ⟨(ks p 0).1, (ks p 0).2.2.2⟩
    (fun y m => ⟨r.1 _ (mem_map_of_mem m), (ks p _).2.1⟩) r.2.1 r.2.2.1 r.2.2.2, dq_nil, dq_nil⟩
  join _ _ _ _ h _ e := joinQ c vp h e
  close _ _ _ h := h
  sreq _ _ h := (dq_plan.1 h).2.1
  sign p s z h e := by
    cases (ite_some e).2
    intro y m; dsimp only at m; split at m
    · exact mem_singleton.1 m ▸ ⟨(ks p 0).1, c.h2 (c.m (DQ.req h).1) (c.u (c.n2 ..))⟩
    · cases m
  made p f h n m := by
    obtain ⟨d, r, _⟩ := dq_plan.1 h
    rcases mem_append.1 m with m | m
    · have m : n ∈ Plan.outs p := m
      unfold Plan.outs at m; split at m
      · obtain ⟨a, q, rfl⟩ := mem_map.1 m
        obtain ⟨x, mx, m⟩ := mem_flatMap.1 (mem_filter.1 q).1
        exact (dq_act.1 ((dq_cell.1 (r.req.2 x mx)).1 a m)).1
      · obtain ⟨a, q, e⟩ := mem_filterMap.1 m
        obtain ⟨y, rfl, e1⟩ := Option.bind_eq_some_iff.1 e
        split at e1 <;> cases e1
        exact (dq_act.1 ((dq_draft.1 d).2.2.2 y q).1).1
    · obtain ⟨k, q, rfl⟩ := mem_map.1 m; exact c.chg r (Option.mem_toList.1 q) f
  prove p _ ch x _ _ f d _ z _ h k _ _ e0 := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨an, ws, ea, hw, ek, st⟩ := prove_mem (k := y.1) (st := y.2) e
    have a := (archOk hP law ch).wordQ c pl (archQ h).1 (archQ h).2 (mem_of_getElem? ea)
    have b := bodyQ c pl vp hw k (fun j _ => (ks p j).2.2.1) (P.x an.n) f
    refine ⟨cl_pp.2 ⟨dq_pack.2 (ek ▸ forall_mem_singleton.2 ⟨b, a⟩), cl_leaf (co ..) (ek ▸ forall_mem_singleton.2 (c.m (dq_body.1 b).1))⟩, fun s m => ?_, dq_nil⟩
    obtain ⟨w, _, i, _, _, rfl | rfl⟩ := st s m
    · exact c.vfact b a i
    · exact c.sfact (dq_body.1 b).1 i
  post op ps f h k e := postQ (dq_w.1 (dq_cons.1 h).1) k e
  claims _ h := c.facts (cl_pp.1 h).1
  job p _ _ _ _ _ _ h _ := ⟨jobQ c pl vp h fun j _ => (ks p j).2.2.1, nofun⟩
  agg ch op l _ z h k e0 := by
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    exact cl_pp.2 ⟨dq_pack.2 fun t m => dq_pack.1 (aggQ (fun _ => (archOk hP law ch).wordQ c pl (archQ h).1 (archQ h).2)
      (forall_mem_map.2 fun x u => (cl_pp.1 (k x u)).1) e) t (mem_sortOn.1 m), cl_pT fun x u => (cl_pp.1 (k x u)).2⟩
  mkBlk _ _ _ h := dq_dl.2 fun k m => let ⟨x, u, e⟩ := mem_map.1 (mem_sortOn.1 m); e ▸ (cl_pp.1 (h x u)).1
  ask _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨dq_dl.2 fun _ _ => dq_n, dq_nil⟩
  serve _ _ _ _ _ _ e := nomatch e
  absorb _ _ _ _ _ _ _ := dq_nil
  accept _ _ _ _ _ _ _ _ _ := dq_nil
end

/-- Knowledge is closed under hashing and holds every well-formed word (G) of its base; atoms are well formed. -/
structure Knows (o : Ops W) (E : Env W) (G : W → Prop) : Prop where
  mem : ∀ K x, x ∈ K → G x → E.knows K x = true
  cl : ∀ K, Closed o (E.knows K · = true)
  good : Closed o G
  out : ∀ K x, E.knows K x = true → G x
  atom : (∀ p, G (E.seed p)) ∧ (∀ t i, G (E.coin t i)) ∧ (∀ t i, G (E.memo t i)) ∧ ∀ k, G (E.nseed k)
theorem knows_top (h : ∀ k x, E.knows k x = true) : Knows o E fun _ => True :=
  ⟨fun _ _ _ _ => h .., fun _ => ⟨fun _ _ _ => h .., fun _ => h ..⟩, ⟨fun _ _ _ => trivial, fun _ => trivial⟩, fun _ _ _ => trivial, by simp⟩
def word : Term → Prop | .nil => False | .cons .. => False | _ => True
theorem knows_sym {accts roles lt} : Knows (symOps lt) (symEnv accts roles lt) word where
  mem K x m g := by cases x <;> simp_all [symEnv, Term.known, Term.built, word]
  cl K := ⟨fun t xs h => by
    have : Term.built K.contains true (.ofList xs) = true := by
      induction xs with
      | nil => rfl
      | cons a r ih => exact Bool.and_eq_true_iff.2 ⟨h a (.head _), ih fun x m => h x (.tail _ m)⟩
    exact Bool.or_eq_true_iff.2 (.inr this), fun _ => rfl⟩
  good := ⟨fun _ _ _ => trivial, fun _ => trivial⟩
  out K x h := by cases x <;> first | trivial | cases h
  atom := ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
variable {G : W → Prop}
theorem Knows.dq (k : Knows o E G) {K d} (g : DQ G d) (s : d.words ⊆ K) : DQ (E.knows K · = true) d := fun x m => k.mem K x (s m) (g x m)
theorem Knows.keys (k : Knows o E G) (p j) : let x := pak o box (E.seed p) j; G x.au ∧ G x.bl ∧ G x.nk ∧ G x.hk :=
  have f := fun {x} (h : G x) a b => k.good.h3 (t := DomainTagNumber.key) h (k.good.num a) (k.good.num b)
  have v := f (k.atom.1 p) (4 : Nat) (0 : Nat)
  ⟨k.good.h1 (k.good.h1 (k.atom.1 p)), f v _ _, f v _ _, f v _ _⟩
theorem Knows.duty (k : Knows o E G) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) :
    Duty (coreR o P Hs low) E G := core_duty k.good pl vp hP law (fun K x _ => k.out K x) k.atom.2.1 k.atom.2.2.1 k.atom.2.2.2 k.keys
end DevicePrivacy.LedgerRules.ChainCircuits
namespace DevicePrivacy.LedgerRules
/-- MeetsNC for coalitions whose knowledge is closed: free terms, and the coalition that writes any word -/
def MeetsK (D : Design) (mde : Mode) (g : Game)
    (calls : (W : Type) → [DecidableEq W] → (o : Ops W) → Env W → List (Move (D W o)) → List (Safe.Call W)) : Prop :=
  ∀ (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) G, EnvOk o E → ChainCircuits.Knows o E G →
    ∀ ms w, run E (World.start (D W o)) ms = some w → Safe.NC o.H (o.num 0) (calls W o E ms) → win mde E w g = false
theorem MeetsK.all {D : Design} {mde g calls} (h : MeetsK D mde g calls) (j : ∀ (W : Type) [DecidableEq W] (o : Ops W), (D W o).joint = false := by intros; rfl) :
    MeetsAll D mde g 0 (2 ^ 256) 1 fun W _ o E ms => (calls W o E ms).map fun a => .h a.1 a.2 := by
  intro W _ o E k l p t s _ co n ms w r a
  refine break_of_not_nc fun c => ?_
  rw [winJ_solo _ _ _ _ (j W o), h W o E _ ⟨fun a b x y e => Int.ofNat_inj.1 (n a b (by omega) (by omega) (by omega) (by omega) e), t, l, p, s, co⟩
    (ChainCircuits.knows_top k) ms w r c] at a
  cases a
theorem MeetsK.sym {D mde g calls} (h : MeetsK D mde g calls) : Solo D mde g := fun lt _ _ ms w t r =>
  h Term (symOps lt) _ _ (envOk_sym t) ChainCircuits.knows_sym ms w r (nc_sym lt _)
end DevicePrivacy.LedgerRules
