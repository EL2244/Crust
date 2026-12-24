import ServiceJoin.GlueSoundness
import RecursiveNode.InstanceObjects
import ServiceJoin.LeafStamping
import ListChild.ChildCallDomains
/-! Join: the cache objects (hs, hv over the service child, up, dv), each given by its checks and one fill: once with what the child attests, once on the log with the decode of the object's own run. -/
set_option autoImplicit false
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
variable (x : Ob) (I : Inst) (D : Cs W4) (P : LedgerRules.ChainCircuits.Par) (E : Nat → W4) {ns : List Nat} {d : Nat}
def UpJ : Prop := x.1.g.kids = 2 ∧ ∃ v, GJ I (Jn.upR E) x [] [] v ∧ ListInstance.upL I.o v ⊆ D
def DvJ : Prop := x.1.g.kids = 1 ∧ ∃ m v, GJ I (Jn.dvR E m) x [] [] v ∧ ListInstance.dvL I.o P v m ⊆ D
/-- hv but for the child -/
def HvJ (r : List Nat) (u : Vars W4 U Bool) : Prop := x.1.g.kids = 0 ∧ (1042, (hR true).port (val I.o) u) ∈ D ∧
  ∃ m bs v, GJ I (Jn.hvR P E m) x bs r v ∧ Opn I 1042 D x bs r ∧ (1042, v.w 1 :: pws (val I.o) v) ∈ D ∧ ListInstance.hvL I.o P v m ⊆ D
/-- what the service child attests: a run from in (port j) to out (port j + 4) -/
def KidJ (o : LedgerRules.Ops W4) (d : Nat) (u : Vars W4 U Bool) : Prop := ∀ j < 4, u.b j = true → Jn.Srv o d D (u.n j) (u.w (1 + j)) (u.w 0) (u.w (1 + (j + 4)))
variable {x I D P E} (s : Fill x) (f : FreeJ I.o realC) (k : Frm x ns) (hE : ∀ k ≤ 8, CachedHistory.cw (val I.o) E k = emp I.o k)
include s f k hE
theorem UpJ.keeps (h : UpJ x I D E) : x.Keeps (Jn.Der I.o P true d 5 D) := fun t => by
  obtain ⟨n, v, g, a⟩ := h
  obtain ⟨y, h⟩ := s.gj f (Jn.up_nat _) (bs := []) nofun g k (by omega)
  rw [Cfg.ks, n] at h t; have q := cons.inj (cons.inj h.2.2).2
  obtain ⟨z, u, w⟩ := Jn.up_step hE h (by rw [q.1]; exact t _ (.head _)) (by rw [(cons.inj q.2).1]; exact t _ (.tail _ (.head _))) a
  exact (cons.inj u).1 ▸ w
theorem DvJ.keeps (h : DvJ x I D P E) : x.Keeps (Jn.Der I.o P true d 5 D) := fun t => by
  obtain ⟨n, m, v, g, a⟩ := h
  obtain ⟨y, h⟩ := s.gj f (Jn.dv_nat _ _) (bs := []) nofun g k (by omega)
  rw [Cfg.ks, n] at h t; have q := cons.inj (cons.inj h.2.2).2
  obtain ⟨z, u, w⟩ := Jn.dv_step hE h (by rw [q.1]; exact t _ (.head _)) a
  exact (cons.inj u).1 ▸ w
theorem HvJ.keeps (hP : P.Ok) (nc : NC I.o.H (zero I.o) D) {r u} (h : HvJ x I D P E r u) (e : Shows x r ((hR true).out (val I.o) u)) (kid : KidJ D I.o d u) : x.Keeps (Jn.Der I.o P true d 5 D) := fun _ => by
  obtain ⟨n, b, m, bs, v, g, op, a, c⟩ := h
  obtain ⟨y, h⟩ := s.gj f (Jn.hv_nat _ _ _) (s.bits nc (l := [u.w 0]) (hr := u.w 0) (ports := (range 8).map (frow u)) op rfl b e) g k (by omega)
  rw [Cfg.ks, n, e] at h
  have t := hs_tie I.num nc a b (cons.inj (cons.inj h.2.2).2).1
  have p := fun j l => LedgerRules.ChainCircuits.Row.mk.inj (map_inj_left.1 t.2 j (mem_range.2 l))
  obtain ⟨z, u, w⟩ := Jn.hv_step hP hE h (fun j l => by
    have ⟨a, b, c, _⟩ := p j (by omega); rw [t.1, (cons.inj a).1, (cons.inj b).1, (cons.inj c).1, (cons.inj (p (j + 4) (by omega)).1).1]; exact kid j l) c
  exact (cons.inj u).1 ▸ w
end CompiledCircuits.FrameRows
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
section
variable {o : LedgerRules.Ops W4} {P : LedgerRules.ChainCircuits.Par} {v : Vars W4 U Bool} {D : Cs W4}
def PlL (l : Cs W4) : Prop := ∀ c ∈ l, Pl c.1
theorem PlL.wf {l} (t : PlL l) (s : l ⊆ D) : l ⊆ wf D := fun c m => wf_pl (s m) (t c m)
theorem un_pl (f : CachedHistory.Un W4) : Pl (f.c o).1 := by unfold CachedHistory.Un.c; split <;> simp [Pl]
theorem ev_pl : ∀ p x, ∀ c ∈ FilledTables.evL o x p, Pl c.1
  | [], _ => nofun | _ :: p, _ => forall_mem_cons.2 ⟨by unfold CachedHistory.st; split <;> simp [ca, Pl], ev_pl p _⟩
theorem full_pl (g) : ∀ k i, ∀ c ∈ FilledTables.fullL o g k i, Pl c.1
  | 0, _ => nofun | k + 1, _ => forall_mem_cons.2 ⟨by simp [ca, Pl], forall_mem_append.2 ⟨full_pl g k _, full_pl g k _⟩⟩
theorem cs_pl (x t L u) : ∀ c ∈ (Jn.Ft.im x t L u).cs o, Pl c.1 := forall_mem_cons.2 ⟨(by decide : Pl 1046), forall_mem_cons.2 ⟨un_pl _, forall_mem_singleton.2 (un_pl _)⟩⟩
theorem pg_pl (f g) : ∀ c ∈ ListInstance.pgL o v f g, Pl c.1 := by simp only [ListInstance.pgL, forall_mem_append]; exact ⟨full_pl _ _ _, full_pl _ _ _, ev_pl _ _, ev_pl _ _⟩
theorem up_pl : PlL (ListInstance.upL o v) := by
  simp only [PlL, ListInstance.upL, forall_mem_cons, forall_mem_append, forall_mem_flatMap]; have a : Pl 1025 := by decide
  exact ⟨a, a, a, pg_pl _ _, fun _ _ => ⟨(by decide : Pl 1046), un_pl _, un_pl _, un_pl _, ev_pl _ _⟩⟩
theorem dv_pl {n} : PlL (ListInstance.dvL o P v n) := by
  simp only [PlL, ListInstance.dvL, ListInstance.wkL, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map]; have a : Pl 1025 := by decide
  exact ⟨a, a, pg_pl _ _, fun _ _ => ⟨(by decide : Pl 1046), un_pl _, cs_pl _ _ _ _, cs_pl _ _ _ _, ev_pl _ _, fun _ _ => (by decide : Pl 1045)⟩⟩
theorem hv_wf {n} (s : ListInstance.hvL o P v n ⊆ D) : ListInstance.hvL o P v n ⊆ wf D := by
  simp only [ListInstance.hvL, cons_subset, append_subset] at s ⊢
  exact ⟨wf_pl s.1 (by decide : Pl DomainTagNumber.an), cr_wf s.2.1, lift_wf s.2.2.1, PlL.wf (forall_mem_append.2 ⟨full_pl _ _ _, forall_mem_map.2 fun _ _ => (by decide : Pl 1026)⟩) s.2.2.2.1, PlL.wf (forall_mem_flatMap.2 fun _ _ => cs_pl _ _ _ _) s.2.2.2.2⟩
end
variable (c : Cfg) (h : c.ts = 1) (G : Lg) (D : Cs W4)
/-- an object of the cache tier; Bt = hs or hv -/
def CObjJ (Bt : Ob → Prop) (y : O2) : Prop := Fk y ∧ y.1.1.pub ∧ (Bt y.1 ∨ FrameRows.Fill y.1 ∧ (UpJ y.1 (c.IQ h) D c.Eb ∨ DvJ y.1 (c.IQ h) D c.P c.Eb))
def BtLJ (x : Ob) : Prop := FrameRows.Fill x ∧ ∃ p L, let u := wit L decW x.2; let r := (p.port.map (·.2)).take 4
  c.CkQ (hR false) x p L ∧ HsJ x (c.IQ h) D c.P c.Eb r u ∧ CachedHistory.Kid (c.IQ h).o c.P true 13 D (u.w 0) ((range 8).map (frow u)) false ∨
  (∃ j gh m g, c.checkJ (hR true) x.1.b x.1.cap j p L gh m g = true) ∧ HvJ x (c.IQ h) D c.P c.Eb r u ∧ KidJ D (c.IQ h).o 13 u
/-- x is filled on G, hv (hR true) is checked on it, D holds the calls of its decode on G -/
def KjK (x : Ob) (p : Prog) (L : Lay) : Prop := OnG G x ∧ ∃ j gh m g, c.checkJ (hR true) x.1.b x.1.cap j p L gh m g = true ∧ ∀ T, c.DecJK G (x.2 ∘ m.c) T → (c.tabJ T).calls (oj h) ⊆ D
def BtKJ (x : Ob) : Prop := ∃ p L, let u := wit L decW x.2; let r := (p.port.map (·.2)).take 4
  c.KqK G D (c.IQ h).o (hR false) x p L ∧ HsJ x (c.IQ h) D c.P c.Eb r u ∨ c.KjK h G D x p L ∧ HvJ x (c.IQ h) D c.P c.Eb r u
def GoodJ (pk : W4) (G : Lg) : Prop := Con G ∧ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkJ R b cap j p L gh m g = true → DownJK b cap L m G h R
def FitJ (net : UInt64) (chid : W4) (P : LedgerRules.ChainCircuits.Par) (v : Dial) : Prop := c.nt = net ∧ c.chid = chid ∧ c.P = P ∧ c.two = 0 ∧ 13 = v.d ∧ 8 = v.m
variable {c h G D}
attribute [local irreducible] HiddenChildVerifier.checkAsk HiddenChildVerifier.okAll BinaryPolyTest.omOk HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk Rel.checkCL
theorem CObjJ.wf {Bt Bt' : Ob → Prop} {y : O2} (f : Bt y.1 → Bt' y.1) : c.CObjJ h D Bt y → c.CObjJ h (wf D) Bt' y := .imp_right <| .imp_right <| .imp f <| .imp_right <| .imp
  (fun ⟨n, v, g, a⟩ => ⟨n, v, g, up_pl.wf a⟩) fun ⟨n, m, v, g, a⟩ => ⟨n, m, v, g, dv_pl.wf a⟩
theorem BtKJ.loc (lg : GoodQ c.chid G ∧ GoodJ c.chid G) (tw : c.two = 0) (hP : c.P.Ok) {x} : c.BtKJ h G D x → c.BtLJ h (wf D) x
  | ⟨p, L, .inl ⟨⟨o, _, _, _, _, k, u⟩, b⟩⟩ => have ⟨T, z, _, i⟩ := lg.1.2 c h rfl _ _ _ _ _ _ _ _ _ (h_nat false) k _ o.1 o.2.1 o.2.2; have i := ((CkQ.cut tw ⟨_, _, _, _, k⟩).2.2.1 _ _ _ i).2 _ _ rfl rfl
    ⟨lg.1.1.fill o, p, L, .inl ⟨⟨_, _, _, _, k⟩, hsJ_wf b, _, i, wf_Q (rows_wf ((innerQuad_iff _ true 13 hP ..).1 i).1.1) (u T z)⟩⟩
  | ⟨p, L, .inr ⟨⟨o, _, _, _, _, k, u⟩, a, b, m, bs, v, e, f, g, s⟩⟩ => have ⟨T, z, i⟩ := lg.2.2 c h rfl _ _ _ _ _ _ _ _ _ (h_nat true) k _ o.1 o.2.1 o.2.2; have n : Pl 1042 := by decide
    ⟨lg.1.1.fill o, p, L, .inr ⟨⟨_, _, _, _, k⟩, ⟨a, wf_pl b n, m, bs, v, e, opn_wf n f, wf_pl g n, hv_wf s⟩, fun j l =>
      i _ _ rfl rfl _ (Subset.trans (calls_j _) (wf_mono (u T z))) j l (frow _ j) (frow _ (j + 4)) (by rw [getElem?_map, getElem?_range (by omega)]; rfl) (by rw [getElem?_map, getElem?_range (by omega)]; rfl)⟩⟩
theorem CObjJ.keeps (tw : c.two = 0) (hP : c.P.Ok) (nc : NC (c.IQ h).o.H (zero (c.IQ h).o) D) {y} (k : c.CObjJ h D (c.BtLJ h D) y) : Fk y ∧ y.1.1.pub ∧ Frm y.1 y.2.1 ∧ y.1.Keeps (Jn.Der (c.IQ h).o c.P true 13 5 D) := by
  obtain ⟨k, u, ⟨s, p, L, ⟨q, b, t⟩ | ⟨⟨_, _, _, _, q⟩, b, t⟩⟩ | ⟨s, q⟩⟩ := k <;> have f := s.frm k.1 k.2.1 <;> refine ⟨k, u, f, ?_⟩
  · obtain ⟨-, -, -, _, _, _, q⟩ := q.cut tw; exact b.keeps s (freeJ c h) f empJ hP nc (s.leaf (h_nat false) q).2 t
  · simp only [checkJ, Bool.and_eq_true] at q; exact b.keeps s (freeJ c h) f empJ hP nc (s.leaf (I := c.IQ h) (h_nat true) q.1.1.1.1.1).2 t
  · exact q.elim (·.keeps s (freeJ c h) f empJ) (·.keeps s (freeJ c h) f empJ)
section
variable {net : UInt64} {chid : W4} {P : LedgerRules.ChainCircuits.Par} {v : Dial} (w : c.FitJ net chid P v)
include w h
theorem FitJ.real : RealOn (opsQuadK net chid chid QuadByteHash.p12) realC c.cv decW encW := by obtain ⟨rfl, rfl, -⟩ := w; exact (c.IQ h).real
theorem FitJ.stamp (lg : GoodQ chid G ∧ GoodJ chid G) {sg lk rr a vs as m} {ob cl : List O2} : let o := opsQuadK net chid chid QuadByteHash.p12; ¬ Brk net chid false o.H (wf D) → Ctx o P v.d v.m 5 (wf D) vs as → (∀ y ∈ ob, c.ObjJ h D (c.PayK h G D) sg lk rr a cl y) →
    (∀ y ∈ cl, c.CObjJ h D (c.BtKJ h G D) y) → Links (cl.map (·.1)) → liftC o (lifts ((ob.flatMap (·.2.2)).flatMap (·.base))) ⊆ wf D → ¬ LostHeader kA m (ob ++ cl) →
    (∀ cv re, ∀ y ∈ ob, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ P (outQuad P true v.d v.m) sg lk rr a 1 kA y) ∧ TwoLoose o P v.d v.m 5 (wf D) vs as ((ob.flatMap (·.2.2)).flatMap (·.base)) := by
  obtain ⟨rfl, rfl, rfl, t, d, e⟩ := w; rw [← d, ← e]
  exact fun n x g k l f z => (stampJ t (nc_led n) x (fun y m => (g y m).wf fun f p => (PayK.loc lg.1 rfl t f p).wf x.1) (fun y m => ((k y m).wf (BtKJ.loc lg t x.1)).keeps t x.1 (nc_led n)) l f z).imp_left fun z _ _ => z
end
variable (pk : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
include q hQ
/-- one cipher, each child at all Q calls; the bounds add -/
theorem bothJ : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (GoodQ pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) ∧ GoodJ pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅))) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140 + 1 / 2 ^ 160) + Q ^ 2 / 2 ^ 256) :=
  (Ideal.Pr_mono _ fun _ => not_and_or.1).trans ((Ideal.Pr_or ..).trans ((add_le_add (goodQ pk q A hQ) ((Ideal.Pr_mono _ fun ω => mt fun d => ⟨conK A ω, d⟩).trans (allJK pk q A hQ))).trans (le_of_eq (by ring))))
end CompiledCircuits.Cfg
