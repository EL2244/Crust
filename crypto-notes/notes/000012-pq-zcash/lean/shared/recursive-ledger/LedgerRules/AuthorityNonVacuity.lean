import LedgerRules.SafeNonVacuity
import LedgerRules.SafeDevice
import LedgerRules.SafeStamp
import LedgerRules.NonMalleability
/-! Non-vacuity of Cx.authority, Cx.same_id, merge_sub, cut_sub, nonmal_two: a whole-range press (auth_oneWord), two presses on two ranges (auth_V). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
variable {W : Type} [DecidableEq W] (k : Kit W) (s : Story W)
def devs : List (Call W) := s.reqs.flatMap (fun r => devC (NS k).sc (box.au k.o r.1) r.2) ++ keyC k.o (kA k)
/-- every logged pair under A's word comes from a device run -/
def logOk : Bool := s.log.all fun y => y.1 != (kA k).au || s.reqs.any fun r =>
  (sign k.o k.P box (fun _ _ => true) r.1 r.2).isSome && r.2.tau.isNone && r.2.msg k.o k.P == y.2
def Auth' : Prop := ∃ z ∈ ZZ k s, far k s z = true ∧
  (∃ r ∈ s.reqs, r.2.hd = z.b.toHd ∧ nA k s ∈ r.2.acts true ∧ Shown k.o k.P z r.2) ∧ ∃ y ∈ s.ver, y.1.fee ≠ z.b.fee ∧
    ((verZ k s y).mv k.o k.P).ins = (z.mv k.o k.P).ins ∧ ((verZ k s y).mv k.o k.P).outs = (z.mv k.o k.P).outs
variable {k s}
theorem auth (g : Good k s (devs k s)) (l : logOk k s = true) : Auth' k s := by
  obtain ⟨z, mz, fz, m, pk, y, my, fee, em, h, _⟩ := g.pay
  have c := g.bare.1; have hz := (g.chain.1.body z mz).1
  have d : devs k s ⊆ D1 k s (devs k s) := fun _ a => mem_append_left _ (mem_append_right _ (by simp [extra, a]))
  simp only [devs, append_subset] at d
  obtain ⟨a, ma, ea⟩ := mem_map.1 m
  obtain ⟨msg, sg, au⟩ := c.authority hz ma d.2 (ea ▸ pk)
  have := all_eq_true.1 l _ sg
  simp only [bne_self_eq_false, Bool.false_or, any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at this
  obtain ⟨r, mr, ⟨⟨⟨_, _⟩, q⟩, tn⟩, e⟩ := this
  have i := c.same_id c h hz em
  exact ⟨z, mz, fz, ⟨r, mr, ea ▸ (au _ _ _ (c.sign q fun _ a => d.1 (mem_flatMap.2 ⟨r, mr, a⟩)).2.2 tn e).2⟩, y, my, fee, i.2.1, i.2.2.1⟩
def uW : BT Nat := eval% cert kitL (devs kitL (sty kitL))
def uV : BT Nat := eval% cert kitV (devs kitV (sty kitV))
theorem auth_oneWord : Auth' kitL (sty kitL) := auth (pre_oneWord.good (t' := uW) (by decide +kernel)) (by decide +kernel)
theorem auth_V : Auth' kitV (sty kitV) := auth (pre_V.good (t' := uV) (by decide +kernel)) (by decide +kernel)
/-- (lo, hi, conditions, unopened) of the presses whose body is on chain, newest first -/
def shape (k : Kit Nat) : List (Nat × Nat × Nat × Nat) := let s := sty k
  (s.reqs.filter fun r => (bodies s.ch).any (·.toHd == r.2.hd)).map fun r => (r.2.lo, r.2.hi, r.2.conds.length, (r.2.display k.o k.P).rest)
theorem shapes : shape kitL = [(0, 1, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0), (0, 1, 0, 0)] ∧
    shape kitV = [(0, 1, 0, 0), (0, 1, 0, 0), (1, 2, 0, 2), (0, 1, 0, 3), (0, 1, 0, 0)] := by
  decide +kernel
/-- by Shown.complete -/
theorem complete_oneWord : ∃ z ∈ ZZ kitL (sty kitL), far kitL (sty kitL) z = true ∧ ∃ r ∈ (sty kitL).reqs, r.2.acts true ~ (z.mv kitL.o kitL.P).ins ∧
    (r.2.acts false ++ r.2.conds.map (·.nt)).map (svn kitL.o) ~ (z.mv kitL.o kitL.P).outs :=
  have g : ∀ r ∈ (sty kitL).reqs, (r.2.display kitL.o kitL.P).rest = 0 := by decide +kernel
  let ⟨z, m, f, ⟨r, mr, hd, _, s⟩, _⟩ := auth_oneWord; let c := s.complete hd (g r mr); ⟨z, m, f, r, mr, c.1, c.2.1⟩
/-- merge_sub and cut_sub, on the two bodies of the last block -/
def ag := agg (kitN mix).o P0 (arch (kitN mix).o P0 (HS (kitN mix)) (sty (kitN mix)).ch.tail)
def ks : List (Pack Nat) := ((sty (kitN mix)).ch.headD []).flatten.map ([·])
theorem stamps : ∃ u, ag .merge ks = some u ∧ u.1 = ks.flatten ∧ u.1.length = 2 ∧ ∃ v, ag .cut (u.1 :: ks.tail) = some v ∧ v.1 <+ u.1 ∧ v.1.length = 1 := by
  obtain ⟨u, e, h⟩ := (Option.any_eq_true ..).1 (by decide +kernel : (ag .merge ks).any (fun u => u.1.length == 2 &&
    (ag .cut (u.1 :: ks.tail)).any (·.1.length == 1)) = true)
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  exact ⟨u, e, merge_sub e, h.1, h.2.imp fun _ v => ⟨v.1, cut_sub v.1, v.2⟩⟩
/-- nonmal_two: one plan, proved at index 1 with fee 1 and at index 2 with fee 2 -/
structure Two (W : Type) extends Scn W where
  (y z : Body W × Nat × W)
  hn : List (HN W)
  ns : List (Note W)
variable (k) (x : Two W)
abbrev FT := Fam.const box (NS k) k.ok
def forms : Option (Two W) := do
  let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60)] (-60) 0 (pk 1 0) 2)
  let (b, s) ← s.prove k (HS k) (nks k 1) p 0; let n ← p.dr.outs[0]?
  let (p, s) ← ((s.mine [b]).idle 2).plan k 1 (pay k [(1, n)] [(pk 2 1, 45), (pk 1 0, 10)] 0 5 (pk 1 0) 0)
  let (y, s) ← s.prove k (HS k) (nks k 1) p 1; let (z, s) ← (s.idle 2).prove k (HS k) (nks k 1) p 2
  pure ⟨s, ← y.head?, ← z.head?, [(kA k, n)], atFee (← p.q.chg k.o k.P) 1 :: p.dr.outs⟩
def DT := hdC k.o x.y.1.toHd ++ hdC k.o x.z.1.toHd ++ x.hn.flatMap (·.calls ((FT k).N 0).sc 4) ++ x.ns.flatMap (noteC k.o) ++
  (x.X.map (0, ·)).flatMap fun y : Nat × _ => witC ((FT k).N y.1).sc.core y.2
def PreT (t : BT W) : Prop := (x.y.1.fee ≠ x.z.1.fee ∧ x.y.1.x ≠ x.z.1.x ∧ (∃ n ∈ x.hn, ∃ g ∈ x.y.1.pairs, n.hit k.o k.P (HS k) 4 g = true) ∧
    (∃ n ∈ x.ns, n.cm k.o ∈ x.y.1.pairs.map (·.1)) ∧ ∃ n ∈ x.ns, x.y.1.cmF = n.cm k.o) ∧ bareOk k x.toScn = true ∧ covers k x.toScn [x.y, x.z] = true ∧
  t.ok k (DT k x) = true ∧ (∀ c ∈ (arch k.o k.P (HS k) (x.ch.drop 2)).st.cks k.P (HS k).exp x.y, c.2 = true) ∧
  (∀ c ∈ (arch k.o k.P (HS k) x.ch).st.cks k.P (HS k).exp x.z, c.2 = true) ∧ x.y.1.m k.o k.P = x.z.1.m k.o k.P ∧ x.z.1.x.toNat < 4 ∧
  ∀ n ∈ x.hn, n.2.pk = n.1.pk k.o k.P
set_option synthInstance.maxSize 1000 in
instance (t) : Decidable (PreT k x t) := by unfold PreT; infer_instance
theorem two_of {t} (h : (forms k).any (PreT k · t) = true) : ∃ x, forms k = some x ∧ PreT k x t ∧ Follows k.o k.P (HS k) 4 x.hn x.ns x.y.1 x.z.1 := by
  obtain ⟨x, e, h⟩ := (Option.any_eq_true ..).1 h; have h := of_decide_eq_true h
  have ⟨_, b, cv, n, c1, c2, em, j, pk⟩ := h
  obtain ⟨⟨_, ch⟩, _, g, _⟩ := bareOk_iff b
  obtain ⟨_, c0, _⟩ := Chain.suffix ((take_append_drop 2 x.ch).symm ▸ ch)
  simp only [covers, all_eq_true, contains_iff_mem] at cv
  have nc := BT.nc n; rw [DT, ← append_nil (_ ++ x.ns.flatMap (noteC k.o))] at nc
  refine ⟨x, e, h, (nonmal_two (F := FT k) (t := 0) (u := 0) (Sg := (· ∈ x.log)) k.ok k.num (((c0.spec k.ok (NS k).toSound).cks (NS k).toSound).1 (c0.arch.1 ▸ c1))
    (((ch.spec k.ok (NS k).toSound).cks (NS k).toSound).1 (ch.arch.1 ▸ c2)) em j pk fun _ a m f q => ?_).of_nc nc⟩
  have : a.1 = 0 ∧ a.2 ∈ [x.y, x.z] := by simp only [mem_cons, not_mem_nil, or_false] at m ⊢; rcases m with rfl | rfl <;> simp
  obtain ⟨v, mv, rfl⟩ := mem_map.1 (cv _ this.2 f q)
  exact ⟨v.2, mem_map.2 ⟨v, mv, by rw [this.1]⟩, g v mv⟩
def tT : BT Nat := eval% BT.of (kitN mix) (((forms (kitN mix)).map (DT (kitN mix))).getD [])
theorem two_forms : ∃ x, forms (kitN mix) = some x ∧ PreT (kitN mix) x tT ∧ Follows (kitN mix).o P0 (HS (kitN mix)) 4 x.hn x.ns x.y.1 x.z.1 :=
  two_of _ (by decide +kernel)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.auth_oneWord
#print axioms LedgerRules.Safe.Demo.auth_V
#print axioms LedgerRules.Safe.Demo.stamps
#print axioms LedgerRules.Safe.Demo.two_forms
