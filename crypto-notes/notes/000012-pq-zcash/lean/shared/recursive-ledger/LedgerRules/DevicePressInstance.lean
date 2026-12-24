import LedgerRules.JoinedLiveness
import LedgerRules.SeedStory
/-! The hypotheses of build_give, and those of Built.sign, hold together at the standard settings, with a toy hash, KEM and signer: one note of 100 pays 60 to a stranger, with a cap of 5. -/
namespace LedgerRules.ChainCircuits.DevicePress.Example
open Safe Safe.Demo List SingleDevice TransparentLane
set_option maxRecDepth 100000
/-- cubing modulo 2^255 - 19 after each word -/
def hash (t : Nat) (l : List W4) : W4 := .ofNat (l.foldl (fun a x => (a + x.toNat + 1) ^ 3 % (2 ^ 255 - 19)) ((t + 2) ^ 41 % (2 ^ 255 - 19)))
abbrev o : Ops W4 := oH hash
abbrev P : Par := .stdFour
def nt : Prim := { id := 1, H := hash }
def KL (_ : Nat) (s : W4) : W4 × W4 := (hash 900 [s], hash 901 [s])
abbrev Y : Vs W4 := .inl SeedStory.toyS
def B : Branch W4 := { par := P, au := .sc, r := 2, tmax := 2, cc := false, shares := false, memo := [(Y, true)], pin := .z }
def T : Table W4 := ⟨[B], SeedStory.toyS, 8⟩
def sd : W4 := sub o (acctSeed nt 1) 0 [o.num (0 : Nat)]
def vr : W4 := ChainCircuits.key o sd 4 0
def Q : Quo W4 := ⟨1, [KL B.alg sd], o.H DomainTagNumber.hv [vr]⟩
def au : W4 := Q.au o B.d
def payee : Adr W4 := Y.s.adr o P (o.num 21) (o.num 22) (Y.s.idx (o.num 5))
def r : PS.Ask W4 := ⟨[((0, 3), ⟨(pakV o au vr 3).pk o P, o.num 31, o.num 32, 100⟩)], [(payee, 60, [o.num 7])], 0, 5, 35, ⟨0, 60⟩, zero o, o.num 77⟩
/-- the user names the payee, value and text, the cap, the deadline and the total -/
def M : Means W4 := { src := au, pay := [(Y.s.fp o payee, 60, [o.num 7])], cap := 5, out := 0, tip := 0, till := 60, last := -1, lane := zero o, total := some 100 }
def plan := DefaultFormat.build o P box Y low (fun _ => true) au vr 0 r []
def fine (y : Plan W4 × List (Payee W4)) : Bool := let D := meanC o P Y y.2 au vr r.chg y.1.q
  clean o o.H (Demo.tabOf o.H D) D && y.1.q.hd.As.length ≤ 2 && sumV (y.1.q.acts true) == 100 && 4 ≤ D.length
theorem fine_ok : plan.any fine = true := by decide +kernel
theorem row : T.at? P.branch = some B := by
  have : T.ok = true := by decide +kernel
  simp only [Table.at?, this]; rfl
attribute [local irreducible] hash
theorem law : PS.Law o Y.s :=
  have L := PS.law_bytes (o := o) rfl (g := 1) (t := 1) (K := SeedStory.toyS) (by decide); ⟨L.xor, L.un, by decide, by decide⟩
theorem fine_inv {p ys} (f : fine (p, ys) = true) : Meant o P Y au 0 r p.q M ∧ NC o.H (zero o) (meanC o P Y ys au vr r.chg p.q) := by
  obtain ⟨f, -⟩ := Bool.and_eq_true_iff.1 f; obtain ⟨f, v⟩ := Bool.and_eq_true_iff.1 f; obtain ⟨n, l⟩ := Bool.and_eq_true_iff.1 f
  have l : p.q.hd.As.length ≤ 2 := of_decide_eq_true l
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, by decide⟩, .refl _, ⟨by decide, by show _ ≤ (2 : Int); omega⟩, ⟨rfl, by decide, rfl⟩,
    .inl ⟨by decide, by decide, by decide⟩, .inl (congrArg some (beq_iff_eq.1 v).symm)⟩, clean_nc n⟩
theorem holds : ∃ cd en, Holds nt KL 1 o T B Q vr 0 (.idx 0) cd en :=
  let ⟨cd, en, _, h⟩ := give_one (nt := nt) (KL := KL) (c := cfNet nt 0 []) (occ := fun _ _ _ => true) (seed := 1) (i := 0) row (by decide); ⟨cd, en, h⟩
theorem keyed : ∀ y ∈ r.ins, y.2.pk = (pakV o (Q.au o B.d) vr y.1.2).pk o P := fun _ z => by cases mem_singleton.1 z; rfl
theorem valued : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0 := fun _ z => by cases mem_singleton.1 z; exact .inr (show (60 : U) ≠ 0 by decide)
/-- the plan is what the user means, no listed call collides, and the device signs it once under the account's key -/
theorem meant_signed (c occ) : ∃ p ys cd en, plan = some (p, ys) ∧ Meant o P Y au 0 r p.q M ∧ NC o.H (zero o) (meanC o P Y ys au vr r.chg p.q) ∧
    Holds nt KL 1 o T B Q vr 0 (.idx 0) cd en ∧
    give nt o T KL c occ 1 (.idx 0) (.pay M none none) P.branch (.press cd en ys p.q none) = some (.sigs [((Q.ks.getD 0 (zero o, zero o)).1, p.q.msg o P)] []) :=
  let ⟨(p, ys), e, f⟩ := (Option.any_eq_true ..).1 fine_ok; let ⟨m, nc⟩ := fine_inv f; let ⟨cd, en, h⟩ := holds
  ⟨p, ys, cd, en, e, m, nc, h, build_give (Au := box) (low := low) (live := fun _ => true) (x := 0) (r := r) (os := []) stdFour_ok (opsQuad_num 1 .z .z QuadByteHash.p12) row rfl rfl
    (.head _) (fun _ z _ => mem_singleton.1 z) law rfl h (by decide) (by decide) e keyed nofun valued ⟨rfl, rfl, rfl⟩ (.inl (by decide)) (by decide) nc m (.inr ⟨rfl, by decide⟩)⟩
/-- a user who means another value does not mean this plan -/
theorem not_meant (q) : ¬ Meant o P Y au 0 r q { M with pay := [(Y.s.fp o payee, 61, [o.num 7])] } := fun m => by
  have := perm_singleton.1 m.pay
  exact absurd (congrArg (·.map (·.2.1)) this) (by decide)
/-- the same payment from a note under the single key of the seed -/
def sole : PS.Ask W4 := { r with ins := [((0, 3), ⟨(pakV o (box.au o sd) vr 3).pk o P, o.num 31, o.num 32, 100⟩)] }
theorem sole_ok : (SeedStory.toyS.build o P box false low (fun _ => true) (box.au o sd) vr 0 sole).isSome = true := by decide +kernel
/-- the hypotheses of Built.sign: the plan is built, spends one note and is signed once -/
theorem built_signed : ∃ q ck p all f, Built o P box (fun a => pakV o (box.au o sd) vr a.2) (fun j => (pakV o (box.au o sd) vr j).nk) 0 q ck p all f ∧ q.ins.length = 1 ∧
    sign o P box (fun _ => SReq.plain) sd p.q = some (p.q.display o P, [(p.au, p.q.msg o P)]) := by
  obtain ⟨⟨p, ys⟩, e⟩ := Option.isSome_iff_exists.1 sole_ok
  obtain ⟨_, _, q, all, f, a, b, -⟩ := PS.build_built (rg := True) stdFour_ok e (fun y m => by cases mem_singleton.1 m; rfl) fun _ y m => by cases mem_singleton.1 m; decide
  have i : q.ins = sole.ins := (PS.req_inv a).1
  have t : p.q.tau = none := (b.au.resolve_right fun u => cons_ne_nil _ _ (i.symm.trans u.1)).2.1
  exact ⟨_, _, p, all, f, b, congrArg length i, (b.sign stdFour_ok rfl).trans (by rw [t]; rfl)⟩
end LedgerRules.ChainCircuits.DevicePress.Example
#print axioms LedgerRules.ChainCircuits.DevicePress.Example.meant_signed
#print axioms LedgerRules.ChainCircuits.DevicePress.Example.built_signed
