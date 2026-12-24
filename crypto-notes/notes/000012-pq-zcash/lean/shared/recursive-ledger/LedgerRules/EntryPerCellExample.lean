import LedgerRules.EntryPerCellCheck
import LedgerRules.DiversifiedKemExample
/-! Non-vacuity of Vs.pressed: C = 2, two inputs, two payees, three cells, one void output, one filler. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS List
set_option maxRecDepth 100000
def sendC (s : Scn Nat) (r : PS.Ask Nat) (fee : Nat) : Option (Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat)) := do
  let (p, ys) ← Vs.build kS.o kS.P box (.inr td) .ofNat (fun _ => true) (au 1) (vr 1) (kS.P.x s.ch.length) r
  let (b, s) ← { s with log := (p.au, p.q.msg kS.o kS.P) :: s.log }.prove kS (HS kS) (fun j => (pakV kS.o (au 1) (vr 1) j).nk) p fee
  pure (s.mine [b], p.q, ys)
def taleC : Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat) := Option.getD (do
  let s := (← sendC {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).1
  sendC s ⟨(foundD kS.o kS.P [.inl toy, .inr td] (au 1) (vr 1) s.ch).map fun g => ((0, g.j), g.nt), [(td.adr kS.o kS.P (au 2) (vr 2) jBD, 30, [42]), (adB 6, 20, [43])], 0, 5, 42, {}, 0, 78⟩ 2)
  ({}, ⟨⟨0, [], 0, 0, 0, 0, 0, []⟩, 0, [], [], none⟩, [])
def moreC := devC (NS kS).sc (au 1) taleC.2.1 ++ taleC.2.2.flatMap (fpC kS.o td.s ·.a)
def tSC : BT Nat := eval% BT.of kS (calls kS moreC taleC.1)
def shownC := press kS.o kS.P 1 1 (Vs.chk kS.o kS.P (.inr td) taleC.2.2) (cd 1) ((cd 1).tag kS.o 1 1) none taleC.2.1
theorem tale_okC : ∃ b ∈ bodies taleC.1.ch, ∃ r, shownC = some r ∧ r.1.ins.length = 2 ∧ b.As.length = 3 ∧ b.memo.length = 3 + 3 * 9 ∧ (∃ x ∈ r.1.outs.zip r.2.1, Vs.Void kS.o x.1 x.2) ∧
    (∃ g ∈ td.incoming kS.o kS.P (td.s.key kS.o (vr 2) 0 0) (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) b, g.nt.v = 30 ∧ g ∈ td.s.sent kS.o kS.P (vr 1) b) ∧
    (∃ g ∈ td.scan kS.o kS.P (au 1) (vr 1) b, g.nt.v = 42) ∧ ∃ g ∈ td.s.change kS.o kS.P (au 1) (vr 1) b, g.nt.v = 3 := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex (k := kS) (s := taleC.1) (by decide +kernel) moreC).of_nc (BT.nc (t := tSC) (by decide +kernel))
  have k : (shownC.any fun r => (bodies taleC.1.ch).any fun b => r.1.txid == b.m kS.o kS.P && r.1.ins.length == 2 && b.As.length == 3 &&
    b.memo.length == 30 && (r.1.outs.zip r.2.1).any (fun x => x.2.fp == zero kS.o && x.2.first) && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 30 && taleC.2.2.any fun y => y.a == td.adr kS.o kS.P (au 2) (vr 2) jBD &&
      x.2.fp == td.s.fp kS.o y.a) && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 42 && x.2.kept) && r.1.chg.any fun n => (atFee n b.fee.toNat).v == 3) = true := by
    decide +kernel
  simp only [Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨r, pr, b, mb, ⟨⟨⟨⟨⟨⟨e, i⟩, a⟩, l⟩, x0, m0, f0, g0⟩, x, mx, v, y, my, ey, f⟩, u, mu, w, kp⟩, n, cn, vn⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ mb)
  have sb : moreC ⊆ calls kS moreC taleC.1 := fun _ m => mem_append_left _ (mem_append_right _ m)
  have fc : ∀ y ∈ taleC.2.2, fpC kS.o td.s y.a ⊆ calls kS moreC taleC.1 := fun y m _ q => sb (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩))
  obtain ⟨p1, _, p3⟩ := Vs.pressed (V := .inr td) (N' := NS kS) c c td_law (H.body z mz).1 pr (fun _ m => sb (mem_append_left _ m)) fc e
  refine ⟨_, mb, r, pr, i, a, l, ⟨x0, m0, (p1 x0 m0).resolve_left fun h => by rw [h.2 f0] at g0; cases g0⟩, ?_, let ⟨g, m, q⟩ := ((p1 u mu).resolve_right fun h => by rw [h.2.2] at kp; cases kp).1.1 (.inl kp); ⟨g, m, q ▸ w⟩, let ⟨g, m, q⟩ := p3 n cn; ⟨g, m, q ▸ vn⟩⟩
  obtain ⟨t, _⟩ | ⟨g, s, q, _, _, t⟩ := ((p1 x mx).resolve_right fun h => by rw [h.1] at v; cases v).1.2
  · exact (c.nc.ne (fc y my (.head _)) (f.symm.trans t)).elim
  · have k := fc y my; rw [ey] at k f
    exact ⟨g, ((t (au 2) (vr 2) jBD has_idx k f).2.2 (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) rfl).resolve_right
      fun ⟨_, _, bad⟩ => td_ok _ (td_law.lt has_idx) _ _ bad, q ▸ v, s⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.tale_okC
