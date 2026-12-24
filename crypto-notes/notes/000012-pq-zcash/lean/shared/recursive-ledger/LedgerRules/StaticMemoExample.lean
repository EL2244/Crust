import LedgerRules.StaticMemoCredit
import LedgerRules.SafeNonVacuity
/-! Non-vacuity of PS.pressed, kernel-checked on a hash with collisions and a toy KEM: A deposits, restores from keys and chain,
    and pays B from what it credits (two cells, one filler). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS List
set_option maxRecDepth 100000
def kS : Kit Nat := { kitN mix with P := { P0 with own := false }, ok := { P0_ok with }, hl := fun _ => rfl, slot := fun N => .plain N rfl }
def toy : PS Nat := ⟨1, 1, 2, 1, fun s => [mix 300 [s.1]], fun _ => true, fun ek m => ([m ^^^ mix 301 ek], mix 302 (m :: ek)),
  fun s c => mix 302 [c.headD 0 ^^^ mix 301 [mix 300 [s.1]], mix 300 [s.1]], (· ^^^ ·), id, fun _ c => c.length == 1⟩
theorem toy_law : Law kS.o toy := ⟨fun a k => by simp [toy, Nat.xor_assoc], fun _ _ => rfl, by decide, by decide⟩
theorem toy_ok (s m) : ¬ toy.Fails s m := fun b => b (by simp [toy, Nat.xor_assoc])
def cd (sd : Nat) : Card Nat := ((enrol1 kS.o kS.P (fun s => (s + 1, s + 2)) 1 sd 0).map (·.1)).getD ⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩
def au (sd : Nat) := (cd sd).avk kS.o 1 sd
def vr (sd : Nat) := (cd sd).view kS.o sd
def jB := toy.issue kS.o (toy.key kS.o (vr 2) 0 0) 5
def send (s : Scn Nat) (r : PS.Ask Nat) (fee : Nat) : Option (Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat)) := do
  let (p, ys) ← toy.build kS.o kS.P box true .ofNat (fun _ => true) (au 1) (vr 1) (kS.P.x s.ch.length) r
  let (b, s) ← { s with log := (p.au, p.q.msg kS.o kS.P) :: s.log }.prove kS (HS kS) (fun j => (pakV kS.o (au 1) (vr 1) j).nk) p fee
  pure (s.mine [b], p.q, ys)
def tale : Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat) := Option.getD (do
  let s := (← send {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).1
  send s ⟨(found kS.o kS.P [toy] (au 1) (vr 1) s.ch).map fun g => ((0, g.j), g.nt), [(toy.adr kS.o kS.P (au 2) (vr 2) jB, 30, [42])], 0, 5, 62, {}, 0, 78⟩ 2)
  ({}, ⟨⟨0, [], 0, 0, 0, 0, 0, []⟩, 0, [], [], none⟩, [])
def more := devC (NS kS).sc (au 1) tale.2.1 ++ tale.2.2.flatMap (fpC kS.o toy ·.a)
def tS : BT Nat := eval% BT.of kS (calls kS more tale.1)
def shown := press kS.o kS.P 1 1 (toy.chk kS.o kS.P tale.2.2) (cd 1) ((cd 1).tag kS.o 1 1) none tale.2.1
theorem tale_ok : ∃ b ∈ bodies tale.1.ch, ∃ r, shown = some r ∧ r.1.ins.length = 2 ∧ b.As.length = 2 ∧ b.memo.length = 3 + 2 * 8 ∧
    (∃ g ∈ toy.incoming kS.o kS.P (toy.key kS.o (vr 2) 0 0) (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) b, g.nt.v = 30 ∧ g ∈ toy.sent kS.o kS.P (vr 1) b) ∧
    (∃ g ∈ toy.scan kS.o kS.P (au 1) (vr 1) b, g.nt.v = 62) ∧ ∃ g ∈ toy.change kS.o kS.P (au 1) (vr 1) b, g.nt.v = 3 := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex (k := kS) (s := tale.1) (by decide +kernel) more).of_nc (BT.nc (t := tS) (by decide +kernel))
  have k : (shown.any fun r => (bodies tale.1.ch).any fun b => r.1.txid == b.m kS.o kS.P && r.1.ins.length == 2 && b.As.length == 2 &&
    b.memo.length == 19 && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 30 && tale.2.2.any fun y => y.a == toy.adr kS.o kS.P (au 2) (vr 2) jB &&
      x.2.fp == toy.fp kS.o y.a) && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 62 && x.2.kept) && r.1.chg.any fun n => (atFee n b.fee.toNat).v == 3) = true := by
    decide +kernel
  simp only [Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨r, pr, b, mb, ⟨⟨⟨⟨⟨e, i⟩, a⟩, l⟩, x, mx, v, y, my, ey, f⟩, u, mu, w, kp⟩, n, cn, vn⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ mb)
  have sb : more ⊆ calls kS more tale.1 := fun _ m => mem_append_left _ (mem_append_right _ m)
  have fc : ∀ y ∈ tale.2.2, fpC kS.o toy y.a ⊆ calls kS more tale.1 := fun y m _ q => sb (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩))
  obtain ⟨p1, _, p3⟩ := pressed (N' := NS kS) c c toy_law (H.body z mz).1 pr (fun _ m => sb (mem_append_left _ m)) fc e
  refine ⟨_, mb, r, pr, i, a, l, ?_, let ⟨g, m, q⟩ := (p1 u mu).1 (.inl kp); ⟨g, m, q ▸ w⟩, let ⟨g, m, q⟩ := p3 n cn; ⟨g, m, q ▸ vn⟩⟩
  obtain ⟨t, _⟩ | ⟨g, s, q, _, _, t⟩ := (p1 x mx).2
  · exact (c.nc.ne (fc y my (.head _)) (f.symm.trans t)).elim
  · have k := fc y my; rw [ey] at k f
    exact ⟨g, ((t (au 2) (vr 2) jB has_idx k f).2.2 (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) rfl).resolve_right
      fun ⟨_, _, bad⟩ => toy_ok _ _ bad, q ▸ v, s⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.tale_ok
