import LedgerRules.EitherVersionCredit
import LedgerRules.StaticMemoExample
/-! Non-vacuity of PD.pressed, kernel-checked on a hash with collisions and a toy KEM (correct, not secret): A deposits under a toy static version, restores from keys
    and chain with both versions, and pays B under a toy diversified version (two cells, one filler); B's two addresses share no word and one trial serves both. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS List
set_option maxRecDepth 100000
def td : PD Nat := ⟨2, 2, 2, 1, fun sd j sg => [sd ^^^ mix 300 [j, sg]], (· % 2 ^ 247),
  fun j ek m ad => (j ^^^ mix 301 [m, ad] % 2 ^ 128, [m ^^^ mix 302 [ek.getD 1 0 ^^^ mix 300 [j, ek.headD 0], ad], mix 303 (m :: ad :: j :: ek)]),
  fun sd ad c => let m := c.2.headD 0 ^^^ mix 302 [sd, ad]; (c.1 ^^^ mix 301 [m, ad] % 2 ^ 128, m), fun m ad j pk => mix 304 [m, ad, j, pk], (· ^^^ ·), id⟩
theorem td_law : PS.Law kS.o td.s := ⟨toy_law.xor, fun _ _ => rfl, by decide, by decide⟩
theorem xr (a b : Nat) : a ^^^ b ^^^ b = a := by simp [Nat.xor_assoc]
theorem td_raw (f : Nat → List Nat → Nat) (N sd sg j m ad z : Nat) (l : j < 2 ^ N) : let u := [m ^^^ f 302 [sd ^^^ f 300 [j, sg] ^^^ f 300 [j, sg], ad], z].headD 0 ^^^ f 302 [sd, ad]
    ((j ^^^ f 301 [m, ad] % 2 ^ N) % 2 ^ N ^^^ f 301 [u, ad] % 2 ^ N, u) = (j, m) := by
  simp only [headD, xr, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow l (Nat.mod_lt (f 301 [m, ad]) (Nat.two_pow_pos N)))]
theorem raw_eq (sd ad x uv) : td.raw sd ad (x, uv) = (x ^^^ mix 301 [uv.headD 0 ^^^ mix 302 [sd, ad], ad] % 2 ^ 128, uv.headD 0 ^^^ mix 302 [sd, ad]) := by unfold td; dsimp only
theorem enc_eq (j sg b m ad) : td.enc j [sg, b] m ad = (j ^^^ mix 301 [m, ad] % 2 ^ 128, [m ^^^ mix 302 [b ^^^ mix 300 [j, sg], ad], mix 303 [m, ad, j, sg, b]]) := by
  unfold td; simp only [getD_cons_succ, getD_cons_zero, headD_cons]
theorem addr_eq (sd j sg) : td.addr sd j sg = [sd ^^^ mix 300 [j, sg]] := by unfold td; dsimp only
theorem wrap_eq {W} {X : PD W} {j ek m ad a b} (h : X.enc j ek m ad = (a, b)) : X.wrap j ek m ad = (a % 2 ^ 128, b) := by simp only [PD.wrap, h]
theorem ek_eq {W} [DecidableEq W] {o : Ops W} {X : PD W} {ik j} : X.ek o ik j = X.s.key o ik 4 j :: X.addr (X.sd o ik) j (X.s.key o ik 4 j) := rfl
theorem td_ok (ik) {j} (l : j < 2 ^ 128) (m ad) : ¬ PD.Fails kS.o td ik j m ad := fun b => b (by
  rw [ek_eq, addr_eq, wrap_eq (enc_eq ..), raw_eq]; exact td_raw mix 128 _ _ j m ad _ l)
def jBD := td.s.issue kS.o (td.s.key kS.o (vr 2) 0 0) 5
def sendD (s : Scn Nat) (r : PS.Ask Nat) (fee : Nat) : Option (Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat)) := do
  let (p, ys) ← td.build kS.o kS.P box true .ofNat (fun _ => true) (au 1) (vr 1) (kS.P.x s.ch.length) r
  let (b, s) ← { s with log := (p.au, p.q.msg kS.o kS.P) :: s.log }.prove kS (HS kS) (fun j => (pakV kS.o (au 1) (vr 1) j).nk) p fee
  pure (s.mine [b], p.q, ys)
def taleD : Scn Nat × SReq Nat × List (ChainCircuits.Payee Nat) := Option.getD (do
  let s := (← send {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).1
  sendD s ⟨(foundD kS.o kS.P [.inl toy, .inr td] (au 1) (vr 1) s.ch).map fun g => ((0, g.j), g.nt), [(td.adr kS.o kS.P (au 2) (vr 2) jBD, 30, [42])], 0, 5, 62, {}, 0, 78⟩ 2)
  ({}, ⟨⟨0, [], 0, 0, 0, 0, 0, []⟩, 0, [], [], none⟩, [])
def moreD := devC (NS kS).sc (au 1) taleD.2.1 ++ taleD.2.2.flatMap (fpC kS.o td.s ·.a)
def tSD : BT Nat := eval% BT.of kS (calls kS moreD taleD.1)
def shownD := press kS.o kS.P 1 1 (td.chk kS.o kS.P taleD.2.2) (cd 1) ((cd 1).tag kS.o 1 1) none taleD.2.1
theorem tale_okD : ∃ b ∈ bodies taleD.1.ch, ∃ r, shownD = some r ∧ r.1.ins.length = 2 ∧ b.As.length = 2 ∧ b.memo.length = 3 + 2 * 9 ∧
    (∃ g ∈ td.incoming kS.o kS.P (td.s.key kS.o (vr 2) 0 0) (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) b, g.nt.v = 30 ∧ g ∈ td.s.sent kS.o kS.P (vr 1) b) ∧
    (∃ g ∈ td.scan kS.o kS.P (au 1) (vr 1) b, g.nt.v = 62) ∧ ∃ g ∈ td.s.change kS.o kS.P (au 1) (vr 1) b, g.nt.v = 3 := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex (k := kS) (s := taleD.1) (by decide +kernel) moreD).of_nc (BT.nc (t := tSD) (by decide +kernel))
  have k : (shownD.any fun r => (bodies taleD.1.ch).any fun b => r.1.txid == b.m kS.o kS.P && r.1.ins.length == 2 && b.As.length == 2 &&
    b.memo.length == 21 && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 30 && taleD.2.2.any fun y => y.a == td.adr kS.o kS.P (au 2) (vr 2) jBD &&
      x.2.fp == td.s.fp kS.o y.a) && (r.1.outs.zip r.2.1).any (fun x => x.1.v == 62 && x.2.kept) && r.1.chg.any fun n => (atFee n b.fee.toNat).v == 3) = true := by
    decide +kernel
  simp only [Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨r, pr, b, mb, ⟨⟨⟨⟨⟨e, i⟩, a⟩, l⟩, x, mx, v, y, my, ey, f⟩, u, mu, w, kp⟩, n, cn, vn⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ mb)
  have sb : moreD ⊆ calls kS moreD taleD.1 := fun _ m => mem_append_left _ (mem_append_right _ m)
  have fc : ∀ y ∈ taleD.2.2, fpC kS.o td.s y.a ⊆ calls kS moreD taleD.1 := fun y m _ q => sb (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩))
  obtain ⟨p1, _, p3⟩ := PD.pressed1 (N' := NS kS) c c td_law (H.body z mz).1 pr (fun _ m => sb (mem_append_left _ m)) fc e
  refine ⟨_, mb, r, pr, i, a, l, ?_, let ⟨g, m, q⟩ := (p1 u mu).1 (.inl kp); ⟨g, m, q ▸ w⟩, let ⟨g, m, q⟩ := p3 n cn; ⟨g, m, q ▸ vn⟩⟩
  obtain ⟨t, _⟩ | ⟨g, s, q, _, _, t⟩ := (p1 x mx).2
  · exact (c.nc.ne (fc y my (.head _)) (f.symm.trans t)).elim
  · have k := fc y my; rw [ey] at k f
    exact ⟨g, ((t (au 2) (vr 2) jBD has_idx k f).2.2 (fun j _ => some ((pakV kS.o (au 2) (vr 2) j).pk kS.o kS.P)) rfl).resolve_right
      fun ⟨_, _, bad⟩ => td_ok _ (td_law.lt has_idx) _ _ bad, q ▸ v, s⟩
def adB (z : Nat) := td.adr kS.o kS.P (au 2) (vr 2) (td.s.issue kS.o (td.s.key kS.o (vr 2) 0 0) z)
def cB (z ad : Nat) := td.wrap (adB z).j (adB z).ek.tail 7 ad
def decB' (sd ad : Nat) (c) := td.dec kS.o kS.P (td.s.key kS.o (vr sd) 0 0) ad c
theorem two_ok : (td.s.putA kS.o (adB 5)).all (· ∉ td.s.putA kS.o (adB 6)) = true ∧ decB' 2 9 (cB 5 9) = some ((adB 5).j, 7) ∧ decB' 2 9 (cB 6 9) = some ((adB 6).j, 7) ∧
    decB' 2 8 (cB 5 9) = none ∧ decB' 1 9 (cB 5 9) = none ∧ decB' 2 9 ((cB 6 9).1, (cB 5 9).2) = none := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.tale_okD
#print axioms LedgerRules.Safe.Demo.two_ok
