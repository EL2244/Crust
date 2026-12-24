import Coordinator.DFaceA2
/-! The request, the seal and the two replies at honest holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}
attribute [local irreducible] Bat.gT Bat.cs Bat.opens Bat.kits Sheet.mu Sheet.th1 Bat.stT

/-- A call of phase at an active holder reaches its phase. -/
theorem fa_step (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) {cs} (c : (proc P b i).cs = some cs) {r : Nat} (hr : r ≠ 0) (n : Nat) (x : Bytes) :
    call o U ((tru o U s hon P b).st i r) .phase (phNo s.I :: n :: x) [] = steps o U ((tru o U s hon P b).st i r) s.rid cs s.k
      (b.phaseT o U s (proc P b i) r) (proc P b i).phases.length n x := by
  obtain ⟨a, -, -, kh, -, -, -, -, ph, -⟩ := act_facts B h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  refine Hon.p1_step (Q := (tru o U s hon P b).st i (r + 1)) h.2.2.2.1.1 a.me.2.2.1 c (show (proc P b i).hd.kh = _ from a.me.1 ▸ kh)
    (ph _ ?_ ?_ _ _) n x <;> (unfold Bat.phaseT; dsimp only; split <;> rfl)
theorem fa_unseal (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) (τ : Place → Bytes) (hτ : ∀ u, (τ u).length = 64) :
    let V := tru o U s hon P b; ∃ a, serveS o U s (some (V.st i 1)) i (8 :: phNo s.I :: 0 :: (s.peers i).flatMap τ) = (a, some (V.st i 1)) ∧
    (∀ u, u ∈ inMask a 0 ↔ u ∈ s.peers i ∧ τ u = V.vt u i) ∧
    if s.Wide i (· ∈ inMask a 0) then a.length = 80 ∧ a.drop 16 = V.sk i else a.length = 16 := by
  intro V
  obtain ⟨a, -, -, -, -, -, -, -, -, cs, c1, -⟩ := act_facts B h
  obtain ⟨-, -, -, -, eT, eN, -⟩ := B.par i h.1 _ h.2.1 h.2.2.1 h.2.2.2.1
  have e : (V.st i 1).hd = b.hd := a.me.1
  have z := fa_s0 (o := o) (rid := s.rid) (cs := cs) (k := s.k) (φ := b.phaseT o U s (proc P b i) 1) (t := (proc P b i).phases.length)
    (fa_sok B) (fa_at B h 1) (e ▸ eT) (e ▸ eN) rfl rfl hτ
  rw [fa_call, fa_step B h c1 (r := 1) (by decide)]
  exact ⟨_, Prod.ext rfl (congrArg some z.1), z.2⟩
theorem fa_one (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) (τ : Place → Bytes) (hτ : ∀ u, Octs 32 (τ u)) :
    let V := tru o U s hon P b; serveS o U s (some (V.st i 1)) i (8 :: phNo s.I :: 1 :: echoB s (V.c s 0) 0 τ (V.sk i) i) =
      if V.L ≠ none ∧ 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 0 u i).length then (encP (V.ent i 1) ++ V.tags i 1, some (V.st i 2))
      else ([], some (V.st i 1)) := by
  intro V
  obtain ⟨a, -, -, -, -, -, -, -, -, cs, c1, -, tu, pk⟩ := act_facts B h
  have z : FaAt U s (V.st i 1) i := fa_at B h 1
  obtain ⟨rd, vl, ct⟩ := fa_echo (o := o) (fa_sok B) z h.1 ((faceC B).poly.1 0) 0 hτ (fa_sk (o := o) (s := s) (i := i) (proc P b i))
  have e0 : (V.st i 1).hd = b.hd := a.me.1
  by_cases hL : V.L = none
  · have e := fa_none (rid := s.rid) (t := (proc P b i).phases.length) (φ := b.phaseT o U s (proc P b i) 1) (x := echoB s (V.c s 0) 0 τ (V.sk i) i) rfl rd
      (show evalH o.H (picksOf o.E (o.E.xa s.k.ρ) (U.par (V.st i 1).hd) cs (V.st i 1).wh (s.mu o)
        (valV (U.par (V.st i 1).hd).S (comB s (V.c s 0) 0).ents (10, 0)).p s.I) = none by
      rw [z.S, show (valV s.S (comB s (V.c s 0) 0).ents (10, 0)).p = V.c s 0 0 from vl, e0]
      exact (pk _).trans (by rw [(faceC B).picks i h, hL]; rfl))
    rw [if_neg fun y => y.1 hL, fa_call, fa_step B h c1 (r := 1) (by decide)]
    exact Prod.ext e.1 (congrArg some e.2)
  obtain ⟨L, eL⟩ := Option.ne_none_iff_exists'.1 hL
  have ec : b.cs o s = flatP L := by unfold Bat.cs; rw [show b.picks o s = some L from eL]
  have pk' : evalH o.H (picksOf o.E (o.E.xa s.k.ρ) (U.par (V.st i 1).hd) cs (V.st i 1).wh (s.mu o)
      (valV (U.par (V.st i 1).hd).S (comB s (V.c s 0) 0).ents (10, 0)).p s.I) = some (b.cs o s) := by
    rw [z.S, show (valV s.S (comB s (V.c s 0) 0).ents (10, 0)).p = V.c s 0 0 from vl, e0]
    exact (pk _).trans (by rw [(faceC B).picks i h, eL, ec]; rfl)
  have sm : V.sk i = (V.st i 1).psk.getD (proc P b i).phases.length [] := by
    show _ = ((proc P b i).psk ++ [_]).getD _ []
    rw [List.getD_eq_getElem?_getD, Hon.p1_at a.inv.sums]; rfl
  have en : form o.E (V.st i 1).out (V.st i 1).share.sec (.psi s.I s.M) = ⟨V.c s 0 (ptP i), []⟩ := congrArg (Vec.mk · []) (fa_ent B h (k := 0) (by decide))
  have ev : form o.E (V.st i 1).out (V.st i 1).share.sec (.v (V.st i 1).st s.I (withKits s.I ((U.par (V.st i 1).hd).kits cs s.I) (b.cs o s))) =
      ⟨V.ent i 1, []⟩ := by
    rw [e0, tu, show (V.st i 1).st = b.stT from a.out.2.2.2.trans (by unfold Bat.stT; rfl)]; rfl
  have ct := ct (b.thE o U s 0) .wListed
  rw [← show _ = (⟨tab (s.len 0) fun t => V.g 0 t (ptP i), []⟩ : Vec) from en] at ct
  have e := fa_s1 (rid := s.rid) (φ := b.phaseT o U s (proc P b i) 1) (x := echoB s (V.c s 0) 0 τ (V.sk i) i)
    (c := V.L ≠ none ∧ 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 0 u i).length) rfl rd sm pk' ev (ct.trans (and_iff_right hL).symm)
  rw [fa_call, fa_step B h c1 (r := 1) (by decide), e]
  split
  · refine Prod.ext ((List.append_nil _).trans (z.text ..)) (congrArg some ?_)
    exact (congrArg (fun l => ({ V.st i 1 with phases := l } : SP)) (Hon.p1_set (proc P b i).phases _ _)).trans rfl
  · rfl
theorem fa_two (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) {lk : Nat} (hl : lk < 4 ^ s.n) (τ : Place → Bytes) (hτ : ∀ u, Octs 32 (τ u)) :
    let V := tru o U s hon P b; serveS o U s (some (V.st i 2)) i (8 :: phNo s.I :: 2 :: lk :: echoB s (V.c s 1) 1 τ [] i) =
      if 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 1 u i).length then (V.m3 i lk, some (V.st i 3)) else ([], some (V.st i 2)) := by
  intro V
  obtain ⟨a, -, -, -, -, -, se, -, -, cs, c1, -, tu, -⟩ := act_facts B h
  have z : FaAt U s (V.st i 2) i := fa_at B h 2
  obtain ⟨rd, vl, ct⟩ := fa_echo (o := o) (fa_sok B) z h.1 ((faceC B).poly.1 1) 1 hτ (fa_zeros 0)
  have e0 : (V.st i 2).hd = b.hd := a.me.1
  have en : (b.phaseT o U s (proc P b i) 2).sent = ⟨V.c s 1 (ptP i), []⟩ := congrArg (Vec.mk · []) (fa_ent B h (k := 1) (by decide))
  have ct := ct (b.thE o U s 1) (.gv (b.cs o s))
  rw [← show _ = (⟨tab (s.len 1) fun t => V.g 1 t (ptP i), []⟩ : Vec) from en] at ct
  rw [fa_call, fa_step B h c1 (r := 2) (by decide)]
  by_cases c : 2 * s.f ≤ ((s.peers i).filter fun u => τ u = V.et 1 u i).length
  · have op : (U.par (V.st i 2).hd).opens cs s.I (comB s (V.c s 1) 1).ents = b.opens o s := by
      unfold Par.opens Bat.opens
      rw [z.S, show (valV s.S (comB s (V.c s 1) 1).ents (2 * (nonces s.I).length, 0)).p = b.cT o U s 1 0 from vl, e0, tu, (at_zero B h).2.1]
    have e := Hon.p2_step2 (o := o) (k := s.k) (Q := V.st i 2) (rid := s.rid) (cs := cs) (φ := b.phaseT o U s (proc P b i) 2)
      (t := (proc P b i).phases.length) (b := echoB s (V.c s 1) 1 τ [] i) rfl hl rd (ct.2 c) op
    rw [show (U.par (V.st i 2).hd).partySlot (V.st i 2).i = s.partySlotAt i by rw [e0, z.me, se]] at e
    rw [if_pos c, e]
    refine Prod.ext (congrArg (· ++ _) ((fa_enc _ _).trans (List.append_nil _))) (congrArg some ?_)
    exact (congrArg (fun l => ({ V.st i 2 with phases := l } : SP)) (Hon.p1_set (proc P b i).phases _ _)).trans rfl
  · rw [if_neg c, fa_s2 (Q := V.st i 2) (φ := b.phaseT o U s (proc P b i) 2) (x := echoB s (V.c s 1) 1 τ [] i) rfl rd fun y => c (ct.1 y)]; rfl

theorem faceA (B : Base o U s hon P b) : FaceA o U s hon P (tru o U s hon P b) where
  act _ h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  idle _ := fa_idle B
  up i hi Q hh e u := ⟨Q, rfl, u, fun φ m => ((B.par i hi Q hh e u).1.inv.spent φ m).1, fun _ m _ => m⟩
  req _ := fa_begin B
  m1 _ := fa_m1 B
  opens _ := fa_opens B
  «unseal» _ := fa_unseal B
  m2 _ h := ⟨fa_len.2, fa_tags B h.1 _ 1⟩
  one _ := fa_one B
  two _ h _ l := fa_two B h l
end Threshold.Moulin.Out
