import Coordinator.DFaceA1
/-! The request and the seal at honest holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}
attribute [local irreducible] Bat.gT Bat.cs Bat.opens Bat.kits Sheet.mu Sheet.th1 Bat.stT

theorem fa_sok (B : Base o U s hon P b) : SOk s := let ⟨_, _, _, _, _, _, r⟩ := B.sheet; sok_of r
theorem fa_at (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) (r : Nat) : FaAt U s ((tru o U s hon P b).st i r) i := by
  obtain ⟨a, -, k, -, e1, e2, -⟩ := act_facts B h
  have z : FaAt U s (proc P b i) i := ⟨a.me.1 ▸ k, a.me.2.1, a.me.1 ▸ e1.symm, a.me.1 ▸ e2.symm⟩
  show FaAt U s (if r = 0 then _ else _) i
  split
  · exact z
  · exact ⟨z.kind, z.me, z.S, z.f⟩
theorem fa_len : ((tru o U s hon P b).ent i 0).length = 10 ∧ ((tru o U s hon P b).ent i 1).length = 2 * s.n :=
  ⟨PB.Alg.tab_len _ _, by
    show (List.map _ (b.rows o s)).length = _
    unfold Bat.rows withKits
    rw [List.length_map, List.length_map, List.length_zipIdx, cs_len]⟩
theorem fa_ent (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) {k : Nat} (hk : k < 2) :
    (tru o U s hon P b).ent i k = b.cT o U s k (ptP i) := by
  have := ((faceC B).on i h).1 k (by omega)
  rw [List.take_of_length_le] at this
  · exact this
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Nat.le_of_eq fa_len.1
    · exact Nat.le_of_eq fa_len.2
theorem fa_tags (B : Base o U s hon P b) (hi : i ∈ s.S) (Q : SP) (k : Nat) : Octs (32 * (s.S.length - 1)) (tagsT o U s b Q i k) :=
  fa_peers (fa_sok B).nodup hi ▸ fa_octs fun _ => Hon.octs_take _ _
theorem fa_sk (Q : SP) : Octs 64 (skT o s Q i) := Hon.octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact Hon.octs_take _ _
theorem fa_zeros (n : Nat) : Octs n (zeros n) := ⟨List.length_replicate .., fun u hu => by rw [List.eq_of_mem_replicate hu]; omega⟩

theorem fa_idle (B : Base o U s hon P b) (hi : i ∈ s.S) (hh : hon i) (n : ¬ (tru o U s hon P b).act i) : (serveS o U s (P i) i (reqB s)).1 = [] := by
  obtain ⟨_, _, _, _, -, -, r⟩ := B.sheet
  cases e : P i with
  | none => rfl
  | some Q =>
    by_cases c : ∃ y cs k, Q.dead = false ∧ Q.rid = some y ∧ Q.cs = some cs ∧ Q.hd.kh = some k
    case neg => exact (fa_req r Q i).2 c
    obtain ⟨y, cs, k, h0, h1, h2, h3⟩ := c
    rw [(fa_req r Q i).1 y cs k h0 h1 h2 h3]
    unfold Spec.begin
    rw [if_pos]
    · rfl
    intro z
    have u : UpS U Q := ⟨h0, z.2.2.1, cs, h2, z.2.2.2.1⟩
    have m := (B.par i hi Q hh e u).1.me
    have q : proc P b i = Q := by unfold proc; rw [e]; rfl
    refine n ⟨hi, hh, ?_⟩
    rw [q]
    exact ⟨e, u, z.1, z.2.2.2.2.2.1, m.1 ▸ m.2.1 ▸ z.2.2.2.2.2.2⟩
theorem fa_begin (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) :
    serveS o U s (some (proc P b i)) i (reqB s) = ((tru o U s hon P b).m1 i, some ((tru o U s hon P b).st i 1)) := by
  obtain ⟨_, _, _, _, -, -, r⟩ := B.sheet
  obtain ⟨a, -, k, kh, -, -, -, -, -, cs, c1, c2, -⟩ := act_facts B h
  have z : FaAt U s (proc P b i) i := fa_at B h 0
  obtain ⟨m1, m2, m3, m4, -⟩ := a.me
  rw [(fa_req r _ i).1 _ cs s.k h.2.2.2.1.1 m3 c1 (m1 ▸ kh)]
  unfold Spec.begin
  rw [if_neg (fun y => y ⟨h.2.2.2.2.1, by rw [m2]; exact decide_eq_true_iff, z.kind, by rw [m1]; exact c2, r.req.2.2.1, h.2.2.2.2.2.1,
    by rw [m1, m2]; exact h.2.2.2.2.2.2⟩)]
  have t : pubH o (.sign (proc P b i).th s.I (s.ms ++ s.M)) = s.th1 o := by rw [m4]; unfold Sheet.th1; rfl
  have mu : evalH o.H (muProg s.k s.M) = s.mu o := by unfold Sheet.mu; rfl
  have x := z.text (o := o) ((tru o U s hon P b).ent i 0) (pubH o (.view (s.th1 o) .nil)) .wListed ⟨(tru o U s hon P b).ent i 0, []⟩
  dsimp only
  rw [t, mu, z.bound, z.mates]
  refine Prod.ext ?_ rfl
  have en : form o.E (proc P b i).out (proc P b i).share.sec (.psi s.I s.M) = ⟨(tru o U s hon P b).ent i 0, []⟩ := rfl
  unfold outOf plain
  dsimp only
  rw [en, x, List.flatten_nil, List.append_nil, List.append_nil, List.flatMap_map, m2]
  rfl
theorem fa_m1 (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) : let V := tru o U s hon P b
    Octs (96 * (s.S.length - 1) + 109) (V.m1 i) ∧ V.sk i = sumOf ((s.bound i).map (V.vt · i)) ∧ ∀ u ∈ s.peers i, V.act u →
      slab (V.m1 u) (64 * s.slot u i) 64 = V.vt u i ∧ ∀ k, k < 2 → slab (V.tags u k) (32 * s.slot u i) 32 = V.et k u i := by
  intro V
  have z : FaAt U s (proc P b i) i := fa_at B h 0
  refine ⟨?_, ?_, fun u hu a => ?_⟩
  · have a := fa_octs (G := s.peers i) fun u => Hon.octs_take (o.ro (.key ((proc P b i).pk u) (.vtag i u (s.th1 o) none))) 64
    have t := fa_tags B h.1 (proc P b i) 0
    have m : Octs (32 * (s.S.length - 1) + 109) (zeros 64 ++ (encP (V.ent i 0) ++ tagsT o U s b (proc P b i) i 0)) :=
      ⟨by rw [List.length_append, List.length_append, (fa_zeros 64).1, t.1, length_encP, show (V.ent i 0).length = 10 from fa_len.1]
          show 64 + (45 + _) = _; omega,
        Hon.ib_app (fa_zeros 64).2 (Hon.ib_app (Hon.ib_encP _) t.2)⟩
    have x := Hon.octs_xor ⟨rfl, m.2⟩ (Hon.octs_take (o.ro (.key (skT o s (proc P b i) i) (.stream (s.th1 o) i none))) _)
    rw [fa_peers (fa_sok B).nodup h.1] at a
    exact ⟨(List.length_append).trans ((congr (congrArg (· + ·) a.1) (x.1.trans m.1)).trans (by omega)), Hon.ib_app a.2 x.2⟩
  · show sumKey o (proc P b i) _ _ _ = _
    unfold sumKey; rw [z.me]; rfl
  · obtain ⟨us, ne⟩ := fa_mem.1 hu
    have iu : i ∈ s.peers u := fa_mem.2 ⟨h.1, fun e => ne e.symm⟩
    have pk := (B.pair i h.1 u us _ _ h.2.1 a.2.1 h.2.2.1 a.2.2.1 h.2.2.2.1 a.2.2.2.1 ne).1
    refine ⟨fa_slab ?_ (Hon.length_take _ _), fun k hk => fa_slab ?_ (Hon.length_take _ _)⟩
    · refine (fa_cut (f := fun j => derive o ((proc P b u).pk j) (.vtag u j (s.th1 o) none)) (fun _ _ => Hon.length_take _ _) _ iu).trans ?_
      show _ = derive o ((proc P b i).pk u) _
      rw [pk]
    · have e := fa_cut (n := 32) (f := fun j => tag o (proc P b u) (b.thE o U s k) (b.nmE o s k) u j j ⟨V.ent u k, []⟩)
        (fun _ _ => Hon.length_take _ _) [] iu
      rw [List.append_nil] at e
      refine e.trans ?_
      show _ = tag o (proc P b i) _ _ _ _ _ _
      unfold tag
      rw [pk, fa_ent B a hk]
theorem fa_opens (B : Base o U s hon P b) (h : (tru o U s hon P b).act i) (x : PartySlot) : let V := tru o U s hon P b
    x.m1 = some (V.m1 i) → unlock o s x i (V.sk i) =
      some { x with sum := some (V.sk i), ent := upd x.ent 0 (some (V.ent i 0)), tags := upd x.tags 0 (V.tags i 0) } := by
  intro V e
  have a := (fa_octs (G := s.peers i) fun u => Hon.octs_take (o.ro (.key ((proc P b i).pk u) (.vtag i u (s.th1 o) none))) 64).1
  rw [fa_peers (fa_sok B).nodup h.1] at a
  have l : (V.ent i 0).length = 10 := fa_len.1
  have l' : (encP (V.ent i 0)).length = 45 := by rw [length_encP, l]; rfl
  obtain ⟨m, hm⟩ : ∃ m, m = zeros 64 ++ (encP (V.ent i 0) ++ V.tags i 0) := ⟨_, rfl⟩
  have d : (x.m1.getD []).drop (64 * (s.S.length - 1)) = xorB m ((o.ro (.key (V.sk i) (.stream (s.th1 o) i none))).take m.length) := by
    rw [e, hm]; exact List.drop_left' a
  have c := Hon.xor_cancel (a := m) (s := (o.ro (.key (V.sk i) (.stream (s.th1 o) i none))).take m.length) (Nat.le_of_eq (Hon.length_take _ _).symm)
  have t1 : m.take 64 = zeros 64 := hm ▸ List.take_left' (fa_zeros 64).1
  have t0 : m.drop 64 = encP (V.ent i 0) ++ V.tags i 0 := hm ▸ List.drop_left' (fa_zeros 64).1
  have t2 : valsRead 10 (cut m 64 45) = some (V.ent i 0) := by rw [cut, t0, List.take_left' l', Hon.p2_vals l]
  have t3 : m.drop 109 = V.tags i 0 := by rw [show 109 = 64 + 45 from rfl, ← List.drop_drop, t0, List.drop_left' l']
  unfold unlock
  simp only [d, c.2, c.1, t1, t2, t3, ne_eq, not_true, if_false]
end Threshold.Moulin.Out
