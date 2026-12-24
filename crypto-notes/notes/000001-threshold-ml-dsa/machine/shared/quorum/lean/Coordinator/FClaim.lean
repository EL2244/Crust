import Coordinator.FClaimA
import Coordinator.DFaceA
import Coordinator.DFaceB
import MoulinProg.OLate
import MoulinProg.HearA
/-! Forms and truth of claims. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {D D' : PhaseCoord} {i u : Place} {j k n : Nat}
  {a : Bytes} {b : Bat}

theorem cl_ten {y : List FP} (l : y.length = 10) : readTen (encP y) ≠ [] ∧ readTen (encP y) = y :=
  have n := JPf.ten_spec.2 y l rfl; ⟨n, Moulin.encP_inj ((JPf.ten_spec.1 n).1.trans l.symm) (JPf.ten_spec.1 n).2⟩
theorem cl_view (nm : Y) (fp : Bytes) :
    stOf o s D i u 0 nm fp = ⟨nm, i, u, fp, .view (s.th1 o) none, (o.ro (.key (vtag s D u i) (.thash (s.th1 o) u i))).take 64⟩ := rfl
section
variable (F : Face o U s hon P (tru o U s hon P b)) (e : Extras o U s hon P) (w : Wf o s D) (t : True' o s hon (tru o U s hon P b) D)
include t in
theorem cl_com (c : D.C k ≠ none) : common s D k = comB s (b.cT o U s k) k ∧ (u ∈ s.S → (common s D k).ents u = ⟨b.cT o U s k (ptP u), []⟩) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 c
  have v : val D k = b.cT o U s k := by unfold val; rw [hx, (t.C k x hx).1]; rfl
  have z : common s D k = comB s (b.cT o U s k) k := by rw [← v]; rfl
  exact ⟨z, fun m => by rw [z]; exact (if_pos m).trans (congrArg (Vec.mk · []) (fa_tab _))⟩
include F e w t
theorem cl_picks (c : D.picks ≠ []) : D.C 0 ≠ none ∧ D.picks = b.cs o s ∧ TnOk (.gv (b.cs o s)) ∧ (b.cs o s).length ≤ 6 := by
  obtain ⟨p0, p⟩ := w.picks (.inr (.inl c))
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 p0
  obtain ⟨rfl, i, z⟩ := t.C 0 v hv
  rw [show val D 0 0 = (tru o U s hon P b).c s 0 0 by unfold val; rw [hv]; rfl, F.c.picks i z, show (tru o U s hon P b).L = b.picks o s from rfl] at p
  have l : (b.cs o s).length = 2 * s.n := cs_len
  have n := F.sheet.n.2.1
  unfold Bat.cs at l ⊢
  split at p
  case h_2 => exact absurd p.2 c
  next L q =>
  rw [q] at l ⊢
  refine ⟨p0, p.1, ⟨by omega, fun x m => ?_⟩, by omega⟩
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m
  obtain ⟨y, -, a⟩ := List.mem_map.1 ((fc_picks q).2 g (l ▸ hg))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] at a
  exact (show _ = (flatP L)[g] from a) ▸ e.2 y
theorem cl_echo (hk : k < 2) (c : Said s D i u (1 + k)) (nm : Y) (fp : Bytes) : stOf o s D i u (1 + k) nm fp =
    ⟨nm, i, u, fp, .echo (b.thE o U s k) (b.nmE o s k) ⟨b.cT o U s k (ptP u), []⟩, etag s D k u i⟩ := by
  have z := (cl_com t (((w.partySlot i c.1).said u).2 k hk c.2.2.2.1).2.2).2 (mem_peers.1 c.2.1).1
  obtain ⟨p0, p, -⟩ := cl_picks F e w t (c.2.2.2.2.resolve_left (by omega))
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact congrArg (fun x => (⟨nm, i, u, fp, .echo _ _ x, _⟩ : Claim)) z
  · show (⟨nm, i, u, fp, .echo (pubH o (.view _ (common s D 0))) (.gv D.picks) ((common s D 1).ents u), _⟩ : Claim) = _
    rw [z, p, (cl_com (u := u) t p0).1]; rfl
omit F e in
theorem cl_term (c : Said s D i u (3 + j)) (nm : Y) (fp : Bytes) : stOf o s D i u (3 + j) nm fp =
    ⟨nm, i, u, fp, .term s.rid (phNo s.I) j (b.gT o U s (2 + j) 0 (ptP u)), encP (term s D i j u)⟩ := by
  have z := (cl_com t ((w.partySlot i c.1).marks j u (.inr c.2.2.2.1)).2.2.2.2).2 (mem_peers.1 c.2.1).1
  unfold stOf
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + j - 1 = 2 + j by omega, Nat.add_sub_cancel_left, z, Bat.cT, Sheet.len,
    if_neg (by omega), if_neg (by omega)]
  rfl
end
variable (B : Base o U s hon P b) (F : Face o U s hon P (tru o U s hon P b)) (e : Extras o U s hon P) (w : Wf o s D)
  (t : True' o s hon (tru o U s hon P b) D) (hh : Hashes o U s hon D P) (ow : Own s D)
include B F e w t hh ow
theorem claims_sound : Sound' o U s hon D P := by
  intro i u k c nm fp hf
  obtain ⟨us, ne⟩ := mem_peers.1 c.2.1
  have iu : i ∈ s.peers u := mem_peers.2 ⟨c.1, ne.symm⟩
  have q := w.partySlot i c.1
  have ai : hon i → (tru o U s hon P b).act i := fun h => t.act w c.1 h (.inl (ow i c.1 k u c.2.2.2.1))
  obtain rfl | ⟨k, hk, rfl⟩ | ⟨j, rfl⟩ : k = 0 ∨ (∃ x, x < 2 ∧ k = 1 + x) ∨ ∃ j, k = 3 + j :=
    if a : k = 0 then .inl a else if _ : k < 3 then .inr (.inl ⟨k - 1, by omega, by omega⟩) else .inr (.inr ⟨k - 3, by omega⟩)
  · rw [cl_view]
    refine ⟨⟨⟨hf, Hon.octs_take _ _⟩, trivial, trivial⟩, fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((q.said u).1 c.2.2.2.1).2
      have a := t.act w us h (.inl (by rw [hx]; nofun))
      refine ⟨_, a.2.2.1, a.2.2.2.1, ?_⟩
      have v : vtag s D u i = derive o ((proc P b u).pk i) (.vtag u i (s.th1 o) none) := by
        rw [vtag, hx, (t.partySlot u a).m1 x hx]
        exact fa_slab (fa_cut (f := fun j => derive o ((proc P b u).pk j) (.vtag u j (s.th1 o) none)) (fun _ _ => Hon.length_take _ _) _ iu)
          (Hon.length_take _ _)
      rw [v]; exact rfl
    · have a := ai h
      exact ⟨_, a.2.2.1, a.2.2.2.1, nofun, trivial, fun _ y => (t.partySlot i a).deny u c.2.2.2.1 (hh i c.1 _ h a.2.2.1 a.2.2.2.1 u c.2.1 y)⟩
  · rw [cl_echo F e w t hk c]
    obtain ⟨-, -, p1, p2⟩ := cl_picks F e w t (c.2.2.2.2.resolve_left (by omega))
    have l : (b.cT o U s k (ptP u)).length ≤ 10 := by
      have := F.sheet.n.2.1
      rw [Bat.cT, PB.Alg.tab_len, Sheet.len]
      repeat' split
      all_goals omega
    have nm : TnOk (b.nmE o s k) ∧ (∀ cs, b.nmE o s k = .gv cs → cs.length ≤ 6) ∧ b.nmE o s k ≠ .acc := by
      unfold Bat.nmE
      split
      · exact ⟨trivial, nofun, nofun⟩
      · exact ⟨p1, fun _ y => Tn.gv.inj y ▸ p2, nofun⟩
    refine ⟨⟨⟨hf, tk_slab ((t.bytes u).2 k) _ _, nm.1, Nat.lt_of_le_of_lt l (by decide), Nat.zero_lt_succ _⟩,
      ⟨nm.2.1, Nat.le_trans l (by decide), Nat.zero_le _⟩, nm.2.2⟩, fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((q.said u).2 k hk c.2.2.2.1).2.1
      have a := t.act w us h (.inr (.inl ⟨k, by rw [hx]; nofun⟩))
      refine ⟨_, a.2.2.1, a.2.2.2.1, ?_⟩
      have y := fa_cut (n := 32) (f := fun j => tag o (proc P b u) (b.thE o U s k) (b.nmE o s k) u j j ⟨(tru o U s hon P b).ent u k, []⟩)
        (fun _ _ => Hon.length_take _ _) [] iu
      rw [List.append_nil] at y
      show etag s D k u i = tag o (proc P b u) _ _ u i i _
      rw [etag, ((t.partySlot u a).ent k x hx).2.1 hk, ← fa_ent B a hk]
      exact fa_slab y (Hon.length_take _ _)
    · have a := ai h
      exact ⟨_, a.2.2.1, a.2.2.2.1, by rw [tkOf, if_pos (by omega)]; nofun, trivial, fun y => absurd (by simp only [List.mem_cons]; omega) y⟩
  · rw [cl_term w t c]
    have hj : j < 3 := by have := c.2.2.1; omega
    have p := (fc_shape B).2
    have l : (term s D i j u).length = 10 := PB.Alg.tab_len ..
    obtain ⟨r1, r2⟩ := cl_ten l
    refine ⟨⟨⟨hf, ⟨by show (encP _).length = 45; rw [Moulin.length_encP, l]; rfl, Hon.ib_encP _⟩, by omega, by omega⟩, trivial, p, hj, r1⟩,
      fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (q.marks j u (.inr c.2.2.2.1)).2.2.1
      have a := t.act w us h (.inr (.inl ⟨_, by rw [hx]; nofun⟩))
      refine ⟨_, a.2.2.1, a.2.2.2.1, r2.trans ?_⟩
      have z := fa_at B a 0
      have rows := fun n hn => ((e.1 u us _ h a.2.2.1 a.2.2.2.1).rows (k := i) (n := phNo s.I) (z := n)
        ⟨(show (U.par (proc P b u).hd).S = s.S from z.S).symm ▸ c.1, (show (proc P b u).i = u from z.me).symm ▸ ne.symm, F.sheet.low i c.1⟩ (by omega) hn).2
      rw [show (proc P b u).i = u from z.me] at rows
      have en : (tru o U s hon P b).ent u (2 + j) = partAt (s.partySlotAt u) (proc P b u).out (phNo s.I) j (b.gT o U s (2 + j) 0 (ptP u)) := by
        rw [(fc_two B a j).2]; exact fc_head ..
      rw [term_eq, hx, ((t.partySlot u a).ent _ x hx).1, Option.getD_some, en, fc_term _ _ _ _ iu]
      exact PB.Alg.tab_congr fun n hn => by rw [rows _ (by omega), rows _ (by omega)]; rfl
    · have a := ai h
      obtain ⟨st, ok, -, -, -, -, -, mt, -⟩ := act_facts B a
      obtain ⟨k1, k2⟩ := (t.partySlot i a).tick j u c.2.2.2.1
      have tk : tkOf D i u (3 + j) = (o.ro (.key ((proc P b i).pk u) (ticketCall s.rid i u (phNo s.I) j
          (b.gT o U s (2 + j) 0 (ptP u) :: term s D i j u)))).take 32 := by
        rw [tkOf, if_neg (by omega), Nat.add_sub_cancel_left, k2]
        exact fa_slab (List.take_of_length_le (Nat.le_of_eq (Hon.length_take _ _))) (Hon.length_take _ _)
      refine ⟨_, a.2.2.1, a.2.2.2.1, tk ▸ (Hon.octs_take _ _).2, tk.trans ?_, fun _ y => k1 ?_⟩
      · dsimp only; rw [r2]
      · refine (JPf.term_own (e.1 i c.1 _ h a.2.2.1 a.2.2.2.1) (mt ▸ c.2.1) (st.me.1 ▸ ok) p hj).2 ?_
        rw [st.me.2.1]
        exact r2.symm.trans y
theorem claims_few (hi : i ∈ s.S ∧ hon i) (c : Few s (tru o U s hon P b) D i) {Q : SP} (nm : Y) {fp : Place → Bytes} (q : P i = some Q)
    (hf : ∀ u, Octs 64 (fp u)) : (s.S.filter fun u => Said s D i u k ∧ Agrees o (Q.pk u) (stOf o s D i u k nm (fp u))).length < 2 * s.f := by
  by_cases ex : ∃ u, Said s D i u k ∧ Agrees o (Q.pk u) (stOf o s D i u k nm (fp u))
  case neg =>
    rw [List.filter_eq_nil_iff.2 fun u _ y => ex ⟨u, of_decide_eq_true y⟩]
    have := F.sheet.f.1
    show 0 < _; omega
  obtain ⟨v, sv, av⟩ := ex
  obtain ⟨Q', q', -, -, -, z⟩ := (claims_sound B F e w t hh ow i v k sv nm _ (hf v)).2.2 hi.2
  cases q.symm.trans q'
  obtain ⟨k, hk, rfl⟩ : ∃ x, x < 2 ∧ k = 1 + x := ⟨k - 1, by
    have := Classical.byContradiction fun y => z y av
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega⟩
  obtain rfl : Q = proc P b i := by rw [proc, q]; rfl
  refine Nat.lt_of_le_of_lt ((F.sheet.nodup.sublist List.filter_sublist).length_le_of_subset fun u m => ?_)
    (c k hk fun _ => t.pair F w (sv.2.2.2.2.resolve_left (by omega)))
  obtain ⟨a1, a2⟩ := of_decide_eq_true (List.mem_filter.1 m).2
  rw [cl_echo F e w t hk a1] at a2
  exact List.mem_filter.2 ⟨a1.2.1, decide_eq_true ⟨a1.2.2.2.1, a2⟩⟩
end Threshold.Moulin.Out.F
