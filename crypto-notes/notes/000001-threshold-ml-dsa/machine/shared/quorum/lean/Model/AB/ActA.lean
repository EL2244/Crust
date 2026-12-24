import Model.AB.ActDef
/-! The link under a step of one run that fixes nothing on the line. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {N : Nat} {E : Env} {k : FKey} {σ σ' : SE} {z : ZF N} {r r' : VS}
theorem Shr.move {m} (a : Shr k σ z m r) (e : σ'.C = σ.C ∧ σ'.sh = σ.sh ∧ σ'.vq = σ.vq) (eR : r'.1.R = r.1.R) (ec : r'.1.cs = r.1.cs)
    (eO : r'.2.O = r.2.O) : Shr k σ' z m r' :=
  ⟨eR ▸ a.kind, ec ▸ a.cs, eR ▸ a.fam, by rw [eR, eO]; exact a.O, by rw [eR, e.1]; exact a.C, by rw [e.1, e.2.1]; exact a.sh,
   by rw [eR, e.2.2]; exact a.key⟩
theorem Bat.move {n b c0 B V} (a : Bat E k σ z n b r c0 B V) (e : σ'.par n = σ.par n) (eR : r'.1.R = r.1.R) (ec : r'.1.cs = r.1.cs)
    (eO : r'.2.O = r.2.O) (eW : r'.2.W = r.2.W) (el : r'.2.lt = r.2.lt) : Bat E k σ' z n b r' c0 B V :=
  ⟨eR ▸ a.kind, ec ▸ a.cs, a.bat, e ▸ a.rd, by rw [eR, el]; exact a.dim, by rw [eR]; exact a.pub,
   by unfold outV; rw [eR, eO, eW]; exact a.out, by rw [eR, eO]; exact a.fit⟩
theorem count_put {α : Type} (p : α → Bool) : ∀ (l : List α) (n : Nat) (a b : α), l[n]? = some a → (p a = true → p b = true) →
    l.countP p ≤ (l.set n b).countP p
  | x :: l, 0, a, b, e, h => by
    cases e; rw [List.set_cons_zero, List.countP_cons, List.countP_cons]
    by_cases c : p x = true
    · rw [if_pos c, if_pos (h c)]; exact Nat.le_refl _
    · rw [if_neg c]; omega
  | x :: l, n + 1, a, b, e, h => by
    rw [List.set_cons_succ, List.countP_cons, List.countP_cons]; exact Nat.add_le_add_right (count_put p l n a b e h) _
theorem get_put {α : Type} {l : List α} {n m : Nat} {a b x : α} (e : l[n]? = some a) (h : (l.set n b)[m]? = some x) :
    (m = n ∧ x = b) ∨ (m ≠ n ∧ l[m]? = some x) := by
  by_cases c : m = n
  · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm c)] at h; exact .inr ⟨c, h⟩
/-- The vault v' differs from v in run n only. -/
def Only (n : Nat) (v v' : VSt) : Prop := v'.kinds = v.kinds ∧ v'.disk = v.disk ∧ ∀ m, m ≠ n → v'.out m = v.out m ∧ v'.key m = v.key m
theorem Only.refl (n v) : Only n v v := ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Only.kept {n v v'} (a : Only n v v') (i o) : Only n v (kept v' n i o).2 := by
  cases o <;> first | exact a | exact ⟨a.1, a.2.1, fun m e => ⟨(PB.Tr.upd2_run _ _ _ _ e).trans (a.2.2 m e).1, (a.2.2 m e).2⟩⟩
theorem kept_same {v v' : VSt} {n} (e : v.out n = v'.out n ∧ v.key n = v'.key n) (i o) : (kept v n i o).1 = (kept v' n i o).1 ∧
    (kept v n i o).2.out n = (kept v' n i o).2.out n ∧ (kept v n i o).2.key n = (kept v' n i o).2.key n := by
  cases o <;> first | exact ⟨rfl, e⟩ | exact ⟨rfl, by simp only [PB.kept, upd2, PB.upd_self, e.1], e.2⟩
structure Acts (q : VQ) : Prop where
  fin : ¬ q.final
  hash : ∀ x, q ≠ .hash x
  form : ∀ n i w, q ≠ .form n i w
  store : ∀ n i p k d, q ≠ .store n i p k d
theorem link_step {c : Cx} {h s τ} {z : c.Z} (A : At c h s σ z τ) {q a M} (hq : Acts q) {n : Nat} {r'' : VS} (e : s.runs[n]? = some r)
    {v u : VSt} {nk : Nat} {l : List Nat} {p : Nat → Nat × Vec} (ov : Only n s.v v) (ou : Only n σ.c.v u) (bl : r''.1 = r'.1)
    (hk : nk ≤ c.j ↔ s.nk ≤ c.j) (cs : r.1.cs.isSome → r'.1.cs.isSome)
    (lin : ∀ m, m ∈ l ↔ ∃ n0, (VH.firsts ((q, a) :: flat h) .keygen)[c.j]? = some n0 ∧ VH.Root ((q, a) :: flat h) m n0)
    (l1 : ∀ m ∈ σ.lin, m ∈ l) (l2 : ∀ m ∈ l, m ∈ σ.lin ∨ (m = n ∧ σ.lin ≠ [] ∧ ∀ i w x, ¬ (flat h).Formed n i w x))
    (p1 : ∀ m, m ≠ n → p m = σ.par m) (p2 : (n ∈ l → n ∈ σ.lin) ∧ p n = σ.par n ∨ r.1.cs = none)
    (par : ∀ m ∈ l, ∀ m' k' d, VH.Parent ((q, a) :: flat h) m m' k' d → σ.ix m' = some (p m).1 ∧ (p m).2 = d)
    (off : n ∉ l → r'' = r' ∧ u.out n = v.out n ∧ u.key n = v.key n)
    (on : n ∈ l → r'.1.R = r.1.R ∧ r'.1.cs = r.1.cs ∧ r'.2.O = r.2.O ∧ r'.2.W = r.2.W ∧ r'.2.lt = r.2.lt ∧ r'.1.md ≠ some false ∧
      (r'.1.md = some true → ∃ x, σ.e = some x ∧ r'.2.κ = kap c.k x ∧ ∀ i : Id, i.val < 128 → r'.2.K i = sto c.k z (p n) i)) :
    Link c.E c.k c.j ((.q q M, .a a) :: h, ⟨v, s.runs.set n r', nk⟩) ({ σ with c := ⟨u, σ.c.runs.set n r'', nk⟩, lin := l, par := p }, z) τ := by
  have L := A.r
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have st : ∀ m i w k' d, VH.Stored ((q, a) :: flat h) m i w k' d ↔ (flat h).Stored m i w k' d := fun m i w k' d =>
    PB.stored_cons.trans ⟨fun x => x.resolve_left (hq.store _ _ _ _ _), .inr⟩
  have nw : ∀ m x, s.runs[m]? = some x → m ≠ n → (s.runs.set n r')[m]? = some x := fun m x y w => by
    rw [List.getElem?_set_ne (Ne.symm w)]; exact y
  have ns : (s.runs.set n r')[n]? = some r' := List.getElem?_set_self lt
  refine ⟨⟨⟨?_, rfl, ou.1.trans (L.blind.2.2.trans ov.1.symm)⟩, fun m hm => ?_, fun w x => ?_, lin, fun w o => ?_, par, fun m b x => ?_,
    fun m b x => ?_, fun m hm x y => ?_, fun m b x i w k' d i1 i2 i3 => ?_, fun x => ?_, ⟨L.len.1, L.len.2.1,
      Nat.le_trans L.len.2.2.1 (count_put _ _ _ _ _ e cs), L.len.2.2.2.trans hk.symm⟩, L.rd, Nat.le_trans L.bsum (A.hs.blocks_le _)⟩, ?_⟩
  · show (σ.c.runs.set n r'').map _ = (s.runs.set n r').map _
    rw [List.map_set, List.map_set, L.blind.1, bl]
  · show (σ.c.runs.set n r'')[m]? = (s.runs.set n r')[m]? ∧ u.out m = v.out m ∧ u.key m = v.key m
    have o := L.off m fun x => hm (l1 m x)
    by_cases w : m = n
    · subst w
      have ln : σ.c.runs.length = s.runs.length := by simpa using congrArg List.length L.blind.1
      rw [ns, List.getElem?_set_self (ln ▸ lt), (off hm).1]; exact ⟨rfl, (off hm).2⟩
    · rw [List.getElem?_set_ne (Ne.symm w), List.getElem?_set_ne (Ne.symm w), (ou.2.2 m w).1, (ou.2.2 m w).2, (ov.2.2 m w).1, (ov.2.2 m w).2]
      exact o
  · show u.disk w = v.disk w
    rw [ou.2.1, ov.2.1]; exact L.disk w x
  · show σ.own w = some o ↔ ∃ m i k', VH.Stored ((q, a) :: flat h) m i w k' o.1.2 ∧ _
    simp only [st]; exact L.own w o
  · obtain ⟨a1, ⟨y, a2, a3⟩, a4⟩ := L.ix m b x
    refine ⟨l1 m a1, ?_, a4⟩
    by_cases w : m = n
    · subst w; rw [e] at a2; cases a2
      obtain ⟨o1, o2, o3, -⟩ := on (l1 m a1)
      exact ⟨r', ns, a3.move ⟨rfl, rfl, rfl⟩ o1 o2 o3⟩
    · exact ⟨y, nw m y a2 w, a3.move ⟨rfl, rfl, rfl⟩ rfl rfl rfl⟩
  · obtain ⟨a1, ⟨y, c0, B, V, a2, a3⟩, a4⟩ := L.blk m b x
    refine ⟨l1 m a1, ?_, a4⟩
    by_cases w : m = n
    · subst w; rw [e] at a2; cases a2
      obtain ⟨o1, o2, o3, o4, o5, -⟩ := on (l1 m a1)
      exact ⟨r', c0, B, V, ns, a3.move (p2.resolve_right (by rw [a3.cs]; nofun)).2 o1 o2 o3 o4 o5⟩
    · exact ⟨y, c0, B, V, nw m y a2 w, a3.move (p1 m w) rfl rfl rfl rfl rfl⟩
  · rcases get_put e y with ⟨rfl, rfl⟩ | ⟨w, y⟩
    · obtain ⟨o1, o2, -, -, -, o6, o7⟩ := on hm
      refine ⟨o6, fun i => ?_, o7⟩
      rw [o2] at i; rw [o1]
      exact (L.has m ((p2.resolve_right fun w => by rw [w] at i; cases i).1 hm) r e).2.1 i
    · have := L.has m ((l2 m hm).resolve_right fun t => w t.1) x y
      exact ⟨this.1, this.2.1, by show _ → ∃ e, _ ∧ _ ∧ ∀ i : Id, _ → _ = sto c.k z (p m) i; rw [p1 m w]; exact this.2.2⟩
  · rcases get_put e i2 with ⟨rfl, rfl⟩ | ⟨_, y⟩
    · rw [(on (l1 m (L.ix m b i1).1)).1]; exact L.key m b r i w k' d i1 e ((st ..).1 i3)
    · exact L.key m b x i w k' d i1 y ((st ..).1 i3)
  · refine L.sd fun y => ?_
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil l x
    rcases l2 m hm with t | t
    · rw [y] at t; cases t
    · exact t.2.1 y
  · refine A.f.frame (PB.Rf.Ext.refl _) (PB.Rr.formed_cons hq.form) (PB.Rr.live_cons A.f.live hq.fin) (PB.Rr.hash_cons hq.hash)
      ⟨rfl, rfl, rfl, .inr rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ ⟨l1, fun m hm => (l2 m hm).imp id fun ⟨t1, _, t2⟩ => t1 ▸ t2⟩
      ⟨fun _ _ x => x, fun _ _ x => .inl x⟩
    have := A.f.kr
    show if nk ≤ c.j then _ else _
    simp only [hk]; exact this

attribute [local irreducible] Par.step unifT FitS
variable {law : LR → List Common → Dist New} {s : VS} {x : RunIn}
theorem pass_len {b : LR} {u o cs f} (e : (b.go u x).1 = .pass o cs f) : ∃ i y, x = .reply i y ∧ 3 ≤ (b.t.tr i).length := by
  obtain ⟨i, y, J, a, -, -, -, d, -⟩ := PB.step_pass e
  have := PB.stop_ge b.R i
  have d : (b.t.tr i).length + 1 = b.R.stop i := d
  cases x <;> cases a
  exact ⟨_, _, rfl, by omega⟩
theorem passV_cs {i o cs f y} (h : (passV law s i o cs f).Supp y) (c : s.1.cs.isSome) : y.2.1.cs.isSome := by
  unfold passV at h; dsimp only at h
  split at h
  · exact (PB.supp_zero h).elim
  split at h
  · split at h
    · rw [supp_pure h]; exact c
    split at h
    · exact (PB.supp_zero h).elim
    obtain ⟨s', a, b⟩ := supp_bind h
    split at b
    · rw [supp_pure b, supp_pure a]; exact c
    · exact (PB.supp_zero b).elim
  · obtain ⟨s', a, rfl⟩ := supp_map h
    split at a
    · split at a
      · rw [supp_pure a]; exact c
      · exact (PB.supp_zero a).elim
    · rename_i w; rw [w] at c; cases c
theorem passV_old {i o cs f y} (h : (passV law s i o cs f).Supp y) (c : s.1.cs.isSome) (md : s.1.md ≠ some false) :
    ∃ o', y = (.pass o' cs (if s.1.R.kind = .reshare then f else s.1.F i), s) := by
  unfold passV at h; dsimp only at h
  split at h
  · exact (PB.supp_zero h).elim
  by_cases k : s.1.R.kind = .reshare
  · rw [if_pos k] at h ⊢
    split at h
    · exact (PB.supp_zero h).elim
    obtain ⟨s', a, b⟩ := supp_bind h
    split at b
    · rw [supp_pure b, supp_pure a]; exact ⟨_, rfl⟩
    · exact (PB.supp_zero b).elim
  · rw [if_neg k] at h ⊢
    obtain ⟨s', a, rfl⟩ := supp_map h
    split at a
    · split at a
      · rw [supp_pure a]; exact ⟨_, rfl⟩
      · exact (PB.supp_zero a).elim
    · rename_i w; rw [w] at c; cases c
theorem passV_none {i o cs f} (k : s.1.R.kind = .reshare) (md : s.1.md = none) : passV law s i o cs f = .zero := by
  unfold passV; dsimp only; rw [if_pos k, if_neg (show ¬ s.1.md = some false by rw [md]; nofun), if_pos md]; split <;> rfl
theorem keys_eq {b : LR} (md : b.md ≠ some false) (y y' : HR) : keys (b, y) = keys (b, y') := by
  funext j; unfold keys; dsimp only; split <;> first | rfl | (rename_i e; exact absurd e md)
theorem keys_none {b : LR} (md : b.md = none) (y : HR) : keys (b, y) = fun _ => .nil := by
  funext j; unfold keys; dsimp only; rw [md]
theorem kept_np {o : RunOut} (c : ¬ IsPass o) (v n i) : kept v n i o = (.out o, v) := by
  cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ c
theorem mode_cs (s : VS) (x : RunIn) : (mode s x).1.cs = s.1.cs := by
  rcases mode_cases s x with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e] <;> rfl
theorem actV_supp {y} (h : (actV law s x).Supp y) : (s.1.cs.isSome → y.2.1.cs.isSome) ∧
    (IsPass y.1 → IsPass ((mode (load s x) x).1.go (keys (mode (load s x) x)) x).1) := by
  have m : (mode (load s x) x).1.cs = s.1.cs := by rw [mode_cs, load_fst]
  unfold actV at h
  split at h
  · exact (PB.supp_zero h).elim
  dsimp only at h
  split at h
  · rename_i e; exact ⟨fun c => passV_cs h (by rw [← m] at c; exact c), fun _ => ⟨_, _, _, e⟩⟩
  · rw [supp_pure h]; exact ⟨fun c => by rw [← m] at c; exact c, id⟩

end E2E.AB
