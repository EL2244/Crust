import Model.AR.BxLd
set_option linter.unusedSimpArgs false
/-! Encapsulation and decapsulation through the labels. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {x y : SB K} {r : BA K × SB K} {L : AK.LSt K} {n : KN K}
attribute [local irreducible] unifT

theorem fits_leaf (h : Leaf x n) : Fits x n n ∧ isLow n = true ∧ isPair n = false := by
  rcases id h with q | ⟨m, rfl, _⟩
  · cases n <;> first | (cases q; done) | exact ⟨⟨h, rfl⟩, rfl, rfl⟩
  · exact ⟨⟨h, rfl⟩, rfl, rfl⟩
theorem key_fin (so : Sound x) (e : Ek x y) (lg : LGrow x.1.names.length x.2.L L) (lb : Grow x (setL y L) → Lbl (setL y L))
    (eq : y.1 = { x.1 with ro := y.1.ro, names := x.1.names ++ [n], encs := y.1.encs, made := y.1.made, decd := y.1.decd })
    (hid : HidEq x.1 y.1) (low : isLow n = true) : KeyOut x (setL y L) n :=
  ⟨e.1.setL lg, ⟨(e.2 so.toSound0).setL, lb (e.1.setL lg)⟩, eq, hid, isLow.vk low⟩
theorem hid_same {s t : ISt K} (a : t.ro = s.ro) (b : t.priv = s.priv) (d : t.early = s.early) : HidEq s t :=
  ⟨fun n c _ => by cases n <;> simp only [valAt, a, b], d⟩
theorem leaf_enc (so : Sound x) {k v} (h : look x.1.encs k = some v) : Leaf x v.2 := by
  obtain ⟨n, i, j, p | e⟩ := k
  · obtain ⟨a, l, q⟩ := so.made _ (so.enc n i j p v h).1; exact .inr ⟨a, q, l⟩
  · exact .inl (so.encTo n i j e v h)
def CtOut (x : SB K) (k : (KN K × Tk) × Id × Id × (Party ⊕ K.EK)) (r : BA K × SB K) : Prop :=
  ∃ n ct, KeyOut x r.2 n ∧ r.1 = .ct ct x.1.names.length ∧ look r.2.1.encs k = some (ct, n) ∧ look r.2.2.L.mk' x.1.names.length = some n
theorem key_enc {sv tk i j} (so : Sound x) (hv : sv < x.1.names.length ∧ SB.isTree (x.1.name sv))
    (h : (c.st K x (.enc sv tk i j (partyAt tk.1 j))).Supp r) : CtOut x ((x.1.name sv, tk), i, j, .inl (partyAt tk.1 j)) r := by
  obtain ⟨a, u⟩ := r
  replace h := sx_st h
  obtain ⟨L, y, h, e⟩ := h
  dsimp only at h e; subst e
  have l := so.lab
  simp only [AK.boxL] at h
  have h := sx_named h
  rw [namesL_tree l hv] at h
  obtain ⟨g, ⟨d, q, h⟩ | ⟨q, t0, t1, u, κ, up, hk, hm, hc, h⟩⟩ := sx_enc h <;> obtain ⟨t, v, _, up', h⟩ := sx_key h <;> have h := sx_log h <;>
    dsimp only at h
  · rw [(l.encs _ _ _ _ _ q).2] at h
    cases sx_ret h
    have f := leaf_enc so q
    refine ⟨d.2, d.1, key_fin so ((ek_push x (fits_leaf f).2.1).trans (ek_keys _ up' _)) (lg_push l rfl rfl rfl rfl (fun _ _ h => h) (.inl rfl))
      (fun G => lbl_push' l G rfl rfl (fits_leaf (f.up G)).1 rfl rfl (fun p => by rw [(fits_leaf f).2.2] at p; cases p) (fun _ _ _ h => .inl h)
        rfl rfl rfl rfl rfl rfl fun _ _ h => h) rfl (hid_same rfl rfl rfl) (fits_leaf f).2.1, rfl, q, bx_self⟩
  · have q' : look x.2.L.n.encs ((x.1.name sv, tk), i, j) = none := by
      cases o : look x.2.L.n.encs ((x.1.name sv, tk), i, j) with
      | none => rfl
      | some d => have := l.back _ (bx_mem o); dsimp only at this; rw [q] at this; cases this
    rw [q'] at h
    cases sx_ret h
    have old : ∀ k i' j' p ct, look x.1.encs (k, i', j', .inl p) ≠ some (ct, .base x.1.names.length) := fun k i' j' p ct o => by
      rcases leaf_enc so o with b | ⟨m, b, lt⟩ <;> cases b; exact Nat.lt_irrefl _ lt
    refine ⟨_, u.ct, key_fin so (((ek_keys x up x.2.log).trans (ek_enc (k := { x.2 with toKSt := t0 }) q hc hk hm)).trans (ek_keys _ up' _))
      (lg_push l rfl rfl rfl rfl (fun _ _ h => h) ?_)
      (fun G => lbl_push l G rfl rfl ⟨.inr ⟨_, rfl, by simp [setL, ISt.push]⟩, rfl⟩ rfl rfl nofun (fun _ _ _ h => .inl h)
        (congrArg (_ :: ·) l.made) (fun k i' j' p v o => ?_) (fun e he => ?_) (fun e he => ?_) (fun m o => ?_) (fun k i' j' p e => ?_)
        fun k i' j' e v o => l.tos k i' j' e v ((bx_new o).resolve_right fun q => by cases q.1)) rfl (hid_same rfl rfl rfl) rfl, rfl, bx_self, bx_self⟩
    · dsimp only; split
      · exact .inr ⟨u, rfl⟩
      · exact .inl rfl
    · rcases bx_new o with o | ⟨e1, e2⟩
      · exact ⟨(l.encs _ _ _ _ _ o).1, bx_keep q' (l.encs _ _ _ _ _ o).2⟩
      · cases e1; cases e2; exact ⟨rfl, bx_self⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact bx_self
      · exact G.encs _ _ (l.back e he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨u, List.mem_cons_self, rfl⟩
      · exact let ⟨b, b1, b2⟩ := l.log e he; ⟨b, List.mem_cons_of_mem _ b1, b2⟩
    · have o' : (look x.2.L.n.opn m).isSome ∨ (m = x.1.names.length ∧ partyAt tk.1 j ∈ x.2.L.n.corrupted) := by
        simp only [setL] at o; split at o
        · rename_i b
          obtain ⟨w, o⟩ := Option.isSome_iff_exists.1 o
          exact (bx_new o).imp (fun o => Option.isSome_iff_exists.2 ⟨w, o⟩) fun o => ⟨o.1, b⟩
        · exact .inl o
      rcases o' with o | ⟨rfl, b⟩
      · refine ⟨G.lt (l.opn m o).1, fun k i' j' p ct w => ?_⟩
        rcases bx_new w with w | ⟨_, e2⟩
        · exact ((l.opn m o).2 _ _ _ _ _ w).imp_right (·.grow G)
        · cases e2; exact absurd (l.opn _ o).1 (Nat.lt_irrefl _)
      · refine ⟨by simp [setL, ISt.push], fun k i' j' p ct w => ?_⟩
        rcases bx_new w with w | ⟨e1, _⟩
        · exact absurd w (old _ _ _ _ _)
        · cases e1; exact .inl b
    · by_cases b : ((x.1.name sv, tk), i, j, (Sum.inl (partyAt tk.1 j) : Party ⊕ K.EK)) = (k, i', j', .inl p)
      · cases b; exact .inr ((bx_ne (by intro q; cases q)).trans (g e))
      · exact (l.aim k i' j' p e).imp (bx_ne b).trans (bx_ne (by intro q; cases q)).trans
theorem key_encTo {sv tk i j e} (so : Sound x) (hv : sv < x.1.names.length ∧ SB.isTree (x.1.name sv))
    (h : (c.st K x (.encTo sv tk i j e)).Supp r) : CtOut x ((x.1.name sv, tk), i, j, .inr e) r := by
  obtain ⟨a, u⟩ := r
  replace h := sx_st h
  obtain ⟨L, y, h, e⟩ := h
  dsimp only at h e; subst e
  have l := so.lab
  simp only [AK.boxL] at h
  have h := sx_named h
  rw [namesL_tree l hv] at h
  obtain ⟨t, v, tv, tm, h⟩ := sx_own h
  obtain ⟨g, ⟨d, q, h⟩ | ⟨q, h⟩⟩ := sx_plant h <;> cases sx_ret h
  · obtain ⟨v', b, e2⟩ := l.tos _ _ _ _ _ q
    cases (tm _ _ b).symm.trans tv
    obtain ⟨d1, d2⟩ := d
    cases e2
    exact ⟨_, d1, key_fin so (ek_push x rfl) (lg_push l rfl rfl rfl rfl (fun _ _ h => h) (.inl rfl))
      (fun G => lbl_push' l G rfl rfl ⟨.inl rfl, rfl⟩ rfl rfl nofun (fun _ _ _ h => .inl h) rfl rfl rfl rfl rfl rfl tm)
      rfl (hid_same rfl rfl rfl) rfl, rfl, q, bx_self⟩
  · refine ⟨_, _, key_fin so ((ek_encTo q _ _).trans (ek_push _ rfl)) (lg_push l rfl rfl rfl rfl (fun _ _ h => h) (.inl rfl))
      (fun G => lbl_push l G rfl rfl ⟨.inl rfl, rfl⟩ rfl rfl nofun (fun _ _ _ h => .inl h) l.made
        (fun k i' j' p v o => l.encs k i' j' p v ((bx_new o).resolve_right fun q => by cases q.1)) (fun e he => G.encs _ _ (l.back e he)) l.log
        (fun m o => ⟨G.lt (l.opn m o).1, fun k i' j' p ct w => ((l.opn m o).2 _ _ _ _ _ ((bx_new w).resolve_right fun q => by cases q.1)).imp_right (·.grow G)⟩)
        (fun k i' j' p e' => ?_) fun k i' j' e v o => ?_) rfl (hid_same rfl rfl rfl) rfl, rfl, bx_self, bx_self⟩
    · by_cases b : ((x.1.name sv, tk), i, j, (Sum.inr e : Party ⊕ K.EK)) = (k, i', j', .inr e')
      · cases b; exact .inl ((bx_ne (by intro q; cases q)).trans (g p))
      · exact (l.aim k i' j' p e').imp (bx_ne (by intro q; cases q)).trans (bx_ne b).trans
    · rcases bx_new o with o | ⟨e1, e2⟩
      · exact let ⟨b, b1, b2⟩ := l.tos _ _ _ _ _ o; ⟨b, tm _ _ b1, b2⟩
      · cases e1; cases e2; exact ⟨_, tv, rfl⟩
theorem key_dec {p ct} (so : Sound x) (h : (c.st K x (.dec p ct)).Supp r) : ∃ n, KeyOut x r.2 n ∧ r.1 = .h x.1.names.length ∧
    DecAt r.2 p ct n ∧ look r.2.2.L.mk' x.1.names.length = some n ∧ Leaf x n := by
  obtain ⟨a, u⟩ := r
  replace h := sx_st h
  obtain ⟨L, y, h, e⟩ := h
  dsimp only at h e; subst e
  have l := so.lab
  simp only [AK.boxL] at h
  obtain ⟨t0, u, n, e0, up, dn, h⟩ := sx_dec so.toSound0 h
  obtain ⟨t, v, e1, up', h⟩ := sx_key h
  cases (up'.1 _ _ e0).symm.trans e1
  have fd : (x.1.made.find? fun e => e.1 = p ∧ e.2.1 = ct) =
      (x.2.L.n.made.find? fun e => e.1 = p ∧ e.2.1 = ct).map fun e => (e.1, e.2.1, .base e.2.2) := by rw [l.made, List.find?_map]; rfl
  have k : Leaf x n ∧ ((AK.BAA.a a, L), y) = ((.a (.h x.1.names.length), { x.2.L with mk' := (x.1.names.length, n) :: x.2.L.mk' }),
      ISt.push { x.1 with decd := ct :: x.1.decd } n, { x.2 with toKSt := t }) := by
    have dn := dn
    simp only [decN] at dn
    cases q : x.2.L.n.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
    | some d =>
      rw [q] at h fd; rw [fd] at dn; cases dn
      obtain ⟨m, lt, b⟩ := so.made _ (List.mem_of_find?_eq_some fd)
      exact ⟨.inr ⟨m, b, lt⟩, sx_ret h⟩
    | none => rw [q] at h fd; rw [fd, e0] at dn; cases dn; exact ⟨.inl rfl, sx_ret h⟩
  obtain ⟨f, k⟩ := k
  cases k
  have E1 := (ek_keys x up x.2.log).trans (ek_decd _ ct)
  have E2 := (ek_push ({ x.1 with decd := ct :: x.1.decd }, { x.2 with toKSt := t0 }) (fits_leaf f).2.1).trans (ek_keys _ up' x.2.log)
  exact ⟨n, key_fin so (E1.trans E2) (lg_push l rfl rfl rfl rfl (fun _ _ h => h) (.inl rfl))
    (fun G => lbl_push' l G rfl rfl (fits_leaf (f.up G)).1 rfl rfl (fun p => by rw [(fits_leaf f).2.2] at p; cases p) (fun _ _ _ h => .inl h)
      rfl rfl rfl rfl rfl rfl fun _ _ h => h) rfl (hid_same rfl rfl rfl) (fits_leaf f).2.1, rfl,
    E2.1.dec p ct n ⟨List.mem_cons_self, dn⟩, bx_self, f⟩

end E2E.AR
