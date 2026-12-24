import RecursiveVerifier.FoldWeights
import RecursiveVerifier.TextOpenings
/-! The hashing and the fold of a node's text are a run of the last game's verifier. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField List RecursiveVerifier.Tag
open Leaf hiding Out
open TowerProofs (mle trunc IP IOP)
open TowerProofs.Rows (In Out)
open TowerProofs.ChildLayoutSteps (w8 part)
open TowerProofs.HiddenFolds (ek)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop}
theorem wp_t7 {a b c d} (h : a < 4096 ∧ b < 256) (x p q) : Wp ρ B (call w7.o (w7.ct 7 a b) c d false x p q) fun y => (one ⟨D4 ρ x, ct 255 0 ⟨7, a, false, b, c, d⟩, D4 ρ p, D4 ρ q⟩).Runs (BB ρ B 99) (D4 ρ (q4 y 0)) := by
  have := wp_tc (ρ := ρ) (B := B) (w := w7) (r := 255) (by omega) rfl (by decide) (t := ⟨7, a, false, b, c, d⟩) ⟨by show 7 < 8; omega, h⟩ x p q
  dsimp only at this; exact this.mono fun _ ⟨Y, u, v⟩ => .ask u (v ▸ .ret)
theorem wp_b7 {cl a ky} {m : List Tm} (c8 : cl < 8) : ∀ c j v, a + j + c < 256 → (bk7 cl m.length ky ((vk ρ m).getD · 0) a j).Runs (BB ρ B 99) (D4 ρ v) →
    Wp ρ B (blks w7 7 cl m c (a + (j + 1)) v) fun u => (bk7 cl m.length ky ((vk ρ m).getD · 0) a (j + c)).Runs (BB ρ B 99) (D4 ρ u)
  | 0, _, _, _, h => .pure h
  | c + 1, j, v, e, h => by
    unfold blks
    wp wp_t7 (by omega) _ _ _ with o, ho
    rw [D4_q4 m, D4_q4 m] at ho; rw [show j + (c + 1) = j + 1 + c by omega]
    exact wp_b7 c8 c (j + 1) _ (by omega) (TowerProofs.OP.runs_bind.2 ⟨_, h, ho⟩)
theorem wp_kh7 {cl} (ky) {m : List Tm} (c8 : cl < 8) (l : 0 < m.length ∧ m.length ≤ 256) : Wp ρ B (kh7 cl ky m) fun d => (Tag.kh7 cl m.length (cD ky) ((vk ρ m).getD · 0)).Runs (BB ρ B 99) (D4 ρ d) := by
  unfold kh7
  wp wp_mr (Q := fun c u => (bk7 cl m.length (cD ky) ((vk ρ m).getD · 0) (16 * c) (min 16 ((m.length + 7) / 8 - 16 * c) - 1)).Runs (BB ρ B 99) (D4 ρ u)) _ (fun c u => by
    obtain ⟨k, e⟩ : ∃ k, min 16 ((m.length + 7) / 8 - 16 * c) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [e]; unfold blks
    wp wp_t7 (by omega) _ _ _ with o, ho
    rw [D4_q4 m, D4_q4 m] at ho
    exact (wp_b7 c8 k 0 _ (by omega) ho).mono fun _ z => by rwa [Nat.zero_add] at z) with y, ⟨-, h⟩
  unfold Tag.kh7; split
  · rw [show ((m.length + 7) / 8 + 15) / 16 = 1 by omega] at h ⊢
    have := h (mapD cs ky) 0 (by omega); rw [show min 16 ((m.length + 7) / 8 - 16 * 0) - 1 = (m.length - 1) / 8 by omega] at this
    exact .pure this
  · rw [show ((m.length + 7) / 8 + 15) / 16 = 2 by omega] at h ⊢
    have a := h (mapD cs ky) 0 (by omega); have b := h (mapD cs ky) 1 (by omega)
    rw [show min 16 ((m.length + 7) / 8 - 16 * 0) - 1 = 15 by omega] at a; rw [show min 16 ((m.length + 7) / 8 - 16 * 1) - 1 = (m.length - 1) / 8 - 16 by omega] at b
    iterate 3 rw [par, if_pos (by decide)]
    rw [par, if_neg (by decide), par, par]
    iterate 3 (refine Wp.bind (.pure (Φ := Eq _) rfl) ?_; rintro _ rfl)
    wp wp_t7 (by omega) _ _ _ with o, ho
    exact .pure (TowerProofs.OP.runs_bind.2 ⟨_, a, TowerProofs.OP.runs_bind.2 ⟨_, b, ho⟩⟩)
theorem wds_at : ∀ (o : List In) (L : List ℕ) i, (∀ (k : ℕ) z, o[k]? = some z → L[k]? = some (wz z).length) → (L.take i).sum < (wds o).length → ∃ z, o[i]? = some z ∧ wz z = ((wds o).drop (L.take i).sum).take (wz z).length
  | [], _, _, _, h => nomatch h
  | z :: o, _, 0, _, _ => ⟨z, rfl, by simp [wds]⟩
  | z :: o, [], _ + 1, h, _ => nomatch h 0 z rfl
  | z :: o, a :: L, i + 1, h, u => by
    cases h 0 z rfl
    simp only [wds, flatMap_cons, take_succ_cons, sum_cons, length_append] at u ⊢
    rw [← drop_drop, drop_left]; exact wds_at o L i (fun k y e => h (k + 1) y e) (by unfold wds; omega)
variable {fo : ℕ → Tag.Fo} {ok : ∀ i, (fo i).ok} {key : DD} {x : Fin 256 × Fin 256}
/-- fold_d2 for calls with free keys and padding -/
theorem fold_d3 {B : In × Out → Prop} {ka kc kp} {o : List In} {H : ℕ → ℕ → K} {w p : ℕ → K} (l : (wds o).length = (fo x.2).n) (c4 : 4 ≤ (fo x.2).cw) (h : ∀ (k : ℕ) z, o[k]? = some z → ∃ a, (fo x.2).cs[k]? = some a ∧ z.ct = ct x.1 x.2 a.1)
    (hH : ∀ j < (fo x.2).k, (Tag.kh7 1 (13 + 3 * (fo x.2).pt) ka (H j)).Runs B (.of ((wds o).getD · 0) ((fo x.2).cw * j)))
    (hz : (fo x.2).zk → (Tag.kh7 3 12 kc w).Runs B (.of ((wds o).getD · 0) ((fo x.2).cw * (fo x.2).k)) ∧ (Tag.kh7 2 (3 * (fo x.2).pt) kp p).Runs B ((fo x.2).lt (wds o) (ckTop 12 w 0))) :
    (Tag.fl fo ok key).D2 B x o (fun j => if j < 2 * (fo x.2).k then ckTop (13 + 3 * (fo x.2).pt) (H (j / 2)) (j % 2) else if j < 2 * (fo x.2).k + (fo x.2).zk.toNat then ckTop 12 w 0 else [])
      fun j => if j < 2 * (fo x.2).zk.toNat then ckTop (3 * (fo x.2).pt) p j else [] := by
  obtain ⟨o1, -, -, o4, o5⟩ := ok x.2
  have b := Bool.toNat_le (fo x.2).zk
  have zk : 0 < (fo x.2).zk.toNat → (fo x.2).zk := by cases (fo x.2).zk <;> simp
  have wl : ∀ a ∈ (fo x.2).cs, ∀ z : In, z.ct = ct x.1 x.2 a.1 → wz z = ((w8 z).take (a.1.ln / 8)).drop (if a.1.bk = 0 then 4 else 0) ∧ (wz z).length = nwd a.1 := fun a m z e => by
    have g := o1 a m; have u := g.1.2.2.2
    rw [wz_ct e ⟨u.1, u.2.1⟩]; simp only [g.2.2.1]; exact ⟨trivial, by rw [length_drop, length_take, show (w8 z).length = 8 from rfl, min_eq_left (by omega)]; rfl⟩
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> dsimp only <;> split <;> rename_i c; rotate_left
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; exact kh7_pa (by omega) (by omega) (hz (zk (by omega))).2 (by omega) (by omega)
  · rfl
  obtain ⟨-, a2, a3⟩ := o5 (j / 2) (by omega)
  obtain ⟨z, e, ez⟩ := wds_at o ((fo x.2).cs.map (nwd ·.1)) ((fo x.2).tp (j / 2)) (fun k z e => let ⟨a, u, v⟩ := h k z e; by rw [getElem?_map, u, (wl a (mem_of_getElem? u) z v).2]; rfl) (by
    rw [← map_take, l, Tag.Fo.n]
    by_cases q : j / 2 < (fo x.2).k
    · have := Nat.mul_le_mul_left (fo x.2).cw q; rw [Nat.mul_succ] at this; omega
    · rw [if_pos (zk (by omega)), ← show j / 2 = (fo x.2).k by omega]; omega)
  obtain ⟨a, u, tc⟩ := h _ z e
  have g := o1 a (mem_of_getElem? u); have wl := wl a (mem_of_getElem? u) z tc
  rw [← map_take, wl.2, wl.1] at ez; rw [show (fo x.2).cs.getD _ default = a by simp [getD, u]] at a2 a3
  generalize a.1 = t, (((fo x.2).cs.take ((fo x.2).tp (j / 2))).map (nwd ·.1)).sum = s, wds o = m at *
  have q := ct_fold x.1.2 x.2.2 g.1
  have pt : part z ((fo x.2).pa t) = .of (m.getD · 0) ((fo x.2).cw * (j / 2)) := by
    have k : ∀ (m : List K) s o, o + 4 ≤ nwd t → TowerProofs.Rows.D.of (((m.drop s).take (nwd t)).getD · 0) o = .of (m.getD · 0) (s + o) := fun m s o v => by
      simp only [TowerProofs.Rows.D.of, getD_eq_getElem?_getD, getElem?_take, getElem?_drop, add_assoc, show o < nwd t by omega, show o + 1 < nwd t by omega, show o + 2 < nwd t by omega, show o + 3 < nwd t by omega, if_true]
    rw [← a2, ← k _ _ _ a3, ← ez, drop_take, ← nwd, k _ _ _ a3]; unfold Tag.Fo.pa; by_cases y : t.bk = 0
    · simp only [y, ne_eq, not_true, false_and, if_true, if_false]; rfl
    · split_ifs <;> first | rfl | simp_all
  have on : ∀ cl n c w, cl < 8 → n ≤ 256 → c < 2 → (fL fo ok key).rt x j 0 = Tag.mp 255 0 (rtFold cl n c) → (fL fo ok key).Pa B (Tag.mp 255 0 (rtFold cl n c)) (ckTop n w c) (.of (m.getD · 0) ((fo x.2).cw * (j / 2))) →
      (fL fo ok key).Opn B x j z 0 (ckTop n w c) := fun cl n c w a1 a2 a4 r p => by
    obtain ⟨t', f, R, e, k, r7⟩ : ∃ t' f R, rtFold cl n c = (t', f) :: R ∧ t'.okFold ∧ t'.ro = 7 := by
      unfold rtFold; split
      · obtain ⟨R, r⟩ := ch7_hd (cl := cl) (n := n) 0 ((n - 1) / 8); exact ⟨_, _, _, r, t7_ok a1 (by omega), rfl⟩
      · exact ⟨_, _, _, rfl, by simp only [Tg.okFold, p7, and_true]; omega, rfl⟩
    have v := (ct_fold (r := 255) (dm := 0) (by omega) (by omega) k).1
    refine ⟨((ct 255 0 t', t'.sd), f), by rw [r, e]; rfl, fun z => ?_, _, ?_, (take_of_length_le (by simp only [ckTop, length_map, length_range]; split_ifs <;> omega)).symm⟩
    · have := congrArg (fun t => (un t).ro) ((congrArg Prod.fst z).trans tc); simp only [v, q.1] at this; omega
    · rw [r]; simp only [tc, v, q.1, q.2.1, g.2.1, r7, if_true, Nat.reduceEqDiff, if_false, pt]; exact p
  refine ⟨_, e, ?_⟩; split
  · exact on 1 _ _ _ (by omega) (by omega) (by omega) (congrArg _ (if_pos ‹_›)) (kh7_pa (by omega) (by omega) (hH _ (by omega)) (by omega) (by omega))
  · exact on 3 _ _ _ (by omega) (by omega) (by omega) (congrArg _ (if_neg ‹_›)) (kh7_pa (by omega) (by omega) (show j / 2 = (fo x.2).k by omega ▸ (hz (zk (by omega))).1) (by omega) (by omega))
theorem tr_fl {w : Ow} (rk : w.rk.v ρ = .ofNat 64 x.1) (wd : w.dm = x.2) (cm : ∀ a ∈ (fo x.2).cs, a.2.2 = false) : Tr ρ w x.1 (fL fo ok key) x 6 ((fo x.2).cs.map unG) where
  hr := x.1.2
  rk := rk
  hd := wd ▸ x.2.2
  lk i a e := by
    rw [getElem?_map] at e; obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨p, rfl⟩ := List.getElem?_eq_some_iff.1 e'
    have w := (ok _).1 _ (getElem_mem p)
    refine ⟨congrArg (·.2.1) (getD_eq_getElem _ _ p), (cm _ (getElem_mem p)).symm, fun z v c q => ⟨p, by simp only [getD_eq_getElem _ _ p]; rw [c, wd, ← w.2.1, ct_un], ?_⟩⟩
    rw [← q]; split
    · subst i; rw [if_pos (show (unG _).bk = 0 from (ok x.2).2.2.1 _ (by simp [head?_eq_getElem?, p]))]; rfl
    have b : i - 1 < (fo x.2).cs.length := by omega
    have u := (ok _).1 _ (getElem_mem b)
    simp only [getD_eq_getElem _ _ p, getD_eq_getElem _ _ b, (ct_fold x.1.2 x.2.2 w.1).1, (ct_fold x.1.2 x.2.2 u.1).1, w.2.1, u.2.1, if_true]
    split; exacts [(if_pos ‹_›).symm, (if_neg ‹_›).symm]
  wf := forall_mem_map.2 fun a m => have u := (ok _).1 a m; ⟨⟨by show 6 < 8; omega, u.1.2.1, u.1.2.2.1⟩, ⟨u.1.2.2.2.1, u.1.2.2.2.2.1⟩, u.2.2.1⟩
theorem bind_at {M C S α β γ : Type} (p : IP M C α) (f : α → IP M C β) (k : β → IOP M C S γ) : (p.bind f).andThen k = p.andThen fun a => (f a).andThen k := by induction p <;> simp only [IP.bind, IP.andThen, *]
theorem wp_srp {w r N y ro cs α} (T : Tr ρ w r N y ro cs) (pd : ℕ → FF) : ∀ (l : List E) j t c, t.L <:+ cs → (∀ i < l.length, fn ρ l i = pd (j + i)) → Wp ρ B (sr w ro false l t c) fun o => o.1.length = l.length ∧
    ∀ κ rs (a : α), Kp ρ B w N y cs o.2.2.2 rs (κ (vs ρ o.1, ev ρ o.2.1)) a → Kp ρ B w N y cs t rs ((srp dE ch pd l.length j (ev ρ c)).andThen κ) a
  | [], _, _, _, _, _ => .pure ⟨rfl, fun _ _ _ => id⟩
  | p :: l, j, t, c, i, h => by
    unfold sr
    wp wp_rd T i 6 false with m, ⟨lm, st⟩
    wp wp_mad _ _ _ with u, hu
    wp wp_mad _ _ _ with c', hc
    wp wp_any _ with y, -
    wp wp_srp (α := α) T pd l (j + 1) _ c' st.1.1 (fun i u => (h (i + 1) (by simpa)).trans (by rw [Nat.add_right_comm]; rfl)) with o, ⟨o1, o2⟩
    have e : ev ρ m.2.ch + pd j = ev ρ (p + m.2.ch) := by rw [ev_add, add_comm, show ev ρ p = pd j from h 0 (by simp)]
    refine .pure ⟨congrArg (· + 1) o1, fun κ rs a z => st.msg lm (fun _ => Co.ch) rfl ?_⟩
    rw [bind_at, e, nx_eq, ← ev_el, ← ev_el, ← ev_add c, ← hu, ← hc]; exact o2 _ _ _ z
theorem flat_drop {α} {f : α → List Tm} {c} (p) : ∀ (ks : List α) j a, (∀ y ∈ ks, (f y).length = c) → ks[j]? = some a → ∃ q, (ks.flatMap f ++ p).drop (c * j) = f a ++ q
  | y :: ks, 0, _, _, e => by cases e; exact ⟨_, append_assoc ..⟩
  | y :: ks, j + 1, a, h, e => by rw [flatMap_cons, append_assoc, Nat.mul_succ, Nat.add_comm, ← drop_drop, drop_left' (h y (.head _))]; exact flat_drop p ks j a (fun z m => h z (.tail _ m)) e
theorem dE_flat (q) : ∀ (l : List E) i, i < l.length → dE (vk ρ (l.flatMap E.l ++ q)) i = fn ρ l i
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => dE_flat q l i (Nat.lt_of_succ_lt_succ h)
theorem ck_get {n i} (H : ℕ → K) (l : 128 < n) (h : i < n) : (ckTop n H 0 ++ ckTop n H 1).getD i 0 = H i := by
  have := R_add 128 (8 * ((n - 1) / 8 - 16 + 1)) H
  simp only [ckTop, if_neg (by omega : ¬ n ≤ 128), if_true, one_ne_zero, if_false, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  erw [← this]; rw [get_R, if_pos (by omega)]
theorem fn3 : ∀ (u : List (List E)) i, (∀ y ∈ u, y.length = 3) → fn ρ u.flatten i = fn ρ (u.getD (i / 3) []) (i % 3)
  | [], _, _ => rfl
  | y :: u, i, h => by
    rw [flatten_cons, fn_app, h y (.head _)]; split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [fn3 u _ fun z m => h z (.tail _ m), show i / 3 = (i - 3) / 3 + 1 by omega, show (i - 3) % 3 = i % 3 by omega]; rfl
end RecursiveVerifier.NodeText
