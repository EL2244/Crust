import Model.AK.TwoStep
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {nk cm : Nat} {cd : Codec} {h : AH K} {F : FN K} {G : GL K}
  {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {q : BQ K} {g y : BH K} {c : Call K}

theorem Rel2.low (R : Rel2 g s t u o l y b k) {a} (ha : D.isH a = false) (hq : ¬ kemE q) : Rel2 g s t u o l ((q, a) :: y) b k :=
  { R with hs := R.hs.low ha hq }
theorem Rel2.pad (R : Rel2 g s t u o l y b k) (cd : Codec) (hq : ¬ kemE q) (z v) :
    Rel2 ((.mention z, .h s.names.length) :: g) (s.push (.val [])) t u o l ((q, .h s.names.length) :: y) (b.push (.val v)) k :=
  ⟨R.toRel0.push (mk := l.mk') (.inl rfl) (R.hs.pad cd hq _ _) (R.tb.old fun p => p.elim) nofun (fun _ => ⟨rfl, trivial⟩) nofun
    (if_neg (by simp [kept, BQ.hk])).symm (fun _ _ z => by rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e) nofun,
   R.en.push R.nr.hf.len rfl nofun nofun⟩
theorem Ctx2.pad (C : Ctx2 cd h (.adv c) F G) (R : Rel2 (base h) s t u o l (baseX x) b k) (z : Big) :
    W nk cm F (.ret (.adv z s.names.length, s.push (.val []))) t u o ≤ X cd nk cm G (lowH .pad fun n => .ret (.adv z n, l)) x b k := by
  rw [X_pad, X_ret, W_ret, R.nr.len]; exact C.ih _ _ _ _ _ _ _ _ _ (R.pad (q := .mention fun _ => 0) cd id _ _)
theorem adv_plain (C : Ctx2 cd h (.adv c) F G) (R : Rel2 (base h) s t u o l (baseX x) b k)
    (hc : ∀ v d, c = .key v d → ¬ pairCall d ∧ ∀ e ∈ s.lab, e.2 = v → ncls e.1 = cls d → cls d = none) :
    W nk cm F (boxN cd s (.adv c)) t u o ≤ X cd nk cm G (lowB (.ro c) fun z => lowH .pad fun n => .ret (.adv z n, l)) x b k := by
  unfold lowB; rw [X_q (q := .ro c) trivial nofun nofun nofun, R_ro]
  exact call_two (Ψ := fun z ro => X cd nk cm G (lowH .pad fun n => .ret (.adv z n, l)) ((.q (.ro c), .a (.big z)) :: x) { b with ro := ro } k) R
    (fun _ _ => X_nn C.nn ..) hc fun ks ap t' u' ro z R' _ _ => C.pad (x := (.q (.ro c), .a (.big z)) :: x) (R'.low rfl id) z
theorem X_open {β : Type} {G : β × XS K → Rat} {a v} (hf : kindAt (baseX x) a = some .seed ∨ kindAt (baseX x) a = some .run) (e : b.name a = .val v)
    (f : BA K → XP K β) : X cd nk cm G (low (.open a) f) x b k = X cd nk cm G (f (.bytes v)) ((.open a, .a (.bytes v)) :: x) b k := by
  unfold low; rw [X_ask (q := .open a) hf]
  simp only [xb, boxX, ISt.expose, e, ISt.bytes, Option.isSome_some, if_true, Prog.run, E_map, E_pure, Option.getD_some]
/-- After the head of a run key or seed: the handle opens, and the rest is the layer's. -/
theorem adv_head (C : Ctx2 cd h (.adv c) F G) (R : Rel2 (base h) s t u o l (baseX x) b k) {a d n} (hd : runCall d ∨ seedCall d) (v : Bytes) :
    W nk cm F (sask (.show (.junk n d)) fun z => .ret (.adv (set64 z v) s.names.length, s.push (.val []))) t u o ≤
    X cd nk cm G (low (.open b.names.length) fun y => match y with
      | .bytes y => own l (.junk n d) fun s z => .ret (.adv (set64 z y) b.names.length, s) | _ => Prog.fail)
      ((.q (.derive a d), .a (.h b.names.length)) :: x) (b.push (.val v)) k := by
  have e : kindAt ((.derive a d, .h b.names.length) :: baseX x) b.names.length = (BQ.derive a d).hk := by
    rw [kind_yes rfl, if_pos (by rw [R.hs.len, R.nr.hf.len, R.nr.len])]
  rw [X_open (v := v) (b := b.push (.val v)) (a := b.names.length) (by
    show kindAt (_ :: baseX x) _ = _ ∨ kindAt (_ :: baseX x) _ = _
    rw [e]; cases d <;> first | exact .inl rfl | exact .inr rfl | exact (hd.elim id id : False).elim) ((getD_snoc ..).trans (if_pos rfl)), R.nr.len]
  exact own_two (R.pad (q := .derive a d) cd id (fun _ => 0) v) (j := .junk n d) trivial fun t' u' lt z R' _ _ => by
    rw [W_ret, X_ret]; exact C.ih _ _ _ _ _ _ _ _ _ R'
theorem named_le {z : Rat} {f : List (KN K) → XP K (BAA K × LSt K)} (h : ∀ x', baseX x' = baseX x → z ≤ X cd nk cm G (f (nl l b.names)) x' b k) :
    z ≤ X cd nk cm G (named l f) x b k := by
  obtain ⟨x', a, e⟩ := X_named (cd := cd) (nk := nk) (cm := cm) (G := G) (l := l) (x := x) (b := b) (k := k) f
  rw [e]; exact h x' a
attribute [local irreducible] W X
theorem cls_pair {n : KN K} (h : ncls n = some .pair) : isPair n := by
  cases n <;> first | trivial | cases h | skip
  rename_i c; cases c <;> cases h
theorem two_adv : Step2 (K := K) cd nk cm (.adv c) := fun h F G C s t u o l x b k R => by
  cases c with
  | pub c => exact adv_plain C R nofun
  | key v d =>
    have e1 : l.n.lab = s.lab := by rw [R.nr.lists]
    have e2 : l.n.cn = s.cn := by rw [R.nr.lists]
    have e3 : l.n.opn = s.opn := by rw [R.nr.lists]
    simp only [boxL]; rw [e1]
    cases f : s.lab.find? fun e => e.2 = v ∧ ncls e.1 = cls d ∧ cls d ≠ none with
    | none =>
      dsimp only; split
      · rename_i p
        simp only [boxN]
        refine pcall_two R C.nn (C.off s) p fun ap t' u' o' lt z R' _ => ?_
        exact C.pad R' z
      · rename_i p
        refine adv_plain C R fun v' d' w => ?_
        cases w
        exact ⟨p, fun e a r w => Classical.byContradiction fun z => List.find?_eq_none.1 f e a (decide_eq_true ⟨r, w, z⟩)⟩
    | some e =>
      have a := List.find?_some f; have a := of_decide_eq_true a
      have m := List.mem_of_find?_eq_some f
      obtain ⟨kd, hk⟩ := Option.ne_none_iff_exists'.1 a.2.2
      have nc : ncls e.1 = some kd := a.2.1.trans hk
      have f' : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some kd) = some e :=
        (find_congr fun z _ => decide_eq_decide.2 (by rw [hk]; simp)).trans f
      have nm : kd ≠ .hedge → e.1 ∈ s.names := fun z => (R.nr.lab e m).1.resolve_right fun ⟨p, w⟩ => by rw [w] at nc; cases nc; exact z rfl
      have cn : ¬ D.isCoins d → look s.cn (e.1, d) = none := fun z => Classical.byContradiction fun w => z (R.nr.cn _ w)
      simp only [boxN, callN, hk, f']
      refine named_le fun x' ex => ?_
      rw [← ex] at R
      have ix := fun z => R.nr.idx (nm z) (by rw [nc]; nofun)
      generalize (nl l b.names).idxOf e.1 = i at ix
      rw [nc] at ix
      unfold wholeN; dsimp only
      by_cases q : runCall d ∨ seedCall d
      · rw [cn fun z => by cases d <;> first | exact z | exact q.elim id id]
        simp only [if_pos q]; unfold lowH
        cases d <;> first | exact (q.elim id id : False).elim | cases hk
        · obtain ⟨p, r⟩ := ix nofun
          rw [X_q (q := .derive i _) ⟨_, _, rfl, R.hs.kind r⟩ nofun nofun nofun, R_derive_val _ _ _ (R.jval r rfl).1]
          unfold acc; dsimp only; rw [(R.jval r rfl).2, p]
          exact row_two (Ψ := fun z ro => X cd nk cm G _ _ (ISt.push { b with ro := ro } (.val (z.take 64))) k) R (nm nofun) (cls_pair nc) rfl
            fun t' u' ro z R' _ _ => adv_head C R' q _
        · obtain ⟨p, r⟩ := ix nofun
          obtain ⟨w, tr, _⟩ := R.tree r rfl
          rw [X_q (q := .derive i _) ⟨_, _, rfl, R.hs.kind r⟩ nofun nofun nofun, R_derive_seed (b, k.1) _ _ (w ▸ tree_not_val tr) (by exact trivial)]
          dsimp only; rw [w, p]
          exact priv_two R (p ▸ tr) (by exact trivial) fun t' u' pv z R' _ => adv_head C R' q _
      · simp only [if_neg q]
        by_cases kn : d.kind ≠ none
        · have hd : d.kind = some kd ∧ kd ≠ .hedge ∧ (D.treeK kd = false → kd = .pair) := by
            cases d <;> first | exact absurd rfl kn | (cases hk; exact ⟨rfl, nofun, fun z => by first | rfl | cases z⟩) | cases hk
          obtain ⟨p, r⟩ := ix hd.2.1
          rw [if_pos kn, cn fun z => D.priv_coins (D.privCall_kind kn) z]; unfold lowB
          rw [X_q (q := .eval i d) ⟨(R.hs.kind r).trans hd.1.symm, kn⟩ nofun nofun nofun]
          cases ht : D.treeK kd
          · obtain rfl := hd.2.2 ht
            rw [R_eval_val _ _ _ (R.jval r rfl).1]; unfold acc; dsimp only; rw [(R.jval r rfl).2, p]
            exact row_two (Ψ := fun z ro => X cd nk cm G (lowH .pad fun n => .ret (.adv z n, l)) ((.q (.eval i d), .a (.big z)) :: x') { b with ro := ro } k)
              R (nm nofun) (cls_pair nc) hk fun t' u' ro z R' _ _ => C.pad (x := (.q (.eval i d), .a (.big z)) :: x') (R'.low rfl id) z
          · obtain ⟨w, tr, _⟩ := R.tree r ht
            rw [R_eval_tree (b, k.1) _ _ (w ▸ tree_not_val tr)]; dsimp only; rw [w, p]
            exact priv_two R (p ▸ tr) (D.privCall_kind kn) fun t' u' pv z R' _ => C.pad (x := (.q (.eval i d), .a (.big z)) :: x') (R'.low rfl id) z
        · rw [if_neg kn, e2]
          cases look s.cn (e.1, d) with
          | some n => exact own_two R (j := .junk e.1 d) trivial fun t' u' lt z R' _ _ => by dsimp only; rw [e3]; exact C.pad R' _
          | none =>
            have hd : D.treeK kd = true ∧ ¬ D.privCall d := by
              clear ix cn nm f' nc a f C
              cases d <;> cases hk <;> simp [runCall, seedCall, D.privCall, D.treeK, KCall.kind] at q kn ⊢
            refine own_two R (j := .row e.1 d) (.inr ⟨?_, hd.2⟩) fun t' u' lt z R' _ _ => C.pad R' z
            by_cases z : kd = .hedge
            · subst z; cases w : e.1 <;> rw [w] at nc <;> first | trivial | cases nc | skip
              rename_i c; cases c <;> cases nc
            · exact (ix z).1 ▸ (R.tree (ix z).2 hd.1).2.1

end E2E.AK
