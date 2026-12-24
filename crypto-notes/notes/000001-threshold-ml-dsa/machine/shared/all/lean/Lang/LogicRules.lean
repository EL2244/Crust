import Lang.LogicFrame
/-! Rules for statements. -/
namespace Threshold.Lang
variable {O : Oracle} {vs : List Nat} {as : List Vec} {tr : Events} {Q : Post} {H : Events → Prop}

theorem wp_iff {c : Stmt} : wp O c vs as tr Q H =
    Wp (exec (askO O) keepMarks c (St.of vs as)) tr (fun s t => Q s.vars.toList s.arrs.toList t) H := by
  unfold wp Wp den
  rcases (exec (askO O) keepMarks c (St.of vs as)).run.run tr with ⟨_ | a, t⟩ <;> rfl
theorem Wp.done {s : St} {vs' : List Nat} {as' : List Vec} (e : s = St.of vs' as') (k : Q vs' as' tr) :
    Wp (Pure.pure s) tr (fun s t => Q s.vars.toList s.arrs.toList t) H := by subst e; exact k
theorem Wp.region {x : Slice} {r : Region} {b : Vec} {P : Region → Events → Prop} (h : Reg vs as x r b) (k : P r tr) :
    Wp (region keepMarks (St.of vs as) x) tr P H := by
  obtain ⟨a, o, l⟩ := r
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  dsimp only at h1 h4; subst h1
  exact Wp.bind (Wp.shown h2 (Wp.bind (Wp.shown h3 (Wp.bind (Wp.check (by rw [of_arr]; exact decide_eq_true h4) (Wp.pure k))))))
theorem Reg.read {x : Slice} {r : Region} {b : Vec} (h : Reg vs as x r b) : (St.of vs as).read r = b := by
  rw [St.read, of_arr]; exact h.2.2.2.2
theorem Reg.size {x : Slice} {r : Region} {b : Vec} (h : Reg vs as x r b) : b.size = r.len := h.2.2.2.2 ▸ size_slice h.2.2.2.1
theorem Wp.regions {xs : List Slice} {rs : List Region} {bs : List Vec} (h : Regs vs as xs rs bs) {P : List Region → Events → Prop}
    (k : P rs tr) : Wp (xs.mapM (Threshold.Lang.region keepMarks (St.of vs as))) tr P H := by
  induction h generalizing P with
  | nil => exact k
  | cons h _ ih => rw [List.mapM_cons]; exact Wp.bind (Wp.region h (Wp.bind (ih (Wp.pure k))))
theorem Regs.read {xs : List Slice} {rs : List Region} {bs : List Vec} (h : Regs vs as xs rs bs) : rs.map (St.of vs as).read = bs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, h.read, ih]
theorem Regs.size {xs : List Slice} {rs : List Region} {bs : List Vec} (h : Regs vs as xs rs bs) : bs.map (·.size) = rs.map (·.len) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.size, ih]
theorem Wp.values {es : List Expr} {xs : List Nat} (h : Vals vs as es xs) {P : List Nat → Events → Prop}
    (k : P xs tr) : Wp (es.mapM (Threshold.Lang.value keepMarks (St.of vs as))) tr P H := by
  induction h generalizing P with
  | nil => exact k
  | cons h _ ih => rw [List.mapM_cons]; exact Wp.bind (Wp.value h (Wp.bind (ih (Wp.pure k))))
theorem cat_eq : ∀ bs : List Vec, cat bs = bs.flatMap (·.toList)
  | [] => rfl
  | [b] => by simp [cat]
  | b :: c :: bs => by rw [cat, cat_eq (c :: bs)]; rfl; exact fun h => nomatch h
theorem Fits.fits {h : Head} {rs : List Region} {n : Nat} (hn : h.nargs = n) (hf : Fits h.params rs) :
    h.fits n (rs.map (·.len)) = true := by
  have : ∀ {ps rs}, Fits ps rs → ((rs.map (·.len)).length == ps.length &&
      (ps.zip (rs.map (·.len))).all fun (p, n) => p.size.all (· == n)) = true := fun hf => by
    induction hf with
    | nil => rfl
    | any hp _ ih => simp_all
    | fix hp hr _ ih => simp_all
  rw [Head.fits, Bool.and_assoc, this hf, hn]; simp
theorem Fits.length {ps : List Arr} {rs : List Region} (hf : Fits ps rs) : ps.length = rs.length := by
  induction hf <;> simp_all
theorem Fresh.elim : ∀ {ns : List Nat} {P : List Vec → Prop} (l : List Vec), Fresh ns P → l.map (·.size) = ns → P l
  | [], _, [], h, _ => h
  | [], _, _ :: _, _, e => nomatch e
  | _ :: _, _, [], _, e => nomatch e
  | _ :: _, P, b :: l, h, e => Fresh.elim (P := fun l => P (b :: l)) l (h b (List.cons.inj e).1) (List.cons.inj e).2
theorem Fresh.mono : ∀ {ns : List Nat} {P P' : List Vec → Prop}, (∀ l, P l → P' l) → Fresh ns P → Fresh ns P'
  | [], _, _, hP, h => hP _ h
  | _ :: _, _, _, hP, h => fun b hb => Fresh.mono (fun l => hP (b :: l)) (h b hb)
theorem outs_size : ∀ (ps : List Arr) (rs : List Region) (cs : List Vec), ps.length = rs.length → rs.length ≤ cs.length →
    (∀ j, j < rs.length → (cs.getD j #[]).size = ((rs.map (·.len)).getD j 0)) → (outsOf ps cs).map (·.size) = outLens ps rs
  | [], [], _, _, _, _ => by simp [outsOf, outLens]
  | [], _ :: _, _, h, _, _ => nomatch h
  | _ :: _, [], _, h, _, _ => nomatch h
  | _ :: _, _ :: _, [], _, h, _ => nomatch h
  | p :: ps, r :: rs, c :: cs, h, h', hs => by
    have ih := outs_size ps rs cs (Nat.succ.inj h) (Nat.le_of_succ_le_succ h') fun j hj => hs (j + 1) (Nat.succ_lt_succ hj)
    have h0 : c.size = r.len := hs 0 (Nat.zero_lt_succ _)
    rw [outsOf, outLens]; cases p.out
    · exact ih
    · exact congr (congrArg List.cons h0) ih
theorem back_eq (t : St) : ∀ (j : Nat) (ps : List Arr) (rs : List Region) (as : List Vec), j + ps.length ≤ t.arrs.size →
    back t j ps rs (St.of vs as) = St.of vs (backL ps rs (outsOf ps (t.arrs.toList.drop j)) as)
  | _, [], _, _, _ => by simp [back, backL]
  | _, _ :: _, [], _, _ => by simp [back, backL]
  | j, p :: ps, r :: rs, as, h => by
    have hj : j < t.arrs.toList.length := by simp at h ⊢; omega
    have ha : t.arr j = t.arrs.toList[j] := by simp [St.arr, show j < t.arrs.size from hj]
    have h' : j + 1 + ps.length ≤ t.arrs.size := by simp at h; omega
    rw [List.drop_eq_getElem_cons hj, back, backL, outsOf]
    cases p.out
    · exact back_eq t (j + 1) ps rs as h'
    · rw [if_pos rfl, of_write, ha]; exact back_eq t (j + 1) ps rs _ h'

theorem wp_mono {c : Stmt} {Q' : Post} {H' : Events → Prop} (h : wp O c vs as tr Q' H') (hQ : ∀ vs as tr, Q' vs as tr → Q vs as tr)
    (hH : ∀ tr, H' tr → H tr) : wp O c vs as tr Q H := by
  rw [wp_iff] at h ⊢; exact Wp.mono h (fun _ _ => hQ _ _ _) hH
theorem wp_skip (k : Q vs as tr) : wp O .skip vs as tr Q H := by unfold wp; exact k
theorem wp_stop (k : H tr) : wp O .stop vs as tr Q H := by unfold wp; exact k
theorem wp_seq {a b : Stmt} (k : wp O a vs as tr (fun vs as tr => wp O b vs as tr Q H) H) : wp O (.seq a b) vs as tr Q H := by
  rw [wp_iff] at k ⊢; exact Wp.bind (k.mono (fun _ _ h => wp_iff.mp h) fun _ h => h)
theorem wp_set {x v : Nat} {e : Expr} (h : Val vs as e v) (k : Q (vs.set x v) as tr) : wp O (.set x e) vs as tr Q H := by
  rw [wp_iff]; exact Wp.bind (Wp.value h (Wp.done (of_set ..) k))
theorem wp_let {x v : Nat} {e : Expr} (h : Val vs as e v) (k : ∀ y, y = v → Q (vs.set x y) as tr) : wp O (.set x e) vs as tr Q H :=
  wp_set h (k v rfl)
theorem wp_put {a j v n : Nat} {i e : Expr} {A : Vec} (ha : as.getD a #[] = A) (hn : A.size = n) (hi : Val vs as i j) (he : Val vs as e v)
    (hj : j < n) (k : Q vs (as.set a (wr A j v)) tr) : wp O (.put a i e) vs as tr Q H := by
  subst ha hn
  rw [wp_iff]
  exact Wp.bind (Wp.shown hi (Wp.bind (Wp.value he (Wp.bind (Wp.check (by rw [of_arr]; exact decide_eq_true hj)
    (Wp.done (of_change ..) k))))))
theorem wp_ite {c : Expr} {a b : Stmt} {v : Nat} (h : Val vs as c v) (k1 : v ≠ 0 → wp O a vs as tr Q H)
    (k0 : v = 0 → wp O b vs as tr Q H) : wp O (.ite c a b) vs as tr Q H := by
  rw [wp_iff]
  refine Wp.bind (Wp.shown h ?_)
  split
  · exact wp_iff.mp (k0 ‹_›)
  · exact wp_iff.mp (k1 ‹_›)
theorem wp_iteBit {c : Expr} {a b : Stmt} {p : Prop} [Decidable p] (h : Val vs as c (bit p)) (k1 : p → wp O a vs as tr Q H)
    (k0 : ¬p → wp O b vs as tr Q H) : wp O (.ite c a b) vs as tr Q H := wp_ite h (fun e => k1 (Classical.not_not.1 fun n => e (bit_neg n))) fun e => k0 (bit_eq_zero.1 e)

theorem HavocV.mono {P P' : List Nat → Prop} (hP : ∀ v, P v → P' v) : ∀ {xs vs : List Nat}, HavocV xs vs P → HavocV xs vs P'
  | [], _, h => hP _ h
  | _ :: _, _, h => fun v => HavocV.mono hP (h v)
theorem HavocA.mono {P P' : List Vec → Prop} (hP : ∀ v, P v → P' v) : ∀ {ys : List Nat} {as : List Vec}, HavocA ys as P → HavocA ys as P'
  | [], _, h => hP _ h
  | _ :: _, _, h => fun b hb => HavocA.mono hP (h b hb)
theorem havoc_mono {xs ys : List Nat} {P P' : List Nat → List Vec → Prop} (h : HavocV xs vs fun vs' => HavocA ys as fun as' => P vs' as')
    (hP : ∀ v a, P v a → P' v a) : HavocV xs vs fun vs' => HavocA ys as fun as' => P' vs' as' :=
  HavocV.mono (fun v => HavocA.mono (hP v)) h

/-- Loop with an invariant that may speak of the events. -/
theorem wp_forE {i l h : Nat} {lo hi : Expr} {body : Stmt} (xs ys : List Nat) (I : Nat → Post)
    (hl : Val vs as lo l) (hh : Val vs as hi h) (hle : l ≤ h) (hw : body.setsIn (i :: xs) ys = true) (h0 : I l vs as tr)
    (hs : ∀ k, l ≤ k → k < h → HavocV (i :: xs) vs fun vs' => HavocA ys as fun as' => ∀ tr', I k vs' as' tr' →
      wp O body (vs'.set i k) as' tr' (I (k + 1)) H)
    (he : HavocV (i :: xs) vs fun vs' => HavocA ys as fun as' => ∀ tr', I h vs' as' tr' → Q vs' as' tr') :
    wp O (.for i lo hi body) vs as tr Q H := by
  rw [wp_iff]
  refine Wp.bind (Wp.shown hl (Wp.bind (Wp.shown hh ?_)))
  have hw' := writes_of_setsIn body hw
  have key : ∀ n k s t, k + n = h → l ≤ k → Same (· ∈ i :: xs) (· ∈ ys) (St.of vs as) s → I k s.vars.toList s.arrs.toList t →
      Wp (loop (fun k s => exec (askO O) keepMarks body (s.set i k)) n k s) t (fun s t => Q s.vars.toList s.arrs.toList t) H := by
    intro n
    induction n with
    | zero => exact fun k s t e _ hs' hI => havoc_elim he hs' t (by cases e; exact hI)
    | succ n ih =>
      intro k s t e hk hs' hI
      have h1 := havoc_elim (hs k hk (by omega)) hs' t hI
      rw [wp_iff, ← of_set] at h1
      refine Wp.bind ((h1.and (exec_same O body hw' _)).mono (fun s' t' h2 => ih (k + 1) s' t' (by omega) (by omega) ?_ h2.2) fun _ h => h)
      exact hs'.trans ((Same.set (List.mem_cons_self ..) s k).trans h2.1)
  exact key _ l _ tr (by omega) (Nat.le_refl _) (Same.refl _) h0
/-- Loop without events. -/
theorem wp_for {i l h : Nat} {lo hi : Expr} {body : Stmt} (xs ys : List Nat) (I : Nat → List Nat → List Vec → Prop)
    (hl : Val vs as lo l) (hh : Val vs as hi h) (hle : l ≤ h) (hw : body.setsIn (i :: xs) ys = true) (h0 : I l vs as)
    (hs : ∀ k, l ≤ k → k < h → HavocV (i :: xs) vs fun vs' => HavocA ys as fun as' => I k vs' as' →
      wp O body (vs'.set i k) as' tr (fun vs as tr' => tr' = tr ∧ I (k + 1) vs as) H)
    (he : HavocV (i :: xs) vs fun vs' => HavocA ys as fun as' => I h vs' as' → Q vs' as' tr) :
    wp O (.for i lo hi body) vs as tr Q H := by
  refine wp_forE xs ys (fun k vs as t => t = tr ∧ I k vs as) hl hh hle hw ⟨rfl, h0⟩ (fun k h1 h2 => ?_) ?_
  · exact havoc_mono (hs k h1 h2) fun _ _ h _ e => e.1 ▸ h e.2
  · exact havoc_mono he fun _ _ h _ e => e.1 ▸ h e.2
theorem wp_unroll {i l h n : Nat} {lo hi : Expr} {body : Stmt} (hl : Val vs as lo l) (hh : Val vs as hi h) (hn : h - l = n)
    (k : unroll O i body H n l Q vs as tr) : wp O (.for i lo hi body) vs as tr Q H := by
  rw [wp_iff]
  refine Wp.bind (Wp.shown hl (Wp.bind (Wp.shown hh ?_)))
  rw [hn]; clear hl hh hn
  induction n generalizing l vs as tr with
  | zero => exact k
  | succ n ih =>
    rw [unroll, wp_iff, ← of_set] at k
    exact Wp.bind (k.mono (fun s t h => ih h) fun _ h => h)
/-- A statement is replaced by what I says of the state after it. -/
theorem wp_cutE {c : Stmt} (xs ys : List Nat) (I : Post) (hw : c.setsIn xs ys = true) (h : wp O c vs as tr I H)
    (k : HavocV xs vs fun vs' => HavocA ys as fun as' => ∀ tr', I vs' as' tr' → Q vs' as' tr') : wp O c vs as tr Q H := by
  rw [wp_iff] at h ⊢
  exact (Wp.and h (exec_same O c (writes_of_setsIn c hw) _)).mono (fun _ t e => havoc_elim k e.1 t e.2) fun _ h => h
theorem wp_cut {c : Stmt} (xs ys : List Nat) (I : List Nat → List Vec → Prop) (hw : c.setsIn xs ys = true)
    (h : wp O c vs as tr (fun vs as tr' => tr' = tr ∧ I vs as) H)
    (k : HavocV xs vs fun vs' => HavocA ys as fun as' => I vs' as' → Q vs' as' tr) : wp O c vs as tr Q H := wp_cutE xs ys _ hw h (havoc_mono k fun _ _ h _ e => e.1 ▸ h e.2)

theorem wp_callE {p : Proc} {x : Option Nat} {args : List Expr} {arrs : List Slice} {ps : List Arr} {xs : List Nat} {rs : List Region}
    {bs : List Vec} {post : Nat → (Nat → Vec) → Events → Prop} (hps : p.head.params = ps) (hn : p.head.nargs = xs.length)
    (hv : Vals vs as args xs) (hr : Regs vs as arrs rs bs) (hf : Fits ps rs) (hp : p.Shows O xs bs post)
    (k : Fresh (outLens ps rs) fun outs => ∀ r ms, post r (fun j => outs.getD j #[]) ms →
      Q (setOpt vs x r) (backL ps rs outs as) (tr ++ ms)) :
    wp O (.call p.head p.body p.res x args arrs) vs as tr Q H := by
  subst hps
  rw [wp_iff]
  refine Wp.bind (Wp.values hv (Wp.bind (Wp.regions hr (Wp.bind (Wp.check (hf.fits hn) ?_)))))
  rw [hr.read]
  have h1 : Wp (exec (askO O) keepMarks p.body (p.head.frame xs bs)) tr _ _ := wp_iff.mp (hp tr)
  refine Wp.bind ((h1.and (exec_same O _ (writes_all _) _)).mono (fun t t' ⟨hs, ms, e, r, hr', hpost⟩ => ?_) fun _ h => h.elim)
  refine Wp.bind (Wp.value hr' ?_)
  have hl : bs.length = rs.length := by simpa using congrArg List.length hr.size
  have hn' : rs.length ≤ t.arrs.size := by rw [hs.na]; simp [Head.frame, hl]
  have h2 := Fresh.elim (outsOf p.head.params t.arrs.toList) k (outs_size _ _ _ hf.length hn' fun j hj => by
    have e1 : (t.arrs.toList.getD j #[]).size = (t.arr j).size := congrArg Array.size (of_arr (vs := t.vars.toList) j).symm
    rw [e1, hs.size j, ← hr.size]
    have e2 : (p.head.frame xs bs).arr j = (p.head.frameA bs).getD j #[] := of_arr (vs := p.head.frameV xs) j
    have hj' : j < bs.length := hl ▸ hj
    rw [e2]; simp [Head.frameA, List.getD_eq_getElem?_getD, List.getElem?_append_left hj', hj']) r ms hpost
  have h3 := back_eq (vs := vs) t 0 p.head.params rs as (by rw [hf.length]; omega)
  rw [List.drop_zero] at h3
  subst e
  cases x with
  | none => exact Wp.done h3 h2
  | some x => exact Wp.done (by dsimp only; rw [h3, of_set]; rfl) h2

theorem wp_call {p : Proc} {x : Option Nat} {args : List Expr} {arrs : List Slice} {ps : List Arr} {xs : List Nat} {rs : List Region}
    {bs : List Vec} {post : Nat → (Nat → Vec) → Prop} (hps : p.head.params = ps) (hn : p.head.nargs = xs.length)
    (hv : Vals vs as args xs) (hr : Regs vs as arrs rs bs) (hf : Fits ps rs) (hp : p.Does O xs bs post)
    (k : Fresh (outLens ps rs) fun outs => ∀ r, post r (fun j => outs.getD j #[]) → Q (setOpt vs x r) (backL ps rs outs as) tr) :
    wp O (.call p.head p.body p.res x args arrs) vs as tr Q H := 
  wp_callE (post := fun r out ms => ms = [] ∧ post r out) hps hn hv hr hf
    (fun t => wp_mono (hp t) (fun _ _ _ ⟨e, r, h1, h2⟩ => ⟨[], by rw [e, List.append_nil], r, h1, rfl, h2⟩) fun _ h => h)
    (Fresh.mono (fun _ h r _ ⟨e, h'⟩ => by subst e; rw [List.append_nil]; exact h r h') k)

theorem wp_xof {d : Dom} {dst : Slice} {parts : List Slice} {rs : List Region} {bs : List Vec} {a o n : Nat} {b A : Vec}
    (hr : Regs vs as parts rs bs) (hd : Reg vs as dst ⟨a, o, n⟩ b) (ha : as.getD a #[] = A)
    (k : ∀ y : Vec, y.size = n → Bnd y 256 → y.toList = stream O d (cat bs) n → Q vs (as.set a (splice A o y)) tr) :
    wp O (.xof d dst parts) vs as tr Q H := by
  subst ha
  rw [wp_iff]
  refine Wp.bind (Wp.regions hr (Wp.bind (Wp.region hd (Wp.bind (Wp.hash (Wp.bind (Wp.xof (Wp.done (of_write ..) ?_))))))))
  refine k _ (length_stream ..) (Bnd.toArray (by decide) (stream_lt _ _ _ _)) ?_
  rw [cat_eq, ← hr.read, List.flatMap_map]
theorem wp_reveal {x v : Nat} {e : Expr} (h : Val vs as e v) (k : Q (vs.set x v) as (tr ++ [.reveal [v]])) :
    wp O (.reveal x e) vs as tr Q H := by
  rw [wp_iff]; exact Wp.bind (Wp.value h (Wp.bind (Wp.mark rfl (Wp.done (of_set ..) k))))
theorem wp_reveals {dst src : Slice} {a o n : Nat} {r : Region} {b b' A : Vec} (hd : Reg vs as dst ⟨a, o, n⟩ b') (hs : Reg vs as src r b)
    (hn : n = r.len) (ha : as.getD a #[] = A) (k : Q vs (as.set a (splice A o b)) (tr ++ [.reveal b.toList])) :
    wp O (.reveals dst src) vs as tr Q H := by
  subst ha
  rw [wp_iff]
  refine Wp.bind (Wp.region hd (Wp.bind (Wp.region hs (Wp.bind (Wp.check (decide_eq_true hn) ?_)))))
  rw [hs.read]
  exact Wp.bind (Wp.mark rfl (Wp.done (of_write ..) k))
theorem wp_commit {a o n s : Nat} {dst src : Slice} {r : Region} {b b' A A' S : Vec} (hd : Reg vs as dst ⟨a, o, n⟩ b')
    (hs : Reg vs as src r b) (hn : n = r.len) (ha : as.getD a #[] = A) (hA : splice A o b = A') (hS : (as.set a A').getD s #[] = S)
    (k : Q vs (as.set a A') (tr ++ [.commit (A'.toList, S.toList)])) : wp O (.commit dst src s) vs as tr Q H := by
  rw [wp_iff]
  refine Wp.bind (Wp.region hd (Wp.bind (Wp.region hs (Wp.bind (Wp.check (decide_eq_true hn) ?_)))))
  have e : (as.set a A').getD a #[] = A' := by
    rw [getD_set']; split
    · rfl
    · rename_i h
      have h0 : as.getD a #[] = #[] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt fun e => h ⟨rfl, e⟩)]; rfl
      rw [h0]; exact (Array.eq_empty_of_size_eq_zero (by rw [← hA, size_splice, ← ha, h0]; rfl)).symm
  dsimp only
  rw [hs.read, of_write, of_arr, of_arr]
  dsimp only
  rw [ha, hA, e, hS]
  exact Wp.bind (Wp.mark rfl (Wp.done rfl k))
theorem wp_reply {x y : Slice} {r r' : Region} {b b' : Vec} (hx : Reg vs as x r b) (hy : Reg vs as y r' b')
    (k : Q vs as (tr ++ [.reply b.toList b'.toList])) : wp O (.reply x y) vs as tr Q H := by
  rw [wp_iff]
  refine Wp.bind (Wp.region hx (Wp.bind (Wp.region hy ?_)))
  rw [hx.read, hy.read]
  exact Wp.bind (Wp.mark rfl (Wp.done rfl k))

/-- From the contract of an entry to its events. -/
theorem Proc.Gives.marks {p : Proc} {ins : List Bytes} {P : Events → Prop} (hf : p.head.fits 0 (ins.map (·.length)) = true)
    (h : p.Gives O (ins.map (·.toArray)) P) : P (marks O p ins) := by
  rw [marks_of_fits O p ins hf]
  unfold Proc.Gives wp at h
  rw [show St.of (p.head.frameV []) (p.head.frameA (ins.map (·.toArray))) = p.head.frame [] (ins.map (·.toArray)) from rfl] at h
  revert h
  generalize den O p.body _ [] = z
  rcases z with ⟨_ | a, t⟩ <;> exact id
theorem Proc.Does.mono {p : Proc} {xs : List Nat} {bs : List Vec} {P P' : Nat → (Nat → Vec) → Prop} (h : p.Does O xs bs P)
    (hP : ∀ r out, P r out → P' r out) : p.Does O xs bs P' := fun t =>
  wp_mono (h t) (fun _ _ _ ⟨e, r, h1, h2⟩ => ⟨e, r, h1, hP _ _ h2⟩) fun _ h => h

end Threshold.Lang
