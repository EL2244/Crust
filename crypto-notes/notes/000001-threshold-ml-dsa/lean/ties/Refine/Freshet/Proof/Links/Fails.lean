import Refine.Freshet.Proof.Links.Step
/-! # A clause that fails on the code shows a collision -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid Oracle
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}
variable {p p' : Proc} {r : Told}

theorem shape_inj (ok : Y.Ok) {κ κ' : Fin Y.U} (e : (shapeOf (Y.sh κ)).bytes = (shapeOf (Y.sh κ')).bytes) : shapeOf (Y.sh κ) = shapeOf (Y.sh κ') := by
  have small (κ : Fin Y.U) : (shapeOf (Y.sh κ)).note.length < 256 ^ 1 ∧ (shapeOf (Y.sh κ)).first < 256 ^ 8 ∧ (shapeOf (Y.sh κ)).attempt < 256 ^ 1 := by
    obtain ⟨⟨_, c⟩, -, n, -⟩ := (ok.shapes κ).1
    refine ⟨by omega, ?_, (Y.sh κ).attempt.hBounds⟩
    unfold keyCount at c
    split_ifs at c with d
    omega
  have a := small κ; have b := small κ'
  obtain ⟨n, f, u, h⟩ := shape_like ok κ
  obtain ⟨n', f', u', h'⟩ := shape_like ok κ'
  rw [h] at a e ⊢; rw [h'] at b e ⊢
  dsimp only at a b
  simp only [Shape.bytes, Shape.terms, Terms.bytes, List.append_assoc] at e
  obtain ⟨e1, e⟩ := le_inj a.1 b.1 e
  obtain ⟨e2, e3⟩ := List.append_inj e e1
  obtain ⟨e4, e5⟩ := be_inj a.2.1 b.2.1 e3
  simp only [List.append_cancel_left_eq] at e5
  rw [e2, e4, (le_inj (u := []) (v := []) a.2.2 b.2.2 (by simpa using e5)).1]
theorem lift_ask (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) : let g := groupOf Y a grp
    let z := t.hall.enter id .idle .gone κ l c; let x := (s.hall.enter Proc.read .idle .gone κ l c).read
    asked g (t.notes κ) κ l z c = asked g (t.notes κ) κ l x c ∧ (Genuine g (t.notes κ) l z c → Genuine g (t.notes κ) l x c) ∧
      ∀ y, x = .joined y → ∀ i, (t.notes κ l).links i = none := by
  intro g z x
  by_cases hc : Later c
  swap
  · cases c <;> try exact (hc trivial).elim
    · exact ⟨rfl, id, nofun⟩
    · refine (show z = x from Simple.enter_read h hg hl ..) ▸ ⟨rfl, id, fun y e => ?_⟩
      rcases Simple.enter_join (κ := κ) (l := l) h hg _ _ with d | ⟨_, d, -⟩ <;> cases ((Simple.enter_read h hg hl ..).trans d).symm.trans e
  have L := lifts h hg κ hl
  have S := side (κ := κ) h hg hl
  have J := fun y => joined_facts (κ := κ) (z := y) h hg hl
  simp only [z, x, enter_later hc]
  clear z x
  generalize (s.hall.proc κ l).read = x at L
  generalize t.hall.proc κ l = z at L S J
  cases z <;> cases x <;> try first | exact L.elim | (refine ⟨?_, ?_, nofun⟩ <;> cases c <;> first | rfl | exact id)
  · exact L.1 ▸ ⟨rfl, id, fun _ _ i => Option.map_eq_none_iff.1 ((J _ rfl).2.2.2 i)⟩
  · rename_i z x
    obtain ⟨e, -⟩ := L
    refine ⟨by rw [e]; cases c <;> rfl, ?_, nofun⟩
    cases c <;> try exact id
    rename_i i front pc
    intro G j hj hi v1 y hy ne
    rw [e] at G S
    rcases Take.take_cases Y.O (g := g) (x := x) rfl S.1 j (bytes front.val) (bytes pc.val) with ⟨-, d⟩ | ⟨-, ⟨-, d⟩ | ⟨_, -, d⟩⟩
    · rw [hi, show Dealt.take _ _ x _ _ _ = _ from d x.held] at hy
      cases hy; exact (ne (by rw [v1]; rfl)).elim
    · exact G j hj hi v1 (2, _) (by rw [hi]; exact congrArg Except.toOption (d z.held)) (show (2 : ℕ) ≠ 1 by decide)
    · exact G j hj hi v1 (0, _) (by rw [hi]; exact congrArg Except.toOption (d z.held)) (show (0 : ℕ) ≠ 1 by decide)
  · refine ⟨by cases c <;> rfl, ?_, nofun⟩
    cases c <;> try exact id
    simp only [Genuine, L.1.held.same.2.2.1, L.1.same.2, imp_self]
  · refine ⟨by cases c <;> rfl, ?_, nofun⟩
    cases c <;> try exact id
    simp only [Genuine, L.1.earlier.held.same.2.2.1, L.2.2.1, imp_self]
  · refine ⟨by cases c <;> rfl, ?_, nofun⟩
    cases c <;> try exact id
    simp only [Genuine, L.same.2.1, imp_self]
theorem closed_unsound (h : ¬ (closed g T a s κ l c R p p' r).2.sound) (hs : s.sound) (ht : s.tried = []) : ¬ Genuine g (s.notes κ) l p.read c ∨
    ¬ Apart (update (s.notes κ) l (noted g T a s κ l c R p.read p'.read r)) ∨ ¬ Alone s κ l c ∨
    (∃ x req, p.read = .joined x ∧ c = .deal req ∧ ¬ Unmet g s.notes l x (bytes req.val)) ∨ ∃ x τ u, p.read = .opened x ∧ p'.read = .voter τ u ∧ ¬ Sole s κ τ := by
  by_contra n
  simp only [not_or, not_not, not_exists, not_and] at n
  obtain ⟨n1, n2, n3, n4, n5⟩ := n
  refine h ?_
  unfold closed; dsimp only
  split <;> try exact ⟨hs, n1, n2, n3⟩
  · exact ⟨⟨hs, n1, n2, n3⟩, n4 _ _ ‹_› rfl, by simp [ht], by simp [ht]⟩
  · exact ⟨⟨hs, n1, n2, n3⟩, n5 _ _ _ ‹_› ‹_›⟩
/-- The results of a request on the code. -/
theorem host_ask (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hf : c.Fits) {u} (hu : u ∈ (Common.fixed (fun _ => ()) (host T a k (.ask κ l c) s)).support) :
    let g := groupOf Y a grp; let p := s.hall.enter Proc.read .idle .gone κ l c
    ∃ R p' r, (p'.read, r) = under g κ l R (oraclesFor g T a s κ l R p.read c) p.read c ∧ u.2 = if s.hall.Admits κ c p'.read then (closed g T a s κ l c R p p' r).2 else
      { s with sound := s.sound ∧ ∀ κ', s.hall.names κ' = some (noted g T a s κ l c R p.read p'.read r).sid → shapeOf (Y.sh κ') = shapeOf (Y.sh κ) } := by
  rw [host] at hu
  simp only [hg] at hu
  rw [if_neg (not_or.2 ⟨hl, not_not.2 hf⟩), Fix.bind, Fix.sample, PMF.mem_support_bind_iff] at hu
  obtain ⟨R, -, hu⟩ := hu
  obtain ⟨h1, h2, h3⟩ := entered (c := c) (κ := κ) h hg hl
  obtain ⟨p', r, e1, -, e3⟩ := run_step (X := Y.X (oraclesFor (groupOf Y a grp) T a s κ l R (s.hall.enter Proc.read .idle .gone κ l c).read c))
    ⟨h.ok.wide, runs_for h.ok _ T a s κ l R _ c, (h.group grp hg).1, (h.group grp hg).2.2.2.1⟩ (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) h1 hf
  rw [me_val h.ok, show bytes (arr 64#usize R.seed).val = .ofFn R.seed from bytes_arr 64#usize R.seed] at e3
  refine ⟨R, p', r, e3 h2 h3, ?_⟩
  simp only [e1, Option.elim_some, Whole.Frame.closes_eq] at hu
  split at hu
  · rw [if_neg ‹_›, (PMF.mem_support_pure_iff ..).1 hu]
  · rw [Fix.map, PMF.mem_support_map_iff] at hu
    obtain ⟨_, -, rfl⟩ := hu
    rw [if_pos (not_not.1 ‹_›)]
theorem plan_names (h : Rel T a k s t m) (hg : s.group = some grp) (nf : ¬ Faulty Y.O L) (ls : Listed (groupOf Y a grp) L t.notes) {κ' j d}
    (a1 : (t.notes κ l).seeds ≠ []) (a2 : (t.notes κ' j).seeds ≠ []) (p1 : Plans (t.notes κ l) d) (p2 : Plans (t.notes κ' j) d) : κ = κ' := by
  obtain ⟨x, hx, e⟩ := p1
  obtain ⟨x', hx', e'⟩ := p2
  cases same_of nf ((ls _ _).1 hx) ((ls _ _).1 hx') (e.symm.trans e')
  obtain ⟨_, -, -, -, y, _, _, _, hy, b, -⟩ := ((facts h hg κ).decided l).2 x hx
  obtain ⟨_, -, -, -, y', _, _, _, hy', b', -⟩ := ((facts h hg κ').decided j).2 x hx'
  cases same_of nf ((ls _ _).1 hy) ((ls _ _).1 hy') (List.append_inj (b.symm.trans b') (by simp only [Echo.dig_length])).1
  obtain ⟨_, -, -, l1, _, _, _, -, -, -, c, -⟩ := ((facts h hg κ).decided l).1 y hy
  obtain ⟨_, -, -, l2, _, _, _, -, -, -, c', -⟩ := ((facts h hg κ').decided j).1 y hy'
  rw [List.append_assoc] at c c'
  exact h.single _ _ _ ((facts h hg κ).named l a1).1 ((List.append_inj (c.symm.trans c') (l1.trans l2.symm)).1 ▸ ((facts h hg κ').named j a2).1)
/-- **A clause that reads no secret fails only at a collision or a digest of zeros.** -/
theorem fails (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hf : c.Fits) (H : Holds (groupOf Y a grp) L lv t v)
    (ls : Listed (groupOf Y a grp) L t.notes) (calm : ∀ κ, ∀ j ∈ Y.C, s.hall.proc κ j = .idle) (hs : s.sound) (ht : s.tried = [])
    (gen : Genuine (groupOf Y a grp) (t.notes κ) l (t.hall.enter id .idle .gone κ l c) c) {u}
    (hu : u ∈ (Common.fixed (fun _ => ()) (host T a k (.ask κ l c) s)).support) (bad : ¬ u.2.sound) : Faulty Y.O (inputs a s u.2 (.ask κ l c) ++ L) := by
  by_contra nf
  obtain ⟨R, p', r, e, eu⟩ := host_ask h hg hl hf hu
  simp only [inputs, hg, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at nf
  generalize hL : _ ++ L = L' at nf
  have s0 : L ⊆ L' := hL ▸ List.subset_append_right ..
  have s1 : asked (groupOf Y a grp) (s.notes κ) κ l (s.hall.enter Proc.read .idle .gone κ l c).read c ⊆ L' := hL ▸ fun _ c => by simp [c]
  have s2 : (u.2.notes κ l).hashed ⊆ L' := hL ▸ fun _ c => by simp [owns, c]
  have ls' : Listed (groupOf Y a grp) L' t.notes := fun κ j => ⟨List.Subset.trans (ls κ j).1 s0, fun c => List.Subset.trans ((ls κ j).2 c) s0⟩
  replace H := H.mono s0
  have G := (entered (c := c) (κ := κ) h hg hl).1
  have lives {n lives κ'} (e : c = .join n lives) (nm : s.hall.names κ' = some (sessionId Y.O (groupOf Y a grp).mark (bytes lives.val) (shapeOf (Y.sh κ)))) :
      bytes lives.val ++ (shapeOf (Y.sh κ)).bytes = lv κ' ++ (shapeOf (Y.sh κ')).bytes ∧ (lv κ').length = 64 * Y.s.n := by
    obtain ⟨l1, b, i⟩ := H.named κ' _ (h.names ▸ nm)
    have := (Prod.mk.inj (same_of nf (s1 (by rw [e, asked]; exact List.mem_cons_self)) i b)).2
    rw [List.append_assoc, List.append_assoc] at this
    exact ⟨List.append_cancel_left this, l1⟩
  split at eu
  · rw [eu] at bad s2
    rcases closed_unsound bad hs ht with q | q | q | ⟨x, req, e1, rfl, q⟩ | ⟨x, τ, w, e1, e2, q⟩
    · exact q (h.notes ▸ (lift_ask h hg hl).2.1 gen)
    · refine q fun j j' y hy y' hy' d => same_of nf (?_ : y ∈ L') (?_ : y' ∈ L') d
      all_goals
        rw [closed_same.2.2.2.1, update_at] at s2
        first
        | (by_cases d : j = l; · exact s2 (by rwa [d, update_self] at hy)
           exact (ls' κ j).1 (by rwa [update_of_ne d, h.notes] at hy))
        | (by_cases d : j' = l; · exact s2 (by rwa [d, update_self] at hy')
           exact (ls' κ j').1 (by rwa [update_of_ne d, h.notes] at hy'))
    · refine q ?_
      unfold Alone
      split
      swap; · trivial
      intro ni y hy e1 x e2 lf nm
      have gd := ((h.group grp hg).2.2.2.2.2.1 y (List.mem_of_getElem? hy)).1
      have mk : x.group = (groupOf Y a grp).mark := by
        generalize y.2 = q at gd e2
        cases q <;> cases e2
        exact gd.1
      rw [mk] at nm
      have := List.append_cancel_right (lives rfl nm).1
      exact (H.used κ l ((H.loc κ l).2 fun d => ni ((Simple.idle_iff (lifts h hg κ hl)).1 d))).2 (y.1, y.2.read)
        (h.pool ▸ List.mem_map_of_mem (List.mem_of_getElem? hy)) x e2 (this ▸ lf.symm)
    · exact q (unmet_of nf (h.notes ▸ ls') (e1 ▸ s1))
    · refine q fun κ' ne j τ' w' e3 eq => ne ?_
      have hj : j ∉ Y.C := fun d => by rw [calm κ' j d] at e3; cases e3
      have L1 := lifts h hg κ' hj
      have L2 := lifts h hg κ hl
      rw [e1] at e
      cases c <;> try cases e2.symm.trans (congrArg Prod.fst e)
      replace e1 : (s.hall.proc κ l).read = _ := e1
      rw [e3] at L1; rw [e1] at L2
      have H1 := H.loc κ' j; have H2 := H.loc κ l
      generalize t.hall.proc κ' j = z1 at L1 H1
      generalize t.hall.proc κ l = z2 at L2 H2
      cases z1 <;> try exact L1.elim
      cases z2 <;> try exact L2.elim
      have dg := L2.same.2.2.2.2.2.2.1
      have tk := vouch_digest ((congrArg Prod.fst e).symm.trans e2) (by obtain ⟨_, -, d⟩ := H2.1; rw [← dg, d]; exact Echo.dig_length ..)
      exact plan_names h hg nf ls' (H1.2 nofun) (H2.2 nofun) H1.1 (by rw [L1.1, eq, tk, ← dg]; exact H2.1)
  · rename_i ad
    rw [eu] at bad
    refine bad ⟨hs, fun κ' nm => ?_⟩
    cases c <;> try exact (ad trivial).elim
    rename_i n lv'
    have nj : ∀ y, (s.hall.enter Proc.read .idle .gone κ l (.join n lv')).read ≠ .joined y := fun y e => by
      rcases Simple.enter_join (κ := κ) (l := l) h hg n lv' with d | ⟨_, d, -⟩ <;> cases d.symm.trans e
    generalize s.hall.enter Proc.read .idle .gone κ l (.join n lv') = p at *
    cases hp : p'.read <;> rw [hp] at ad e nm <;> try exact (ad trivial).elim
    cases p <;> try first | exact (nj _ rfl).elim | cases congrArg Prod.fst e
    rename_i y x
    simp only [under, step, Proc.read, oraclesFor, (based_agree ["freshet/session", "freshet/kem", "freshet/ek", "freshet/join"]).join] at e
    simp only [Greeted.join, next] at e
    split_ifs at e with c1 c2 <;> cases congrArg Prod.fst e
    obtain ⟨e1, l1⟩ := lives rfl (nm.trans (congrArg some (by rw [← show bytes x.group.val = _ from G.1]; rfl)))
    exact (shape_inj h.ok (List.append_inj e1 ((not_not.1 (not_or.1 c1).2).trans l1.symm)).2).symm

end Refine.Freshet.Whole.Links
