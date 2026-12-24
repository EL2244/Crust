import Model.AK.TwoEncA
import Model.AK.TwoCorruption
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem iv_ik {m z} {n : KN K} (h : n ≠ .base m) : iv (setAt t (.ik m) z) n = iv t n := by
  cases n <;> first | rfl | skip
  · exact congrArg (tk 32) (setAt_ne _ _ fun w => h (by cases w; rfl))
  · exact sumT_set _ (by simp [NSt.iparts]) _ _
def NSt.sealedTo (s : NSt K) (n : KN K) (tk : Tk) (i j : Id) (e : K.EK) (r : Made K) (op : List (Nat × Made K)) : NSt K :=
  { s with encs := (((n, tk), i, j), (r.ct, .base s.names.length)) :: s.encs, made := (r.p, r.ct, s.names.length) :: s.made
           cn := ((n, .coins tk i j e), s.names.length) :: s.cn, opn := op ++ s.opn }
section
variable {n : KN K} {tk i j e op} {r : Made K} {z : Big}
theorem Tb.enc {lt ro pv} (T : Tb s t u lt ro pv) (fr : ∀ a ∈ s.made, a.2.2 < s.names.length) (hc : ¬ (r.ct ∈ s.made.map (·.2.1) ∨ r.ct ∈ s.decd)) :
    Tb (s.sealedTo n tk i j e r op) (setAt t (.ik s.names.length) (some z)) (.ik s.names.length :: u) lt ro pv := by
  have d : ∀ j, (∀ m, j ≠ .ik m) → setAt t (.ik s.names.length) (some z) j = t j := fun j w => setAt_ne _ _ (w _)
  have p : ∀ {a : KN K}, isPair a → iv (setAt t (.ik s.names.length) (some z)) a = iv t a := fun w => iv_ik fun q => by rw [q] at w; exact w
  have m0 : ∀ {p c m}, (p, c, m) ∈ s.made → iv (setAt t (.ik s.names.length) (some z)) (.base m) = iv t (.base m) := fun w =>
    iv_ik fun q => Nat.ne_of_lt (fr _ w) (KN.base.inj q)
  have c0 : ∀ {a c}, t (.irow a c) ≠ none → iv (setAt t (.ik s.names.length) (some z)) a = iv t a := fun w => by
    obtain ⟨_, _, _, ⟨_, _, rfl, q⟩ | q, _⟩ := T.half _ _ w
    · exact m0 q
    · exact iv_ik fun v => by rw [v] at q; exact q.1
  refine ⟨fun j w => by rw [d j fun m q => by rw [q] at w; exact w]; exact T.own j w, fun a c v w => by rw [d (.row a c) nofun]; exact T.priv a c v w,
    fun a v w c q => by rw [p w, d (.row a c) nofun]; exact T.sec a v w c q, fun a c w => ?_,
    fun v c w q => T.free v c w fun a y => by rw [← c0 y]; exact q a (by rw [d (.irow a c) nofun]; exact y), fun c w => ?_,
    fun a v w => ⟨fun a' v' w' q => (T.inj a v w).1 a' v' w' (by rwa [p w, p w'] at q), by rw [p w]; exact (T.inj a v w).2⟩,
    fun v c w q => T.plain v c w (by rwa [d (.plain _) nofun] at q), fun a c w q => T.fresh a c w (by rwa [d (.row a c) nofun] at q),
    fun a v => ⟨(T.drawn a v).1, fun j w => set_ne ((T.drawn a v).2 j w)⟩, T.ord, fun m => ?_, fun j v w => ?_⟩
  · rw [d (.irow a c) nofun] at w ⊢
    obtain ⟨h1, ct, h2, h3, h4⟩ := T.half a c w
    rw [c0 w]
    refine ⟨h1, ct, h2, h3.imp (fun ⟨p, m, v, q⟩ => ⟨p, m, v, List.mem_cons_of_mem _ q⟩) id, fun p m v => ?_⟩
    rcases List.mem_cons.1 v with q | q
    · cases q; exact absurd (h3.imp (fun ⟨_, _, _, q⟩ => List.mem_map_of_mem (f := (·.2.1)) q) (·.2)) hc
    · rw [m0 q]; exact h4 p m q
  · rw [d (.plain c) nofun]
    refine T.out c fun q => w ?_
    cases c with
    | pub => exact q
    | key v c => exact q.imp id fun ⟨a, h1, h2, h3, h4⟩ => ⟨a, h1, h2, h3, (p h2).trans h4⟩
  · by_cases q : m = s.names.length
    · rw [q, setAt_self]; exact ⟨fun _ => ⟨_, List.mem_cons_self, rfl⟩, fun _ => nofun⟩
    · rw [setAt_ne _ _ fun w => q (Slot.ik.inj w), T.ik]
      exact ⟨fun ⟨a, v, w⟩ => ⟨a, List.mem_cons_of_mem _ v, w⟩, fun ⟨a, v, w⟩ => ⟨a, (List.mem_cons.1 v).resolve_left fun y => q (by rw [← w, y]), w⟩⟩
  · by_cases q : j = .ik s.names.length
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (T.hid j (by rwa [setAt_ne _ _ q] at v) w)
theorem Km.enc {w w' cnt κ sh} (M : Km s w o b k) (hp : r.p = partyAt tk.1 j) (hk : k.1.keys r.p ≠ none)
    (hc : ¬ (r.ct ∈ s.made.map (·.2.1) ∨ r.ct ∈ s.decd)) (h1 : ∀ m, m < s.names.length → w' (.base m) = w (.base m))
    (h2 : w' (.base s.names.length) = bytesOf κ) (ho : (op = [(s.names.length, r)] ∧ sh = o.shut) ∨ (op = [] ∧ sh = r :: o.shut)) :
    Km ((s.sealedTo n tk i j e r op).push (.base s.names.length)) w' { o with k := { k.1 with cnt := cnt, made := [] }, shut := sh }
      (SB.withEnc b ((n, tk), i, j, .inl r.p) r.p r.ct (.val (bytesOf κ))) ({ k.1 with cnt := cnt, made := (r.p, r.ct, κ) :: k.1.made }, r :: k.2) := by
  have ln : ((s.sealedTo n tk i j e r op).push (.base s.names.length)).names.length = s.names.length + 1 := List.length_append
  have o0 : look s.opn s.names.length = none := Classical.byContradiction fun z => let ⟨_, v⟩ := look_mem z; Nat.lt_irrefl _ (M.idx.2.2 _ v)
  have o1 : ∀ a ∈ s.made, look (op ++ s.opn) a.2.2 = look s.opn a.2.2 := fun a v => by
    rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact if_neg (Nat.ne_of_gt (M.idx.1 a v).1)
    · rfl
  refine ⟨fun v i' j' => ?_, congrArg (r.ct :: ·) M.made, M.decd, ?_, List.nodup_cons.2 ⟨fun z => hc (.inl z), M.uniq⟩,
    ⟨fun a v => ?_, List.nodup_cons.2 ⟨fun z => ?_, M.idx.2.1⟩, fun a v => ?_⟩, rfl, M.corrupted, congrArg ((r.p, r.ct) :: ·) M.log, ?_⟩
  · show look (_ :: b.encs) _ = (look (_ :: s.encs) _).map _ ∧ ∀ c, look (_ :: s.encs) _ = some c → _
    rw [D.look_cons, D.look_cons]
    by_cases q : ((n, tk), i, j) = (v, i', j')
    · cases q
      rw [if_pos (by rw [hp]), if_pos rfl, Option.map_some, h2]
      exact ⟨rfl, fun c z => by cases z; exact ⟨_, rfl, hp ▸ List.mem_cons_self⟩⟩
    · rw [if_neg fun z => q (by simp only [Prod.mk.injEq] at z ⊢; exact ⟨z.1, z.2.1, z.2.2.1⟩), if_neg q, (M.encs v i' j').1]
      refine ⟨?_, fun c z => let ⟨m, a, d⟩ := (M.encs v i' j').2 c z; ⟨m, a, List.mem_cons_of_mem _ d⟩⟩
      cases z : look s.encs (v, i', j') with
      | none => rfl
      | some c => obtain ⟨m, a, d⟩ := (M.encs v i' j').2 c z; simp only [Option.map_some, a, h1 m (M.idx.1 _ d).1]
  · show _ :: k.1.made.map _ = _ :: s.made.map _
    rw [M.keys]; dsimp only; rw [h2]; exact congrArg _ (List.map_congr_left fun a v => by rw [h1 _ (M.idx.1 a v).1])
  · rcases List.mem_cons.1 v with rfl | v
    · exact ⟨ln ▸ Nat.lt_succ_self _, hk⟩
    · exact ⟨ln ▸ Nat.lt_succ_of_lt (M.idx.1 a v).1, (M.idx.1 a v).2⟩
  · obtain ⟨a, v, q⟩ := List.mem_map.1 z
    exact Nat.ne_of_lt (M.idx.1 a v).1 q
  · rw [ln]
    rcases List.mem_append.1 v with v | v
    · rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [List.mem_singleton.1 v]; exact Nat.lt_succ_self _
      · cases v
    · exact Nat.lt_succ_of_lt (M.idx.2.2 a v)
  · have q : (k.2.filter fun e' => ∀ a ∈ (r.p, r.ct, s.names.length) :: s.made, a.2.1 = e'.ct → look (op ++ s.opn) a.2.2 = none) = o.shut := by
      rw [M.shut]
      refine List.filter_congr fun e' v => decide_eq_decide.2 ⟨fun h a y c => o1 a y ▸ h a (List.mem_cons_of_mem _ y) c, fun h a y c => ?_⟩
      rcases List.mem_cons.1 y with rfl | y
      · obtain ⟨a', p1, _, p3⟩ := M.ent v
        exact absurd (.inl (List.mem_map.2 ⟨a', p1, p3.trans c.symm⟩)) hc
      · exact (o1 a y).trans (h a y c)
    show sh = (r :: k.2).filter fun e' => ∀ a ∈ (r.p, r.ct, s.names.length) :: s.made, a.2.1 = e'.ct → look (op ++ s.opn) a.2.2 = none
    rw [List.filter_cons, q]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg fun z => by have := of_decide_eq_true z _ List.mem_cons_self rfl; simp [look] at this]
    · refine (if_pos (decide_eq_true fun a y c => ?_)).symm
      rcases List.mem_cons.1 y with rfl | z
      · exact o0
      · exact absurd (.inl (List.mem_map.2 ⟨a, z, c⟩)) hc
theorem Rel2.enc (R : Rel2 g s t u o l y b k) {sv cnt sh} (hf : Fair cd g (.enc sv tk i j r.p)) (hp : r.p = partyAt tk.1 j) (hk : k.1.keys r.p ≠ none)
    (hc : ¬ (r.ct ∈ s.made.map (·.2.1) ∨ r.ct ∈ s.decd)) (ho : (op = [(s.names.length, r)] ∧ sh = o.shut) ∨ (op = [] ∧ sh = r :: o.shut)) :
    Rel2 ((.enc sv tk i j r.p, .ct r.ct s.names.length) :: g) ((s.sealedTo (s.name sv) tk i j e r op).push (.base s.names.length))
      (setAt t (.ik s.names.length) (some z)) (.ik s.names.length :: u) { o with k := { k.1 with cnt := cnt, made := [] }, shut := sh }
      { l with mk' := (s.names.length, .base s.names.length) :: l.mk', n := { l.n with
          encs := (((s.name sv, tk), i, j), (r.ct, .base s.names.length)) :: l.n.encs, made := (r.p, r.ct, s.names.length) :: l.n.made
          cn := ((s.name sv, .coins tk i j e), s.names.length) :: l.n.cn, opn := op ++ l.n.opn } }
      ((.enc sv tk i j r.p, .ct r.ct s.names.length) :: y)
      (SB.withEnc b ((s.name sv, tk), i, j, .inl r.p) r.p r.ct (.val (bytesOf (pre 32 (by decide) z))))
      ({ k.1 with cnt := cnt, made := (r.p, r.ct, pre 32 (by decide) z) :: k.1.made }, r :: k.2) := by
  have fr := fun a v => (R.km.idx.1 a v).1
  have t0 : t (.ik s.names.length) = none := Classical.byContradiction fun w => let ⟨a, v, q⟩ := (R.tb.ik _).1 w; Nat.ne_of_lt (fr a v) q
  have v0 : iv (setAt t (.ik s.names.length) (some z)) (.base s.names.length) = bytesOf (pre 32 (by decide) z) := by
    rw [bytesOf_pre]; simp only [iv, setAt_self, SB.tk]
  have N := R.nr.cong (w' := iv (setAt t (.ik s.names.length) (some z))) fun a v => iv_ik fun q =>
    let ⟨a', v', q'⟩ := R.nr.bas _ (q ▸ v); Nat.ne_of_lt (fr a' v') q'
  have E := (R.en.grow (Grows.set t0 (some z))).add (n := .base s.names.length) (tk := tk) (i := i) (j := j) (tg := .inl r.p)
    (c := (r.ct, .val (bytesOf (pre 32 (by decide) z)))) (a := .ct r.ct s.names.length) R.nr.hf.len rfl (R.nr.hf.lt hf.1) nofun
  refine ⟨⟨(R.tb.enc fr hc).old fun w => w.elim, R.hs.both hf fun _ _ _ => trivial, ?_,
    R.km.enc hp hk hc (fun m w => iv_ik fun q => Nat.ne_of_lt w (KN.base.inj q)) v0 ho, R.τ, fun a v => ?_⟩, { E with }⟩
  · rw [← v0]
    refine Nr.snoc (s := s.sealedTo (s.name sv) tk i j e r op) (l := { l with n := { l.n.sealedTo (s.name sv) tk i j e r op with
      encs := (((s.name sv, tk), i, j), (r.ct, .base s.names.length)) :: l.n.encs, made := (r.p, r.ct, s.names.length) :: l.n.made
      cn := ((s.name sv, .coins tk i j e), s.names.length) :: l.n.cn } }) (p := r.p) { N with
      car := fun a c v => ⟨(N.car a c v).1, (N.car a c v).2.imp (fun ⟨p, m, v, q⟩ => ⟨p, m, v, List.mem_cons_of_mem _ q⟩) id⟩
      bas := fun m v => let ⟨a, p, q⟩ := N.bas m v; ⟨a, List.mem_cons_of_mem _ p, q⟩
      lists := by dsimp only; rw [N.lists]; rfl
      cn := fun a v => ?_ } rfl List.mem_cons_self
    by_cases q : (s.name sv, KCall.coins tk i j e) = a
    · rw [← q]; trivial
    · exact N.cn a fun w => v (by show look (_ :: s.cn) a = none; rw [D.look_cons, if_neg q, w])
  · have w := (R.cold a v).grow (Grows.set t0 (some z))
    unfold Read; rw [name_old (s := s.sealedTo (s.name sv) tk i j e r op) (R.nr.hf.lt w.1)]; exact ⟨kind_mono w.1, w.2⟩
end
theorem two_enc {sv tk i j p} : Step2 (K := K) cd nk cm (.q (.enc sv tk i j p)) := fun h F G C s t u o l x b k R => by
  have hf : Fair cd (base h) (.enc sv tk i j p) := C.fair.1
  have hp : p = partyAt tk.1 j := C.fair.2.1
  obtain ⟨n1, n2, n3⟩ := R.svs hf.1
  have en := R.km.encs (s.name sv, tk) i j
  have le : l.n.encs = s.encs := by rw [R.nr.lists]
  have lf : (p ∈ l.n.corrupted) = (p ∈ o.corrupted) := by rw [R.nr.lists, R.km.corrupted]
  rw [← hp] at en
  simp only [boxN, boxL]
  obtain ⟨x', e1, e2⟩ := X_named (cd := cd) (nk := nk) (cm := cm) (G := G) (l := l) (x := x) (b := b) (k := k) _
  rw [e2, n3, low, X_ask (q := .q (.enc sv tk i j p)) (x := x') ⟨by rw [e1]; exact R.hs.fair hf, nofun, nofun⟩]
  simp only [xb, boxX, n1]
  rw [if_neg fun ⟨e, w⟩ => let ⟨cv, a, r1, r2⟩ := R.earlier hf.1 w; hf.2.1 cv e a r1 r2]
  have bx : ∀ a a1 a2 a3, baseX ((.log, .log a1) :: (.key p, .key a2 a3) :: (BQX.q (.enc sv tk i j p), BAX.a a) :: x') =
      (.enc sv tk i j p, a) :: baseX x := fun _ _ _ _ => congrArg (_ :: ·) e1
  simp only [boxJ, boxI, n1, en.1]
  cases q : look s.encs ((s.name sv, tk), i, j) with
  | some c =>
    obtain ⟨m, c1, c2⟩ := en.2 c q
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (R.km.idx.1 _ c2).2
    simp only [Option.map_some, ISt.again, Prog.run, E_map, E_pure, W_ret]
    rw [X_key, wk_old hz, X_log]
    simp only [X_ret, le, q, R.nr.len]
    refine C.ih _ _ _ _ _ _ _ _ _ (bx _ _ _ _ ▸ ⟨R.toRel0.push (.inr ⟨_, rfl⟩) (R.hs.both hf fun _ _ _ => trivial) (R.tb.old fun w => by rw [c1] at w; exact w.elim)
      (fun kd w => by cases w; rw [c1]; exact ⟨.inr trivial, (if_neg id).symm⟩) nofun nofun (if_pos (.inl rfl)).symm
      (fun _ ct w => ?_) fun m' w => ⟨_, c2, KN.base.inj (c1.symm.trans w)⟩, R.en.push R.nr.hf.len rfl nofun nofun⟩)
    rcases car_one w with v | ⟨⟨_, v⟩, _⟩ <;> cases v
    exact .inl ⟨_, _, c1, c2⟩
  | none =>
    simp only [Option.map_none, Prog.run, E_map, E_bind]
    rw [W_kask]
    simp only [ko, kemO, kemX]
    rw [SB.E_withKey, SB.E_withKey, R.km.kst, wk_bare]
    refine E_mono_supp fun r hr => ?_
    have R1 := R.keyed hr
    have hk := (wk_has hr).2.1
    dsimp only
    by_cases cc : cm ≤ r.1.cnt p
    · simp only [if_pos cc, E_zero_dist]; exact Rat.le_refl
    simp only [if_neg cc, E_map, E_bind]
    refine E_mono _ fun m => ?_
    have t0 : t (.ik s.names.length) = none := Classical.byContradiction fun w =>
      let ⟨a, v, q⟩ := (R.tb.ik _).1 w; Nat.ne_of_lt (R.km.idx.1 a v).1 q
    by_cases w : K.dec r.2.2 (K.encI r.2.1 m).1 ≠ (K.encI r.2.1 m).2 ∨ (p ∉ o.corrupted ∧ ((K.encI r.2.1 m).1, bytesOf (K.encI r.2.1 m).2) ∈ o.tests)
    · rw [if_pos w]; dsimp only; rw [W_ret, C.halt]
      exact E_nonneg _ fun _ => E_nonneg _ fun _ => X_nn C.nn ..
    rw [if_neg w]
    by_cases cl : (K.encI r.2.1 m).1 ∈ s.made.map (·.2.1) ∨ (K.encI r.2.1 m).1 ∈ s.decd
    · by_cases f : p ∈ o.corrupted <;> simp only [f, if_true, if_false, if_pos cl, W_ret, C.halt] <;>
        exact E_nonneg _ fun _ => E_nonneg _ fun _ => X_nn C.nn ..
    have cb : ¬ ((K.encI r.2.1 m).1 ∈ b.made.map (·.2.1) ∨ (K.encI r.2.1 m).1 ∈ b.decd) := fun z => cl (z.imp (R.km.made ▸ id) (R.km.decd _))
    rw [← E_pre 32 (by decide)]
    by_cases f : p ∈ o.corrupted <;> simp only [f, if_true, if_false, if_neg cl, if_neg cb, W_dt, W_draw_none t0, W_ret, ISt.again, Prog.run, E_pure,
      Bool.false_eq_true] <;> refine E_mono _ fun z => ?_ <;> rw [X_key, wk_old (z := r.2) (by exact hk), X_log] <;>
      simp only [X_ret, q, R.nr.len, lf, f, if_true, if_false, show look l.n.encs ((s.name sv, tk), i, j) = none from le ▸ q]
    · exact C.ih _ _ _ _ _ _ _ _ _ (bx _ _ _ _ ▸ R1.enc (r := ⟨p, _, m, _⟩) hf hp (by rw [hk]; nofun) cl (.inl ⟨rfl, rfl⟩))
    · exact C.ih _ _ _ _ _ _ _ _ _ (bx _ _ _ _ ▸ R1.enc (r := ⟨p, _, m, _⟩) hf hp (by rw [hk]; nofun) cl (.inr ⟨rfl, rfl⟩))

end E2E.AK
