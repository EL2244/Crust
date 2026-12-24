import Model.AK.TwoCorruptionA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem Rel2.chain (R : Rel2 g s t u o l y b k) (f : Nat) : ∀ a kd, kindAt g a = some kd → D.treeK kd = true →
    RO.chain (makers g) f a = D.nc f (s.name a) := by
  induction f with
  | zero => intro a _ _ _; cases s.name a <;> rfl
  | succ f ih =>
    intro a kd h ht
    obtain ⟨q, e, hk⟩ := Option.bind_eq_some_iff.1 h
    cases q <;> first | (cases hk; cases ht; done) | (cases hk; done) | skip
    · simp only [RO.chain, e, (R.en.par a).1 _ e, D.nc]
    · rename_i p c
      obtain ⟨v, w, m, z⟩ := R.hs.par a p c e
      obtain rfl : w = kd := by simpa [BQ.hk, m] using hk
      rcases D.makes_kind m with ⟨_, r | r⟩ | ⟨r1, _, r3⟩ | ⟨_, r, _⟩ <;> first | (subst r; cases ht; done) | skip
      simp only [RO.chain, e, ((R.en.par a).2 p c e r3).2, D.nc]; rw [ih p v z r1]
/-- An encapsulation below under the name of sv comes from a call under the same chain. -/
theorem Rel2.earlier (R : Rel2 g s t u o l y b k) {sv tk i j tg} (h : kindAt g sv = some .sv) (e : look b.encs ((s.name sv, tk), i, j, tg) ≠ none) :
    ∃ cv a, (D.encQ cv tk i j tg, a) ∈ g ∧ RO.chain (makers g) 4 cv = RO.chain (makers g) 4 sv := by
  obtain ⟨cv, a, _, p, q⟩ := R.en.eh _ _ _ _ _ e
  have : kindAt g cv = some .sv := by
    cases tg
    · exact (R.hs.sv cv tk i j a).1 _ q
    · exact (R.hs.sv cv tk i j a).2 _ q
  exact ⟨cv, a, q, by rw [R.chain 4 cv _ this rfl, R.chain 4 sv _ h rfl, p]⟩
theorem Rel2.svs (R : Rel2 g s t u o l y b k) {sv} (h : kindAt g sv = some .sv) :
    b.name sv = s.name sv ∧ isTree (s.name sv) ∧ (nl l b.names).getD sv (.val []) = s.name sv :=
  have a := R.tree h rfl
  ⟨a.1, a.2.1, (R.nr.nl_get sv).resolve_right fun z => tree_not_val a.2.1 z.2⟩
theorem En.add {be n sv tk i j tg c a} (E : En s t g be) (hl : (makers g).length = s.names.length) (ha : D.isH a = true) (lt : sv < s.names.length)
    (h : ∀ e, tg = .inr e → ∃ z, t (.row (s.name sv) (.coins tk i j e)) = some z ∧ c = D.encOf e z) :
    En (s.push n) t ((D.encQ sv tk i j tg, a) :: g) ((((s.name sv, tk), i, j, tg), c) :: be) := by
  have P := E.push (q := D.encQ sv tk i j tg) (n := n) hl ha (by cases tg <;> nofun) (by cases tg <;> nofun)
  refine ⟨fun n' tk' i' j' tg' z => ?_, fun n' tk' i' j' e c' z => ?_, P.par⟩ <;> rw [D.look_cons] at z <;> split at z
  · rename_i w; cases w
    exact ⟨sv, a, Nat.lt_of_lt_of_le lt (by simp [NSt.push]), name_old lt, List.mem_cons_self⟩
  · exact P.eh _ _ _ _ _ z
  · rename_i w; cases w; cases z; exact h e rfl
  · exact P.pl _ _ _ _ _ _ z
theorem Rel2.planted (R : Rel2 g s t u o l y b k) {sv tk i j e z be} (hf : Fair cd g (.encTo sv tk i j e))
    (h1 : ∀ v i j p, look be (v, i, j, .inl p) = look b.encs (v, i, j, .inl p))
    (E : En (s.push (D.encOf e z).2) t ((.encTo sv tk i j e, .ct (D.encOf e z).1 s.names.length) :: g) be) :
    Rel2 ((.encTo sv tk i j e, .ct (D.encOf e z).1 s.names.length) :: g) (NSt.push { s with decd := (D.encOf e z).1 :: s.decd } (D.encOf e z).2) t u o
      { l with mk' := (s.names.length, (D.encOf e z).2) :: l.mk' } ((.encTo sv tk i j e, .ct (D.encOf e z).1 s.names.length) :: y)
      (ISt.push { b with encs := be } (D.encOf e z).2) k := by
  have R1 := R.decd (D.encOf e z).1
  have R2 : Rel0 g { s with decd := (D.encOf e z).1 :: s.decd } t u o l y { b with encs := be } k := { R1 with
    km := { R1.km with encs := fun v i j => by show look be _ = _ ∧ _; rw [h1]; exact R.km.encs v i j
                       decd := fun c w => List.mem_cons_of_mem _ (R.km.decd c w) } }
  exact ⟨R2.push (.inr ⟨_, rfl⟩) (R.hs.both hf fun _ _ _ => trivial) (R2.tb.old fun z => z.elim)
    (fun kd w => by cases w; exact ⟨.inl trivial, (if_neg id).symm⟩) nofun nofun (if_pos (.inl rfl)).symm
    (fun _ ct w => by rcases car_one w with v | ⟨⟨_, v⟩, _⟩ <;> cases v; exact .inr ⟨trivial, List.mem_cons_self⟩) nofun, { E with }⟩
theorem two_encTo {sv tk i j e} : Step2 (K := K) cd nk cm (.q (.encTo sv tk i j e)) := fun h F G C s t u o l x b k R => by
  have hf : Fair cd (base h) (.encTo sv tk i j e) := C.fair.1
  obtain ⟨n1, n2, n3⟩ := R.svs hf.1
  simp only [boxN, boxL]
  obtain ⟨x', e1, e2⟩ := X_named (cd := cd) (nk := nk) (cm := cm) (G := G) (l := l) (x := x) (b := b) (k := k) _
  rw [e2, n3]
  refine own_two R (j := .row (s.name sv) (.coins tk i j e)) (.inr ⟨n2, fun z => D.priv_coins z trivial⟩) fun t' u' lt z R' _ hz => ?_
  rw [W_ret, low, X_ask (q := .plant sv tk i j e (coinsOf z)) (show Fair cd (baseX x') (.encTo sv tk i j e) by rw [e1]; exact R.hs.fair hf)]
  simp only [xb, boxX, n1]
  rw [if_neg fun ⟨p, w⟩ => let ⟨cv, a, r1, r2⟩ := R.earlier hf.1 w; hf.2.2 cv p a r1 r2]
  have bx : ∀ a, baseX ((BQX.plant sv tk i j e (coinsOf z), BAX.a a) :: x') = (.encTo sv tk i j e, a) :: baseX x := fun a => congrArg (_ :: ·) e1
  cases q : look b.encs ((s.name sv, tk), i, j, .inr e) with
  | some c =>
    obtain ⟨z', p, rfl⟩ := R'.en.pl _ _ _ _ _ _ q
    obtain rfl : z' = z := Option.some.inj (p.symm.trans hz)
    simp only [ISt.again, Prog.run, E_map, E_pure, X_ret, R.nr.len]
    exact C.ih _ _ _ _ _ _ _ _ _ (bx _ ▸ R'.planted hf (fun _ _ _ _ => rfl) (R'.en.push R.nr.hf.len rfl nofun nofun))
  | none =>
    simp only [ISt.again, Prog.run, E_map, E_pure, X_ret, R.nr.len]
    exact C.ih _ _ _ _ _ _ _ _ _ (bx _ ▸ R'.planted hf (fun _ _ _ _ => by rw [D.look_cons, if_neg nofun])
      (R'.en.add (tg := .inr e) R.nr.hf.len rfl (R.nr.hf.lt hf.1) fun _ w => by cases w; exact ⟨z, hz, rfl⟩))
/-- The names after a new ciphertext. -/
theorem Nr.snoc {w bn} (N : Nr s w g l bn) {q : BQ K} {c m p} (hq : q.hk = some .out) (hm : (p, c, m) ∈ s.made) :
    Nr (s.push (.base m)) w ((q, .ct c s.names.length) :: g) { l with mk' := (s.names.length, .base m) :: l.mk' } (bn ++ [.val (w (.base m))]) := by
  have e : ∀ i, kindAt ((q, .ct c s.names.length) :: g) i = if i = s.names.length then some .out else kindAt g i := fun i => by
    rw [kind_yes rfl, N.hf.len, hq]
  have f : ∀ i, (bn ++ [KN.val (w (.base m))]).getD i (.val []) = if i = s.names.length then .val (w (.base m)) else bn.getD i (.val []) := fun i => by
    rw [getD_snoc, N.len]
  have ln : (s.push (.base m)).names.length = s.names.length + 1 := List.length_append
  refine { N with
    hf := N.hf.one rfl fun kd z => by rw [hq] at z; cases z; exact .inr trivial
    len := by rw [ln, List.length_append, N.len]; rfl
    kind := fun i => ?_, nok := fun i => ?_, pv := fun i v => ?_, mk' := fun i => ?_
    memo := fun z => ⟨(N.memo z).1, fun v p => let r := (N.memo z).2 v p; ⟨(name_old (N.hf.lt r.2)).trans r.1, kind_mono r.2⟩⟩
    car := fun i ct p => ?_
    bas := fun m' p => (List.mem_append.1 p).elim (N.bas m') fun z => by cases List.mem_singleton.1 z; exact ⟨_, hm, rfl⟩
    lab := fun z p => ⟨(N.lab z p).1.imp (List.mem_append_left _) id, (N.lab z p).2⟩ }
  · rw [e, f, name_snoc]; split
    · exact fun _ => (if_neg id).symm
    · exact N.kind i
  · rw [e, f, name_snoc]; split
    · nofun
    · exact N.nok i
  · rw [e, name_snoc]; split
    · nofun
    · exact N.pv i v
  · show look (_ :: l.mk') i = _
    rw [e, name_snoc, D.look_cons]
    by_cases c : i = s.names.length
    · rw [if_pos c.symm, if_pos c, if_pos c, if_pos (.inl rfl)]
    · rw [if_neg (Ne.symm c), if_neg c, if_neg c]; exact N.mk' i
  · rcases car_cons p with z | z
    · rcases car_one z with v | ⟨_, v⟩ <;> cases v
      exact ⟨by omega, by rw [name_snoc, if_pos rfl]; exact .inl ⟨_, _, rfl, hm⟩⟩
    · have r := N.car i ct z
      exact ⟨by have := r.1; omega, by rw [name_old r.1]; exact r.2⟩

end E2E.AK
