import Model.SB.Step1
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}
variable {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N M : Nat} {F : BA K → RS K → Rat}
  {X : BA K × (ISt K × KS K) → Rat} {B : Rat}

theorem Ctx.pushed {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) (h1 : 1 ≤ q.isOwn) (an : BA K)
    (hq : makers ((q, an) :: h) = makers h ++ [q]) {s1 : ISt K} {g1 : Gh K} {k1 : KS K} (hi : Inv s1 g1) (hc : Calm s1)
    (e : g1.cd = g.cd) (b : Bd s1 (c + q.isCall) (o + q.isOwn)) (hn : s1.names = s.names) (hm : s1.made = s.made)
    (km : k1.made = k.made) (kk : ∀ p x, k1.keys p = some x → K.gen.Supp x) {nm : KN K} (hw : WF s1 g1 nm)
    (hf : Fresh s1 nm) (hsh : ∀ kd, q.hk = some kd → Shape kd nm) (hvk : ∀ th i w l, q ≠ .vkey th i w l)
    (hcar : ∀ x ct, Car [(q, an)] x ct → x = s.names.length ∧ OwnsCt s nm ct) (x : RS K → KN K)
    (hx : ∀ G, Good s1 g1 G → ∀ r, Rel s1 g1 k1 G r → x r = rn s1 g1 G nm) :
    U s1 g1 k1 (fun r => F an (pushN r (x r))) ≤ X (an, (s1.push nm, k1)) + (B + cB N) := by
  have h2 := U_push (k := k1) hi hw hf (C.fn an) x hx
  have b0 := C.full.bd.names
  have h3 := C.ih an (s1.push nm) g1 k1 (C.full.one hq (hi.push hw hf) (hc.push hf) e
    ⟨by show (s1.names ++ [nm]).length ≤ _; rw [hn, List.length_append]; simp; omega, b.ro, b.seen, b.oc⟩
    (by show s1.names ++ _ = _; rw [hn]) hsh (fun th i w l z => (hvk th i w l z).elim)
    (by show _ = s1.made.map _; rw [km, hm]; exact C.full.kmade) kk
    (fun e he => by show e ∈ s1.made; rw [hm]; exact he) fun x ct z => ⟨(hcar x ct z).1, fun m em => by
      show ∃ e ∈ s1.made, _; rw [hm]; exact (hcar x ct z).2 m em⟩)
  rw [← Rat.add_assoc]; exact lemA h2 h3 (b.push hi C.hc)
macro "nocar" : term => `(fun _ _ z => by rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e)
theorem B3 (C : 0 ≤ B) (N : Nat) : 0 ≤ B + cB N := Rat.add_nonneg C cB_nn
theorem rn_val {G : Gv K} (v : Bytes) : rn s g G (.val v) = .val v := if_neg id
theorem fresh_val (v : Bytes) : Fresh s (.val v) := .inr (.inl trivial)

theorem step_hedge {p} (C : Ctx cd h s g k c o N M (.hedge p) F X B) : Goal cd nk cm s g k (.hedge p) F X B (cB N) := by
  unfold Goal; rw [I_def]; simp only [R_hedge, boxI, IV_give]
  have h1 : U s g k (fun r => F (.h r.1.names.length) (pushN r (.hedge p))) ≤ U s g k fun r => F (.h s.names.length) (pushN r (.hedge p)) :=
    U_mono fun G _ r hr => by rw [hr.len]; exact Rat.le_refl
  have h2 := C.pushed (Nat.le_refl _) (.h s.names.length) rfl C.full.inv C.full.calm rfl C.bd rfl rfl rfl C.full.keys (nm := .hedge p)
    trivial (.inr (.inr (.inl trivial))) (fun kd e => by cases e; trivial) nofun nocar (fun _ => .hedge p)
    fun _ _ _ _ => (if_pos trivial).symm
  exact lemE (Rat.le_trans h1 h2) Rat.le_refl

theorem shape_derive {cc : KCall K} {x o'} {n : KN K} (e : cc.makes = some (x, o')) (hs : Shape x n) :
    (isTree n ∧ treeCall cc ∧ Shape o' (.der n cc)) ∨ (isTree n ∧ seedCall cc ∧ o' = .seed) ∨
      ((isVal n ∨ isPair n) ∧ ((runCall cc ∧ o' = .run) ∨ (vtagCall cc ∧ o' = .tag))) := by
  cases cc <;> cases e <;> first
    | exact .inl ⟨hs, trivial, hs, trivial⟩
    | exact .inr (.inl ⟨hs, trivial, rfl⟩)
    | exact .inr (.inr ⟨hs, .inl ⟨trivial, rfl⟩⟩)
    | exact .inr (.inr ⟨hs, .inr ⟨trivial, rfl⟩⟩)
theorem I_derive {a} (cc : KCall K) (hv : ¬ isVal (s.name a)) (hp : look s.priv (s.name a, cc) = none) :
    boxI cd true s (.derive a cc) = s.give (.der (s.name a) cc) := by
  simp only [boxI]
  cases e : s.name a <;> first | (rw [e] at hv; exact (hv trivial).elim) | (rw [e] at hp; cases cc <;> first | rfl | simp only [hp])
theorem I_derive_sent {a} {cc : KCall K} (hv : ¬ isVal (s.name a)) (vc : vtagCall cc) {x} (hp : look s.priv (s.name a, cc) = some x) :
    boxI cd true s (.derive a cc) = s.give (.val (x.take 64)) := by
  simp only [boxI]
  cases cc <;> first | exact vc.elim | skip
  cases e : s.name a <;> first | (rw [e] at hv; exact (hv trivial).elim) | (rw [e] at hp; simp only [hp])
theorem fresh_der (H : Inv s g) {n : KN K} {cc : KCall K} (hs : Sec s (.der n cc)) (hp : look s.priv (n, cc) = none) :
    Fresh s (.der n cc) := by
  by_cases m : KN.der n cc ∈ s.names
  · exact .inl m
  · refine .inr (.inr (.inr ⟨id, ⟨⟨hs, ?_⟩, nofun, fun a c e _ => by cases e; exact hp⟩, nofun⟩))
    cases e : look s.opened (.der n cc) with
    | none => rfl
    | some v => exact absurd (H.opened _ v e).1 m
theorem step_derive {a cc} (C : Ctx cd h s g k c o N M (.derive a cc) F X B) :
    Goal cd nk cm s g k (.derive a cc) F X B (cA N M + cB N) := by
  unfold Goal; rw [I_def]
  obtain ⟨x, o', f1, f2⟩ := C.fair
  have ha := C.full.lt f2; have H := C.full.inv
  have hk : ∀ kd, (BQ.derive a cc : BQ K).hk = some kd → kd = o' := fun kd e => by
    simp only [BQ.hk, f1, Option.map_some, Option.some.injEq] at e; exact e.symm
  have z1 := cA_nn (N := N) (M := M)
  have t1 : cB N ≤ cA N M + cB N := by clear C H; grind
  have len : ∀ {g' : Gh K} (x : RS K → KN K), U s g' k (fun r => F (.h r.1.names.length) (pushN r (x r))) ≤
      U s g' k fun r => F (.h s.names.length) (pushN r (x r)) := fun _ => U_mono fun G _ r hr => by rw [hr.len]; exact Rat.le_refl
  have go := fun {g' : Gh K} (e : Ext s g s g' 0) (nm : KN K) => C.pushed (nm := nm) (Nat.le_refl _) (.h s.names.length) rfl e.inv
    C.full.calm e.cd C.bd rfl rfl rfl C.full.keys
  rcases shape_derive f1 (C.full.shape a _ f2) with ⟨t, tc, sh⟩ | ⟨t, sc, rfl⟩ | ⟨hs, kc⟩
  · have ns : ¬ seedCall cc := fun z => by cases cc <;> first | exact z | exact tc
    have h1 : U s g k (fun r => (rstep cd nk cm r (.derive a cc)).E fun y => F y.1 y.2) ≤
        U s g k fun r => F (.h s.names.length) (pushN r (.der (s.name a) cc)) := U_mono fun G _ r hr => le_of_eq' (by
      rw [R_derive_tree r _ cc (by rw [hr.name_tree t]; exact tree_not_val t) ns, hr.name_tree t, hr.len])
    have h2 := go (Ext.rfl' H 0) (.der (s.name a) cc) (.inl ⟨t, tc⟩) (.inr (.inr (.inl ⟨t, tc⟩))) (fun kd e => hk kd e ▸ sh) nofun nocar
      (fun _ => .der (s.name a) cc) fun _ _ _ _ => (if_pos (show isTree (KN.der (s.name a) cc) from ⟨t, tc⟩)).symm
    rw [I_derive cc (tree_not_val t) (priv_none H _ (by cases cc <;> first | exact tc.elim | rfl)), IV_give]
    exact lemE (Rat.le_trans h1 h2) t1
  · have hp : look s.priv (s.name a, cc) = none := priv_none H _ (by cases cc <;> first | exact sc.elim | rfl)
    have ky : isKey (KN.der (s.name a) cc) := Or.inr sc
    have h0 : U s g k (fun r => (rstep cd nk cm r (.derive a cc)).E fun y => F y.1 y.2) ≤ U s g k fun r =>
        (lazy (univ Big) r.1.priv (s.name a, cc)).E fun x => (fun (b : Big) r' => F (.h r'.1.names.length) (pushN r' (.val (b.take 64))))
          x.1 ({ r.1 with priv := x.2 }, r.2) := U_mono fun G _ r hr => le_of_eq' (by
      rw [R_derive_seed r _ cc (by rw [hr.name_tree t]; exact tree_not_val t) sc, hr.name_tree t])
    obtain ⟨g', e, hin, h1⟩ := U_seed (k := k) H (name_mem ha) t sc
      (F := fun (b : Big) r' => F (.h r'.1.names.length) (pushN r' (.val (b.take 64)))) fun _ => Fn.pushH C.fn _
    have h2 := go e (.der (s.name a) cc) (.inr (.inl ⟨t, sc, hin⟩)) (fresh_der H (sec_key ky) hp) (fun kd z => hk kd z ▸ ⟨t, sc⟩) nofun
      nocar (fun r => .val (((look r.1.priv (s.name a, cc)).getD Classical.ofNonempty).take 64)) fun G _ r hr => by
        obtain ⟨b, eb, ev⟩ := ent_key e.inv ky hin G
        rw [hr.priv, if_pos t, eb, rn, if_neg (key_not_tree ky), ← ev]; rfl
    rw [I_derive cc (tree_not_val t) hp, IV_give]
    exact lemE (Rat.le_trans h0 (Rat.le_trans h1 (Rat.le_trans (len _) h2))) t1
  · have nt : ¬ isTree (s.name a) := hs.elim (fun v t => tree_not_val t v) pair_not_tree
    have hF : ∀ b : Big, Fn fun r' => F (.h r'.1.names.length) (pushN r' (.val (b.take cc.len))) := fun b => Fn.pushH C.fn _
    have h0 : U s g k (fun r => (rstep cd nk cm r (.derive a cc)).E fun y => F y.1 y.2) ≤
        U s g k (acc (fun r => .key (jval r.1 a) cc) fun x r' => F (.h r'.1.names.length) (pushN r' (.val (x.take cc.len)))) :=
      U_mono fun G _ r hr => le_of_eq' (R_derive_val r _ _ (hr.name_val nt))
    have shv : ∀ (b : Big) kd, (BQ.derive a cc : BQ K).hk = some kd → Shape kd (KN.val (b.take cc.len) : KN K) := fun b kd z => by
      rw [hk kd z]
      rcases kc with ⟨rc, rfl⟩ | ⟨_, rfl⟩
      · exact .inl ⟨_, rfl, by cases cc <;> first | exact rc.elim | exact take_isB _ _⟩
      · exact .inl trivial
    rcases hs with hs | hs
    · obtain ⟨v, hv⟩ := val_cases hs
      have h1 := U_call (k := k) (nk := nk) (cm := cm) H C.full.calm (.key v cc) (fun _ _ h => h.key a _)
        (fun G _ r hr => by rw [val_at_val hr H hv]) hF
        (fun s x => s.give (.val (x.take cc.len))) (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) (B3 C.hB N)
        fun s1 x e st _ => by
          rw [IV_give, e.names]
          exact Rat.le_trans (U_mono fun G _ r hr => by rw [hr.len, e.names]; exact Rat.le_refl)
            (C.pushed (Nat.le_refl _) (.h s.names.length) rfl e.inv (C.full.calm.still e.names st) e.cd (C.bdx e (Nat.le_refl _))
              e.names e.made rfl C.full.keys (nm := .val (x.take cc.len)) trivial (fresh_val _) (shv x) nofun nocar
              (fun _ => .val (x.take cc.len)) fun _ _ _ _ => (rn_val _).symm)
      have h2 := C.full.bd.call C.cN.1 C.cN.2
      simp only [boxI, hv]; exact lemC (Rat.le_trans h0 h1) (by clear h0 h1 C go len; grind)
    · have ow : Owns s (s.name a) cc := (owns_pair hs).2 (by
        rcases kc with ⟨z, _⟩ | ⟨z, _⟩ <;> cases cc <;> first | exact z.elim | rfl)
      cases hp : look s.priv (s.name a, cc) with
      | some x =>
        have vc : vtagCall cc ∧ o' = .tag := kc.resolve_left fun z => by
          rw [priv_none H _ (by have := z.1; cases cc <;> first | exact this.elim | rfl)] at hp; cases hp
        have l48 : cc.len = 64 := by have := vc.1; cases cc <;> first | exact this.elim | rfl
        have h1 := U_known (g := g) (k := k) ha (sec_pair hs) ow hp
          (F := fun x r' => F (.h r'.1.names.length) (pushN r' (.val (x.take cc.len))))
        have h2 := go (Ext.rfl' H 0) (.val (x.take cc.len)) trivial (fresh_val _) (shv x) nofun nocar (fun _ => .val (x.take cc.len))
          fun _ _ _ _ => (rn_val _).symm
        rw [I_derive_sent (pair_not_val hs) vc.1 hp, IV_give, ← l48]
        exact lemE (Rat.le_trans h0 (Rat.le_trans h1 (Rat.le_trans (len _) h2))) t1
      | none =>
        obtain ⟨g', e, hin, h1⟩ := U_hidden (k := k) H ha cc ow hp (.inr hs) hF
        have sec : Sec s (.der (s.name a) cc) := kc.elim (fun z => sec_key (Or.inl z.1)) fun z => sec_tag z.1
        have h2 := go e (.der (s.name a) cc) (.inr (.inr (kc.imp (fun z => ⟨hs, z.1, hin⟩) fun z => ⟨hs, z.1, .inl hin⟩)))
          (fresh_der H sec hp) (fun kd z => by
            rw [hk kd z]
            rcases kc with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> exact .inr ⟨hs, z⟩) nofun nocar
          (fun r => .val ((rd r a cc).take cc.len)) fun G _ r hr => by
            rw [rn, if_neg sec.2.1]
            rcases kc with ⟨z, _⟩ | ⟨z, _⟩
            · obtain ⟨b, eb, ev⟩ := ent_key e.inv (Or.inl z) hin G
              rw [hr.rd ha (sec_pair hs) _ ow eb, ← ev]; cases cc <;> first | exact z.elim | rfl
            · obtain ⟨b, eb⟩ := ent_some (s := s) (G := G) hin
              rw [hr.rd ha (sec_pair hs) _ ow eb, val_tag z, eb]; cases cc <;> first | exact z.elim | rfl
        rw [I_derive cc (pair_not_val hs) hp, IV_give]
        exact lemE (Rat.le_trans h0 (Rat.le_trans h1 (Rat.le_trans (len _) h2))) t1

theorem Ctx.again {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) (h1 : 1 ≤ q.isOwn) (hk : q.hk = some .out) (hd : ∀ p ct, q ≠ .dec p ct)
    {y} {e : K.CT × KN K} (he : look s.encs y = some e) {Z : RS K → Rat}
    (hZ : ∀ G r, Rel s g k G r → Z r = F (.ct e.1 r.1.names.length) (pushN r (rn s g G e.2))) :
    U s g k Z ≤ X (.ct e.1 s.names.length, (s.push e.2, k)) + (B + cB N) := by
  have H := C.full.inv
  have w : (isVal e.2 ∨ isBase e.2) ∧ WF s g e.2 ∧ Fresh s e.2 ∧ OwnsCt s e.2 e.1 := by
    rcases H.encs y e he with v | ⟨x, hx, rfl⟩
    · cases z : e.2 <;> rw [z] at v <;> first | exact v.elim | exact ⟨.inl trivial, trivial, fresh_val _, fun _ b => nomatch b⟩
    · exact ⟨.inr (H.made x hx).2, H.wf _ (H.made x hx).1, .inl (H.made x hx).1, fun _ _ => ⟨x, hx, rfl, rfl⟩⟩
  refine Rat.le_trans (U_mono (F' := fun r => F (.ct e.1 s.names.length) (pushN r (((look r.1.encs y).map (·.2)).getD (.val []))))
    fun G _ r hr => le_of_eq' (by rw [hZ G r hr, hr.len, hr.encs, he]; rfl)) ?_
  exact C.pushed h1 _ rfl H C.full.calm rfl C.bd rfl rfl rfl C.full.keys w.2.1 w.2.2.1
    (fun kd z => by rw [hk] at z; cases z; exact w.1) (fun _ _ _ _ z => by rw [z] at hk; cases hk)
    (fun _ _ z => by
      rcases car_one z with z | ⟨⟨_, z⟩, _⟩
      · cases z; exact ⟨rfl, w.2.2.2⟩
      · exact (hd _ _ z).elim) _ fun G _ r hr => by rw [hr.encs, he]; rfl

theorem step_encTo {cv tk i j ek} (C : Ctx cd h s g k c o N M (.encTo cv tk i j ek) F X B) :
    Goal cd nk cm s g k (.encTo cv tk i j ek) F X B (cB N) := by
  unfold Goal; rw [I_def]; simp only [boxI]
  have t : isTree (s.name cv) := C.full.shape cv _ C.fair.1
  have H := C.full.inv
  cases e : look s.encs ((s.name cv, tk), i, j, .inr ek) with
  | some x =>
    have := C.again (Nat.le_refl _) rfl (fun _ _ z => nomatch z) e
      (Z := fun r => (rstep cd nk cm r (.encTo cv tk i j ek)).E fun y => F y.1 y.2) fun G r hr => by
        rw [R_encTo, hr.name_tree t, hr.encs, e]; rfl
    simp only [ISt.again, IV_ret]; exact lemE this Rat.le_refl
  | none =>
    let A : K.CT × (Fin 32 → Fin 256) → RS K → Rat := fun x r => F (.ct x.1 s.names.length) (pushN r (.val (bytesOf x.2)))
    have hA : ∀ x, Fn (A x) := fun x => ⟨fun _ _ h => (C.fn _).resp _ _ (h.pushN _), fun _ => (C.fn _).nn _, fun _ => (C.fn _).le _⟩
    have h1 : U s g k (fun r => (rstep cd nk cm r (.encTo cv tk i j ek)).E fun y => F y.1 y.2) ≤ U s g k fun r => (K.enc ek).E fun x =>
        A x ({ r.1 with encs := (((s.name cv, tk), i, j, .inr ek), (x.1, .val (bytesOf x.2))) :: r.1.encs }, r.2) :=
      U_mono fun G _ r hr => le_of_eq' (by rw [R_encTo, hr.name_tree t, hr.encs, e, hr.len]; rfl)
    have h2 := U_coin (s := s) (g := g) (k := k) (K.enc ek) (F := fun x r =>
        A x ({ r.1 with encs := (((s.name cv, tk), i, j, .inr ek), (x.1, .val (bytesOf x.2))) :: r.1.encs }, r.2))
      fun x => ⟨fun _ _ h => (hA x).resp _ _ (h.encs' _ _), fun _ => (hA x).nn _, fun _ => (hA x).le _⟩
    have b := C.bd
    have h3 := E_le_add (K.enc ek) (Z := fun x => X (.ct x.1 s.names.length, (ISt.push { s with
        encs := (((s.name cv, tk), i, j, .inr ek), (x.1, .val (bytesOf x.2))) :: s.encs } (.val (bytesOf x.2)), k))) (B3 C.hB N) fun x _ =>
      Rat.le_trans (U_encTo (hA x) _ x.1 (bytesOf x.2)) (C.pushed (Nat.le_refl _) (.ct x.1 s.names.length) rfl (H.encTo _ _ _)
        (C.full.calm.still rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩) rfl ⟨b.names, b.ro, b.seen, b.oc⟩ rfl rfl rfl C.full.keys
        (nm := .val (bytesOf x.2)) trivial (fresh_val _) (fun kd z => by cases z; exact .inl trivial) nofun (fun _ _ z => by
          rcases car_one z with z | ⟨⟨_, z⟩, _⟩ <;> cases z
          exact ⟨rfl, fun _ z => nomatch z⟩) (fun _ => .val (bytesOf x.2)) fun _ _ _ _ => (rn_val _).symm)
    simp only [IV_coin, ISt.again, IV_ret]; exact lemE (Rat.le_trans h1 (Rat.le_trans h2 h3)) Rat.le_refl

end E2E.SB
