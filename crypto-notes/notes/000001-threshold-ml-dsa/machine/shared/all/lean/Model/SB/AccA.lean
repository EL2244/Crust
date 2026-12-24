import Model.SB.Push
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g g' : Gh K} {k : KS K} {G G' : Gv K} {nk cm : Nat}

theorem Keep.both (kp : Keep s g s' g') (hn : s'.names = s.names) (hm : s'.made = s.made) (he : s'.encs = s.encs) (hτ : s'.τ = s.τ)
    (hro : s'.ro = s.ro) (hd : s'.decd = s.decd) (hg : Good s g G) {r : RS K} (hr : Rel s g k G r) : Good s' g' G ∧ Rel s' g' k G r := by
  have sec : ∀ n, Sec s' n ↔ Sec s n := fun n => by unfold Sec; rw [kp.opened]
  have hid : ∀ n, Hid s' n ↔ Hid s n := fun n => by unfold Hid; rw [sec, kp.opened]
  refine ⟨⟨by rw [hn, kp.val]; exact hg.inj, fun n h a c o => ?_, fun e h e₀ q => ?_⟩, hτ ▸ hr.τ, hro ▸ hr.pub, fun n h a c o => ?_,
    fun v c h => ?_, by rw [hn, kp.rn]; exact hr.names, by rw [kp.ent]; exact hr.priv, by rw [he, kp.rn]; exact hr.encs, hm ▸ hr.made,
    hd ▸ hr.decd, by rw [hr.kem]; unfold kemOf; rw [hm]⟩
  · rw [kp.val, hro]; exact hg.ks n (hn ▸ h) ((hid n).1 a) c ((owns_congr hm n c).1 o)
  · rw [kp.cipher]; exact hg.pend e (kp.pend ▸ h) e₀ (oldest_congr kp.pend _ ▸ q)
  · rw [kp.val, kp.ent]; exact hr.sec n (hn ▸ h) ((sec n).1 a) c ((owns_congr hm n c).1 o)
  · rw [hro]; exact hr.out v c fun n hx a o => by
      rw [← kp.val]; exact h n (hn ▸ hx) ((sec n).2 a) ((owns_congr hm n c).2 o)
theorem sval_congr (ho : s'.opened = s.opened) (hl : s'.link = s.link) (G : Gv K) (n : KN K) : sval s' G n = sval s G n := by
  cases n <;> simp only [sval, ho, hl]

theorem opens_cases {n : KN K} (h : n.opens ≠ none) : ∃ a c, n = .der a c ∧ (isKey (.der a c) ∨ vtagCall c) ∧
    (n.opens = some .seed ∨ n.opens = some .run ∨ n.opens = some .tag) := by
  cases n <;> first | exact (h rfl).elim | skip
  rename_i a c
  cases c <;> first
    | exact (h rfl).elim
    | exact ⟨_, _, rfl, .inl (Or.inl trivial), .inr (.inl rfl)⟩
    | exact ⟨_, _, rfl, .inl (Or.inr trivial), .inl rfl⟩
    | exact ⟨_, _, rfl, .inr trivial, .inr (.inr rfl)⟩
theorem opens_of {a : KN K} {c : KCall K} (h : isKey (.der a c) ∨ vtagCall c) : (KN.der a c).opens ≠ none := by
  cases c <;> first | exact Option.some_ne_none _ | (rcases h with (h | h) | h <;> exact h.elim)
theorem ckls_kind {c : KCall K} (h : c.kind ≠ none ∨ ckls c ≠ some .pair) : ckls c = c.kind := by
  cases c <;> first | rfl | exact (h.elim (fun z => z rfl) fun z => z rfl).elim
theorem kind_plain {c : KCall K} (h : c.kind ≠ none) : ¬ runCall c ∧ ¬ seedCall c ∧ ¬ pairCall c := by
  cases c <;> first | exact (h rfl).elim | exact ⟨id, id, id⟩
theorem owner_some (H : Inv s g) {v : Bytes} {c : KCall K} {n : KN K} (h : s.owner v c = some n) :
    n ∈ s.names ∧ look s.opened n = some v ∧ n.opens ≠ none ∧ n.opens = c.kind := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have p := List.find?_some he; simp only [decide_eq_true_eq] at p
  have q := look_nodup H.onodup (List.mem_of_find?_eq_some he)
  rw [p.1] at q
  exact ⟨(H.opened _ _ q).1, q, p.2⟩
theorem owner_none {v : Bytes} {c : KCall K} (h : s.owner v c = none) {n : KN K} (e : look s.opened n = some v) (o : n.opens ≠ none) :
    n.opens ≠ c.kind := fun z =>
  List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) _ (look_mem e) (decide_eq_true ⟨rfl, o, z⟩)
theorem owner_none_hid (H : Inv s g) {v : Bytes} {c : KCall K} (h : s.owner v c = none) {n : KN K} (hs : Sec s n) (o : Owns s n c)
    (e : val s g G n = v) : Hid s n := by
  refine ⟨hs, ?_⟩
  cases q : look s.opened n with
  | none => rfl
  | some u =>
    have b : val s g G n = u := H.val_bytes ((bytes_of_not_val hs.1).trans q)
    have w := (H.opened n u q).2
    cases n <;> first | exact w.elim | exact (hs.2.2 ⟨trivial, by rw [q]; exact Option.some_ne_none _⟩).elim | skip
    rename_i a c₀
    have t : (KN.der a c₀).opens ≠ none := opens_of (by
      by_cases t : vtagCall c₀
      · exact .inr t
      · simp only [Opened, if_neg t] at w; exact .inl w.1)
    have p : (KN.der a c₀).opens = ckls c := o.2
    obtain ⟨_, _, _, _, z⟩ := opens_cases t
    refine absurd (p.trans (ckls_kind (.inr fun y => ?_))) (owner_none h (b.symm.trans e ▸ q) t)
    rw [p, y] at z; rcases z with z | z | z <;> cases z

theorem raw_off {y : Ent K} (h : ∀ τ, τ ≠ (y.1, some y.2) → G' τ = G τ) {a : KN K} (ha : a ≠ .der y.1 y.2) : raw G' a = raw G a := by
  cases a <;> try rfl
  rename_i n c
  exact congrArg (·.take 64) (h (n, some c) fun e => ha (by rw [(Prod.mk.inj e).1, Option.some.inj (Prod.mk.inj e).2]))
theorem sval_off (H : Inv s g) {y : Ent K} (h : ∀ τ, τ ≠ (y.1, some y.2) → G' τ = G τ) (hy : ∀ a ∈ s.names, isKey a → a ≠ .der y.1 y.2)
    {m : KN K} (hm : isKey m) (ne : m ≠ .der y.1 y.2) : sval s G' m = sval s G m := by
  rw [sval_key (key_not_val hm), sval_key (key_not_val hm), raw_off h ne]
  cases q : look s.link m with
  | none => rfl
  | some x => have := H.link _ (look_mem q); simp only [raw_off h (hy _ this.2.1 this.2.2.2.1)]
theorem ent_off (H : Inv s g) {y x : Ent K} (h : ∀ τ, τ ≠ (y.1, some y.2) → G' τ = G τ) (hy : ∀ a ∈ s.names, isKey a → a ≠ .der y.1 y.2)
    (hx : x ≠ y) : ent s g G' x = ent s g G x := by
  have e1 : strm s g G' x.1 x.2 = strm s g G x.1 x.2 := by
    obtain ⟨n, c⟩ := x
    cases n <;> try rfl
    simp only [strm]; split
    · cases e : s.oldest _ with
      | none => rfl
      | some u =>
        have : u.hs.map (sval s G') = u.hs.map (sval s G) := List.map_congr_left fun a ha =>
          ((H.pend u (oldest_mem e).1).2.2.1 a ha).elim (fun ⟨_, z, _⟩ => z ▸ rfl) fun z => sval_off H h hy z.2 (hy a z.1 z.2)
        simp only [Option.map_some, this]
    · rfl
  have e2 : hidB s G' x = hidB s G x := by
    unfold hidB; rw [h _ (slot_ne hx)]
    split
    · rename_i z
      rw [sval_off H h hy (m := .der x.1 x.2) z fun e => hx (Prod.ext (KN.der.inj e).1 (KN.der.inj e).2)]
    · rfl
  unfold ent; rw [e1, e2]
theorem off_kind {y : Ent K} (hk : y.2.kind ≠ none) : ∀ a ∈ s.names, isKey a → a ≠ .der y.1 y.2 := fun _ _ z e => by
  subst e; exact z.elim (kind_plain hk).1 (kind_plain hk).2.1
theorem new_key (H : Inv s g) {y : Ent K} (h : y ∉ g.hid) : ∀ a ∈ s.names, isKey a → a ≠ .der y.1 y.2 := fun _ ha z e => by
  subst e
  rcases H.wf _ ha with w | w | w | w
  · exact key_not_tree z w
  · exact h w.2.2
  · exact h w.2.2
  · exact key_not_vtag z w.2.1
theorem hidB_new (H : Inv s g) {y : Ent K} (h : y ∉ g.hid) : hidB s G y = G (y.1, some y.2) := by
  unfold hidB; split
  · rename_i z
    have n : KN.der y.1 y.2 ∉ s.names := fun m => new_key H h _ m z rfl
    have o : look s.opened (.der y.1 y.2) = none := look_none fun v m => n (H.opened _ v (look_nodup H.onodup m)).1
    have l : look s.link (.der y.1 y.2) = none := look_none fun v m => n (H.link _ m).1
    rw [sval_key id, o, l]; exact set64_self _
  · rfl
theorem ent_privs {x y : Ent K} (h : x ≠ y) (b : Big) : ent { s with priv := (y, b) :: s.priv } g G x = ent s g G x := by
  have kp : Keep s g { s with priv := s.priv } g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e : ∀ n c, strm { s with priv := (y, b) :: s.priv } g G n c = strm s g G n c := fun n c => by
    cases n <;> rfl
  unfold ent; rw [e]; show (look ((y, b) :: s.priv) x).or _ = _; rw [look_ne (Ne.symm h)]; rfl
def Gh.addH (g : Gh K) (x : Ent K) : Gh K := { g with hid := x :: g.hid, sl := (x.1, some x.2) :: g.sl }
theorem ent_addH {x y : Ent K} (h : x ≠ y) : ent s (g.addH y) G x = ent s g G x := by
  have e : x ∈ (g.addH y).hid ↔ x ∈ g.hid := by simp [Gh.addH, h]
  have e1 : strm s (g.addH y) G x.1 x.2 = strm s g G x.1 x.2 := by obtain ⟨n, c⟩ := x; cases n <;> rfl
  unfold ent; rw [e1]
  by_cases c : x ∈ g.hid
  · rw [if_pos c, if_pos (e.2 c)]
  · rw [if_neg c, if_neg fun z => c (e.1 z)]
theorem agree_of {y : Ent K} (cd : g'.cd = g.cd) (base : ∀ n, G' (n, none) = G (n, none))
    (key : ∀ n ∈ s.names, isKey n → sval s' G' n = sval s G n) (h1 : ∀ x, x ≠ y → ent s' g' G' x = ent s g G x)
    (h2 : Read s g y → ent s' g' G' y = ent s g G y) : Agree s g G s' g' G' :=
  have h : ∀ x, Read s g x → ent s' g' G' x = ent s g G x := fun x r => by
    by_cases e : x = y
    · subst e; exact h2 r
    · exact h1 x e
  ⟨cd, fun n _ _ => base n, key, fun x a _ => h x (.inl a), fun x _ _ r => h x r⟩
theorem Ext.addH (H : Inv s g) {x : Ent K} (hn : x.1 ∈ s.names)
    (hk : (isBase x.1 ∧ pairCall x.2) ∨ (isPair x.1 ∧ ckls x.2 = some .pair) ∨ (isTree x.1 ∧ seedCall x.2)) : Ext s g s (g.addH x) 0 :=
  ⟨H.grow rfl rfl rfl rfl rfl rfl rfl (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ h => h)
      (fun y hy => (List.mem_cons.1 hy).elim (fun e => .inr (by subst e; exact ⟨hn, List.mem_cons_self, hk⟩)) .inl) fun _ h => .inl h,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨G, fun _ _ => rfl⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem Ext.addP (H : Inv s g) {x : Ent K} (hn : x.1 ∈ s.names) (hk : x.2.kind ≠ none) (hv : ¬ isVk x.1)
    (ht : vtagCall x.2 → .der x.1 x.2 ∉ s.names) (hp : look s.priv x = none) (b : Big) : Ext s g { s with priv := (x, b) :: s.priv } g 0 :=
  ⟨H.grow rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (look_grow hp b) (fun _ h => .inl h) fun y hy => by
      by_cases e : x = y
      · exact .inr (e ▸ ⟨hn, hk, hv, ht⟩)
      · exact .inl (by rwa [show look _ y = look s.priv y from look_ne e _ _] at hy),
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, look_grow hp b, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨G, fun n _ => sval_congr rfl rfl G n⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem Still.addP {x : Ent K} (nt : ¬ vtagCall x.2) (b : Big) : Still s { s with priv := (x, b) :: s.priv } :=
  ⟨fun _ _ h => look_ne (fun e => nt (by rw [e]; exact h)) _ _, fun _ _ => rfl, rfl⟩

theorem rel_key (A : Agree s g G s' g' G') (H : Inv s g) (hg : Good s g G) {r r' : RS K} (hr : Rel s g k G r) {n : KN K}
    (hn : n ∈ s.names) (hs : Sec s n) {c : KCall K} (ow : Owns s n c) {b : Big} (e1 : s'.names = s.names) (e2 : s'.made = s.made)
    (e3 : s'.encs = s.encs) (e4 : s'.τ = s.τ) (e5 : s'.ro = s.ro) (e6 : s'.decd = s.decd) (e7 : s'.opened = s.opened)
    (he1 : ent s' g' G' (n, c) = some b) (he2 : ∀ x, x ≠ (n, c) → ent s' g' G' x = ent s g G x)
    (l1 : look r'.1.ro (.key (val s g G n) c) = some b) (l2 : ∀ x, x ≠ .key (val s g G n) c → look r'.1.ro x = look r.1.ro x)
    (e : r' = setRo r r'.1.ro) : Rel s' g' k G' r' := by
  have sec : ∀ n, Sec s' n ↔ Sec s n := fun n => by unfold Sec; rw [e7]
  refine A.rel H e1 e2 e3 hr (by rw [e, e4]; exact hr.τ) (fun c0 => ?_) (fun m h a c0 o => ?_) (fun v c0 h => ?_)
    (by rw [e]; rfl) (fun x => ?_) (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e, e6]; exact hr.decd) (by rw [e]; rfl)
  · rw [l2 _ (fun z => by cases z), e5, hr.pub c0]
  · by_cases z : (m, c0) = (n, c)
    · cases z; rw [l1, he1]
    · rw [he2 _ z, l2, hr.sec m h ((sec m).1 a) c0 o]
      intro y
      obtain ⟨a1, a2⟩ := Call.key.inj y
      exact z (Prod.ext (hg.inj' H h hn ((sec m).1 a) hs o (a2 ▸ ow) a1) a2)
  · rw [l2, e5, hr.out v c0 fun m hm a => h m hm ((sec m).2 a)]
    intro y
    obtain ⟨a1, a2⟩ := Call.key.inj y
    exact h n hn ((sec n).2 hs) (a2 ▸ ow) a1.symm
  · have : look r'.1.priv x = look r.1.priv x := by rw [e]; rfl
    rw [this, hr.priv]
    by_cases t : isTree x.1
    · rw [if_pos t, if_pos t, he2 x fun z => hs.2.1 (by rw [z] at t; exact t)]
    · rw [if_neg t, if_neg t]

def Probe (s : ISt K) (g : Gh K) (c : Call K) (G : Gv K) : Prop :=
  ∃ v c₀, c = .key v c₀ ∧ ∃ n ∈ s.names, Hid s n ∧ Owns s n c₀ ∧ val s g G n = v
theorem probe_le (H : Inv s g) (hc : Calm s) (c : Call K) : P (slots g.sl) (Probe s g c) ≤ w256 + s.names.length * w384 := by
  have z1 := w256_nn; have z2 := cast_nn s.names.length w384_nn
  cases c with
  | pub c => rw [P_false _ fun _ ⟨_, _, e, _⟩ => by cases e]; exact Rat.add_nonneg z1 z2
  | key v c =>
    have h2 : P (slots g.sl) (fun G => ∃ e ∈ s.made, ctOf c = some e.2.1 ∧ val s g G e.2.2 = v) ≤ w256 := by
      by_cases a : ∃ e ∈ s.made, ctOf c = some e.2.1
      · obtain ⟨e, he, a⟩ := a
        have m := H.made e he
        have := val_point H (H.wf _ m.1) (Hid.live H hc m.1 ⟨sec_base m.2, H.closed (.inl m.2)⟩) v
        rw [if_pos m.2] at this
        exact Rat.le_trans (P_mono _ fun _ ⟨x, hx, b, z⟩ => by
          rwa [H.uniq x hx e he (Option.some.inj (b.symm.trans a))] at z) this
      · rw [P_false _ fun _ ⟨x, hx, b, _⟩ => a ⟨x, hx, b⟩]; exact z1
    have h3 := P_exists (slots g.sl) s.names (fun n G => ¬ isBase n ∧ Hid s n ∧ val s g G n = v) (w := w384) fun n hn => by
      by_cases a : ¬ isBase n ∧ Hid s n
      · have := val_point H (H.wf _ hn) (Hid.live H hc hn a.2) v
        rw [if_neg a.1] at this
        exact Rat.le_trans (P_mono _ fun _ h => h.2.2) this
      · rw [P_false _ fun _ h => a ⟨h.1, h.2.1⟩]; exact w384_nn
    have h4 := P_mono (slots g.sl) (p := Probe s g (.key v c))
      (q := fun G => (∃ e ∈ s.made, ctOf c = some e.2.1 ∧ val s g G e.2.2 = v) ∨
        ∃ n ∈ s.names, ¬ isBase n ∧ Hid s n ∧ val s g G n = v) fun G ⟨_, _, q, n, hn, a, o, e⟩ => by
        cases q
        by_cases z : isBase n
        · cases n <;> first | exact z.elim | skip
          obtain ⟨x, hx, y1, y2⟩ := o
          exact .inl ⟨x, hx, y2, y1 ▸ e⟩
        · exact .inr ⟨n, hn, z, a, e⟩
    exact Rat.le_trans h4 (Rat.le_trans (P_or _ _ _) (Rat.le_trans (Rat.add_le_add_right.2 h2) (Rat.add_le_add_left.2 h3)))
theorem Rel.free (H : Inv s g) {r : RS K} (hr : Rel s g k G r) {c : Call K} (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none)
    (hb : ¬ Probe s g c G) : look r.1.ro c = look s.ro c := by
  cases c with
  | pub c => exact hr.pub c
  | key v c => exact hr.out v c fun n hn a o e => hb ⟨v, c, rfl, n, hn, owner_none_hid H (ho v c rfl) a o e, o, e⟩
theorem Ext.addR (H : Inv s g) {c : Call K} (h0 : look s.ro c = none) (b : Big) (sn : List Y) (hs : sn.length ≤ s.seen.length + 1) :
    Ext s g { s with ro := (c, b) :: s.ro, seen := sn } g 1 :=
  ⟨H.grow rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => .inl h) fun _ h => .inl h,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, look_grow h0 b, fun _ _ h => h,
    fun G => ⟨G, fun n _ => sval_congr rfl rfl G n⟩, by show s.ro.length + 1 + s.opened.length ≤ _ + s.opened.length + 1; omega, hs⟩
theorem rel_add (H : Inv s g) {r : RS K} (hg : Good s g G) (hr : Rel s g k G r) {c : Call K}
    (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none) (hb : ¬ Probe s g c G) (b : Big) :
    Good { s with ro := (c, b) :: s.ro } g G ∧ Rel { s with ro := (c, b) :: s.ro } g k G (setRo r ((c, b) :: r.1.ro)) := by
  have kp : Keep s g { s with ro := (c, b) :: s.ro } g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have A := kp.agree G
  have ne : ∀ n ∈ s.names, Sec s n → ∀ c₀, Owns s n c₀ → c ≠ .key (val s g G n) c₀ := fun n hn a c₀ o e =>
    hb ⟨_, _, e, n, hn, owner_none_hid H (ho _ _ e) a o rfl, o, rfl⟩
  have both : ∀ x, look r.1.ro x = look s.ro x → look ((c, b) :: r.1.ro) x = look ((c, b) :: s.ro) x := fun x e => by
    rw [look_cons, look_cons, e]
  refine ⟨A.good H rfl rfl hg (fun n hn a c₀ o => ?_) (A.pend_same H hg rfl), A.rel H rfl rfl rfl hr hr.τ (fun c₀ => both _ (hr.pub c₀))
    (fun n hn a c₀ o => ?_) (fun v c₀ h => both _ (hr.out v c₀ h)) rfl (by rw [kp.ent]; exact hr.priv) rfl rfl hr.decd rfl⟩
  · exact (look_ne (ne n hn a.1 c₀ o) _ _).trans (hg.ks n hn a c₀ o)
  · rw [kp.ent]; exact (look_ne (ne n hn a c₀ o) _ _).trans (hr.sec n hn a c₀ o)
theorem U_read (H : Inv s g) (hc : Calm s) {c : Call K} (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none) (h0 : look s.ro c = none)
    {c' : RS K → Call K} (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = c) {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    U s g k (acc c' F) ≤ (unifT Big).E (fun b => U { s with ro := (c, b) :: s.ro } g k (F b)) + (w256 + s.names.length * w384) := by
  have nn : ∀ G, 0 ≤ (unifT Big).E fun b => Vg { s with ro := (c, b) :: s.ro } g k G (F b) := fun G =>
    E_nonneg _ fun b => Vg_nonneg (hF b).nn
  have h1 := U_le (s := s) (g := g) (k := k) (F := acc c' F)
    (X := fun G => (unifT Big).E (fun b => Vg { s with ro := (c, b) :: s.ro } g k G (F b)) + I (Probe s g c G))
    (fun G => Rat.add_nonneg (nn G) (I_nonneg _)) fun G hg r hr => by
      by_cases hb : Probe s g c G
      · have a : acc c' F r ≤ 1 := E_test_le_one _ fun x => ⟨(hF _).nn _, (hF _).le _⟩
        have := nn G
        rw [I_pos hb]; grind
      · rw [I_neg hb, Rat.add_zero, acc_none (by rw [hc' G hg r hr, hr.free H ho hb, h0]), hc' G hg r hr]
        exact E_mono _ fun b => let x := rel_add H hg hr ho hb b; Vg_ge (hF b) x.1 x.2
  rw [E_add, E_comm] at h1
  exact Rat.le_trans h1 (Rat.add_le_add_left.2 (probe_le H hc c))

def seenCall : Call K → Prop | .pub _ => True | .key _ c => rcptCall c
theorem call_owner {α : Type} {v : Bytes} {c : KCall K} {n : KN K} (h : s.owner v c = some n) (f : ISt K → Big → KP K α) :
    s.call (.key v c) f = s.under n c f := by
  unfold ISt.call; simp only [h, Option.map_some]
theorem call_some {α : Type} {c : Call K} {b : Big} (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none) (h : look s.ro c = some b)
    (f : ISt K → Big → KP K α) : s.call c f = f s b := by
  unfold ISt.call
  cases c with
  | pub c => simp only [h]
  | key v c => simp only [ho v c rfl, h, Option.map_none]
theorem call_seen {α : Type} {c : Call K} (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none) (h : look s.ro c = none) (hc : seenCall c)
    (f : ISt K → Big → KP K α) : s.call c f = .coin (unifT Big) fun b =>
      if b.y ∈ s.seen then Prog.fail else f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b := by
  unfold ISt.call
  cases c with
  | pub c => simp only [h]
  | key v c => cases c <;> first | exact hc.elim | simp only [ho v _ rfl, h, Option.map_none]
theorem call_plain {α : Type} {c : Call K} (ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none) (h : look s.ro c = none)
    (hc : ¬ seenCall c) (f : ISt K → Big → KP K α) : s.call c f = .coin (unifT Big) fun b => f { s with ro := (c, b) :: s.ro } b := by
  unfold ISt.call
  cases c with
  | pub c => exact (hc trivial).elim
  | key v c => cases c <;> first | exact (hc trivial).elim | simp only [ho v _ rfl, h, Option.map_none]
theorem IV_under {α : Type} (n : KN K) (c : KCall K) (f : ISt K → Big → KP K α) (Ψ) : IV nk cm (s.under n c f) k Ψ =
    (lazy (univ Big) s.priv (n, c)).E fun r => IV nk cm (f { s with priv := r.2 } r.1) k Ψ := IV_coin ..

end E2E.SB
