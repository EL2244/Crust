import Model.SB.AccA
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

theorem Inv.seen (H : Inv s g) (l : List Y) : Inv { s with seen := l } g :=
  H.grow rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => .inl h) fun _ h => .inl h
theorem U_seen {F : RS K → Rat} (hF : Fn F) (l : List Y) : U s g k F ≤ U { s with seen := l } g k F :=
  U_le (fun _ => Vg_nonneg hF.nn) fun _ hg _ hr =>
    let x := Keep.both (s := s) (g := g) (s' := { s with seen := l }) (g' := g) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hg hr
    Vg_ge hF x.1 x.2
theorem P_seen (l : List Y) : P (unifT Big) (fun b => b.y ∈ l) ≤ l.length * w512 :=
  Rat.le_trans (le_of_eq' (E_y fun y => I (y ∈ l))) (P_mem_y l)
def plainCall (c : KCall K) : Prop := c.kind ≠ some .seed ∧ c.kind ≠ some .run ∧ c.kind ≠ some .tag
theorem owner_plain {c : KCall K} (h : plainCall c) (v : Bytes) : s.owner v c = none := by
  refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun e _ z => ?_)
  have z := of_decide_eq_true z
  obtain ⟨_, _, _, _, q⟩ := opens_cases z.2.1
  rw [z.2.2] at q; exact q.elim h.1 fun q => q.elim h.2.1 h.2.2
theorem Rel.at {G : Gv K} {r : RS K} (h : Rel s g k G r) {a : Nat} (ha : a < s.names.length) (hs : Sec s (s.name a)) (c : KCall K)
    (ow : Owns s (s.name a) c) : look r.1.ro (.key (jval r.1 a) c) = ent s g G (s.name a, c) := by
  rw [h.val_at hs.2.1]; exact h.sec _ (name_mem ha) hs c ow
theorem Rel.rd {G : Gv K} {r : RS K} (h : Rel s g k G r) {a : Nat} (ha : a < s.names.length) (hs : Sec s (s.name a))
    (c : KCall K) (ow : Owns s (s.name a) c) {b : Big} (hx : ent s g G (s.name a, c) = some b) : rd r a c = b := by
  unfold SB.rd; rw [h.at ha hs c ow, hx]; rfl
theorem Rel.known {G : Gv K} {r : RS K} (hr : Rel s g k G r) (H : Inv s g) (hg : Good s g G) {v : Bytes} {cc : KCall K} {b : Big}
    (hp : plainCall cc) (e : look s.ro (.key v cc) = some b) : look r.1.ro (.key v cc) = some b := by
  rw [hr.out v cc fun n hn hs ow z => hg.miss hn (owner_none_hid H (owner_plain hp v) hs ow z) ow (by rw [e]; exact Option.some_ne_none _) z,
    e]
theorem U_under (H : Inv s g) {α : Type} {n : KN K} (hn : n ∈ s.names) (hs : Sec s n) (hv : ¬ isVk n) {c : KCall K} (ow : Owns s n c)
    (hk : c.kind ≠ none) (nt : ¬ vtagCall c) {c' : RS K → Call K}
    (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = .key (val s g G n) c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) (f : ISt K → Big → KP K α) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat}
    (hB : 0 ≤ B) (IH : ∀ s' b, Ext s g s' g 0 → Still s s' → U s' g k (F b) ≤ IV nk cm (f s' b) k Ψ + B) :
    U s g k (acc c' F) ≤ IV nk cm (s.under n c f) k Ψ + B := by
  have _ := hΨ
  rw [IV_under]
  cases hp : look s.priv (n, c) with
  | some b =>
    rw [E_lazy_some hp]
    exact Rat.le_trans (U_mono fun G hg r hr => le_of_eq' (acc_some (by rw [hc' G hg r hr, hr.sec n hn hs c ow, ent_priv hp])))
      (IH s b (Ext.rfl' H 0) (.rfl' s))
  | none =>
    rw [E_lazy_none hp, ← unifT_eq]
    refine Rat.le_trans ?_ (E_le_add _ hB fun b _ =>
      IH _ b (Ext.addP H (x := (n, c)) hn hk hv (fun z => (nt z).elim) hp b) (Still.addP (x := (n, c)) nt b))
    have he1 : ∀ b G, ent { s with priv := ((n, c), b) :: s.priv } g G (n, c) = some b := fun b G => ent_priv (look_self _ _ _)
    by_cases hx : (n, c) ∈ g.hid
    · refine U_resample (H.hid _ hx).2.1 (fun b => { s with priv := ((n, c), b) :: s.priv }) (fun _ => g) (fun _ => rfl) hF
        fun b G G' e1 e2 hg r hr => ?_
      have e3 : ∀ τ, τ ≠ (n, some c) → G τ = G' τ := fun τ h => (e2 τ h).symm
      have h0 : ent s g G' (n, c) = some b := by
        rw [ent_live hp hv hx, hidB_plain (kind_plain hk).1 (kind_plain hk).2.1]; exact congrArg some e1
      have he2 : ∀ x, x ≠ (n, c) → ent { s with priv := ((n, c), b) :: s.priv } g G x = ent s g G' x := fun x h =>
        (ent_privs h b).trans (ent_off H (y := (n, c)) e3 (off_kind hk) h)
      have A : Agree s g G' { s with priv := ((n, c), b) :: s.priv } g G := agree_of rfl (fun m => e3 _ (none_ne m (n, c)))
        (fun m hm z => (sval_congr rfl rfl G m).trans (sval_off H (y := (n, c)) e3 (off_kind hk) z (off_kind hk m hm z))) he2
        fun _ => (he1 b G).trans h0.symm
      have l1 : look r.1.ro (.key (val s g G' n) c) = some b := (hr.sec n hn hs c ow).trans h0
      exact ⟨A.good0 H rfl rfl hg rfl rfl fun _ h => h, r,
        rel_key A H hg hr hn hs ow rfl rfl rfl rfl rfl rfl rfl (he1 b G) he2 l1 (fun _ _ => rfl) rfl,
        le_of_eq' (acc_some (by rw [hc' G' hg r hr]; exact l1))⟩
    · refine U_bind (unifT Big) (fun b => { s with priv := ((n, c), b) :: s.priv }) (fun _ => g) (fun _ => rfl) (fun _ => k) F hF
        fun G hg r hr => ⟨fun b => setRo r ((.key (val s g G n) c, b) :: r.1.ro), le_of_eq' ?_, fun b _ => ?_⟩
      · rw [acc_none (by rw [hc' G hg r hr, hr.sec n hn hs c ow, ent_none hp hv hx]), hc' G hg r hr]
      · have A : Agree s g G { s with priv := ((n, c), b) :: s.priv } g G := agree_of rfl (fun _ => rfl)
          (fun m _ _ => sval_congr rfl rfl G m) (fun x h => ent_privs h b) fun z => (z.elim hx fun z => z hp).elim
        exact ⟨A.good0 H rfl rfl hg rfl rfl fun _ h => h, rel_key A H hg hr hn hs ow rfl rfl rfl rfl rfl rfl rfl (he1 b G)
          (fun x h => ent_privs h b) (look_self _ _ _) (fun x h => look_ne (Ne.symm h) _ _) rfl⟩
theorem acc_ar1 {u0 u1 z B a p q : Rat} (h1 : u0 ≤ u1 + a) (h4 : u1 ≤ z + B + p) (h5 : p ≤ q) : u0 ≤ z + B + (a + q) := by grind
theorem acc_ar2 {u0 u1 z B a q : Rat} (h1 : u0 ≤ u1 + a) (h4 : u1 ≤ z + B) (hq : 0 ≤ q) : u0 ≤ z + B + (a + q) := by grind
theorem acc_ar3 {u0 z B a : Rat} (h1 : u0 ≤ z + B) (hq : 0 ≤ a) : u0 ≤ z + B + a := by grind
def cCall (s : ISt K) : Rat := w256 + s.names.length * w384 + s.seen.length * w512
theorem U_call (H : Inv s g) (hc : Calm s) {α : Type} (c : Call K) {c' : RS K → Call K}
    (hr : ∀ r r', Same r r' → c' r = c' r') (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) (f : ISt K → Big → KP K α) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat}
    (hB : 0 ≤ B) (IH : ∀ s' b, Ext s g s' g 1 → Still s s' → ((∀ v c₀, c = .key v c₀ → plainCall c₀) → look s'.ro c = some b) →
      U s' g k (F b) ≤ IV nk cm (f s' b) k Ψ + B) :
    U s g k (acc c' F) ≤ IV nk cm (s.call c f) k Ψ + B + cCall s := by
  have _ := hr
  have z4 := cast_nn s.seen.length w512_nn
  have z5 : 0 ≤ cCall s := Rat.add_nonneg (Rat.add_nonneg w256_nn (cast_nn _ w384_nn)) z4
  by_cases ho : ∀ v c₀, c = .key v c₀ → s.owner v c₀ = none
  · cases h0 : look s.ro c with
    | some b =>
      have h2 : U s g k (acc c' F) ≤ U s g k (F b) := U_mono fun G hg r x => le_of_eq' (acc_some (by
        rw [hc' G hg r x, x.free H ho, h0]
        rintro ⟨v, c₀, rfl, n, hn, a, o, e⟩
        exact hg.miss hn a o (by rw [h0]; exact Option.some_ne_none _) e))
      rw [call_some ho h0]
      exact acc_ar3 (Rat.le_trans h2 (IH s b (Ext.rfl' H 1) (.rfl' s) fun _ => h0)) z5
    | none =>
      have h1 := U_read (k := k) H hc ho h0 hc' hF
      by_cases sc : seenCall c
      · have h4 := abort_le (unifT Big) (fun b => b.y ∈ s.seen) (A := fun b => U { s with ro := (c, b) :: s.ro } g k (F b))
          (Z := fun b => IV nk cm (f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b) k Ψ) hB (fun b => U_le_one (hF b))
          fun b _ => Rat.le_trans (U_seen (hF b) (b.y :: s.seen))
            (IH _ b (Ext.addR H h0 b _ (Nat.le_refl _)) ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩ fun _ => look_self _ _ _)
        rw [call_seen ho h0 sc, IV_coin, E_congr (unifT Big) (g := fun b => if b.y ∈ s.seen then 0 else
          IV nk cm (f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b) k Ψ) fun b => by
            split
            · exact IV_fail ..
            · rfl]
        exact acc_ar1 h1 h4 (P_seen s.seen)
      · have h4 := E_le_add (unifT Big) (A := fun b => U { s with ro := (c, b) :: s.ro } g k (F b))
          (Z := fun b => IV nk cm (f { s with ro := (c, b) :: s.ro } b) k Ψ) hB fun b _ =>
          IH _ b (Ext.addR H h0 b s.seen (Nat.le_succ _)) ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩ fun _ => look_self _ _ _
        rw [call_plain ho h0 sc, IV_coin]
        exact acc_ar2 h1 h4 z4
  · obtain ⟨v, c₀, n, rfl, e⟩ : ∃ v c₀ n, c = .key v c₀ ∧ s.owner v c₀ = some n := Classical.byContradiction fun z =>
      ho fun v c₀ q => Classical.byContradiction fun y => by
        obtain ⟨n, w⟩ := Option.ne_none_iff_exists'.1 y; exact z ⟨v, c₀, n, q, w⟩
    obtain ⟨a1, a2, a3, a4⟩ := owner_some H e
    obtain ⟨a, c₁, rfl, b1, b2⟩ := opens_cases a3
    have hs : Sec s (.der a c₁) := b1.elim sec_key sec_tag
    have hk : c₀.kind ≠ none := a4 ▸ a3
    have nt : ¬ vtagCall c₀ := fun t => by
      rw [a4] at b2; cases c₀ <;> first | exact t | (rcases b2 with z | z | z <;> cases z)
    rw [call_owner e]
    refine acc_ar3 (U_under H a1 hs id ⟨a3, a4.trans (ckls_kind (.inl hk)).symm⟩ hk nt (fun G hg r x => ?_) hF f Ψ hΨ hB
      fun s' b x st => IH s' b (x.weak (Nat.zero_le _)) st fun p => ?_) z5
    · rw [hc' G hg r x, H.val_bytes (n := .der a c₁) a2]
    · rw [owner_plain (p v c₀ rfl)] at e; cases e
theorem U_hidden (H : Inv s g) {a : Nat} (ha : a < s.names.length) (c : KCall K)
    (ow : Owns s (s.name a) c) (hp : look s.priv (s.name a, c) = none)
    (hk : (isBase (s.name a) ∧ pairCall c) ∨ isPair (s.name a)) {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    ∃ g', Ext s g s g' 0 ∧ (s.name a, c) ∈ g'.hid ∧
      U s g k (acc (fun r => .key (jval r.1 a) c) F) ≤ U s g' k (fun r => F (rd r a c) r) := by
  have hs : Sec s (s.name a) := hk.elim (fun q => sec_base q.1) sec_pair
  have hv : ¬ isVk (s.name a) := hk.elim (fun q => base_not_vk q.1) pair_not_vk
  by_cases hx : (s.name a, c) ∈ g.hid
  · refine ⟨g, Ext.rfl' H 0, hx, U_mono fun G _ r hr => ?_⟩
    obtain ⟨b, e⟩ := ent_some (s := s) (G := G) hx
    rw [acc_some ((hr.at ha hs c ow).trans e), hr.rd ha hs c ow e]; exact Rat.le_refl
  · have X := Ext.addH H (x := (s.name a, c)) (name_mem ha) (hk.imp id fun p => .inl ⟨p, (owns_pair p).1 ow⟩)
    have h1 := U_new (s := s) (g := g) (k := k) (s' := s) (g' := g.addH (s.name a, c)) (k' := k) (s.name a, some c) rfl
      (F₀ := fun b r => F b (setRo r ((.key (jval r.1 a) c, b) :: r.1.ro))) (fun _ _ => (hF _).le _) (Fn.rd hF a c)
      (W := acc (fun r => .key (jval r.1 a) c) F) (fun _ => False)
      (fun G _ r hr => le_of_eq' (acc_none ((hr.at ha hs c ow).trans (ent_none hp hv hx)))) fun G hg r hr G' e _ => by
        have he2 : ∀ x, x ≠ (s.name a, c) → ent s (g.addH (s.name a, c)) G' x = ent s g G x := fun x h =>
          (ent_addH h).trans (ent_off H (y := (s.name a, c)) e (new_key H hx) h)
        have he1 : ent s (g.addH (s.name a, c)) G' (s.name a, c) = some (G' (s.name a, some c)) := by
          rw [ent_live (g := g.addH (s.name a, c)) hp hv List.mem_cons_self, hidB_new H hx]
        have A : Agree s g G s (g.addH (s.name a, c)) G' := agree_of rfl (fun n => e _ (none_ne n (s.name a, c)))
          (fun m hm z => sval_off H (y := (s.name a, c)) e (new_key H hx) z (new_key H hx m hm z)) he2
          fun z => (z.elim hx fun z => z hp).elim
        have R : Rel s (g.addH (s.name a, c)) k G' (setRo r ((.key (jval r.1 a) c, G' (s.name a, some c)) :: r.1.ro)) :=
          rel_key A H hg hr (name_mem ha) hs ow rfl rfl rfl rfl rfl rfl rfl he1 he2
            (by rw [← hr.val_at hs.2.1]; exact look_self _ _ _) (fun x h => look_ne (by rw [hr.val_at hs.2.1]; exact Ne.symm h) _ _) rfl
        refine ⟨A.good0 H rfl rfl hg rfl rfl fun _ h => h, _, R, ?_⟩
        show F _ _ ≤ F _ _
        rw [R.rd ha hs c ow he1]; exact Rat.le_refl
    rw [P_false _ fun _ z => z, Rat.add_zero] at h1
    exact ⟨_, X, List.mem_cons_self, h1⟩
theorem U_known {a : Nat} (ha : a < s.names.length) (hs : Sec s (s.name a)) {c : KCall K} {b : Big}
    (ow : Owns s (s.name a) c) (hp : look s.priv (s.name a, c) = some b) {F : Big → RS K → Rat} :
    U s g k (acc (fun r => .key (jval r.1 a) c) F) ≤ U s g k (F b) :=
  U_mono fun _ _ _ hr => le_of_eq' (acc_some ((hr.at ha hs c ow).trans (ent_priv hp)))
theorem Inv.tree (H : Inv s g) {n : KN K} (hn : n ∈ s.names) (ht : isTree n) {c : KCall K} (hk : c.kind ≠ none) (nt : ¬ vtagCall c)
    (hp : look s.priv (n, c) = none) (b : Big) : Inv { s with priv := ((n, c), b) :: s.priv } g :=
  (Ext.addP H (x := (n, c)) hn hk (tree_not_vk ht) (fun z => (nt z).elim) hp b).inv
theorem U_tree (H : Inv s g) {n : KN K} (ht : isTree n) {c : KCall K} (hk : c.kind ≠ none) (nt : ¬ vtagCall c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    U s g k (fun r => (lazy (univ Big) r.1.priv (n, c)).E fun x => F x.1 ({ r.1 with priv := x.2 }, r.2)) ≤
      (lazy (univ Big) s.priv (n, c)).E fun x => U { s with priv := x.2 } g k (F x.1) := by
  have _ := nt
  have hx : (n, c) ∉ g.hid := fun z => by
    rcases (H.hid _ z).2.2 with q | q | q
    · exact base_not_tree q.1 ht
    · exact pair_not_tree q.1 ht
    · exact (kind_plain hk).2.1 q.2
  cases h0 : look s.priv (n, c) with
  | some b =>
    rw [E_lazy_some h0]
    exact U_mono fun G _ r hr => le_of_eq' (by rw [E_lazy_some (by rw [hr.priv, if_pos ht]; exact ent_priv h0)])
  | none =>
    rw [E_lazy_none h0, ← unifT_eq]
    refine U_bind (unifT Big) (fun b => { s with priv := ((n, c), b) :: s.priv }) (fun _ => g) (fun _ => rfl) (fun _ => k) F hF
      fun G hg r hr => ⟨fun b => ({ r.1 with priv := ((n, c), b) :: r.1.priv }, r.2),
        le_of_eq' (by rw [E_lazy_none (by rw [hr.priv, if_pos ht]; exact ent_none h0 (tree_not_vk ht) hx), ← unifT_eq]), fun b _ => ?_⟩
    have A : Agree s g G { s with priv := ((n, c), b) :: s.priv } g G := agree_of rfl (fun _ => rfl)
      (fun m _ _ => sval_congr rfl rfl G m) (fun x h => ent_privs h b) fun z => (z.elim hx fun z => z h0).elim
    refine ⟨A.good0 H rfl rfl hg rfl rfl fun _ h => h, A.rel H rfl rfl rfl hr hr.τ hr.pub (fun m h a c0 o => ?_) hr.out rfl
      (fun x => ?_) rfl rfl hr.decd rfl⟩
    · rw [ent_privs (fun e => a.2.1 (by rw [(Prod.mk.inj e).1]; exact ht))]; exact hr.sec m h a c0 o
    · show look (_ :: r.1.priv) x = _
      by_cases e : (n, c) = x
      · subst e; rw [look_self, if_pos ht, ent_priv (look_self _ _ _)]
      · rw [look_ne e, hr.priv, ent_privs (Ne.symm e)]
theorem U_seed (H : Inv s g) {n : KN K} (hn : n ∈ s.names) (ht : isTree n) {c : KCall K} (hk : seedCall c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    ∃ g', Ext s g s g' 0 ∧ (n, c) ∈ g'.hid ∧
      U s g k (fun r => (lazy (univ Big) r.1.priv (n, c)).E fun x => F x.1 ({ r.1 with priv := x.2 }, r.2)) ≤
        U s g' k fun r => F ((look r.1.priv (n, c)).getD Classical.ofNonempty) r := by
  have hp : look s.priv (n, c) = none := priv_none H n (by cases c <;> first | exact hk.elim | rfl)
  have hv := tree_not_vk ht
  by_cases hx : (n, c) ∈ g.hid
  · refine ⟨g, Ext.rfl' H 0, hx, U_mono fun G _ r hr => ?_⟩
    obtain ⟨b, e⟩ := ent_some (s := s) (G := G) hx
    have l : look r.1.priv (n, c) = some b := by rw [hr.priv, if_pos ht, e]
    rw [E_lazy_some l, l]; exact Rat.le_refl
  · have hF' : Fn fun r : RS K => F ((look r.1.priv (n, c)).getD Classical.ofNonempty) r :=
      ⟨fun r r' h => by show F _ _ = F _ _; rw [h.priv]; exact (hF _).resp _ _ h, fun _ => (hF _).nn _, fun _ => (hF _).le _⟩
    have h1 := U_new (s := s) (g := g) (k := k) (s' := s) (g' := g.addH (n, c)) (k' := k) (n, some c) rfl
      (F₀ := fun b r => F b ({ r.1 with priv := ((n, c), b) :: r.1.priv }, r.2)) (fun _ _ => (hF _).le _) hF'
      (W := fun r => (lazy (univ Big) r.1.priv (n, c)).E fun x => F x.1 ({ r.1 with priv := x.2 }, r.2)) (fun _ => False)
      (fun G _ r hr => le_of_eq' (by rw [E_lazy_none (by rw [hr.priv, if_pos ht]; exact ent_none hp hv hx), ← unifT_eq]))
      fun G hg r hr G' e _ => by
        have he2 : ∀ x, x ≠ (n, c) → ent s (g.addH (n, c)) G' x = ent s g G x := fun x h =>
          (ent_addH h).trans (ent_off H (y := (n, c)) e (new_key H hx) h)
        have he1 : ent s (g.addH (n, c)) G' (n, c) = some (G' (n, some c)) := by
          rw [ent_live (g := g.addH (n, c)) hp hv List.mem_cons_self, hidB_new H hx]
        have A : Agree s g G s (g.addH (n, c)) G' := agree_of rfl (fun m => e _ (none_ne m (n, c)))
          (fun m hm z => sval_off H (y := (n, c)) e (new_key H hx) z (new_key H hx m hm z)) he2
          fun z => (z.elim hx fun z => z hp).elim
        refine ⟨A.good0 H rfl rfl hg rfl rfl fun _ h => h, ({ r.1 with priv := ((n, c), G' (n, some c)) :: r.1.priv }, r.2),
          A.rel H rfl rfl rfl hr hr.τ hr.pub (fun m h a c0 o => ?_) hr.out rfl (fun x => ?_) rfl rfl hr.decd rfl, ?_⟩
        · rw [he2 _ fun z => a.2.1 (by rw [(Prod.mk.inj z).1]; exact ht)]; exact hr.sec m h a c0 o
        · show look (_ :: r.1.priv) x = _
          by_cases z : (n, c) = x
          · subst z; rw [look_self, if_pos ht, he1]
          · rw [look_ne z, hr.priv, he2 x (Ne.symm z)]
        · show F _ _ ≤ F ((look (_ :: r.1.priv) _).getD _) _
          rw [look_self]; exact Rat.le_refl
    rw [P_false _ fun _ z => z, Rat.add_zero] at h1
    exact ⟨_, Ext.addH H (x := (n, c)) hn (.inr (.inr ⟨ht, hk⟩)), List.mem_cons_self, h1⟩
theorem ent_key (H : Inv s g) {n : KN K} {c : KCall K} (hk : isKey (.der n c)) (h : (n, c) ∈ g.hid) (G : Gv K) :
    ∃ b, ent s g G (n, c) = some b ∧ b.take 64 = val s g G (.der n c) := by
  have hp : look s.priv (n, c) = none := priv_none H n (by cases c <;> first | rfl | (rcases hk with z | z <;> exact z.elim))
  refine ⟨_, ent_live hp (hid_not_vk H h) h, ?_⟩
  unfold hidB; rw [if_pos (show runCall c ∨ seedCall c from hk), set64_take _ (H.sval_isB hk), val_key (.inr hk)]
theorem U_miss (H : Inv s g) {a : Nat} (ha : a < s.names.length) (hs : isPair (s.name a)) {c : KCall K} {n : Nat} (hn : 32 ≤ n)
    (hn' : n ≤ 64) (hk : c.kind = some .pair) (hp : look s.priv (s.name a, c) = none) (tag : Bytes) {F : Bool → RS K → Rat}
    (hF : ∀ b, Fn (F b)) :
    ∃ g', Ext s g s g' 0 ∧ U s g k (acc (fun r => .key (jval r.1 a) c) fun x => F (decide (tag = x.take n))) ≤
      U s g' k (F false) + w256 := by
  have _ := hn'
  have k0 : c.kind ≠ none := by rw [hk]; exact Option.some_ne_none _
  have ow : Owns s (s.name a) c := (owns_pair hs).2 ((ckls_kind (.inl k0)).trans hk)
  obtain ⟨g', h1, h2, h3⟩ := U_hidden (k := k) H ha c ow hp (.inr hs) (F := fun x => F (decide (tag = x.take n))) fun b => hF _
  have lv : ∀ G, ent s g' G (s.name a, c) = some (G (s.name a, some c)) := fun G => by
    rw [ent_live hp (pair_not_vk hs) h2, hidB_plain (kind_plain k0).1 (kind_plain k0).2.1]
  have h4 := U_step (s := s) (g := g') (k := k) (s' := s) (g' := g') (k' := k)
    (F := fun r => F (decide (tag = (rd r a c).take n)) r) (hF false) (fun r => (hF _).le r) rfl
    (fun G => tag = (G (s.name a, some c)).take n) fun G hg hb r hr => ⟨hg, r, hr, by
      show F (decide (tag = (rd r a c).take n)) r ≤ F false r
      rw [hr.rd ha (sec_pair hs) c ow (lv G), decide_eq_false hb]; exact Rat.le_refl⟩
  have h5 : P (slots g'.sl) (fun G => tag = (G (s.name a, some c)).take n) ≤ w256 := by
    rw [← w32]
    exact slots_hit' (h1.inv.hid _ h2).2.1 32 (by decide) _ fun G₁ G₂ _ p q => by
      rw [← take_take _ hn, ← take_take (G₂ _) hn, ← p, ← q]
  exact ⟨g', h1, Rat.le_trans h3 (Rat.le_trans h4 (Rat.add_le_add_left.2 h5))⟩
theorem U_sum (H : Inv s g) (hc : Calm s) {a : Nat} (hw : Wait s (s.name a)) (b : Bytes) {F : Bool → RS K → Rat} (hF : ∀ b, Fn (F b)) :
    U s g k (fun r => F (decide (b = jval r.1 a)) r) ≤ U s g k (F false) + w384 := by
  have h4 := U_step (s := s) (g := g) (k := k) (s' := s) (g' := g) (k' := k) (F := fun r => F (decide (b = jval r.1 a)) r) (hF false)
    (fun r => (hF _).le r) rfl (fun G => val s g G (s.name a) = b) fun G hg hb r hr => ⟨hg, r, hr, by
      show F (decide (b = jval r.1 a)) r ≤ F false r
      rw [hr.val_at (vk_not_tree hw.2.1), decide_eq_false fun e => hb e.symm]; exact Rat.le_refl⟩
  have h5 := val_point H (H.wf _ hw.1) (Hid.live H hc hw.1 hw.hid) b
  rw [if_neg (vk_not_base hw.2.1)] at h5
  exact Rat.le_trans h4 (Rat.add_le_add_left.2 h5)

end E2E.SB
