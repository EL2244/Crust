import Model.SB.Den
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat}

macro "ar" : tactic => `(tactic| ((try generalize w256 = w1 at *); (try generalize w384 = w2 at *); (try generalize w512 = w3 at *); grind))
theorem nodup_len {α : Type} {l l' : List α} (h : l.Nodup) (hs : ∀ x ∈ l, x ∈ l') : l.length ≤ l'.length := by
  induction l generalizing l' with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := hs a List.mem_cons_self
    have := ih (l' := l'.erase a) (List.nodup_cons.1 h).2 fun x hx =>
      (List.mem_erase_of_ne fun e : x = a => (List.nodup_cons.1 h).1 (e ▸ hx)).2 (hs x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

variable {h : BH K} {s s' : ISt K} {g g' : Gh K} {k k' : KS K} {c o c' o' N M : Nat} {q : BQ K} {a : BA K}
theorem Inv.op_le (H : Inv s g) : s.opened.length ≤ s.names.length := by
  have := nodup_len H.onodup (l' := s.names) fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (H.opened _ _ (look_nodup H.onodup he)).1
  rwa [List.length_map] at this
structure Bd (s : ISt K) (c o : Nat) : Prop where
  names : s.names.length ≤ o
  ro : s.ro.length ≤ c + s.opened.length
  seen : s.seen.length ≤ c
  oc : o ≤ c
theorem Bd.ext {d : Nat} (b : Bd s c o) (e : Ext s g s' g' d) : Bd s' (c + d) o := by
  have := e.rol; have := e.seen; have := b.names; have := b.ro; have := b.seen; have := b.oc
  exact ⟨by rw [e.names]; omega, by omega, by omega, by omega⟩
theorem Bd.mono (b : Bd s c o) (h1 : c ≤ c') (h2 : o ≤ o') (h3 : o' ≤ c') : Bd s c' o' := by
  have := b.names; have := b.ro; have := b.seen
  exact ⟨by omega, by omega, by omega, h3⟩
def cA (N M : Nat) : Rat := w256 + M * w384 + N * w512
def cB (N : Nat) : Rat := 3 * (N * w384)
theorem cA_nn : 0 ≤ cA N M := by have := w256_nn; have := cast_nn M w384_nn; have := cast_nn N w512_nn; unfold cA; ar
theorem cB_nn : 0 ≤ cB N := by have := cast_nn N w384_nn; unfold cB; ar
theorem nat_mul_w {x y z : Nat} (h : x ≤ y * z) {w : Rat} (hw : 0 ≤ w) : (x : Rat) * w ≤ y * (z * w) := by
  have := cast_le h hw; rwa [Rat.natCast_mul, Rat.mul_assoc] at this
theorem Bd.call (b : Bd s c o) (h1 : c ≤ N) (h2 : o ≤ M) : cCall s ≤ cA N M := by
  have a1 := cast_le (Nat.le_trans b.names h2) w384_nn; have a2 := cast_le (Nat.le_trans b.seen h1) w512_nn
  unfold cCall cA; ar
theorem Bd.push (b : Bd s c o) (H : Inv s g) (h1 : c ≤ N) : ((s.names.length : Rat) + s.ro.length) * w384 ≤ cB N := by
  have := b.names; have := b.ro; have := b.oc; have := H.op_le
  have := nat_mul_w (x := s.names.length + s.ro.length) (y := 3) (z := N) (by omega) w384_nn
  simpa [Rat.natCast_add, cB] using this
theorem w384_le : w384 ≤ w256 := by unfold w384 w256; decide +kernel
theorem w256_cA : w256 ≤ cA N M := by have := cast_nn M w384_nn; have := cast_nn N w512_nn; unfold cA; ar

section arith
variable {a b c' B x y z : Rat}
theorem lemA (h1 : a ≤ b + x) (h2 : b ≤ c' + B) (h3 : x ≤ y) : a ≤ c' + B + y := by grind
theorem lem0 (h1 : a ≤ b) (h2 : b ≤ c' + B) (h3 : 0 ≤ y) : a ≤ c' + B + y := by grind
theorem lemB (h1 : a ≤ b) (h2 : b ≤ c' + B + x) (h3 : x ≤ y) : a ≤ c' + B + y := by grind
theorem lemC (h1 : a ≤ c' + (B + z) + x) (h : z + x ≤ y) : a ≤ c' + B + y := by grind
theorem lemE (h : a ≤ c' + (B + z)) (h3 : z ≤ y) : a ≤ c' + B + y := by grind
theorem add_le' {u v : Rat} (h1 : x ≤ u) (h2 : y ≤ v) : x + y ≤ u + v := by grind
end arith

def Shape : HK → KN K → Prop
  | .out, n => isVal n ∨ isBase n
  | .inn, n => isVal n ∨ isBase n
  | .pair, n => isVal n ∨ isPair n
  | .run, n => (∃ v, n = .val v ∧ IsB 64 v) ∨ isRun n
  | .seed, n => isSeed n
  | .tag, n => isVal n ∨ isTag n
  | .sk, n => isVk n
  | _, n => isTree n
def Car (h : BH K) (x : Nat) (ct : K.CT) : Prop := (∃ q, (q, .ct ct x) ∈ h) ∨ ∃ p, (.dec p ct, .h x) ∈ h
def OwnsCt (s : ISt K) (n : KN K) (ct : K.CT) : Prop := ∀ m, n = .base m → ∃ e ∈ s.made, e.2.2 = n ∧ e.2.1 = ct
theorem car_cons {y : BQ K × BA K} {x : Nat} {ct : K.CT} (H : Car (y :: h) x ct) : Car [y] x ct ∨ Car h x ct := by
  rcases H with ⟨p, a⟩ | ⟨p, a⟩ <;> rcases List.mem_cons.1 a with a | a
  · exact .inl (.inl ⟨p, a ▸ List.mem_cons_self⟩)
  · exact .inr (.inl ⟨p, a⟩)
  · exact .inl (.inr ⟨p, a ▸ List.mem_cons_self⟩)
  · exact .inr (.inr ⟨p, a⟩)
theorem car_one {x : Nat} {ct : K.CT} (H : Car [(q, a)] x ct) : a = .ct ct x ∨ ((∃ p, q = .dec p ct) ∧ a = .h x) := by
  rcases H with ⟨p, z⟩ | ⟨p, z⟩ <;> cases List.mem_singleton.1 z
  · exact .inl rfl
  · exact .inr ⟨⟨p, rfl⟩, rfl⟩
structure Full (cd : Codec) (h : BH K) (s : ISt K) (g : Gh K) (k : KS K) (c o : Nat) : Prop where
  inv : Inv s g
  calm : Calm s
  cd : g.cd = cd
  bd : Bd s c o
  len : (makers h).length = s.names.length
  shape : ∀ a kd, kindAt h a = some kd → Shape kd (s.name a)
  kmade : k.made.map (fun x => (x.1, x.2.1)) = s.made.map fun x => (x.1, x.2.1)
  keys : ∀ p x, k.keys p = some x → K.gen.Supp x
  card : ∀ x ct, Car h x ct → x < s.names.length ∧ OwnsCt s (s.name x) ct
  vkat : ∀ (a : Nat) th i w l, (makers h)[a]? = some (.vkey th i w l) → ∃ ids l', s.name a = .vk th i w ids l'
variable {cd : Codec}
theorem Full.lt (H : Full cd h s g k c o) {i : Nat} {kd : HK} (hk : kindAt h i = some kd) : i < s.names.length := by
  rw [← H.len]
  obtain ⟨x, e, _⟩ := Option.bind_eq_some_iff.1 hk
  exact (List.getElem?_eq_some_iff.1 e).1
theorem Full.same (H : Full cd h s g k c o) (hq : makers ((q, a) :: h) = makers h) (hi : Inv s' g') (hc : Calm s') (e : g'.cd = g.cd)
    (b : Bd s' c' o') (hn : s'.names = s.names) (hm : s'.made = s.made) (km : k'.made = k.made)
    (kk : ∀ p x, k'.keys p = some x → K.gen.Supp x) : Full cd ((q, a) :: h) s' g' k' c' o' := by
  have e1 : ∀ i, s'.name i = s.name i := fun i => by unfold ISt.name; rw [hn]
  refine ⟨hi, hc, e.trans H.cd, b, by rw [hq, hn, H.len], fun i kd hk => ?_, by rw [km, hm, H.kmade], kk, fun x ct hx => ?_,
    fun x th i w l hx => by rw [e1]; exact H.vkat x th i w l (hq ▸ hx)⟩
  · rw [e1]; exact H.shape i kd (by unfold kindAt at hk ⊢; rwa [hq] at hk)
  · have := H.card x ct ((car_cons hx).resolve_left fun z => by
      have l := congrArg List.length hq
      rcases car_one z with rfl | ⟨_, rfl⟩ <;> simp [makers] at l)
    unfold OwnsCt; rw [e1, hn, hm]; exact this
theorem Full.one (H : Full cd h s g k c o) {n : KN K} (hq : makers ((q, a) :: h) = makers h ++ [q]) (hi : Inv s' g') (hc : Calm s')
    (e : g'.cd = g.cd) (b : Bd s' c' o') (hn : s'.names = s.names ++ [n]) (hsh : ∀ kd, q.hk = some kd → Shape kd n)
    (hvk : ∀ th i w l, q = .vkey th i w l → ∃ ids l', n = .vk th i w ids l')
    (km : k'.made.map (fun x => (x.1, x.2.1)) = s'.made.map fun x => (x.1, x.2.1))
    (kk : ∀ p x, k'.keys p = some x → K.gen.Supp x) (hsub : ∀ e ∈ s.made, e ∈ s'.made)
    (hcar : ∀ x ct, Car [(q, a)] x ct → x = s.names.length ∧ OwnsCt s' n ct) : Full cd ((q, a) :: h) s' g' k' c' o' := by
  have hl := H.len
  have e1 : s'.name s.names.length = n := by unfold ISt.name; rw [hn]; simp
  have e2 : ∀ x, x < s.names.length → s'.name x = s.name x := fun x l => by
    unfold ISt.name; rw [hn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left l]
  refine ⟨hi, hc, e.trans H.cd, b, by rw [hq, hn]; simp [hl], fun i kd hk => ?_, km, kk, fun x ct hx => ?_, fun x th i w l hx => ?_⟩
  · unfold kindAt at hk; rw [hq] at hk
    by_cases l : i < (makers h).length
    · rw [List.getElem?_append_left l] at hk; rw [e2 i (hl ▸ l)]; exact H.shape i kd hk
    · obtain ⟨x, z, z'⟩ := Option.bind_eq_some_iff.1 hk
      have l2 := (List.getElem?_eq_some_iff.1 z).1
      have : i = (makers h).length := by simp at l2; omega
      subst this
      have : x = q := by simpa using z.symm
      subst this
      rw [hl, e1]; exact hsh kd z'
  · rcases car_cons hx with z | z
    · obtain ⟨rfl, w⟩ := hcar x ct z
      rw [e1, hn]; exact ⟨by simp, w⟩
    · obtain ⟨l, w⟩ := H.card x ct z
      refine ⟨by rw [hn, List.length_append]; omega, fun m em => ?_⟩
      rw [e2 x l] at em ⊢
      obtain ⟨y, hy, b⟩ := w m em
      exact ⟨y, hsub y hy, b⟩
  · rw [hq] at hx
    by_cases lt : x < (makers h).length
    · rw [List.getElem?_append_left lt] at hx; rw [e2 x (hl ▸ lt)]; exact H.vkat x th i w l hx
    · have l2 := (List.getElem?_eq_some_iff.1 hx).1
      have : x = (makers h).length := by simp at l2; omega
      subst this
      have : q = .vkey th i w l := by simpa using hx
      rw [hl, e1]; exact hvk th i w l this

theorem Inv.not_tree (H : Inv s g) {n : KN K} {v : Bytes} (e : s.bytes n = some v) : ¬ isTree n := fun t => by
  rw [bytes_of_not_val (tree_not_val t), H.closed (.inr (.inr t))] at e; cases e
theorem Rel.val_bytes {G : Gv K} {r : RS K} (hr : Rel s g k G r) (H : Inv s g) {i : Nat} {v : Bytes} (e : s.bytes (s.name i) = some v) :
    jval r.1 i = v := by rw [hr.val_at (H.not_tree e), H.val_bytes e]
theorem Rel.name_val {G : Gv K} {r : RS K} (hr : Rel s g k G r) {i : Nat} (t : ¬ isTree (s.name i)) :
    r.1.name i = .val (val s g G (s.name i)) := by rw [hr.name_at, rn, if_neg t]
theorem Rel.name_tree {G : Gv K} {r : RS K} (hr : Rel s g k G r) {i : Nat} (t : isTree (s.name i)) : r.1.name i = s.name i := by
  rw [hr.name_at, rn, if_pos t]
noncomputable def accL : List (Nat × KCall K) → (List Big → RS K → Rat) → RS K → Rat
  | [], F => F []
  | x :: l, F => acc (fun r => .key (jval r.1 x.1) x.2) fun b => accL l fun t => F (b :: t)
noncomputable def readL (l : List (Nat × KCall K)) (r : RS K) : List Big := l.map fun x => rd r x.1 x.2
theorem accL_reach (l : List (Nat × KCall K)) (r : RS K) {F F' : List Big → RS K → Rat}
    (H : ∀ t r', r'.1.names = r.1.names → (∀ c b, look r.1.ro c = some b → look r'.1.ro c = some b) → t = readL l r' → F t r' = F' t r') :
    accL l F r = accL l F' r := by
  induction l generalizing r F F' with
  | nil => exact H [] r rfl (fun _ _ h => h) rfl
  | cons x l ih =>
    have key : ∀ (b : Big) (r1 : RS K), r1.1.names = r.1.names → (∀ c b, look r.1.ro c = some b → look r1.1.ro c = some b) →
        look r1.1.ro (.key (jval r.1 x.1) x.2) = some b → accL l (fun t => F (b :: t)) r1 = accL l (fun t => F' (b :: t)) r1 :=
      fun b r1 n1 p1 e1 => ih r1 fun t r' n2 p2 e2 => H _ r' (n2.trans n1) (fun c b h => p2 c b (p1 c b h)) (by
        have j : jval r'.1 x.1 = jval r.1 x.1 := by unfold jval ISt.name; rw [n2, n1]
        show b :: t = rd r' x.1 x.2 :: readL l r'
        rw [← e2, rd, j, p2 _ _ e1]; rfl)
    show acc _ _ r = acc _ _ r
    cases e : look r.1.ro (.key (jval r.1 x.1) x.2) with
    | some b => rw [acc_some e, acc_some e]; exact key b r rfl (fun _ _ h => h) e
    | none =>
      rw [acc_none e, acc_none e]
      refine E_congr _ fun b => key b _ rfl (fun c b' h => ?_) ?_
      · show look (_ :: r.1.ro) c = _
        rw [look_cons, if_neg fun z => by rw [z, h] at e; cases e]; exact h
      · show look (_ :: r.1.ro) _ = _
        rw [look_cons, if_pos rfl]
theorem accL_read (l : List (Nat × KCall K)) (F : List Big → RS K → Rat) :
    accL l F = accL l fun _ r' => F (readL l r') r' := funext fun r => accL_reach l r fun _ _ _ _ e => by rw [e]
theorem Fn.readL (l : List (Nat × KCall K)) {F : List Big → RS K → Rat} (hF : ∀ t, Fn (F t)) : Fn fun r => F (readL l r) r := by
  refine ⟨fun r r' h => ?_, fun r => (hF _).nn _, fun r => (hF _).le _⟩
  have e : SB.readL l r = SB.readL l r' := List.map_congr_left fun x _ => by unfold SB.rd; rw [h.jval, h.ro]
  show F (SB.readL l r) r = F (SB.readL l r') r'
  rw [e]; exact (hF _).resp _ _ h
theorem Fn.accL (l : List (Nat × KCall K)) {F : List Big → RS K → Rat} (hF : ∀ t, Fn (F t)) : Fn (accL l F) := by
  induction l generalizing F with
  | nil => exact hF []
  | cons x l ih => exact Fn.acc (fun a => ih fun t => hF _) fun _ _ h => h.key _ _

def HalfOf (s : ISt K) (g : Gh K) (n : KN K) (cc : KCall K) (u : KN K) : Prop :=
  (∃ v b, n = .val v ∧ look s.ro (.key v cc) = some b ∧ u = .val (b.take 64)) ∨ (isBase n ∧ u = n ∧ (n, cc) ∈ g.hid)
theorem val_at_val {G : Gv K} {r : RS K} (hr : Rel s g k G r) (H : Inv s g) {i : Nat} {v : Bytes} (e : s.name i = .val v) :
    jval r.1 i = v := hr.val_bytes H (by rw [e]; rfl)
theorem U_half {α : Type} (H : Inv s g) (hc : Calm s) (b : Bd s c o) (h1 : c ≤ N) (h2 : o ≤ M) {i : Nat} (hi : i < s.names.length)
    (hs : isVal (s.name i) ∨ isBase (s.name i)) {cc : KCall K} (hp : pairCall cc) (ow : isBase (s.name i) → Owns s (s.name i) cc)
    {F : RS K → Rat} (hF : Fn F) (f : ISt K → KN K → KP K α) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (IH : ∀ s' g' u, Ext s g s' g' 1 → Still s s' → HalfOf s' g' (s.name i) cc u → U s' g' k F ≤ IV nk cm (f s' u) k Ψ + B) :
    U s g k (acc (fun r => .key (jval r.1 i) cc) fun _ => F) ≤ IV nk cm (s.half (s.name i) cc f) k Ψ + B + cA N M := by
  have z1 := b.call h1 h2; have z3 := cA_nn (N := N) (M := M)
  have pc : plainCall cc := by cases cc <;> first | exact hp.elim | exact ⟨nofun, nofun, nofun⟩
  rcases hs with hs | hs
  · obtain ⟨v, hv⟩ := val_cases hs
    have := U_call (k := k) (nk := nk) (cm := cm) H hc (.key v cc) (fun _ _ h => h.key i cc)
      (fun G _ r hr => by rw [val_at_val hr H hv]) (F := fun _ => F) (fun _ => hF)
      (fun s x => f s (.val (x.take 64))) Ψ hΨ hB fun s' x e st l => IH s' g _ e st
        (.inl ⟨v, x, hv, l fun _ _ z => (Call.key.inj z).2 ▸ pc, rfl⟩)
    rw [hv]; simp only [ISt.half]; exact lemB Rat.le_refl this z1
  · have hp' : look s.priv (s.name i, cc) = none := priv_none H _ (by cases cc <;> first | exact hp.elim | rfl)
    obtain ⟨g', e, hin, h3⟩ := U_hidden (k := k) H hi cc (ow hs) hp' (.inl ⟨hs, hp⟩) (F := fun _ => F) fun _ => hF
    have h4 := IH s g' _ (e.weak (Nat.zero_le _)) (.rfl' s) (.inr ⟨hs, rfl, hin⟩)
    have h5 : s.half (s.name i) cc f = f s (s.name i) := by cases z : s.name i <;> rw [z] at hs <;> first | exact hs.elim | rfl
    rw [h5]; exact lem0 h3 h4 z3

def CompOf (s : ISt K) (g : Gh K) (th : Y) (i : Id) (w : Wt) (x : Id × Nat) (y : Id × KN K) : Prop :=
  (∃ v b, s.name x.2 = .val v ∧ look s.ro (.key v (.vtag x.1 i th w)) = some b ∧ y = (0, .val (b.take 48))) ∨
  (isPair (s.name x.2) ∧ y = (x.1, s.name x.2) ∧ Read s g (s.name x.2, .vtag x.1 i th w))
theorem CompOf.ext {d th i w x y} (h : CompOf s g th i w x y) (e : Ext s g s' g' d) : CompOf s' g' th i w x y := by
  unfold CompOf; rw [e.name]
  exact h.imp (fun ⟨v, b, p, q, r⟩ => ⟨v, b, p, e.ro _ _ q, r⟩) fun ⟨p, q, r⟩ => ⟨p, q, r.mono e.hid e.priv⟩
theorem ar_a {a b B l A x : Rat} (h : a ≤ b + (B + l * A) + x) (h1 : x ≤ A) : a ≤ b + B + (l + 1) * A := by grind
theorem ar_b {a a' b B l A : Rat} (h0 : a ≤ a') (h : a' ≤ b + (B + l * A)) (h1 : 0 ≤ A) : a ≤ b + B + (l + 1) * A := by grind
theorem vtag_plain (j i th w) : plainCall (.vtag j i th w : KCall K) := ⟨nofun, nofun, nofun⟩
theorem U_comps {α : Type} {th i w} {F : RS K → Rat} (hF : Fn F) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) (l : List (Id × Nat)) :
    ∀ {s : ISt K} {g : Gh K} {c o : Nat} {B : Rat} (f : ISt K → List (Id × KN K) → KP K α), Inv s g → Calm s → Bd s c o →
      c + l.length ≤ N → o ≤ M → 0 ≤ B → (∀ x ∈ l, x.2 < s.names.length ∧ (isVal (s.name x.2) ∨ isPair (s.name x.2))) →
      (∀ s' g' r, Ext s g s' g' l.length → Still s s' → All₂ (CompOf s' g' th i w) l r → U s' g' k F ≤ IV nk cm (f s' r) k Ψ + B) →
      U s g k (accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun _ => F) ≤
        IV nk cm (ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s f) k Ψ + B + l.length * cA N M := by
  induction l with
  | nil => intro s g c o B f H _ _ _ _ _ _ IH; have := IH s g [] (Ext.rfl' H _) (.rfl' s) .nil; simpa [accL, ISt.comps] using this
  | cons x l ih =>
    intro s g c o B f H hc b h1 h2 hB hl IH
    simp only [List.length_cons] at h1 IH ⊢
    obtain ⟨hx, hs⟩ := hl x List.mem_cons_self
    have z1 := b.call (N := N) (M := M) (by omega) h2; have z3 := cA_nn (N := N) (M := M)
    have z4 := cast_nn l.length z3
    have hA : Fn (accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun _ => F) := Fn.accL _ fun _ => hF
    have rest : ∀ s1 g1 y, Ext s g s1 g1 1 → Still s s1 → CompOf s1 g1 th i w x y →
        U s1 g1 k (accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun _ => F) ≤
          IV nk cm (ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s1 fun s r => f s (y :: r)) k Ψ +
            (B + l.length * cA N M) := fun s1 g1 y e st cy => by
      have := ih (fun s r => f s (y :: r)) e.inv (hc.still e.names st) (b.ext e) (by omega) h2 hB
        (fun z hz => by rw [e.name, e.names]; exact hl z (List.mem_cons_of_mem _ hz)) fun s2 g2 r e2 st2 cr =>
          IH s2 g2 (y :: r) (Nat.add_comm 1 _ ▸ e.trans e2) (st.trans st2) (.cons (cy.ext e2) cr)
      simp only [e.name] at this; rwa [← Rat.add_assoc]
    have e1 : ((l.length + 1 : Nat) : Rat) = l.length + 1 := by simp
    rw [e1]
    show U s g k (acc _ fun _ => accL _ fun _ => F) ≤ _
    rcases hs with hs | hs
    · obtain ⟨v, hv⟩ := val_cases hs
      have := U_call (k := k) (nk := nk) (cm := cm) H hc (.key v (.vtag x.1 i th w))
        (c' := fun r => .key (jval r.1 x.2) (.vtag x.1 i th w)) (fun _ _ h => h.key x.2 _) (fun G _ r hr => by rw [val_at_val hr H hv])
        (F := fun _ => accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun _ => F) (fun _ => hA)
        (fun s1 a => ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s1 fun s r => f s ((0, .val (a.take 48)) :: r)) Ψ hΨ
        (Rat.add_nonneg hB z4) fun s1 a e st lk => by
          have n1 : s1.name x.2 = .val v := (e.name _).trans hv
          have n0 := lk fun _ _ z => by cases z; exact vtag_plain _ _ _ _
          have n2 : CompOf s1 g th i w x (0, .val (a.take 48)) := Or.inl ⟨v, a, n1, n0, rfl⟩
          exact rest s1 g _ e st n2
      have hc : ISt.comps th i w ((x :: l).map fun x => (x.1, s.name x.2)) s f = s.call (.key v (.vtag x.1 i th w)) fun s1 a =>
          ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s1 fun s r => f s ((0, .val (a.take 48)) :: r) := by
        simp only [List.map_cons, hv]; rfl
      rw [hc]; exact ar_a this z1
    · have hc : ISt.comps th i w ((x :: l).map fun x => (x.1, s.name x.2)) s f =
          ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s fun s' r => f s' ((x.1, s.name x.2) :: r) := by
        simp only [List.map_cons]; cases z : s.name x.2 <;> rw [z] at hs <;> first | exact hs.elim | rfl
      have ow : Owns s (s.name x.2) (.vtag x.1 i th w) := (owns_pair hs).2 rfl
      rw [hc]
      cases hp : look s.priv (s.name x.2, .vtag x.1 i th w) with
      | some a =>
        have h3 := U_known (g := g) (k := k) hx (sec_pair hs) ow hp
          (F := fun _ => accL (l.map fun x => (x.2, .vtag x.1 i th w)) fun _ => F)
        exact ar_b h3 (rest s g (x.1, s.name x.2) (Ext.rfl' H 1) (.rfl' s) (.inr ⟨hs, rfl, .inr (by rw [hp]; exact nofun)⟩)) z3
      | none =>
        obtain ⟨g1, e, hin, h3⟩ := U_hidden (k := k) H hx _ ow hp (.inr hs) fun _ => hA
        exact ar_b h3 (rest s g1 (x.1, s.name x.2) (e.weak (Nat.zero_le _)) (.rfl' s) (.inr ⟨hs, rfl, .inl hin⟩)) z3

end E2E.SB
