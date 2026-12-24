import Model.SB.Cong
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {G : Gv K}

theorem flatten_isB : ∀ {l : List Bytes}, (∀ v ∈ l, IsB 64 v) → IsB (64 * l.length) l.flatten
  | [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := flatten_isB (l := l) fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨by rw [List.flatten_cons, List.length_append, h1.1, h2.1, List.length_cons]; omega, fun b hb => ?_⟩
    rw [List.flatten_cons] at hb
    exact (List.mem_append.1 hb).elim (h1.2 b) (h2.2 b)
theorem plain_isB (cd : Codec) (m : Inner) {l : List Bytes} (h : ∀ v ∈ l, IsB 64 v) :
    IsB (48 + 64 * l.length + (cd.enc m).length) (cd.plain m l) := by
  have f := flatten_isB h
  refine ⟨by simp only [Codec.plain, List.length_append, List.length_replicate, f.1], fun b hb => ?_⟩
  rcases List.mem_append.1 hb with hb | hb
  · rcases List.mem_append.1 hb with hb | hb
    · rw [List.eq_of_mem_replicate hb]; decide
    · exact f.2 b hb
  · exact cd.byte m b hb
theorem xor_stream {p : Bytes} {n : Nat} (hp : IsB n p) (hl : n ≤ 2 ^ 25) (z : Big) :
    xorB p ((ISt.streamOf p z).take p.length) = z.take n := by
  have e := hp.1
  apply List.ext_getElem
  · rw [xorB_length, take_length, take_length, Nat.min_self, e]
  · intro i h1 h2
    have hi : i < p.length := by rw [take_length] at h2; omega
    have hb := hp.2 _ (List.getElem_mem hi)
    have hz := (z.1 ⟨i, by omega⟩).isLt
    have hx : (z.1 ⟨i, by omega⟩).val ^^^ p[i] < 2 ^ 8 := Nat.xor_lt_two_pow hz hb
    simp only [xorB, List.getElem_zipWith, Big.take, tab, List.getElem_map, List.getElem_range, Big.byte, ISt.streamOf]
    rw [dif_pos (show i < 2 ^ 25 by omega), dif_pos (show i < 2 ^ 25 by omega), if_pos hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Fin.ofNat]
    rw [Nat.mod_eq_of_lt hx, Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem stream_inj {p : Bytes} (hp : ∀ b ∈ p, b < 256) (z z' : Big) (h : ISt.streamOf p z = ISt.streamOf p z') : z = z' := by
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun j => ?_) h2
  have := congrFun (congrArg Prod.fst h) j
  simp only [ISt.streamOf] at this
  by_cases c : j.val < p.length
  · rw [if_pos c, if_pos c] at this
    have hb := hp _ (List.getElem_mem c)
    have e := congrArg Fin.val this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c, Option.getD_some, Fin.ofNat] at e
    rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (z.1 j).isLt hb), Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (z'.1 j).isLt hb)] at e
    have := congrArg (· ^^^ p[j.val]) e
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    exact Fin.ext this
  · rwa [if_neg c, if_neg c] at this
theorem xorB_swap : ∀ a b c : Bytes, xorB (xorB a b) c = xorB (xorB a c) b
  | [], _, _ => rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by
    have := xorB_swap a b c
    simp only [xorB, List.zipWith_cons_cons] at this ⊢
    rw [this, Nat.xor_assoc, Nat.xor_comm y, Nat.xor_assoc]
theorem xorB_append {a a' b b' : Bytes} (h : a.length = b.length) : xorB (a ++ a') (b ++ b') = xorB a b ++ xorB a' b' :=
  List.zipWith_append h
theorem xorB_zero : ∀ a : Bytes, xorB a (List.replicate a.length 0) = a
  | [] => rfl
  | x :: a => by
    have := xorB_zero a
    simp only [xorB, List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero] at this ⊢
    rw [this]
theorem tied_flatten (H : Inv s g) (G : Gv K) : ∀ {a b : List (KN K)} {ds : List Bytes}, a.length = b.length → (∀ x ∈ a, Carried s x) →
    All₂ (fun x d => Tied s x.1 x.2 d) (a.zip b) ds →
    (b.map (sval s G)).flatten = xorB (a.map (sval s G)).flatten ds.flatten ∧ ds.flatten.length = 64 * a.length
  | [], [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, e, _, _ => nomatch e
  | _ :: _, [], _, e, _, _ => nomatch e
  | x :: a, y :: b, _, e, hc, h => by
    cases h with
    | cons p q =>
      obtain ⟨i1, i2⟩ := tied_flatten H G (Nat.succ.inj e) (fun z hz => hc z (List.mem_cons_of_mem _ hz)) q
      have l1 := (H.carried_isB (G := G) (hc x List.mem_cons_self)).1
      refine ⟨?_, by rw [List.flatten_cons, List.length_append, i2, p.1.1, List.length_cons]; omega⟩
      simp only [List.map_cons, List.flatten_cons]
      rw [xorB_append (l1.trans p.1.1.symm), ← i1, ← p.2 G]
theorem cipher_tied (H : Inv s g) {e : Pend K} (he : ∀ x ∈ e.hs, Carried s x) {l : List (KN K)} (hl : ∀ x ∈ l, Carried s x)
    (len : e.hs.length = l.length) {ds : List Bytes} (h : All₂ (fun x d => Tied s x.1 x.2 d) (e.hs.zip l) ds) (G : Gv K) :
    xorB (cipher s g G e e.m e.hs) (List.replicate 48 0 ++ ds.flatten ++ List.replicate (g.cd.enc e.m).length 0) =
      cipher s g G e e.m l := by
  obtain ⟨t1, t2⟩ := tied_flatten H G len he h
  have f : ∀ {u : List (KN K)}, (∀ x ∈ u, Carried s x) → ∀ v ∈ u.map (sval s G), IsB 64 v := fun h v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact H.carried_isB (h x hx)
  have p1 := (plain_isB g.cd e.m (f he)).1; have p2 := (plain_isB g.cd e.m (f hl)).1
  have p3 := (flatten_isB (f he)).1
  rw [List.length_map] at p1 p2 p3
  unfold cipher
  rw [xorB_swap, p2, p1, len]
  congr 1
  unfold Codec.plain
  rw [xorB_append (by simp only [List.length_append, List.length_replicate, p3, t2]), xorB_append (by simp), ← t1, xorB_zero]
  rfl

def addP (s : ISt K) (e : Pend K) : ISt K := { s with pend := e :: s.pend }
theorem oldest_addP (e : Pend K) (n : KN K) : (addP s e).oldest n = (s.oldest n).or (if e.sk = n then some e else none) := by
  unfold ISt.oldest addP
  by_cases c : e.sk = n
  · rw [List.filter_cons_of_pos (by simp [c]), List.getLast?_cons, if_pos c]
    cases (s.pend.filter _).getLast? <;> rfl
  · rw [List.filter_cons_of_neg (by simp [c]), if_neg c, Option.or_none]
theorem oldest_of_mem {e : Pend K} (h : e ∈ s.pend) : s.oldest e.sk ≠ none := fun z => by
  have : s.pend.filter (·.sk = e.sk) = [] := List.getLast?_eq_none_iff.1 z
  exact List.filter_eq_nil_iff.1 this e h (by simp)
theorem sval_addP (e : Pend K) (G : Gv K) : sval (addP s e) G = sval s G := by funext n; cases n <;> rfl
theorem cipher_addP (e : Pend K) (G : Gv K) : cipher (addP s e) g G = cipher s g G := by
  funext a m hs; unfold cipher; rw [sval_addP]
theorem strm_addP (e : Pend K) {n : KN K} (h : (addP s e).oldest n = s.oldest n) (c : KCall K) :
    strm (addP s e) g G n c = strm s g G n c := by
  cases n <;> try rfl
  simp only [strm, h, sval_addP]
theorem ent_addP (e : Pend K) {x : Ent K} (h : strm (addP s e) g G x.1 x.2 = strm s g G x.1 x.2) : ent (addP s e) g G x = ent s g G x := by
  unfold ent hidB; rw [h, sval_addP]; rfl
theorem agree_addP (H : Inv s g) (e : Pend K) (G : Gv K) : Agree s g G (addP s e) g G :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => by rw [sval_addP],
    fun x hx _ => ent_addP e (by rw [strm_none (hid_not_vk H hx), strm_none (hid_not_vk H hx)]),
    fun x hx _ _ => ent_addP e (by rw [strm_none (pair_not_vk hx), strm_none (pair_not_vk hx)])⟩
theorem ext_addP (H : Inv s g) {e : Pend K} (h1 : e.sk ∈ s.names) (h2 : isVk e.sk) (h3 : ∀ a ∈ e.hs, Carried s a)
    (h4 : 48 + 64 * e.hs.length + (g.cd.enc e.m).length ≤ 2 ^ 25) : Ext s g (addP s e) g 0 :=
  ⟨⟨fun n h => (H.wf n h).mono (fun _ h => h) (fun _ h => h) fun _ _ h => h, H.base, H.made, H.uniq, H.encs, H.hid, H.priv,
      fun n v h => ⟨(H.opened n v h).1, (H.opened n v h).2.mono fun _ _ h => h⟩, H.onodup, H.sent, H.link, H.lnodup,
      fun a ha => (List.mem_cons.1 ha).elim (fun q => by subst q; exact ⟨h1, h2, h3, h4⟩) (H.pend a), H.one⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨G, fun _ _ => by rw [sval_addP]⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem calm_addP (hc : Calm s) (e : Pend K) : Calm (addP s e) := hc
theorem good_addP (H : Inv s g) (hg : Good s g G) {e : Pend K}
    (h : ∀ e₀, (addP s e).oldest e.sk = some e₀ → e.c = cipher s g G e₀ e.m e.hs) : Good (addP s e) g G := by
  refine (agree_addP H e G).good H rfl rfl hg (fun n a b c o => hg.ks n a b c o) fun a ha e₀ q => ?_
  rw [cipher_addP]
  rcases List.mem_cons.1 ha with rfl | ha
  · exact h e₀ q
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (oldest_of_mem ha)
    rw [oldest_addP, hx] at q
    exact hg.pend a ha e₀ (hx.trans q)
theorem step_old (H : Inv s g) (hg : Good s g G) {r : RS K} (hr : Rel s g k G r) {e e₀ : Pend K} (h0 : s.oldest e.sk = some e₀)
    (hc : e.c = cipher s g G e₀ e.m e.hs) : Good (addP s e) g G ∧ Rel (addP s e) g k G r := by
  have old : ∀ n, (addP s e).oldest n = s.oldest n := fun n => by
    rw [oldest_addP]; split
    · rename_i c; rw [← c, h0]; rfl
    · exact Option.or_none
  have he : ∀ x, ent (addP s e) g G x = ent s g G x := fun x => ent_addP e (strm_addP e (old _) _)
  refine ⟨good_addP H hg fun x q => ?_, (agree_addP H e G).rel H rfl rfl rfl hr hr.τ hr.pub
    (fun n a b c o => by rw [he]; exact hr.sec n a b c o) hr.out rfl (fun x => by rw [he]; exact hr.priv x) rfl rfl hr.decd rfl⟩
  rw [old, h0] at q; cases q; exact hc
theorem step_new (H : Inv s g) (hg : Good s g G) {r : RS K} (hr : Rel s g k G r) {th i w ids l} {e : Pend K}
    (hn : e.sk = .vk th i w ids l) (hw : Wait s e.sk) (h0 : s.oldest e.sk = none) (hc : e.c = cipher s g G e e.m e.hs) :
    Good (addP s e) g G ∧ Rel (addP s e) g k G (setRo r ((.key (val s g G e.sk) (.stream th i w),
      ISt.streamOf (g.cd.plain e.m (e.hs.map (sval s G))) e.z) :: r.1.ro)) := by
  have new : (addP s e).oldest e.sk = some e := by rw [oldest_addP, h0, if_pos rfl]; rfl
  have own : Owns s e.sk (.stream th i w) := by rw [hn]; exact rfl
  have he : ∀ x : Ent K, x.1 ≠ e.sk → ent (addP s e) g G x = ent s g G x := fun x q =>
    ent_addP e (strm_addP e (by rw [oldest_addP, if_neg (Ne.symm q), Option.or_none]) _)
  refine ⟨good_addP H hg fun x q => by rw [new] at q; cases q; exact hc, (agree_addP H e G).rel H rfl rfl rfl hr hr.τ
    (fun c => ?_) (fun n a b c o => ?_) (fun v c h => ?_) rfl (fun x => ?_) rfl rfl hr.decd rfl⟩
  · show look (_ :: r.1.ro) _ = _
    rw [look_ne fun z => by cases z]; exact hr.pub c
  · show look (_ :: r.1.ro) _ = _
    by_cases q : n = e.sk
    · subst q
      have oc : c = .stream th i w := by rw [hn] at o; exact o
      subst oc
      rw [look_self]
      unfold ent; rw [show (addP s e).priv = s.priv from rfl, priv_vk H hw.2.1, Option.none_or]
      have : strm (addP s e) g G e.sk (.stream th i w) = some (ISt.streamOf (g.cd.plain e.m (e.hs.map (sval s G))) e.z) := by
        have new' := new
        rw [hn] at new' ⊢
        simp only [strm, if_true, new', Option.map_some, sval_addP]
      rw [this]; rfl
    · rw [look_ne, he (n, c) q]
      · exact hr.sec n a b c o
      · intro z
        obtain ⟨z1, z2⟩ := Call.key.inj z
        subst z2
        exact q (hg.inj' H a hw.1 b hw.sec o own z1.symm)
  · show look (_ :: r.1.ro) _ = _
    rw [look_ne]
    · exact hr.out v c h
    · intro z
      obtain ⟨z1, z2⟩ := Call.key.inj z
      subst z2
      exact h e.sk hw.1 hw.sec own z1
  · show look r.1.priv x = _
    rw [hr.priv]
    by_cases t : isTree x.1
    · rw [if_pos t, if_pos t, he x fun q => vk_not_tree hw.2.1 (q ▸ t)]
    · rw [if_neg t, if_neg t]
theorem Rel.jvals {r : RS K} (hr : Rel s g k G r) {hs : List Nat} (hl : ∀ x ∈ hs, Carried s (s.name x)) :
    hs.map (jval r.1) = (hs.map s.name).map (sval s G) := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => by
    have q := (hl x hx).k64
    rw [hr.val_at (q.elim (fun v t => tree_not_val t v) key_not_tree), val_key q]; rfl
theorem Rel.stream (H : Inv s g) {r : RS K} (hr : Rel s g k G r) {a : Nat} {th i w ids l} (hn : s.name a = .vk th i w ids l)
    (hw : Wait s (s.name a)) : look r.1.ro (.key (jval r.1 a) (.stream th i w)) =
      (s.oldest (s.name a)).map fun e => ISt.streamOf (g.cd.plain e.m (e.hs.map (sval s G))) e.z := by
  rw [hr.val_at (vk_not_tree hw.2.1), hr.sec _ hw.1 hw.sec _ (by rw [hn]; exact rfl), ent_vk H hw.2.1, hn]
  simp only [strm, if_true]

end E2E.SB
