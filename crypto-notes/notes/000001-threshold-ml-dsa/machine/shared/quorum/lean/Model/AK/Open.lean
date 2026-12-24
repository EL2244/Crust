import Model.AK.Pair
import Model.AK.Corruption
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {ro : RT K} {o o' : OSt K}

/-- Ciphertexts open: l lists them. -/
def NSt.opened (s : NSt K) (p : Party) (l : List (Nat × Made K)) : NSt K := { s with corrupted := p :: s.corrupted, opn := l ++ s.opn }
structure Opens (s : NSt K) (κ : Nat → Made K) (o o' : OSt K) (l : List (Nat × Made K)) : Prop where
  new : ∀ e ∈ l, e.2 = κ e.1 ∧ e.2 ∈ o.shut ∧ look s.opn e.1 = none
  rest : ∀ m, κ m ∈ o.shut → look l m = none → κ m ∈ o'.shut
  sub : (∀ e ∈ o'.shut, e ∈ o.shut) ∧ o'.tests = o.tests
  uniq : ∀ m m' c, (.base m, c) ∈ s.rows → (.base m', c) ∈ s.rows → m = m'
variable {p : Party} {l : List (Nat × Made K)}
theorem pslot_open (H : Core0 s t κ ro o) (O : Opens s κ o o' l) {v c} (h : t (s.pslot v c) ≠ none) : (s.opened p l).pslot v c = s.pslot v c := by
  have : l.find? (fun e => bytesOf e.2.k = v ∧ (KN.base e.1, c) ∈ s.rows) = none := List.find?_eq_none.2 fun e he z => by
    obtain ⟨z1, z2⟩ := of_decide_eq_true z
    obtain ⟨n1, n2, n3⟩ := O.new e he
    obtain ⟨m, r1, r2, _⟩ := H.rows _ z2
    cases r1
    unfold NSt.pslot at h; split at h
    · rename_i e' g
      have a := List.find?_some g; have a := of_decide_eq_true a
      exact J.look_of_mem (List.mem_of_find?_eq_some g) (O.uniq _ _ _ z2 a.2 ▸ n3)
    · exact H.shut _ n2 (by rw [z1, n1]; exact H.tests v c _ h r2)
  unfold NSt.pslot NSt.opened; dsimp only; rw [List.find?_append, this]; rfl
theorem look_open (O : Opens s κ o o' l) {m} (h : look s.opn m ≠ none) : look (l ++ s.opn) m = look s.opn m := by
  rw [look_append, show look l m = none from Classical.byContradiction fun z => let ⟨_, y⟩ := look_mem z; h (O.new _ y).2.2]; rfl
theorem hslot_open (H : Core0 s t κ ro o) (O : Opens s κ o o' l) {a c} (w : s.Shut a → (a, c) ∈ s.rows) (h : t (s.hslot a c) ≠ none) :
    (s.opened p l).hslot a c = s.hslot a c := by
  unfold NSt.hslot at h ⊢
  by_cases y : (a, c) ∈ s.rows
  · rw [if_pos y, if_pos (show (a, c) ∈ (s.opened p l).rows from y)]
  · rw [if_neg y] at h ⊢
    have : (s.opened p l).keyOf a = s.keyOf a := by
      cases a <;> first | rfl | skip
      simp only [NSt.keyOf, NSt.opened]; rw [look_open O fun z => y (w ⟨_, rfl, z⟩)]
    rw [if_neg (show (a, c) ∉ (s.opened p l).rows from y), this, pslot_open H O h]
theorem parts_open (H : Core0 s t κ ro o) (W : Wf s t) (O : Opens s κ o o' l) {n} (hn : Nm s n) : (s.opened p l).parts n = s.parts n := by
  have d := (H.drawn n hn).2
  cases n <;> first | rfl | skip
  simp only [NSt.parts] at d ⊢
  rw [hslot_open H O (W.half _ _ _ _ _ _ _ hn).1 (d _ (by simp)), hslot_open H O (W.half _ _ _ _ _ _ _ hn).2 (d _ (by simp))]
/-- **The opening at a corruption** keeps all true values and rows. -/
theorem Core0.opened (H : Core0 s t κ ro o) (W : Wf s t) (O : Opens s κ o o' l) : Core0 (s.opened p l) t κ ro o' := by
  have e : ∀ {n}, Nm s n → tv (s.opened p l) t κ n = tv s t κ n := fun hn => by rw [tv_named hn.2, tv_named hn.2, parts_open H W O hn]
  refine { H with
    sec := fun n c a b => by rw [e a]; exact H.sec n c a b, out := fun c y => H.out c fun z => y ?_
    inj := fun n n' a b y z => H.inj n n' a b y (by rwa [e a, e b] at z), lab := fun y hy => ?_
    ks := fun y hy n a b => by rw [e a]; exact H.ks y hy n a b, drawn := fun n a => by rw [parts_open H W O a]; exact H.drawn n a
    rows := fun y hy => ?_, opn := fun y hy => (List.mem_append.1 hy).elim (fun z => (O.new y z).1) (H.opn y)
    tests := fun v d ct a b => O.sub.2 ▸ H.tests v d ct a b, shut := fun y hy => O.sub.2 ▸ H.shut y (O.sub.1 y hy) }
  · cases c with
    | pub => exact z
    | key v d => exact z.imp (fun ⟨n, a, b, w⟩ => ⟨n, a, b, (e a).trans w⟩) id
  · obtain ⟨a, b, c⟩ := H.lab y hy
    exact ⟨by rw [e ⟨.inr (J.look_of_mem hy), b⟩]; exact a, b, fun d m z => (look_open O (by rw [c d m z]; nofun)).trans (c d m z)⟩
  · obtain ⟨m, a, b, c, d⟩ := H.rows y hy
    refine ⟨m, a, b, c, fun z => ?_⟩
    have z : (look l m).or (look s.opn m) = none := (look_append l s.opn m).symm.trans z
    exact O.rest m (d (Option.or_eq_none_iff.1 z).2) (Option.or_eq_none_iff.1 z).1
/-- Two pairs that share the row of a shut half differ in value: the other halves are plain answers under two keys (Tied gives hv). -/
theorem shared (H : Core0 s t κ ro o) {j : Slot K} {v v' c} (hc : pairCall c) (hv : v ≠ v') (h0 : t j ≠ none) (h1 : t (.plain (.key v c)) ≠ none)
    (h2 : t (.plain (.key v' c)) ≠ none) : sumT t [j, .plain (.key v c)] zeros64 ≠ sumT t [j, .plain (.key v' c)] zeros64 := fun e => by
  obtain ⟨x, a⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨y, b⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨z, d⟩ := Option.ne_none_iff_exists'.1 h2
  simp only [sumT, List.foldr_cons, List.foldr_nil, a, b, d, tk, xorB_zeros_o (take_length ..)] at e
  rw [xorB_comm, xorB_comm (x.take 64)] at e
  have := H.apart.2 (.key v c) (.key v' c) hc hc h1 h2 (by
    rw [b, d]; exact xorB_cancel (by simp only [tk, take_length]) (by simp only [tk, take_length]) e)
  exact hv (Call.key.inj this).1
theorem hslot_shut {a x c d} (h : s.Shut a) (e : s.hslot x d = .row a c) : x = a ∧ d = c := by
  unfold NSt.hslot NSt.pslot at e; split at e
  · exact Slot.row.inj e
  · split at e
    · rename_i y g
      obtain ⟨m, p, q⟩ := h
      rw [p] at e; cases e; exact absurd q (J.look_of_mem (List.mem_of_find?_eq_some g))
    · cases e
def Two (s : NSt K) (b b' : KN K) (c : KCall K) : Prop := ∃ v v', v ≠ v' ∧ s.hslot b c = .plain (.key v c) ∧ s.hslot b' c = .plain (.key v' c)
/-- **A new cold pair is apart from each other pair.** h1, h2 are what Tied gives: no place holds a base in one name and a val in another. -/
theorem pair_apart (H : Core0 s t κ ro o) {a b i j cx lo hi} (ij : i < j) (hd : ∀ x ∈ s.parts (.pair a b i j cx lo hi), t x ≠ none)
    (ord : ∀ a b i j cx lo hi, Nm s (.pair a b i j cx lo hi) → i < j)
    (sh : (s.Shut a ∧ (a, .pair i j cx lo hi) ∈ s.rows ∧ .row a (.pair i j cx lo hi) ∈ u) ∨
      (s.Shut b ∧ (b, .pair j i cx lo hi) ∈ s.rows ∧ .row b (.pair j i cx lo hi) ∈ u))
    (h1 : ∀ b', Nm s (.pair a b' i j cx lo hi) → Two s b b' (.pair j i cx lo hi))
    (h2 : ∀ a', Nm s (.pair a' b i j cx lo hi) → Two s a a' (.pair i j cx lo hi)) (m) (hm : Nm s m) (hc : ncls m = some .pair) :
    Apart s u (.pair a b i j cx lo hi) m ∨ tv s t κ (.pair a b i j cx lo hi) ≠ tv s t κ m := by
  have sw : ∀ x y : Slot K, sumT t [x, y] zeros64 = sumT t [y, x] zeros64 := fun x y => by
    simp only [sumT, List.foldr_cons, List.foldr_nil]; rw [← xorB_assoc_o, ← xorB_assoc_o, xorB_comm (tk 64 (t x))]
  have dm := (H.drawn m hm).2
  cases m with
  | der n c => cases c <;> cases hc
  | pair a' b' i' j' cx' lo' hi' =>
    have o' := ord _ _ _ _ _ _ _ hm
    simp only [Apart, tv, NSt.parts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd dm ⊢
    rcases sh with ⟨x, y, z⟩ | ⟨x, y, z⟩
    · have e : s.hslot a (.pair i j cx lo hi) = .row a (.pair i j cx lo hi) := if_pos y
      refine Classical.or_iff_not_imp_left.2 fun w => ?_
      rcases Classical.not_not.1 fun q => w ⟨_, z, .inl ⟨.inl e.symm, q⟩⟩ with q | q <;> obtain ⟨rfl, q'⟩ := hslot_shut x q.symm <;> cases q'
      · obtain ⟨v, v', p1, p2, p3⟩ := h1 b' hm
        rw [p2] at hd ⊢; rw [p3] at dm ⊢; exact shared H trivial p1 hd.1 hd.2 dm.2
      · exact absurd ij (Fin.lt_asymm o')
    · have e : s.hslot b (.pair j i cx lo hi) = .row b (.pair j i cx lo hi) := if_pos y
      refine Classical.or_iff_not_imp_left.2 fun w => ?_
      rcases Classical.not_not.1 fun q => w ⟨_, z, .inl ⟨.inr e.symm, q⟩⟩ with q | q <;> obtain ⟨rfl, q'⟩ := hslot_shut x q.symm <;> cases q'
      · exact absurd ij (Fin.lt_asymm o')
      · obtain ⟨v, v', p1, p2, p3⟩ := h2 a' hm
        rw [p2] at hd ⊢; rw [p3] at dm ⊢; rw [sw, sw (.plain (.key v' _))]; exact shared H trivial p1 hd.2 hd.1 dm.1
  | _ => cases hc
/-- **A new ciphertext**: the row of its coins is junk with the coins of the KEM game. -/
theorem Core.newEnc (H : Core s t u κ ro o) {n d m} {e : Made K} (hn : Nm s n) (hl : look s.lab n = none) (hc : ncls n = cls d)
    (hk : ¬ (runCall d ∨ seedCall d)) (h0 : look s.cn (n, d) = none) (h1 : t (.row n d) = none) (h2 : t (.junk n d) = none)
    (fr : (∀ c, (.base m, c) ∉ s.rows) ∧ look s.opn m = none ∧ ∀ x, look s.cn x ≠ some m) (z : Big) :
    look ro (.key (tv s t κ n) d) = none ∧ Core { s with cn := ((n, d), m) :: s.cn } (setAt t (.junk n d) (some z)) u (upd κ m e)
      ((.key (tv s t κ n) d, setCoins z e.m) :: ro) o := by
  have k : ∀ m', m' ≠ m → upd κ m e m' = κ m' := fun m' y => if_neg y
  have a : ∀ {x}, Nm s x → ∀ t, tv s t (upd κ m e) x = tv s t κ x := fun y _ => by rw [tv_named y.2, tv_named y.2]
  have r : ∀ {m' c}, (KN.base m', c) ∈ s.rows → upd κ m e m' = κ m' := fun y => k _ fun w => fr.1 _ (w ▸ y)
  have w0 : whole s t κ n d = none := by simp only [whole, h0, if_neg hk, h1]
  have C : Core s t u (upd κ m e) ro o := { H with
    sec := fun x c y w => by
      rw [a y, H.sec x c y w]; unfold whole; split
      · rename_i m' g; rw [k m' fun q => fr.2.2 _ (q ▸ g)]
      · rfl
    half := fun m' c y => by rw [r y]; exact H.half m' c y
    out := fun c y => H.out c fun w => y (by
      cases c with
      | pub => exact w
      | key v c => exact w.imp (fun ⟨x, p, q, g⟩ => ⟨x, p, q, (a p t).trans g⟩) fun ⟨m', p, q⟩ => ⟨m', p, by rw [r p]; exact q⟩)
    inj := fun x x' p q y w => H.inj x x' p q y (by rwa [a p, a q] at w)
    lab := fun y hy => let ⟨p, q, g⟩ := H.lab y hy
      ⟨p.trans (a ⟨.inr (J.look_of_mem hy), q⟩ t).symm, q, fun c m' w => by rw [k m' fun q => fr.2.2 _ (q ▸ w)]; exact g c m' w⟩
    ks := fun y hy x p q => by rw [a p]; exact H.ks y hy x p q
    rows := fun y hy => let ⟨m', p, q⟩ := H.rows y hy; ⟨m', p, by rw [r (c := y.2) (p ▸ hy)]; exact q⟩
    opn := fun y hy => by rw [k y.1 fun q => J.look_of_mem hy (by rw [q]; exact fr.2.1)]; exact H.opn y hy }
  refine ⟨(H.sec n d hn hc).trans w0, ?_⟩
  have D1 := C.newRow (z := setCoins z e.m) hn hc (t' := setAt t (.row n d) (some (setCoins z e.m))) (fun _ => keep h1)
    (fun j y _ => setAt_ne _ _ y) (by simp only [whole, h0, if_neg hk, setAt_self]) fun y => absurd y hk
  have tt : ∀ {x}, Nm s x → tv { s with cn := ((n, d), m) :: s.cn } (setAt t (.junk n d) (some z)) (upd κ m e) x =
      tv s (setAt t (.row n d) (some (setCoins z e.m))) (upd κ m e) x := fun y => (C.tv_set h2 _ y).trans (C.tv_set h1 _ y).symm
  have pl : ∀ c (j : Slot K) x, j ≠ .plain c → setAt t j x (.plain c) = t (.plain c) := fun _ _ _ y => setAt_ne _ _ y.symm
  have rw' : ∀ x c, setAt t (.junk n d) (some z) (.row x c) = t (.row x c) := fun _ _ => setAt_ne _ _ nofun
  have cn : ∀ x, x ≠ (n, d) → look (((n, d), m) :: s.cn) x = look s.cn x := fun x y => by rw [D.look_cons, if_neg (Ne.symm y)]
  rw [a hn] at D1
  refine ⟨⟨fun x c y w => ?_, fun m' c y => ?_, fun c y => ?_, fun x x' p q y w => D1.inj x x' p q y (by rwa [tt p, tt q] at w),
    fun y hy => ?_, fun y hy x p q => by rw [tt p]; exact D1.ks y hy x p q, fun v c k y => H.plain v c k (by rwa [pl _ (.junk n d) _ nofun] at y),
    fun x y => ⟨(H.drawn x y).1, fun j w => set_ne ((H.drawn x y).2 j w)⟩, fun x c => ⟨fun y => ?_, fun y w => ?_⟩,
    fun y hy => by rw [rw']; exact C.rows y hy, C.opn, fun v c ct y => H.tests v c ct (by rwa [pl _ (.junk n d) _ nofun] at y), H.shut,
    by simp only [show ∀ c, setAt t (.junk n d) (some z) (.plain c) = t (.plain c) from fun c => pl c _ _ nofun]; exact H.apart⟩, H.hid⟩
  · rw [tt y, D1.sec x c y w]
    by_cases q : (x, c) = (n, d)
    · cases q; simp only [whole, h0, if_neg hk, setAt_self, D.look_cons, if_true, Option.map_some, upd]
    · have g1 : setAt t (.junk n d) (some z) (.junk x c) = t (.junk x c) := setAt_ne _ _ fun g => q (by cases g; rfl)
      have g2 : setAt t (.row n d) (some (setCoins z e.m)) (.row x c) = t (.row x c) := setAt_ne _ _ fun g => q (by cases g; rfl)
      have g3 : setAt t (.row n d) (some (setCoins z e.m)) (.junk x c) = t (.junk x c) := setAt_ne _ _ nofun
      simp only [whole, cn _ q, rw', g1, g2, g3]
  · rw [D1.half m' c y, rw']; exact setAt_ne _ _ fun g => ncls_base hn.2 m' (Slot.row.inj g).1.symm
  · rw [D1.out c fun w => y ((C.owned_set h2 _ c).2 ((C.owned_set h1 _ c).1 w)), pl _ (.row n d) _ nofun, pl _ (.junk n d) _ nofun]
  · obtain ⟨p, q, g⟩ := D1.lab y hy
    exact ⟨p.trans (tt ⟨.inr (J.look_of_mem hy), q⟩).symm, q, fun c m' w => g c m' (by
      rwa [show look (((n, d), m) :: s.cn) (y.1, c) = _ from cn _ fun g => J.look_of_mem hy (by cases g; exact hl)] at w)⟩
  · by_cases q : (x, c) = (n, d)
    · cases q; rw [setAt_self]; nofun
    · exact set_ne ((H.both x c).1 (by rwa [show look (((n, d), m) :: s.cn) (x, c) = _ from cn _ q] at y))
  · rw [rw', setAt_ne _ _ fun g => hk (by cases g; exact w)]; exact (H.both x c).2 y w

end E2E.AK
