import Model.AK.OneKemA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s s' : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K}

/-- The state after a new ciphertext, before its handle is pushed; l is empty, or the entry if it is born open. -/
def NSt.enc1 (s : NSt K) (n : KN K) (tk : Tk) (i j : Id) (ek : K.EK) (e : Made K) (l : List (Nat × Made K)) : NSt K :=
  { s with encs := (((n, tk), i, j), (e.ct, .base s.names.length)) :: s.encs, made := (e.p, e.ct, s.names.length) :: s.made
           cn := ((n, .coins tk i j ek), s.names.length) :: s.cn, opn := l ++ s.opn }
theorem At.ne (B : Ledger h s κ o) {g v j cx ct} (A : At g s v j cx ct) : v ≠ .base s.names.length := fun e => by
  obtain ⟨_, _, _, ⟨m, a, b⟩ | ⟨⟨_, a⟩, _⟩⟩ := A <;> rw [e] at a <;> cases a
  exact Nat.lt_irrefl _ (B.made _ _ _ b).2.2.1
theorem Full1.norow (H : Full1 h s t u κ r o) (c) : (KN.base s.names.length, c) ∉ s.rows := fun y => by
  obtain ⟨_, _, b, _⟩ := H.core.rows _ y
  cases c <;> first | cases b | skip
  exact (H.drawn.src.rows _ _ _ _ _ _ y).ne H.ledger rfl
theorem Ledger.noopn (B : Ledger h s κ o) : look s.opn s.names.length = none := Classical.byContradiction fun y =>
  let ⟨_, a⟩ := look_mem y; let ⟨_, _, b⟩ := B.opn _ a; Nat.lt_irrefl _ (B.made _ _ _ b).2.2.1
theorem Ledger.cn_lt (B : Ledger h s κ o) {x m} (y : look s.cn x = some m) : m < s.names.length := by
  obtain ⟨_, _, _, _, _, _, _, _, b, _⟩ := B.cn x.1 x.2 m y
  obtain ⟨m', _, e, c, _⟩ := B.encs _ _ _ _ _ b
  rw [KN.base.inj (Prod.mk.inj e).2]; exact (B.made _ _ _ c).2.2.1
theorem Ledger.kinds (B : Ledger h s κ o) {n} (y : Nm s n) : isTree n ∨ isPair n :=
  (y.1.elim .inl (B.labn n)).elim (fun z => (B.form n z).elim (fun w => by cases n <;> first | exact absurd rfl y.2 | exact w.elim)
    fun w => w.elim (fun ⟨_, _, _, a, _⟩ => absurd (a ▸ rfl) y.2) (·.2)) fun ⟨_, a⟩ => .inl (a ▸ trivial)
section
variable {n : KN K} {tk : Tk} {i j : Id} {ek : K.EK} {e : Made K} {l : List (Nat × Made K)} (hl : ∀ y ∈ l, y = (s.names.length, e))
include hl
theorem enc_look {m} (y : m ≠ s.names.length) : look (l ++ s.opn) m = look s.opn m := by
  rw [look_append, show look l m = none from Classical.byContradiction fun z => let ⟨_, w⟩ := look_mem z; y (Prod.mk.inj (hl _ w)).1]; rfl
theorem enc_shut {a} (y : a ≠ .base s.names.length) : (s.enc1 n tk i j ek e l).Shut a ↔ s.Shut a :=
  exists_congr fun m => and_congr_right fun z => by rw [show look (s.enc1 n tk i j ek e l).opn m = _ from enc_look hl fun w => y (w ▸ z)]
theorem enc_hslot (H : Full1 h s t u κ r o) {a} (y : a ≠ .base s.names.length) (c) : (s.enc1 n tk i j ek e l).hslot a c = s.hslot a c := by
  have k : (s.enc1 n tk i j ek e l).keyOf a = s.keyOf a := by
    cases a <;> first | rfl | skip
    simp only [NSt.keyOf, NSt.enc1]; rw [enc_look hl fun w => y (w ▸ rfl)]
  unfold NSt.hslot NSt.pslot; rw [k]; simp only [NSt.enc1]
  rw [List.find?_append, List.find?_eq_none.2 fun x z w => H.norow c (by have := (of_decide_eq_true w).2; rwa [hl x z] at this)]; rfl
theorem enc_parts (H : Full1 h s t u κ r o) {x} (y : Nm s x) : (s.enc1 n tk i j ek e l).parts x = s.parts x := by
  cases x <;> first | rfl | skip
  obtain ⟨_, a, b, _⟩ := H.ledger.pairs _ _ _ _ _ _ _ y
  simp only [NSt.parts]; rw [enc_hslot hl H (a.ne H.ledger), enc_hslot hl H (b.ne H.ledger)]
theorem enc_hot (B : Ledger h s κ o) {x} (y : Nm s x) : (s.enc1 n tk i j ek e l).Hot x ↔ s.Hot x := by
  rcases B.kinds y with z | z
  · rw [under_hot z, under_hot z]; rfl
  · cases x <;> first | exact z.elim | skip
    obtain ⟨_, a, b, _⟩ := B.pairs _ _ _ _ _ _ _ y
    simp only [NSt.Hot]; rw [enc_shut hl (a.ne B), enc_shut hl (b.ne B)]
omit hl in
theorem enc_shut' {a} (y : (s.enc1 n tk i j ek e l).Shut a) : s.Shut a :=
  let ⟨m, a, b⟩ := y; ⟨m, a, (Option.or_eq_none_iff.1 ((look_append l s.opn m).symm.trans b)).2⟩
theorem enc_core (H : Full1 h s t u κ r o) {t' u' κ' ro'} (C : Core { s with cn := ((n, .coins tk i j ek), s.names.length) :: s.cn } t' u' κ' ro' o)
    (hk : κ' s.names.length = e) (hn : look s.lab n = none) (hr : ∀ c, t' (.row (.base s.names.length) c) = none) {sh}
    (h1 : ∀ y ∈ o.shut, y ∈ sh) (h2 : ∀ y ∈ sh, (y.ct, bytesOf y.k) ∉ o.tests) : Core (s.enc1 n tk i j ek e l) t' u' κ' ro' { o with shut := sh } := by
  have p : ∀ {x}, Nm s x → (s.enc1 n tk i j ek e l).parts x = s.parts x := enc_parts hl H
  have v : ∀ {x}, Nm s x → tv (s.enc1 n tk i j ek e l) t' κ' x = tv s t' κ' x := fun y => by rw [tv_named y.2, tv_named y.2, p y]
  refine { C with
    sec := fun x c a b => by rw [v a]; exact C.sec x c a b, out := fun c y => C.out c fun z => y ?_
    inj := fun x x' a b y z => C.inj x x' a b y (by rwa [v a, v b] at z), lab := fun y hy => ?_
    ks := fun y hy x a b => by rw [v a]; exact C.ks y hy x a b, drawn := fun x a => by rw [p a]; exact C.drawn x a
    rows := fun y hy => ?_, opn := fun y hy => (List.mem_append.1 hy).elim (fun z => by rw [hl y z]; exact hk.symm) (C.opn y)
    shut := h2, hid := fun x a b => ?_ }
  · cases c with
    | pub => exact z
    | key w d => exact z.imp (fun ⟨x, a, b, g⟩ => ⟨x, a, b, (v a).trans g⟩) id
  · obtain ⟨a, b, c⟩ := C.lab y hy
    refine ⟨by rw [v ⟨.inr (J.look_of_mem hy), b⟩]; exact a, b, fun d m z => (enc_look hl fun w => ?_).trans (c d m z)⟩
    have := c d m z; rw [w, show look s.opn s.names.length = none from H.ledger.noopn] at this; cases this
  · obtain ⟨m, a, b, c, d⟩ := C.rows y hy
    exact ⟨m, a, b, c, fun z => h1 _ (d (Option.or_eq_none_iff.1 ((look_append l s.opn m).symm.trans z)).2)⟩
  · obtain ⟨y, j1, j2, j3⟩ := C.hid x a b
    refine ⟨y, by rw [p a]; exact j1, j2, ?_⟩
    cases y <;> first | exact j3 | skip
    exact j3.imp id fun w => (enc_shut hl fun g => (C.drawn x a).2 _ j1 (by rw [g]; exact hr _)).2 w
theorem enc_ledger (B : Ledger h s κ o) {sv y sh} (hs : sv < s.names.length ∧ s.name sv = n ∧ isTree n) (hp : e.p = partyAt tk.1 j)
    (h0 : look s.encs ((n, tk), i, j) = none) (hc : look s.cn (n, .coins tk i j ek) = none) (nd : e.ct ∉ s.decd)
    (ky : o.k.keys e.p = some y ∧ y.1 = ek ∧ K.dec y.2 e.ct = e.k ∧ K.encI y.1 e.m = (e.ct, e.k))
    (h1 : ∀ y ∈ o.shut, y ∈ sh) (h2 : ∀ y ∈ sh, y ∈ o.shut ∨ (y = e ∧ l = [])) (h3 : l = [] → e ∈ sh) :
    Ledger ((.q (.enc sv tk i j e.p), .a (.ct e.ct s.names.length)) :: h) ((s.enc1 n tk i j ek e l).push (.base s.names.length))
      (upd κ s.names.length e) { o with shut := sh } := by
  have M : More1 s (s.enc1 n tk i j ek e l) := ⟨fun _ => List.mem_cons_of_mem _, fun _ y => y, fun x y => (List.mem_cons.1 y).elim (fun z => .inr (z ▸ nd)) .inl⟩
  have k : ∀ {m}, m < s.names.length → upd κ s.names.length e m = κ m := fun y => if_neg (Nat.ne_of_lt y)
  have k0 : upd κ s.names.length e s.names.length = e := if_pos rfl
  have lt : ∀ {i'}, i' < s.names.length → i' < ((s.enc1 n tk i j ek e l).push (.base s.names.length)).names.length := fun y => by
    rw [len_push]; exact Nat.lt_succ_of_lt y
  have np : ∀ {i'}, i' < s.names.length → ((s.enc1 n tk i j ek e l).push (.base s.names.length)).name i' = s.name i' :=
    fun y => nm_push (s := s.enc1 n tk i j ek e l) y
  have nm : ∀ {x}, Nm ((s.enc1 n tk i j ek e l).push (.base s.names.length)) x → Nm s x := fun y => (nm_of_push y).resolve_right fun z => y.2 (z ▸ rfl)
  have up : ∀ y ∈ base h, y ∈ (BQ.enc sv tk i j e.p, BA.ct e.ct s.names.length) :: base h := fun _ => List.mem_cons_of_mem _
  have hd : ∀ {b p c}, Holds s b p c → Holds ((s.enc1 n tk i j ek e l).push (.base s.names.length)) b p c := fun y => (y.more M rfl).push
  refine ⟨B.hf.one rfl fun kd w => by cases w; simp [ShN, D.treeK, isBase], fun x y => (List.mem_append.1 y).elim
      (fun z => (B.form x z).imp id (·.imp (fun ⟨m, p, c, a, b⟩ => ⟨m, p, c, a, M.made _ b⟩) id))
      fun z => .inr (.inl ⟨_, _, _, List.mem_singleton.1 z, List.mem_cons_self⟩),
    fun x y => (B.labn x y).imp (List.mem_append_left _) id, fun a y z => ?_,
    fun sv' tk' i' j' p c a y => (List.mem_cons.1 y).elim (fun g => by
      cases g; exact ⟨hp, holds_new (s := s.enc1 n tk i j ek e l) (.inl ⟨_, rfl, List.mem_cons_self⟩)⟩) fun g => (B.henc _ _ _ _ _ _ _ g).imp id hd,
    fun sv' tk' i' j' p c a y => hd (B.hto _ _ _ _ _ _ _ ((List.mem_cons.1 y).resolve_left fun g => by cases g)),
    fun p c a y => hd (B.hdec _ _ _ ((List.mem_cons.1 y).resolve_left fun g => by cases g)), fun p ct m y => ?_, fun x y => ?_,
    fun x y => (List.mem_append.1 y).elim (fun z => ⟨e.p, e.ct, by rw [hl x z]; exact List.mem_cons_self⟩)
      fun z => let ⟨p, c, w⟩ := B.opn x z; ⟨p, c, M.made _ w⟩, fun n' tk' i' j' x y => ?_, fun n' c m y => ?_,
    fun x y => (B.hot x (nm y)).trans ((hot_eq (s := s.enc1 n tk i j ek e l) (s' := NSt.push (s.enc1 n tk i j ek e l) _) rfl rfl x).trans (enc_hot hl B (nm y))).symm,
    ⟨B.corrupted.1, fun p y => let ⟨z, w⟩ := B.corrupted.2 p y; ⟨z, List.mem_cons_of_mem _ w⟩⟩,
    fun a b i j cx lo hi y => let ⟨p, q, w, z⟩ := B.pairs a b i j cx lo hi (nm y); ⟨p, (q.more M).mono up, (w.more M).mono up, z⟩, B.made0⟩
  · have c : a < s.names.length := Classical.byContradiction fun c => by
      obtain rfl : a = s.names.length := by rw [len_push] at y; exact Nat.le_antisymm (Nat.le_of_lt_succ y) (Nat.le_of_not_lt c)
      rw [show NSt.name _ s.names.length = _ from nm_new (s := s.enc1 n tk i j ek e l) _] at z; exact z
    rw [np c] at z ⊢
    rw [show makers (base (_ :: h)) = makers (base h) ++ [.enc sv tk i j e.p] from rfl, List.getElem?_append_left (B.hf.len ▸ c)]
    exact (B.par a c z).imp id fun ⟨b, d, p1, p2, p3⟩ => ⟨b, d, p1, lt p2, by rw [np p2]; exact p3⟩
  · rcases List.mem_cons.1 y with z | z
    · cases z; rw [k0]
      refine ⟨rfl, rfl, by rw [len_push]; exact Nat.lt_succ_self _, ⟨_, ky.1, ky.2.2⟩, fun w => h3 ?_, _, _, _, _, _, List.mem_cons_self⟩
      cases l with
      | nil => rfl
      | cons x l => exact absurd w (by rw [hl x List.mem_cons_self]; exact J.look_of_mem (e := (s.names.length, e)) List.mem_cons_self)
    · obtain ⟨a, b, c, d, f, sv, tk, i, j, g, w⟩ := B.made p ct m z
      rw [k c]; exact ⟨a, b, lt c, d, fun q => h1 _ (f ((enc_look hl (Nat.ne_of_lt c)).symm.trans q)), sv, tk, i, j, g, up _ w⟩
  · rcases h2 x y with z | ⟨rfl, rfl⟩
    · obtain ⟨m, a, b, c⟩ := B.shut x z
      have d := (B.made _ _ _ a).2.2.1
      exact ⟨m, M.made _ a, (k d).trans b, (enc_look hl (Nat.ne_of_lt d)).trans c⟩
    · exact ⟨_, List.mem_cons_self, k0, B.noopn⟩
  · replace y : look (_ :: s.encs) _ = _ := y
    rw [D.look_cons] at y; split at y
    · rename_i z; cases z; cases y
      exact ⟨_, _, by rw [k0], by rw [k0, ← hp]; exact List.mem_cons_self, hp ▸ ky.1, by rw [ky.2.1]; exact if_pos rfl⟩
    · obtain ⟨m, z, a, b, c, d⟩ := B.encs _ _ _ _ _ y
      exact ⟨m, z, by rw [k (B.cn_lt d)]; exact ⟨a, M.made _ b, c, D.look_keep hc d⟩⟩
  · replace y : look (_ :: s.cn) _ = _ := y
    rw [D.look_cons] at y; split at y
    · rename_i z; cases z; cases y
      exact ⟨tk, i, j, ek, sv, _, _, rfl, by rw [k0]; exact if_pos rfl, lt hs.1, (np hs.1).trans hs.2.1, hs.2.2, List.mem_cons_self⟩
    · obtain ⟨tk', i', j', e', sv', p, a, b1, b2, b3, b4, b5, b6⟩ := B.cn _ _ _ y
      exact ⟨tk', i', j', e', sv', p, a, b1, by rw [k (B.cn_lt y)]; exact D.look_keep h0 b2, lt b3, (np b3).trans b4, b5, up _ b6⟩
end

end E2E.AK
