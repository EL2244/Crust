import LedgerRules.DefaultMemo
import LedgerRules.StaticEquivalence
/-! The default memo on free terms, all sizes, on the stock and on the diversified KEM. Shown: each pad itself, the ciphertext, fillers. Recipes have no xor and no Decaps;
    the diversified KEM's x (a number) is outside the terms. -/
namespace LedgerRules.ChainCircuits.DefaultFormat
open LedgerRules.Priv List PS
variable {ι : Type} {f : ι → Term}
def oT (lt : Term → Term → Bool) : Ops Term := ⟨Priv.H, .num, lt⟩
def pd (r i : Nat) (ks : List Term) : Term := Priv.H DomainTagNumber.sx (ks ++ [.num (r + 8 * i : Nat)])
/-- an entry: coin H(ovk, a), c = H(coin, b), K = H(coin, d) -/
structure En where
  (a b d : List Term)
  (he r cm hr : Term)
variable (k : Term) (t : Nat) (e : En)
def En.m := Priv.H DomainTagNumber.sm (k :: e.a)
def En.c := Priv.H 301 (e.m k :: e.b)
def En.K := Priv.H 302 (e.m k :: e.d)
def En.h := Priv.H DomainTagNumber.sc [e.c k]
def En.s := pd 5 0 [e.K k, e.he, e.h k]
def En.box := (range (t + 1)).map (pd 3 · [e.r, e.h k])
def En.mid := [pd 6 0 [e.s k, e.cm], pd 1 0 [k, e.h k], pd 7 0 [e.s k, e.cm], pd 2 0 [k, e.h k, e.cm]]
def En.ws := e.c k :: pd 0 0 [e.s k] :: (e.mid k ++ e.box k t)
/-- words 1.. of an entry; word 0 is (j or x, place) under pd 0 0 [s] (PS.half) -/
def En.tail (x : Term → Term → Term) (pk : Term) (pl : List Term) := zipWith x [e.r, e.s k, pk, e.hr] (e.mid k) ++ zipWith x pl (e.box k t) ++ [e.c k]
variable {k t e}
theorem mask_eq {lt} (X : PS Term) (r ks) (l : List Term) : X.mask (oT lt) r ks l = zipWith X.xor l ((range l.length).map (pd r · ks)) :=
  ext_getElem (by simp [mask]) (by simp [mask]; intros; rfl)
theorem entry_S {lt} {X : PS Term} (I : ∀ e m, X.enc e m = ([Priv.H 301 (m :: e)], Priv.H 302 (m :: e))) (y n) (p : Nat) : let o := oT lt
    let e : En := ⟨[X.fp o y.a, n.cm o, .num p], y.a.ek.tail, y.a.ek.tail, o.H DomainTagNumber.se y.a.ek.tail, y.r, n.cm o, hr o y.a.ek y.a.pk⟩
    X.entry o k y n p = .num (X.half o (e.s k) 0 y.a.j + 2 ^ 128 * X.half o (e.s k) 1 p : Nat) :: e.tail k y.text.length X.xor y.a.pk (pack o n.v y.a.j p :: y.text) := by
  simp only [PS.entry, I, mask_eq]; rfl
theorem entry_D {lt} {X : PD Term} (I : ∀ j e m a, (X.enc j e m a).2 = [Priv.H 301 (m :: a :: .num j :: e)]) (J : ∀ m a j p, X.kdf m a j p = Priv.H 302 [m, a, .num j, p])
    (M : ∀ m, X.mu m = m) (ad y n) (p : Nat) : let o := oT lt
    let e : En := ⟨[ad, X.s.fp o y.a, n.cm o, .num p], ad :: .num y.a.j :: y.a.ek.tail, [ad, .num y.a.j, zero o], o.H DomainTagNumber.se (y.a.ek.tail.take 1), y.r, n.cm o, hr o y.a.ek y.a.pk⟩
    ∃ x : Nat, X.entry o k ad y n p = .num (x + 2 ^ 128 * X.s.half o (e.s k) 1 p : Nat) ::
      e.tail k y.text.length X.xor y.a.pk (pack o n.v y.a.j p :: y.text) :=
  ⟨_, by simp only [PD.entry, PD.wrap, PD.coin, PD.ks, I, J, M, mask_eq]; rfl⟩
theorem pd_inj {r i ks r' i' ks'} : pd r i ks = pd r' i' ks' ↔ ks = ks' ∧ r + 8 * i = r' + 8 * i' := by
  simp only [pd, H_inj, true_and]; exact ⟨fun e => by simpa [Int.natCast_inj, -Int.natCast_add] using append_inj' e rfl, fun ⟨a, b⟩ => by rw [a, b]⟩
/-- filler coins; filler i: its words from index lo on, and for the stock KEM a ciphertext -/
def co (ck A : Term) (i j : Nat) := Priv.H DomainTagNumber.sco [Priv.H DomainTagNumber.sco [ck, .num i, .num j], A]
def fil (ck A : Term) (ek : Option (Term × Term → List Term)) (n i : Nat) : List Term := match ek with
  | some g => (range n).map (fun j => co ck A i (j + 3)) ++ [Priv.H 301 (co ck A i 2 :: g (co ck A i 0, co ck A i 1))] | none => (range n).map (co ck A i)
theorem fil_S {X : PS Term} (I : ∀ e m, X.enc e m = ([Priv.H 301 (m :: e)], Priv.H 302 (m :: e))) {ck A i} : X.filler (co ck A i) = fil ck A (some X.ek) (6 + X.t) i := by
  simp only [PS.filler, I, fil]
theorem fil_D {X : PD Term} {ck A i} : X.filler (co ck A i) = fil ck A none X.s.wide i := rfl
/-- the words of a memo: record pads, shut entries, fillers; and what must stay unshown -/
def mw (k g ck A : Term) (t n u : Nat) (ek : Option (Term × Term → List Term)) (es : List En) : List Term := [pd 4 0 [g, A], pd 4 1 [g, A]] ++ es.flatMap (·.ws k t) ++ (range u).flatMap (fil ck A ek n)
def Inner (k ck A : Term) (ek : Option (Term × Term → List Term)) (es : List En) (x : Term) : Prop :=
  (∃ e ∈ es, x ∈ [e.m k, e.K k, e.s k, e.r]) ∨ ∃ i : Nat, (∃ j : Nat, x = Priv.H DomainTagNumber.sco [ck, .num i, .num j]) ∨ ek.isSome ∧ x = co ck A i 2
variable {g ck A : Term} {n u : Nat} {ek : Option (Term × Term → List Term)} {es : List En}
section
variable (w : Words f)
include w
theorem pd_opq {r i ks x} (s : Sec f x) (m : x ∈ ks) : Opq f (pd r i ks) := opq_H w s (mem_append_left _ m)
/-- shut: address, hr, note, place, text may be known -/
theorem shut (a : Sec f k) (b : Sec f e.r) (c : ∀ x, f x ∉ [e.m k, e.K k, e.s k]) : ∀ x ∈ e.ws k t, Opq f x := by
  have m : Sec f (e.m k) := Opq.sec (opq_H w a (.head _)) fun x h => c x (by simp [h])
  have K : Sec f (e.K k) := Opq.sec (opq_H w m (.head _)) fun x h => c x (by simp [h])
  have s : Sec f (e.s k) := Opq.sec (pd_opq w K (.head _)) fun x h => c x (by simp [h])
  simp only [En.ws, En.mid, En.box, cons_append, nil_append, forall_mem_cons, forall_mem_map]
  exact ⟨opq_H w m (.head _), pd_opq w s (.head _), pd_opq w s (.head _), pd_opq w a (.head _), pd_opq w s (.head _), pd_opq w a (.head _), fun _ _ => pd_opq w b (.head _)⟩
/-- a void: key and commitment are opaque under any pk, 0 or a shown key -/
theorem void_opq {lt} {a : Nat} {pk psi v} (s : Sec f ck) : let o := oT lt; let sd := o.H DomainTagNumber.sco [ck, o.num a, zero o, zero o]; let rcm := o.H DomainTagNumber.rcm [sd, psi]
    (∀ x, f x ∉ [sd, rcm]) → Opq f (kOf (val o) rcm pk) ∧ ((∀ x, f x ≠ kOf (val o) rcm pk) → Opq f (Note.cm o ⟨pk, psi, rcm, v⟩)) := by
  intro o sd rcm c
  have q : Opq f (kOf (val o) rcm pk) := opq_H w (Opq.sec (opq_H w (Opq.sec (opq_H w s (.head _)) fun x h => c x (by simp [h]; exact .inl rfl)) (.head _)) fun x h => c x (by simp [h]; exact .inr rfl)) (.head _)
  exact ⟨q, fun d => opq_H w (q.sec d) (.head _)⟩
theorem mw_opq (a : Sec f k) (b : Sec f g) (c : Sec f ck) (r : ∀ e ∈ es, ∃ i : Nat, e.r = Priv.H DomainTagNumber.sco [ck, .num i]) (d : ∀ x, ¬ Inner k ck A ek es (f x)) :
    ∀ x ∈ mw k g ck A t n u ek es, Opq f x := by
  have q : ∀ i j, Opq f (co ck A i j) := fun i j => opq_H w (Opq.sec (opq_H w c (.head _)) fun x h => d x (.inr ⟨i, .inl ⟨j, h⟩⟩)) (.head _)
  simp only [mw, forall_mem_append, forall_mem_cons, mem_flatMap]
  refine ⟨⟨⟨pd_opq w b (.head _), pd_opq w b (.head _), nofun⟩, fun x ⟨e, m, v⟩ => shut w a ?_ (fun y h => d y (.inl ⟨e, m, by simp at h ⊢; rcases h with h | h | h <;> simp [h]⟩)) x v⟩, fun x ⟨i, _, v⟩ => ?_⟩
  · obtain ⟨i, h⟩ := r e m; exact Opq.sec (h ▸ opq_H w c (.head _)) fun y h => d y (.inl ⟨e, m, by simp [h]⟩)
  · cases ek <;> simp only [fil, mem_append, mem_map, mem_singleton] at v
    · obtain ⟨_, _, rfl⟩ := v; exact q _ _
    · obtain ⟨_, _, rfl⟩ | rfl := v
      · exact q _ _
      · exact opq_H w ((q i 2).sec fun y h => d y (.inr ⟨i, .inr ⟨rfl, h⟩⟩)) (.head _)
end
attribute [local simp] DomainTagNumber.sx DomainTagNumber.sco DomainTagNumber.sm DomainTagNumber.sk DomainTagNumber.ck DomainTagNumber.key DomainTagNumber.sc
theorem ws_nodup : (e.ws k t).Nodup := by
  simp [En.ws, En.mid, En.box, En.c, pd_inj, nodup_iff_pairwise_ne, pairwise_map]
  refine ⟨by simp [pd], by omega, by omega, by omega, ?_⟩
  exact nodup_range.imp (by omega)
theorem ws_meet {e' : En} {x} (a : x ∈ e.ws k t) (b : x ∈ e'.ws k t) : e.a = e'.a := by
  simp only [En.ws, En.mid, En.box, mem_append, mem_cons, mem_map, not_mem_nil, or_false] at a b
  rcases a with rfl | rfl | (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases b with b | b | (b | b | b | b) | ⟨_, _, b⟩ <;>
    first | (simp [En.c, pd] at b; done) | (simp [En.s, En.h, En.c, En.K, En.m, pd_inj] at b; first | omega | simp_all)
theorem fil_mem {i x} (h : x ∈ fil ck A ek n i) : (∃ j, x = co ck A i j ∧ (ek.isSome → j ≠ 2)) ∨ ∃ l, x = Priv.H 301 (co ck A i 2 :: l) := by
  cases ek <;> simp only [fil, mem_append, mem_map, mem_singleton] at h
  · obtain ⟨_, _, rfl⟩ := h; exact .inl ⟨_, rfl, nofun⟩
  · obtain ⟨_, _, rfl⟩ | rfl := h; exact .inl ⟨_, rfl, by omega⟩; exact .inr ⟨_, rfl⟩
theorem ws_mem {x} (h : x ∈ e.ws k t) : x = e.c k ∨ ∃ r i ks, x = pd r i ks ∧ r < 8 ∧ r ≠ 4 ∧ r ≠ 5 := by
  simp only [En.ws, En.mid, En.box, mem_append, mem_cons, mem_map, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl, by decide⟩
/-- entries at distinct (fp, cm, place): all words differ -/
theorem mw_nodup (d : (es.map (·.a)).Nodup) : (mw k g ck A t n u ek es).Nodup := by
  refine nodup_append.2 ⟨nodup_append.2 ⟨by simp [pd_inj], pairwise_flatMap.2 ⟨fun _ _ => ws_nodup, (pairwise_map.1 d).imp fun h x a y b e => h (ws_meet a (e ▸ b))⟩, ?_⟩,
    pairwise_flatMap.2 ⟨fun i _ => ?_, nodup_range.imp fun h x a y b e => h ?_⟩, ?_⟩
  · rintro x a _ b rfl; obtain ⟨_, _, b⟩ := mem_flatMap.1 b
    simp only [mem_cons, not_mem_nil, or_false] at a
    rcases ws_mem b with b | ⟨_, _, _, b, _⟩ <;> rcases a with rfl | rfl <;> first | (simp [En.c, pd] at b; done) | (have := (pd_inj.1 b).2; omega)
  · cases ek <;> simp [fil, co, pairwise_append, pairwise_map, Int.natCast_inj] <;> exact nodup_range
  · rintro x a _ b rfl; obtain ⟨_, _, b⟩ := mem_flatMap.1 b
    simp only [mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at a
    rcases fil_mem b with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> rcases a with (a | a) | ⟨_, _, a⟩ <;> first | (simp [co, pd] at a; done) |
      (rcases ws_mem a with a | ⟨_, _, _, a, _⟩ <;> simp [co, pd, En.c, En.m] at a)
  · subst e; rcases fil_mem a with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> rcases fil_mem b with ⟨_, b, _⟩ | ⟨_, b⟩ <;> simp [co, Int.natCast_inj] at b <;> simp [b]
theorem mw_mem {x} (h : x ∈ mw k g ck A t n u ek es) : (∃ l, x = Priv.H 301 l) ∨ (∃ r i ks, x = pd r i ks ∧ r < 8 ∧ r ≠ 5) ∨ ∃ i j, x = co ck A i j ∧ (ek.isSome → j ≠ 2) := by
  simp only [mw, mem_append, mem_cons, not_mem_nil, or_false, mem_flatMap] at h
  rcases h with ((rfl | rfl) | ⟨_, _, a⟩) | ⟨_, _, a⟩
  iterate 2 exact .inr (.inl ⟨_, _, _, rfl, by decide⟩)
  · exact (ws_mem a).imp (⟨_, ·⟩) fun ⟨r, i, l, a, b, _, c⟩ => .inl ⟨r, i, l, a, b, c⟩
  · exact (fil_mem a).elim (fun ⟨j, a⟩ => .inr (.inr ⟨_, j, a⟩)) fun ⟨_, a⟩ => .inl ⟨_, a⟩
/-- The memo. vr is an atom; ck = H(hk, z, view) with z an atom or hk a child of vr. f: all else that is held (addresses, hr, notes, other memos,
    and, for a disclosure or a hostile payee, the whole of the entries outside es); it shows no secret above, no inner word, no word of this memo, and its words are built or opaque.
    Then record pads, shut entries and fillers are equivalent to as many fresh atoms. -/
theorem memo_fresh {a b hk z vw : Term} {la lb : List Term} {p q : Nat} (w : Words f) (ek' : k = Priv.H DomainTagNumber.sk (.seed p :: la)) (eg : g = Priv.H DomainTagNumber.sk (.seed p :: lb))
    (ec : ck = Priv.H DomainTagNumber.ck [hk, z, vw]) (hz : (∃ i j, z = .coin i j ∧ ∀ x, f x ≠ z) ∨ hk = Priv.H DomainTagNumber.key [.seed p, a, b] ∧ ∀ x, f x ≠ hk)
    (r : ∀ e ∈ es, ∃ i : Nat, e.r = Priv.H DomainTagNumber.sco [ck, .num i]) (d : (es.map (·.a)).Nodup) : let l := mw k g ck A t n u ek es
    let F := Sum.elim f l.get; let G := Sum.elim f fun i : Fin l.length => Term.coin q i
    (∀ x, f x ∉ [.seed p, k, g, ck] ∧ ¬ Inner k ck A ek es (f x) ∧ f x ∉ l ∧ ∀ i, f x ≠ .coin q i) →
    (∀ x, Blt F G (f x) (f x) ∨ Opq F (f x) ∧ Opq G (f x)) → SE F G := by
  intro l F G c st
  have m : ∀ i, _ := fun i : Fin l.length => mw_mem (get_mem l i)
  have ne : ∀ y : Term, (∀ x, f x ≠ y) → (∀ l, y ≠ Priv.H 301 l ∧ y ≠ Priv.H DomainTagNumber.sx l ∧ y ≠ Priv.H DomainTagNumber.sco l) → ∀ x, F x ≠ y := fun y a b =>
    fun | .inl x => a x | .inr i => fun h => by rcases m i with ⟨_, v⟩ | ⟨_, _, _, v, _⟩ | ⟨_, _, v, _⟩ <;> have := h.symm.trans v <;>
      first | exact (b _).1 this | exact (b _).2.1 this | exact (b _).2.2 this
  have wF : Words F := fun x a b => ne _ (w · a b) (fun _ => ⟨nofun, nofun, nofun⟩) x
  have sv : Sec F (.seed p) := opq_seed.sec (ne _ (fun x h => (c x).1 (by simp [h])) fun _ => ⟨nofun, nofun, nofun⟩)
  have sk : Sec F k := Opq.sec (ek' ▸ opq_H wF sv (.head _)) (ne _ (fun x h => (c x).1 (by simp [h])) (by simp [ek']))
  have sg : Sec F g := Opq.sec (eg ▸ opq_H wF sv (.head _)) (ne _ (fun x h => (c x).1 (by simp [h])) (by simp [eg]))
  have sc : Sec F ck := by
    refine Opq.sec (ec ▸ ?_) (ne _ (fun x h => (c x).1 (by simp [h])) (by simp [ec]))
    rcases hz with ⟨_, _, rfl, h⟩ | ⟨e, h⟩
    · exact opq_H wF (opq_coin.sec (ne _ h fun _ => ⟨nofun, nofun, nofun⟩)) (by simp)
    · exact opq_H wF (Opq.sec (e ▸ opq_H wF sv (.head _)) (ne _ h (by simp [e]))) (.head _)
  have q : ∀ x ∈ l, Opq F x := mw_opq wF sk sg sc r <| by
    rintro (x | i); exact (c x).2.1
    show ¬ Inner _ _ _ _ _ (l.get i); have v := m i; generalize l.get i = y at v
    rintro (⟨e, me, h⟩ | ⟨_, ⟨_, h⟩ | ⟨s, h⟩⟩)
    · obtain ⟨_, er⟩ := r e me
      simp only [mem_cons, not_mem_nil, or_false, er] at h
      rcases h with rfl | rfl | rfl | rfl <;> rcases v with ⟨_, v⟩ | ⟨_, _, _, v, _⟩ | ⟨_, _, v, _⟩ <;>
        first | (have := (pd_inj.1 v).2; omega) | (simp [En.m, En.K, En.s, pd, co, ec] at v)
    · subst h; rcases v with ⟨_, v⟩ | ⟨_, _, _, v, _⟩ | ⟨_, _, v, _⟩ <;> simp [pd, co] at v
    · subst h; rcases v with ⟨_, v⟩ | ⟨_, _, _, v, _⟩ | ⟨_, _, v, n⟩ <;> simp [pd, co] at v
      exact n s (by omega)
  have iu : ∀ i j, l.get i = l.get j → i = j := fun i j h => Fin.ext ((mw_nodup d).getElem_inj.1 h)
  exact se_of_pres (fun | .inl x => st x | .inr a => .inr ⟨q _ (get_mem ..), opq_coin⟩)
    (fun | .inl _, .inl _, _, e => e | .inl x, .inr a, _, e => ((c x).2.2.1 ((show f x = l.get a from e) ▸ get_mem ..)).elim
         | .inr a, .inl x, _, e => ((c x).2.2.1 ((show l.get a = f x from e) ▸ get_mem ..)).elim | .inr _, .inr _, _, e => iu _ _ e ▸ rfl)
    (fun | .inl _, .inl _, _, e => e | .inl x, .inr a, _, e => ((c x).2.2.2 _ e).elim | .inr a, .inl x, _, e => ((c x).2.2.2 _ e.symm).elim
         | .inr _, .inr _, _, e => Fin.ext (Term.coin.inj e).2 ▸ rfl)
/-- not void: two entries, one told (its r, hr held, with z and the other's hr), the other shut -/
example : let k := Priv.H DomainTagNumber.sk [.seed 0, .num 1]; let ck := Priv.H DomainTagNumber.ck [Priv.H DomainTagNumber.key [.seed 0, .num 3, .num 0], .adv 0, .adv 1]
    let l := mw k (Priv.H DomainTagNumber.sk [.seed 0, .num 2]) ck (.adv 2) 2 8 1 (some fun s => [s.1]) [⟨[.num 5], [.adv 3], [.adv 3], .adv 4, Priv.H DomainTagNumber.sco [ck, .num (2 : Nat)], .adv 5, .adv 6⟩]
    let f : Unit → Term := fun _ => Priv.H DomainTagNumber.sco [ck, .num 1]
    SE (Sum.elim f l.get) (Sum.elim f fun i : Fin l.length => .coin 7 i) := by
  intro k ck l f
  have o : ∀ u : Fin l.length → Term, (∀ i, u i ∈ l ∨ ∃ j, u i = .coin 7 j) → Opq (Sum.elim f u) (f ()) := fun u h => by
    have ne : ∀ y, f () ≠ y → y ∉ l → (∀ j, y ≠ .coin 7 j) → ∀ x, Sum.elim f u x ≠ y := fun y a b c =>
      fun | .inl _ => a | .inr i => fun e => (h i).elim (fun m => b ((show u i = y from e) ▸ m)) fun ⟨j, m⟩ => c j (e.symm.trans m)
    have w : Words (Sum.elim f u) := fun x a b => ne (.cons a b) nofun (fun m => by rcases mw_mem m with ⟨_, v⟩ | ⟨_, _, _, v, _⟩ | ⟨_, _, v, _⟩ <;> cases v) nofun x
    exact opq_H w (Opq.sec (opq_H w (Opq.sec (opq_H w (opq_seed.sec (ne _ nofun (by decide) nofun)) (.head _)) (ne _ (by decide) (by decide) nofun)) (.head _))
      (ne _ (by decide) (by decide) nofun)) (.head _)
  refine memo_fresh (fun _ _ _ => nofun) rfl rfl rfl (.inr ⟨rfl, fun _ => by decide⟩) (forall_mem_singleton.2 ⟨2, rfl⟩) (by simp) (fun _ => ⟨by decide, ?_, by decide, nofun⟩)
    fun _ => .inr ⟨o _ fun _ => .inl (get_mem ..), o _ fun _ => .inr ⟨_, rfl⟩⟩
  simp [Inner, f, ck, co, En.m, En.K, En.s, pd]
/-- insBy a l is a permutation of a :: l; hence (memo_form) Build's memo is par, the masked record, and the entries of its outputs with fillers to one a cell, in some order -/
theorem ins_perm {α} {o : Ops Term} {g : α → Term} {a} : ∀ {l}, insBy o g a l ~ a :: l
  | [] => .rfl | _ :: _ => by rw [insBy]; split; first | exact .rfl | exact (ins_perm.cons _).trans (.swap ..); first | exact (ins_perm.cons _).trans (.swap ..) | exact .rfl
theorem memo_form {lt P vr j v ys q m} {V : Vs Term} (h : V.memo (oT lt) P vr j v (fun i k => (oT lt).H DomainTagNumber.sco [ck, (oT lt).num i, (oT lt).num k]) ys q = some m) : let o := oT lt
    let E := (q.outsAt P).filterMap fun x => (ys.find? (V.s.fits o x.1)).map (V.entry o (V.s.key o vr 1 0) q.hd · x.1 x.2)
    ∃ c l, q.chg o P = some c ∧ l ~ E ++ (range (q.cells.length - E.length)).map (fun i => V.filler (co ck c.psi i)) ∧
      m = V.s.par o :: zipWith V.s.xor [c.rcm, pack o c.v j v.toNat] [pd 4 0 [V.s.key o vr 2 0, c.psi], pd 4 1 [V.s.key o vr 2 0, c.psi]] ++ l.flatten := by
  obtain ⟨c, a, b⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨c, _, a, ?_, (Option.some.inj b).symm⟩
  have : ∀ (g : List Term → Term) l, l.foldr (insBy (oT lt) g) [] ~ l := fun g l => by induction l with | nil => rfl | cons _ _ i => exact ins_perm.trans (i.cons _)
  exact this ..
/-- COINS. The ck of a request reads hk, z and the view; r are its children -/
theorem req_ck {lt P au vr x r j ys q fl} {X : PS Term} (h : X.req (oT lt) P fl au vr x r = some (ck, j, ys, q)) : let o := oT lt
    (∃ l, ck = Priv.H DomainTagNumber.ck [key o vr 3 0, r.z, Priv.H DomainTagNumber.dig (parW o P ++ Priv.H DomainTagNumber.dig [au, r.lane] :: Priv.H DomainTagNumber.mm [X.par o, .num fl.toNat] :: zero o :: l ++ (val o).n (.ofNat r.ins.length) ::
      r.ins.map (·.2.cm o) ++ [zero o, .num r.chg.toNat, zero o] ++ r.to.flatMap fun y => [X.fp o y.1, .num y.2.1.toNat, o.H DomainTagNumber.stx y.2.2])] ∧
      l = [.num r.ext.coin, (val o).pk (ofInt r.pub) (.ofNat r.cap.toNat) (.ofNat x) (.ofNat r.ext.till)]) ∧ ∀ y ∈ ys, ∃ i : Nat, y.r = Priv.H DomainTagNumber.sco [ck, .num i] := by
  simp only [PS.req, draft, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, ⟨_, _, h⟩, rfl, _, rfl, _⟩ := h
  refine ⟨⟨_, ?_, rfl⟩, by simp only [forall_mem_map]; exact fun _ _ => ⟨_, rfl⟩⟩
  repeat' split at h
  all_goals simp only [Option.bind_eq_some_iff, Option.some.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp [flatMap_map, oT, pakV]
/-- own addresses of ask come from the ck of the ask with blanks; equal coin words give equal (chg, ck, i); issue and mintD: equal (key, z, tip) -/
theorem ask_own {lt P au vr x r os r'} {V : Vs Term} (h : ask (oT lt) P V au vr x r os = some r') : let o := oT lt; let tx := replicate V.s.t (zero o)
    ∃ k, V.s.req o P true au vr x { r with to := r.to ++ os.map fun v => (⟨0, zero o, []⟩, v, tx) } = some k ∧
      r'.to = r.to ++ os.zipIdx.map fun y => (self o P V au vr (Priv.H DomainTagNumber.sco [k.1, .num y.2, zero o, zero o, zero o]), y.1, tx) := by
  simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, k, a, rfl⟩ := h; exact ⟨k, a, rfl⟩
theorem own_inj {g' ck' z : Term} {i i' a a' : Nat} (e : Priv.H DomainTagNumber.sco [g, Priv.H DomainTagNumber.sco [ck, .num i, z, z, z], .num a] = Priv.H DomainTagNumber.sco [g', Priv.H DomainTagNumber.sco [ck', .num i', z, z, z], .num a']) :
    g = g' ∧ ck = ck' ∧ i = i' ∧ a = a' := by simpa [Int.natCast_inj, and_assoc] using e
theorem issue_inj {lt} {X Y : PS Term} {k' z z' tip tip'} (e : (oT lt).H DomainTagNumber.sco [X.key (oT lt) k 10 0, z, tip] = (oT lt).H DomainTagNumber.sco [Y.key (oT lt) k' 10 0, z', tip']) :
    k = k' ∧ X.par (oT lt) = Y.par (oT lt) ∧ z = z' ∧ tip = tip' := by simpa [PS.key, oT, and_assoc] using e
end LedgerRules.ChainCircuits.DefaultFormat
#print axioms LedgerRules.ChainCircuits.DefaultFormat.memo_form
#print axioms LedgerRules.ChainCircuits.DefaultFormat.req_ck
#print axioms LedgerRules.ChainCircuits.DefaultFormat.void_opq
#print axioms LedgerRules.ChainCircuits.DefaultFormat.memo_fresh
