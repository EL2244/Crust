import TowerProofs.IndexedChildLayout
import TowerProofs.RunBounds
/-! One step for any layout whose calls carry their class in the constants: a class = one ct word and a side bit read off the input; a call names one value in each other class. Messages are segments of calls. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell w8 part fst)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
def Wf (t : D) : Prop := t.a = 0xBB67AE856A09E667#64 ∧ t.b = 0xA54FF53A3C6EF372#64 ∧ t.d.toNat < 2 ^ 40
def sc (z : In) (n : ℕ) : In := { z with ct := { z.ct with c := .ofNat 64 n } }
/-- the call for output block j -/
def xt (z : In) (j : ℕ) : In := sc z (z.ct.c.toNat + j)
theorem sc_self (z : In) : sc z z.ct.c.toNat = z := by simp [sc]
theorem sc_c (z : In) {n} (h : n < 2 ^ 64) : (sc z n).ct.c.toNat = n := Nat.mod_eq_of_lt h
section
variable (xo : ℕ → Prop)
/-- where xo holds of the rest of the counter, its low 8 bits number the output blocks of one call -/
noncomputable def own (z : In) : In × Fin 257 := if xo (z.ct.c.toNat / 256) then (sc z (z.ct.c.toNat / 256 * 256), ⟨z.ct.c.toNat % 256, by omega⟩) else (z, 0)
theorem own_inj : Function.Injective (own xo) := Function.LeftInverse.injective (g := fun p => xt p.1 p.2) fun z => by
  have := z.ct.c.isLt
  unfold own; split
  · dsimp only; rw [xt, sc_c _ (by omega), Nat.div_add_mod']; exact sc_self z
  · exact sc_self z
noncomputable def bun : Bun ((D × D) ⊕ In × Fin 257) Out In 257 where
  pt z j := if h : ∃ p, own xo p = (z, j) then (.inl (eI h.choose).1, (eI h.choose).2) else (.inr (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg (own xo) (eI.injective (Prod.ext (Sum.inl.inj e.1) e.2))).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Sum.inr.inj e.1)
  Real k := k.isLeft
  own p := own xo (eI.symm (p.1.elim id fun _ => default, p.2))
  own_pt k x r := by
    cases k with
    | inr => cases r
    | inl k => have h : ∃ p, own xo p = own xo (eI.symm (k, x)) := ⟨_, rfl⟩; exact (dif_pos h).trans (congrArg (fun p => ((Sum.inl (eI p).1 : (D × D) ⊕ In × Fin 257), (eI p).2)) (own_inj xo h.choose_spec))
/-- The model: a uniform cipher on 512-bit states under 512-bit keys, asked both ways; a cell shows the cipher's values -/
theorem cell_own (ω z) : (bun xo).cell ω (own xo z).1 (own xo z).2 = ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ := congrArg (fun p => ω p.1 p.2) ((bun xo).own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
/-- calls with their output blocks -/
def prim (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C ((own xo g.1).1, c) ∧ outp g.1.cv (c (own xo g.1).2) = g.2
def Pl (t : D) : Prop := xo (t.c.toNat / 256) → t.c.toNat % 256 = 0
variable {xo}
theorem ent {C : Log In Cell} (z y) (h : Pl xo z.ct) : prim xo C (z, y) → fst C (z, y) := by
  have : own xo z = (z, 0) := by
    unfold own; split; swap; rfl
    have := h ‹_›; exact Prod.ext (by dsimp only; rw [show z.ct.c.toNat / 256 * 256 = z.ct.c.toNat by omega, sc_self]) (Fin.ext this)
  simp only [prim, fst, this, imp_self]
theorem own_xt {z : In} (a : xo (z.ct.c.toNat / 256)) (b : z.ct.c.toNat % 256 = 0) {j : Fin 257} (l : j.1 < 256) : own xo (xt z j) = (z, j) := by
  have := z.ct.c.isLt
  have c : (xt z j).ct.c.toNat = z.ct.c.toNat + j := sc_c _ (by omega)
  have d : (z.ct.c.toNat + j) / 256 = z.ct.c.toNat / 256 := by omega
  rw [own, if_pos (by rwa [c, d])]
  refine Prod.ext ?_ (Fin.ext (by dsimp only; omega))
  dsimp only; rw [c, d, show z.ct.c.toNat / 256 * 256 = z.ct.c.toNat by omega]; exact sc_self z
theorem own_wf {z : In} (h : Wf (own xo z).1.ct) : Wf z.ct := by unfold own at h; split at h <;> exact h
end
/-- Sl = the slice; sd = the side bit; sl t c = the part of a call with constants t that names a call of class c; tg x i = constants of transcript call i < n x; fd = first state;
en = the call ends a segment, cm = that segment starts with a root; by table: the classes from the root down (flag: the block holds data), words -/
structure Lay where
  X : Type
  Sl : D → Prop
  wf : ∀ t, Sl t → Wf t
  xo : ℕ → Prop
  sd : In → Bool
  sl : D → D × Bool → ℕ
  n : X → ℕ
  tg : X → ℕ → D
  inj : ∀ x i x' i', i < n x → i' < n x' → tg x i = tg x' i' → x = x' ∧ i = i'
  ok : ∀ x, ∀ i < n x, Sl (tg x i) ∧ xo ((tg x i).c.toNat / 256) ∧ (tg x i).c.toNat % 256 = 0 ∧ ∀ z, z.ct = tg x i → sd z = false
  fd : X → D
  (en cm : X → ℕ → Bool)
  rt : X → ℕ → ℕ → List ((D × Bool) × Bool)
  nw : X → ℕ → ℕ
namespace Lay
variable (N : Lay)
def cz (z : In) : D × Bool := (z.ct, N.sd z)
def Is (z : In) (t : D × Bool) : Prop := N.cz z = t ∧ N.Sl z.ct ∧ Pl N.xo z.ct
noncomputable def names (z : In) (c : D × Bool) : Finset D := if c = N.cz z then ∅ else {part z (N.sl z.ct c)}
@[reducible] noncomputable def sig : Sig In Cell := ⟨(D × Bool) ⊕ In, D, fun z => if N.Sl z.ct then .inl (N.cz z) else .inr z, fun e => low (e.2 0), fun z c => c.elim (N.names z) fun _ => ∅⟩
theorem win0 (z) : N.sig.win z (N.sig.cls z) = ∅ := by dsimp only; split; exacts [if_pos rfl, rfl]
theorem wt : N.sig.Wt (1 / 2 ^ 256) 1 0 where
  p0 := by positivity
  hp x d := by
    convert cell_density (J := 257) 0 (low · = d) (p := 1 / 2 ^ 256) (le_trans (le_of_eq (congrArg _ (card_equiv (t := {y | y.lo = d}) (outp default) fun _ => by simp [outp]))) (by simpa using low_density {d}))
  hw c e := by
    unfold Sig.forb; split
    · next h => subst h; rw [win0]; simp
    · cases c; swap; simp
      simp only [Sum.elim_inl, names, empty_union]; split <;> simp
  h0 x := by rw [win0]; rfl
/-- a column and the calls above it -/
inductive Pa (B : In × Out → Prop) : List ((D × Bool) × Bool) → List K → D → Prop
  | first {t z y} : N.Is z t.1 → B (z, y) → Pa B [t] (w8 z) y.lo
  | next {t c r z y w} : N.Is z t.1 → c.1 ≠ t.1 → B (z, y) → Pa B (c :: r) w (part z (N.sl z.ct c.1)) → Pa B (t :: c :: r) (if t.2 then w ++ w8 z else w) y.lo
/-- z = the transcript call that holds the root -/
def Opn (B : In × Out → Prop) (x : N.X) (l : ℕ) (z : In) (i : ℕ) (s : List K) : Prop := ∃ c ∈ (N.rt x l i).head?, c.1 ≠ N.cz z ∧ ∃ w, N.Pa B (N.rt x l i) w (part z (N.sl z.ct c.1)) ∧ s = w.take (N.nw x l)
/-- z is call i and holds the state s -/
def Lk (x : N.X) (i : ℕ) (s : D) (z : In) : Prop := i < N.n x ∧ z.ct = N.tg x i ∧ part z (if i = 0 then 1 else N.sl (N.tg x i) (N.tg x (i - 1), false)) = s
/-- newest call first -/
inductive Tx (C : Log In Cell) (x : N.X) : List (In × Cell) → In → Prop
  | start {z} : N.Lk x 0 (N.fd x) z → Tx C x [] z
  | more {L e z} : Tx C x L e.1 → C e → N.Lk x (L.length + 1) (low (e.2 0)) z → Tx C x (e :: L) z
def seg (f : Bool) (o : List In) : List (Itm (List In) In Cell) := .msg o :: if f then [.root (o.headD ⟨default, default, default, default⟩)] else []
/-- the closed segments, and the calls of the open one -/
def st (x : N.X) : List (In × Cell) → List (Itm (List In) In Cell) × List In
  | [] => ([], [])
  | e :: L => if N.en x L.length then ((st x L).1 ++ seg (N.cm x L.length) ((st x L).2 ++ [e.1]) ++ [.coin e.2], []) else ((st x L).1, (st x L).2 ++ [e.1])
variable {N} {B B' : In × Out → Prop} {C C' : Log In Cell} {P : (D × Bool) ⊕ In → D → Prop} {x : N.X}
theorem Pa.mono (s : ∀ z y, Pl N.xo z.ct → B (z, y) → B' (z, y)) {w r d} (t : N.Pa B r w d) : N.Pa B' r w d := by
  induction t with
  | first i m => exact .first i (s _ _ i.2.2 m)
  | next i n m _ ih => exact .next i n (s _ _ i.2.2 m) ih
theorem same (hc : ¬ N.sig.Col C) {z y z' y' t} (m : fst C (z, y)) (m' : fst C (z', y')) (i : N.Is z t) (i' : N.Is z' t) (e : y.lo = y'.lo) : z = z' := by
  obtain ⟨c, m, u⟩ := m; obtain ⟨c', m', u'⟩ := m'; dsimp only at u u'; subst u u'; exact congrArg Prod.fst (Sig.uniq hc m m' (by simp only [i.1, i'.1, i.2.1, i'.2.1, if_true]) e)
theorem rch {z y t} (m : fst C (z, y)) (i : N.Is z t) (n : N.sig.Named C P (.inl t) y.lo) : fst (N.sig.Reach C P) (z, y) ∧ ∀ c, ∀ d ∈ N.names z c, N.sig.Named C P (.inl c) d := by
  obtain ⟨c, m, u⟩ := m; dsimp only at u; subst u; have r := Sig.Named.reach (σ := N.sig) (P := P) (e := (z, c)) (by simp only [i.1, i.2.1, if_true]; exact n) m; exact ⟨⟨c, r, rfl⟩, fun _ _ o => .inr ⟨_, r, o⟩⟩
theorem Pa.cl {w r d} (t : N.Pa (fst C) r w d) (n : ∀ c ∈ r.head?, N.sig.Named C P (.inl c.1) d) : N.Pa (fst (N.sig.Reach C P)) r w d := by
  induction t with
  | first i m => exact .first i (rch m i (n _ rfl)).1
  | next i e m _ ih => have r := rch m i (n _ rfl); exact .next i e r.1 (ih (by rintro _ ⟨⟩; exact r.2 _ _ (by simp [names, i.1, e])))
theorem Pa.uniq (hc : ¬ N.sig.Col C) {w w' r d} (t : N.Pa (fst C) r w d) : ∀ {d'}, N.Pa (fst C) r w' d' → d = d' → w = w' := by
  induction t generalizing w' with
  | first i m => intro _ u e; cases u with | first i' m' => rw [same hc m m' i i' e]
  | next i _ m _ ih => intro _ u e; cases u with | next i' _ m' u => cases same hc m m' i i' e; rw [ih u rfl]
theorem seg_mem {f o z r} (m : r ∈ roots (seg f (o ++ [z]))) : r ∈ o ++ [z] := by
  cases f <;> simp only [seg, roots, if_true, Bool.false_eq_true, if_false, List.mem_singleton, List.not_mem_nil] at m
  subst m; cases o <;> exact .head _
theorem st_mem {r} : ∀ L, r ∈ roots (N.st x L).1 ∨ r ∈ (N.st x L).2 → r ∈ L.map (·.1)
  | [], m => by simp [st, roots] at m
  | e :: L, m => by
    have k : r ∈ (N.st x L).2 ++ [e.1] → r ∈ (e :: L).map (·.1) := fun m => (List.mem_append.1 m).elim (fun m => .tail _ (st_mem L (.inr m))) fun m => List.mem_singleton.1 m ▸ .head _
    rw [st] at m; split at m
    · simp only [roots_append, roots, List.append_nil, List.mem_append (t := roots _), List.not_mem_nil, or_false] at m
      exact m.elim (fun m => .tail _ (st_mem L (.inl m))) fun m => k (seg_mem m)
    · exact m.elim (fun m => .tail _ (st_mem L (.inl m))) k
theorem Tx.is {L z} (h : N.Tx C x L z) : (L.length < N.n x ∧ z.ct = N.tg x L.length) ∧ ∀ e ∈ L, C e := by
  induction h with | start a => exact ⟨⟨a.1, a.2.1⟩, nofun⟩ | more _ m i ih => exact ⟨⟨i.1, i.2.1⟩, List.forall_mem_cons.2 ⟨m, ih.2⟩⟩
theorem Tx.sl {L z} (h : N.Tx C x L z) : N.Sl z.ct := h.is.1.2 ▸ (N.ok _ _ h.is.1.1).1
theorem Tx.cz {L z} (h : N.Tx C x L z) : N.cz z = (N.tg x L.length, false) := Prod.ext h.is.1.2 ((N.ok _ _ h.is.1.1).2.2.2 _ h.is.1.2)
theorem Tx.mono (s : ∀ e, C e → C' e) {L z} (t : N.Tx C x L z) : N.Tx C' x L z := by induction t with | start a => exact .start a | more _ m a ih => exact .more ih (s _ m) a
theorem Tx.cl {L z} (h : N.Tx C x L z) (w : ∀ c, ∀ d ∈ N.names z c, N.sig.Named C P (.inl c) d) : N.Tx (N.sig.Reach C P) x L z := by
  induction h with
  | start a => exact .start a
  | @more L e z t m a ih =>
    have i := t.is.1
    have r : N.sig.Reach C P e := Sig.Named.reach (by
      simp only [t.sl, if_true, ← a.2.2]
      exact w _ _ (by rw [names, t.cz, if_neg fun u => by have := (N.inj _ _ _ _ i.1 a.1 ((congrArg Prod.fst u).trans a.2.1)).2; omega, a.2.1]; exact mem_singleton_self _)) m
    exact .more (ih fun _ _ o => .inr ⟨e, r, o⟩) r a
theorem Tx.uniq (hc : ¬ N.sig.Col C) {L L' z} (h : N.Tx C x L z) (h' : N.Tx C x L' z) : L = L' := by
  induction h generalizing L' with
  | start a => exact (List.length_eq_zero_iff.1 (N.inj _ _ _ _ a.1 h'.is.1.1 (a.2.1.symm.trans h'.is.1.2)).2.symm).symm
  | more t m a ih =>
    have l := (N.inj _ _ _ _ a.1 h'.is.1.1 (a.2.1.symm.trans h'.is.1.2)).2
    cases h' with
    | start => cases l
    | more t' m' a' =>
      have l := Nat.succ.inj l
      cases Sig.uniq hc m m' (by simp only [t.sl, t'.sl, if_true]; rw [t.cz, t'.cz, l]) (a.2.2.symm.trans (l ▸ a'.2.2))
      rw [ih t']
variable (N)
@[reducible] noncomputable def fmt : Fmt N.sig N.X (List In) (List K) where
  R := In
  ptr _ _ r c d := N.sig.W r c d
  Chain C x tr z := ∃ L, N.Tx C x L z ∧ tr = (N.st x L).1 ++ seg (N.cm x L.length) ((N.st x L).2 ++ [z])
  Opens C := N.Opn (fst C)
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨b, c, d, w, t, e⟩ => ⟨b, c, d, w, t.mono fun _ _ _ m => m.imp fun _ u => ⟨s _ u.1, u.2⟩, e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ => .inl, e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d w
    have m := List.mem_of_getElem? m
    rw [roots_append] at m
    obtain rfl | y : r = z ∨ r ∈ L.map (·.1) := (List.mem_append.1 m).elim (fun m => .inr (st_mem L (.inl m))) fun m =>
      (List.mem_append.1 (seg_mem m)).elim (fun m => .inr (st_mem L (.inr m))) fun m => .inl (List.mem_singleton.1 m)
    · exact .inl w
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 y; exact .inr ⟨e, (t.cl fun _ _ => .inl).is.2 e me, w⟩
  chain_uniq hc := by
    rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩
    obtain rfl := (N.inj _ _ _ _ t.is.1.1 t'.is.1.1 (t.is.1.2.symm.trans t'.is.1.2)).1
    obtain rfl := t.uniq hc t'; exact ⟨rfl, rfl⟩
  opens_cl := fun ⟨b, c, d, w, t, e⟩ => ⟨b, c, d, w, t.cl fun _ u => Option.mem_unique c u ▸ .inl (by simp [Sig.W, names, d]), e⟩
  opens_uniq hc := by rintro ⟨b, c, -, w, t, rfl⟩ ⟨b', c', -, w', t', rfl⟩; cases Option.mem_unique c c'; rw [t.uniq hc t' rfl]
end Lay
variable {α : Type} {C : Log In Cell}
/-- message words of a call: by its length; a first block (START) begins with the state -/
def wz (z : In) : List K := ((w8 z).take (z.ct.d.toNat % 2 ^ 32 / 8)).drop (if z.ct.d.getLsbD 32 then 4 else 0)
def wds (o : List In) : List K := o.flatMap wz
def lcv (o : List In) : D := (o.getLast?.map (·.cv)).getD default
/-- the words between two coins arrive at once and are cut by the lengths of p -/
def norm : IOP (List K) Cell (List K) α → List K → D → IOP (List In) Cell (List K) α
  | .ret a, _, _ => .ret a
  | .rej, _, _ => .rej
  | .send n k, b, v => norm (k (b.take n)) (b.drop n) v
  | .commit n k, b, v => .commit n (norm k (b.drop 4) v)
  | .coin n k, _, v => .coin n fun c => .send 0 fun o => norm (k fun j => outp v (c j)) (wds o) (lcv o)
  | .read l i k, b, v => .read l i fun s => norm (k s) b v
def ver (p : IOP (List K) Cell (List K) α) : IOP (List In) Cell (List K) α := .send 0 fun o => norm p (wds o) (lcv o)
theorem norm_safe {ε Φ} {p : IOP (List K) Cell (List K) α} {T} (b v) (h : p.Safe ε Φ T) : (norm p b v).Safe ε Φ T := by
  induction p generalizing T b v with
  | ret => exact h
  | rej => trivial
  | send n k ih => exact ih _ _ _ (h _)
  | commit n k ih => exact fun u => ih _ _ (h u)
  | coin n k ih => exact le_trans (Nat.cast_le.2 (card_le_card_of_injOn (Equiv.piCongrRight fun _ => outp v) (fun c m => mf.2 ⟨mem_univ _, fun s => (mf.1 m).2 fun _ => ih _ _ _ s⟩) (Equiv.injective _).injOn)) h
  | read l i k ih => exact fun s e => ih _ _ _ (h s e)
def Agree (B : In × Out → Prop) (z : In) (y : Out) (c : Cell) : Prop := c 0 = y ∧ ∀ j : Fin 257, j.1 < 256 → ∀ y', B (xt z j, y') → c j = y'
namespace Lay
variable (N : Lay) (B : In × Out → Prop) (x : N.X)
/-- the calls of one segment, from call i and state s; its last call and output -/
inductive Seg : ℕ → D → List In → In → Out → Prop
  | last {i s z y} : N.Lk x i s z → N.en x i = true → B (z, y) → Seg i s [z] z y
  | more {i s z y o z' y'} : N.Lk x i s z → N.en x i = false → B (z, y) → Seg (i + 1) y.lo o z' y' → Seg i s (z :: o) z' y'
/-- acceptance on single calls: calls and state before the open segment, its calls, its unread words, the calls that hold roots, whether it has committed -/
inductive Ex : IOP (List K) Cell (List K) α → ℕ → D → List In → List K → List In → Bool → α → Prop
  | ret {a i s o b r f} : Ex (.ret a) i s o b r f a
  | send {n k i s o b r f a} : Ex (k (b.take n)) i s o (b.drop n) r f a → Ex (.send n k) i s o b r f a
  | commit {n k i s z o b r a} : Ex k i s (z :: o) (b.drop 4) (r ++ [z]) true a → Ex (.commit n k) i s (z :: o) b r false a
  | coin {n k i s o b r a z y} (o') : N.Seg B x i s o z y → (∀ c, Agree B z y c → Ex (k c) (i + o.length) y.lo o' (wds o') r false a) → Ex (.coin n k) i s o b r (N.cm x (i + o.length - 1)) a
  | read {l j k i s o b r f a u w} : r[l]? = some u → N.Opn B x l u j w → Ex (k w) i s o b r f a → Ex (.read l j k) i s o b r f a
/-- the verifier p accepts with output a, all calls in B -/
def Acc (p : IOP (List K) Cell (List K) α) (a : α) : Prop := ∃ o, N.Ex B x p 0 (N.fd x) o (wds o) [] false a
variable {N x}
theorem Lk.pl {i s z} (h : N.Lk x i s z) : Pl N.xo z.ct := fun _ => h.2.1 ▸ (N.ok _ _ h.1).2.2.1
theorem Seg.tx {i s o z y} (h : N.Seg (prim N.xo C) x i s o z y) : ∀ L, L.length = i → (∀ z, N.Lk x i s z → N.Tx C x L z) → ∃ L' c, N.Tx C x L' z ∧ C (z, c) ∧ outp z.cv (c 0) = y ∧
    L'.length + 1 = i + o.length ∧ (N.st x L').1 = (N.st x L).1 ∧ (N.st x L').2 ++ [z] = (N.st x L).2 ++ o ∧ N.en x L'.length = true ∧ o.getLast? = some z := by
  induction h with
  | last k e m => rintro L rfl t; obtain ⟨c, m, u⟩ := ent _ _ k.pl m; exact ⟨L, c, t _ k, m, u, rfl, rfl, rfl, e, rfl⟩
  | @more i s z y o z' y' k e m g ih =>
    rintro L rfl t; obtain ⟨c, m', u⟩ := ent _ _ k.pl m; dsimp only at u m'; subst u
    obtain ⟨L', c', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih ((z, c) :: L) rfl fun _ q => .more (t _ k) m' q
    simp only [st, e, Bool.false_eq_true, if_false, List.append_assoc, List.singleton_append] at a5 a6
    exact ⟨L', c', a1, a2, a3, by rw [a4, List.length_cons]; omega, a5, a6, a7, by cases o; cases a8; rwa [List.getLast?_cons_cons]⟩
theorem Ex.acc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {p : IOP (List K) Cell (List K) α} {i s o b r f a} (h : N.Ex (prim N.xo C) x p i s o b r f a) :
    ∀ L, L.length = i → (N.st x L).2 = [] → r = roots ((N.st x L).1 ++ seg f o) → (∀ z, N.Lk x i s z → N.Tx C x L z) → ∃ suf, N.fmt.Acc C x (norm p b (lcv o)) ((N.st x L).1 ++ seg f o) suf a := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret⟩
  | send _ ih => exact ih
  | @commit n k i s z o b r a _ ih =>
    intro L l e q t
    obtain ⟨suf, u⟩ := ih L l e (by simp [q, seg, roots_append, roots]) t
    exact ⟨_, .commit (r := z) (by simpa [seg] using u)⟩
  | @coin n k i s o b r a z y o' g _ ih =>
    intro L l e q t
    obtain ⟨L', c, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := g.tx L l t
    rw [e, List.nil_append] at a6
    rw [← a4, Nat.add_sub_cancel] at q ⊢
    have ok := N.ok _ _ a1.is.1.1; rw [← a1.is.1.2] at ok
    have s1 : N.st x ((z, c) :: L') = ((N.st x L).1 ++ seg (N.cm x L'.length) o ++ [.coin c], []) := by rw [st, if_pos a7, a5, a6]
    obtain ⟨suf, u⟩ := ih (fun j => outp z.cv (c j)) ⟨rfl, fun j w y' ⟨c', m', e'⟩ => by
        simp only [own_xt ok.2.1 ok.2.2.1 w] at m' e'; exact fn z c' c m' a2 ▸ e'⟩ ((z, c) :: L') a4 (by rw [s1]) (by rw [s1, q]; simp [seg, roots_append, roots]) fun u v => .more a1 a2 (a4 ▸ v)
    rw [s1] at u
    rw [show lcv o = z.cv by rw [lcv, a8]; rfl]
    exact ⟨_, .coin ⟨L', a1, by rw [a5, a6]⟩ a2 (.send u)⟩
  | read m o _ ih => exact fun L a b c t => (ih L a b c t).imp fun _ k => .read (c ▸ m) (have ⟨b, c, d, w, t, e⟩ := o; ⟨b, c, d, w, t.mono ent, e⟩) k
variable (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
/-- Every run that accepts on calls of the log has its conclusion on the tables that the log holds -/
def Know (D : Finset (In × Cell)) : Prop := ∀ x a, N.Acc (prim N.xo (· ∈ D)) x (p x) a → ∃ tr, N.fmt.Acc (· ∈ D) x (ver (p x)) [] tr a ∧ Φ x (N.fmt.tabs (· ∈ D) x tr) a
variable {N p Φ}
theorem wf_density : (#{x : Out | Wf x.hi} : ℝ) ≤ 1 / 2 ^ 152 * Fintype.card Out := by
  have : #{x : Out | Wf x.hi} ≤ #(((univ : Finset (D × K)) ×ˢ range (2 ^ 40)).image fun p => Out.mk p.1.1 ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, p.1.2, .ofNat 64 p.2⟩) := card_le_card fun x m => by
    obtain ⟨a, b, c⟩ := (mf.1 m).2
    exact mem_image.2 ⟨((x.lo, x.hi.c), x.hi.d.toNat), mem_product.2 ⟨mem_univ _, mem_range.2 c⟩, by rw [← a, ← b]; simp⟩
  refine (Nat.cast_le.mpr (this.trans card_image_le)).trans (le_of_eq ?_)
  rw [card_product, card_range, card_univ, Fintype.card_prod, card_O, card_D, card_K, ← pow_add, ← pow_add, Nat.cast_pow, Nat.cast_pow, show 512 = 152 + (256 + 64 + 40) from rfl, pow_add _ 152]; field_simp; norm_num
/-- One step on the slice: ρ (Q e + Q^2 / 2^257); calls off the slice are free -/
theorem know {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 1 / 2 ^ 152 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ (In × Cell) β) (hQ : ∀ ω, (A.calls ((bun N.xo).ideal.ans ω)).length ≤ Q) :
    (bun N.xo).ideal.Pr (fun ω => ¬ N.Know p Φ ((bun N.xo).ideal.log ω A ∅)) ≤ ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := (bun N.xo).step (R := N.sig.Rb (N.fmt.Bad ε (fun x => ver (p x)) Φ)) (u := ε) (v := 1 / 2 ^ 256) e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := N.wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this; exact this) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (wf_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : N.Sl ((bun N.xo).own (k, v)).1.ct := by
        by_contra g
        refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.sl
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      exact own_wf (N.wf _ this)
  refine ((bun N.xo).ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c fun x a ⟨o, t⟩ => ?_).trans (le_of_eq (by ring))
  have g := (bun N.xo).ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  obtain ⟨suf, k⟩ := t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] rfl rfl rfl fun _ => .start
  exact ⟨_, .send k, N.fmt.readout (ver := fun x => ver (p x)) (fun _ _ => id) n (fun _ => norm_safe _ _ (s x)) (.send k)⟩
/-- the same at every moment of the run -/
theorem rare {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 1 / 2 ^ 152 ≤ ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 131) : (bun N.xo).ideal.Rare (¬ N.Know p Φ ·) ∅ Q (ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  Ideal.rare _ (fun _ => id) fun A a => by rw [Ideal.PrC_empty]; exact know s e0 q0 A a
#print axioms know
#print axioms rare
end Lay
end RecursiveVerifier.Tag
