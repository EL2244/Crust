import TowerProofs.IndexedChildLayout
import TowerProofs.RunBounds
/-! One step for stock keyed BLAKE3 as one random function of (key, whole message), all output blocks shown. Keys are free: a chain starts at the layout's key and the format is read off its first call. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.WholeMessageStep
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqOut
/-- key and message -/
def Wi := D × {m : List K // m.length ≤ 2048}
noncomputable instance : Fintype Wi := have : Finite {m : List K // m.length ≤ 2048} := List.finite_length_le K 2048; @Fintype.ofFinite _ (inferInstanceAs (Finite (D × _)))
instance : Inhabited Wi := ⟨(default, ⟨[], Nat.zero_le _⟩)⟩
def ms (z : Wi) : List K := z.2.1
/-- four words from place o -/
def w4 (m : List K) (o : ℕ) : D := .of (m.getD · 0) o
def dg (e : Wi × Cell) : D := (e.2 0).lo
@[reducible] noncomputable def sig : Sig Wi Cell := ⟨Unit, D, fun _ => (), dg, fun z _ => (range 2048).image (w4 (ms z))⟩
theorem wt : sig.Wt (1 / 2 ^ 256) 2049 2048 where
  p0 := by positivity
  hp x d := by convert cell_density (J := 257) 0 (fun y : Out => y.lo = d) (p := 1 / 2 ^ 256) (by simpa using low_density {d}); rfl
  hw c e := (card_union_le _ _).trans (by rw [if_pos rfl, card_singleton]; exact Nat.add_le_add_left (card_image_le.trans (card_range _).le) 1)
  h0 x := card_image_le.trans (card_range _).le
theorem win {o} (z) (h : o < 2048) : sig.W z () (w4 (ms z) o) := mem_image_of_mem _ (mem_range.2 h)
/-- from a digest down the places r to a message -/
inductive Pa (B : Log Wi Cell) : List ℕ → List K → D → Prop
  | nil {e} : B e → Pa B [] (ms e.1) (dg e)
  | cons {o r e w} : B e → o < 2048 → Pa B r w (w4 (ms e.1) o) → Pa B (o :: r) w (dg e)
/-- hd = the format of a first call; en = step i ends a segment, cm = that segment starts with a root; by table: places from the root down, words of a leaf -/
structure Lay where
  X : Type
  hd : Wi → X
  key : D
  (en cm : X → ℕ → Bool)
  rt : X → ℕ → ℕ → List ℕ
  nw : X → ℕ → ℕ
variable {B C C' : Log Wi Cell} {P : Unit → D → Prop} {α : Type}
theorem Pa.mono (s : ∀ e, C e → C' e) {r w d} (t : Pa C r w d) : Pa C' r w d := by induction t with | nil m => exact .nil (s _ m) | cons m l _ i => exact .cons (s _ m) l i
theorem Pa.cl {r w d} (t : Pa C r w d) (n : sig.Named C P () d) : Pa (sig.Reach C P) r w d := by
  induction t with
  | nil m => exact .nil (Sig.Named.reach n m)
  | cons m l _ i => have r := Sig.Named.reach n m; exact .cons r l (i (.inr ⟨_, r, win _ l⟩))
theorem Pa.uniq (hc : ¬ sig.Col C) {r w w' d} (t : Pa C r w d) : ∀ {d'}, Pa C r w' d' → d = d' → w = w' := by
  induction t with
  | nil m => intro _ u e; cases u with | nil m' => rw [Sig.uniq hc m m' rfl e]
  | cons m _ _ i => intro _ u e; cases u with | cons m' _ u => cases Sig.uniq hc m m' rfl e; exact i u rfl
def seg (f : Bool) (o : List Wi) : List (Itm (List Wi) Wi Cell) := .msg o :: if f then [.root (o.headD default)] else []
theorem seg_mem {f o z r} (m : r ∈ roots (seg f (o ++ [z]))) : r ∈ o ++ [z] := by
  cases f <;> simp only [seg, roots, if_true, Bool.false_eq_true, if_false, List.mem_singleton, List.not_mem_nil] at m
  subst m; cases o <;> exact .head _
def coins (t : List (Itm (List Wi) Wi Cell)) : List Cell := t.filterMap fun | .coin c => some c | _ => none
def wds (o : List Wi) : List K := o.flatMap fun z => (ms z).drop 4
/-- the words between two coins arrive at once and are cut by the lengths of p -/
def norm : IOP (List K) Cell (List K) α → List K → IOP (List Wi) Cell (List K) α
  | .ret a, _ => .ret a
  | .rej, _ => .rej
  | .send n k, b => norm (k (b.take n)) (b.drop n)
  | .commit n k, b => .commit n (norm k (b.drop 4))
  | .coin n k, _ => .coin n fun c => .send 0 fun o => norm (k c) (wds o)
  | .read l i k, b => .read l i fun s => norm (k s) b
def ver (p : IOP (List K) Cell (List K) α) : IOP (List Wi) Cell (List K) α := .send 0 fun o => norm p (wds o)
theorem norm_safe {ε Φ} {p : IOP (List K) Cell (List K) α} {T} (b) (h : p.Safe ε Φ T) : (norm p b).Safe ε Φ T := by
  induction p generalizing T b with
  | ret => exact h
  | rej => trivial
  | send n k ih => exact ih _ _ (h _)
  | commit n k ih => exact fun u => ih _ (h u)
  | coin n k ih => exact le_trans (Fmt.card_mono fun c m s => m fun _ => ih _ _ s) h
  | read l i k ih => exact fun s e => ih _ _ (h s e)
/-- segments and open words of a list of steps -/
def view (en : ℕ → Bool) : List (Wi × Cell) → List (List K × Cell) × List K
  | [] => ([], [])
  | e :: u => let v := view en u; if en u.length then (v.1 ++ [(v.2 ++ (ms e.1).drop 4, e.2)], []) else (v.1, v.2 ++ (ms e.1).drop 4)
namespace Lay
variable (N : Lay)
def Opn (B : Log Wi Cell) (x : N.X) (l : ℕ) (z : Wi) (i : ℕ) (s : List K) : Prop := ∃ w, Pa B (N.rt x l i) w (w4 (ms z) 4) ∧ s = w.take (N.nw x l)
/-- newest call first -/
inductive Tx (C : Log Wi Cell) (x : N.X) : List (Wi × Cell) → Wi → Prop
  | start {z} : N.hd z = x → w4 (ms z) 0 = N.key → Tx C x [] z
  | more {L e z} : Tx C x L e.1 → C e → w4 (ms z) 0 = dg e → dg e ≠ N.key → Tx C x (e :: L) z
def st (x : N.X) : List (Wi × Cell) → List (Itm (List Wi) Wi Cell) × List Wi
  | [] => ([], [])
  | e :: L => if N.en x L.length then ((st x L).1 ++ seg (N.cm x L.length) ((st x L).2 ++ [e.1]) ++ [.coin e.2], []) else ((st x L).1, (st x L).2 ++ [e.1])
variable {N} {x : N.X}
theorem st_mem {r} : ∀ L, r ∈ roots (N.st x L).1 ∨ r ∈ (N.st x L).2 → r ∈ L.map (·.1)
  | [], m => by simp [st, roots] at m
  | e :: L, m => by
    have k : r ∈ (N.st x L).2 ++ [e.1] → r ∈ (e :: L).map (·.1) := fun m => (List.mem_append.1 m).elim (fun m => .tail _ (st_mem L (.inr m))) fun m => List.mem_singleton.1 m ▸ .head _
    rw [st] at m; split at m
    · simp only [roots_append, roots, List.append_nil, List.mem_append (t := roots _), List.not_mem_nil, or_false] at m
      exact m.elim (fun m => .tail _ (st_mem L (.inl m))) fun m => k (seg_mem m)
    · exact m.elim (fun m => .tail _ (st_mem L (.inl m))) k
theorem Tx.mem {L z} (h : N.Tx C x L z) : ∀ e ∈ L, C e := by induction h with | start => nofun | more _ m _ _ i => exact List.forall_mem_cons.2 ⟨m, i⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {L z} (t : N.Tx C x L z) : N.Tx C' x L z := by induction t with | start a b => exact .start a b | more _ m a b i => exact .more i (s _ m) a b
theorem Tx.cl {L z} (h : N.Tx C x L z) (w : sig.Named C P () (w4 (ms z) 0)) : N.Tx (sig.Reach C P) x L z := by
  induction h with
  | start a b => exact .start a b
  | more _ m a b i => have r := Sig.Named.reach (σ := sig) (a ▸ w) m; exact .more (i (.inr ⟨_, r, win _ (by omega)⟩)) r a b
theorem Tx.uniq (hc : ¬ sig.Col C) {x' L L' z} (h : N.Tx C x L z) (h' : N.Tx C x' L' z) : x = x' ∧ L = L' := by
  induction h generalizing L' with
  | start a b => cases h' with
    | start a' => exact ⟨a.symm.trans a', rfl⟩
    | more _ _ c d => exact (d (c.symm.trans b)).elim
  | more _ m a b i => cases h' with
    | start _ c => exact (b (a.symm.trans c)).elim
    | more t m' c => cases Sig.uniq hc m m' rfl (a.symm.trans c); exact (i t).imp_right (congrArg _)
variable (N)
@[reducible] noncomputable def fmt : Fmt sig N.X (List Wi) (List K) where
  R := Wi
  ptr _ _ r c d := sig.W r c d
  Chain C x tr z := ∃ L, N.Tx C x L z ∧ tr = (N.st x L).1 ++ seg (N.cm x L.length) ((N.st x L).2 ++ [z])
  Opens := N.Opn
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨w, t, e⟩ => ⟨w, t.mono s, e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl (.inl (win _ (by omega))), e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d w
    have m := List.mem_of_getElem? m
    rw [roots_append] at m
    obtain rfl | y : r = z ∨ r ∈ L.map (·.1) := (List.mem_append.1 m).elim (fun m => .inr (st_mem L (.inl m))) fun m =>
      (List.mem_append.1 (seg_mem m)).elim (fun m => .inr (st_mem L (.inr m))) fun m => .inl (List.mem_singleton.1 m)
    · exact .inl w
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 y; exact .inr ⟨e, (t.cl (.inl (win _ (by omega)))).mem e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩; obtain ⟨rfl, rfl⟩ := t.uniq hc t'; exact ⟨rfl, rfl⟩
  opens_cl := fun ⟨w, t, e⟩ => ⟨w, t.cl (.inl (win _ (by omega))), e⟩
  opens_uniq hc := by rintro ⟨w, t, rfl⟩ ⟨w', t', rfl⟩; rw [t.uniq hc t' rfl]
variable (B x)
/-- z is step i and starts with the state s -/
def Lk (i : ℕ) (s : D) (z : Wi) : Prop := w4 (ms z) 0 = s ∧ (i = 0 → N.hd z = x)
/-- the steps of one segment, from step i and state s; the cell of its last step -/
inductive Seg : ℕ → D → List Wi → Cell → Prop
  | last {i s z c} : N.Lk x i s z → N.en x i = true → B (z, c) → Seg i s [z] c
  | more {i s z c o c'} : N.Lk x i s z → N.en x i = false → B (z, c) → Seg (i + 1) (c 0).lo o c' → Seg i s (z :: o) c'
/-- acceptance: steps and state before the open segment, its steps, its unread words, the steps that hold roots, whether it has committed; G = words and coin cell of each segment to come -/
inductive Ex : IOP (List K) Cell (List K) α → ℕ → D → List Wi → List K → List Wi → Bool → List (List K × Cell) → α → Prop
  | ret {a i s o b r f} : Ex (.ret a) i s o b r f [] a
  | send {n k i s o b r f G a} : Ex (k (b.take n)) i s o (b.drop n) r f G a → Ex (.send n k) i s o b r f G a
  | commit {n k i s z o b r G a} : Ex k i s (z :: o) (b.drop 4) (r ++ [z]) true G a → Ex (.commit n k) i s (z :: o) b r false G a
  | coin {n k i s o b r G a c} (o') : N.Seg B x i s o c → Ex (k c) (i + o.length) (c 0).lo o' (wds o') r false G a → Ex (.coin n k) i s o b r (N.cm x (i + o.length - 1)) ((wds o, c) :: G) a
  | read {l j k i s o b r f G a u w} : r[l]? = some u → N.Opn B x l u j w → Ex (k w) i s o b r f G a → Ex (.read l j k) i s o b r f G a
/-- the verifier p accepts with output a and segments G, all calls in B -/
def Acc (p : IOP (List K) Cell (List K) α) (G : List (List K × Cell)) (a : α) : Prop := ∃ o, N.Ex B x p 0 N.key o (wds o) [] false G a
/-- the steps (newest first) that lead from the key to a state -/
inductive Walk : List (Wi × Cell) → D → Prop
  | nil : Walk [] N.key
  | cons {e u} : Walk u (w4 (ms e.1) 0) → B e → Walk (e :: u) (dg e)
/-- i steps lead to the state s and close the segments G, whatever the verifier tests -/
def Run (i : ℕ) (G : List (List K × Cell)) (s : D) : Prop := ∃ u, N.Walk B u s ∧ u.length = i ∧ view (N.en x) u = (G, [])
variable {N B x}
theorem Seg.mono (h : ∀ e, C e → C' e) {i s o c} (g : N.Seg C x i s o c) : N.Seg C' x i s o c := by induction g with | last k e m => exact .last k e (h _ m) | more k e m _ i => exact .more k e (h _ m) i
theorem Ex.mono (h : ∀ e, C e → C' e) {p : IOP (List K) Cell (List K) α} {i s o b r f G a} (e : N.Ex C x p i s o b r f G a) : N.Ex C' x p i s o b r f G a := by
  induction e with
  | ret => exact .ret
  | send _ i => exact .send i
  | commit _ i => exact .commit i
  | coin o g _ i => exact .coin o (g.mono h) i
  | read m o _ i => exact .read m (N.fmt.opens_mono h o) i
/-- if a verifier that shows only g of its output accepts with y, the full one accepts with some a, g a = y -/
theorem Ex.unbind {γ} (g : α → γ) {y} {p : IOP (List K) Cell (List K) α} : ∀ {i s o b r f G}, N.Ex C x (p.bind fun a => .ret (g a)) i s o b r f G y → ∃ a, N.Ex C x p i s o b r f G a ∧ g a = y := by
  induction p with
  | ret a => intro _ _ _ _ _ _ _ h; cases h; exact ⟨a, .ret, rfl⟩
  | rej => intro _ _ _ _ _ _ _ h; cases h
  | send n k i => intro _ _ _ _ _ _ _ h; cases h with | send h => exact (i _ h).imp fun _ a => ⟨.send a.1, a.2⟩
  | commit n k i => intro _ _ _ _ _ _ _ h; cases h with | commit h => exact (i h).imp fun _ a => ⟨.commit a.1, a.2⟩
  | coin n k i => intro _ _ _ _ _ _ _ h; cases h with | coin o t h => exact (i _ h).imp fun _ a => ⟨.coin o t a.1, a.2⟩
  | read l j k i => intro _ _ _ _ _ _ _ h; cases h with | read m o h => exact (i _ h).imp fun _ a => ⟨.read m o a.1, a.2⟩
theorem Seg.walk {i s o c} (g : N.Seg C x i s o c) : ∀ u, N.Walk C u s → u.length = i → N.Run C x (i + o.length) ((view (N.en x) u).1 ++ [((view (N.en x) u).2 ++ wds o, c)]) (c 0).lo := by
  induction g with
  | last k e m => rintro u w rfl; exact ⟨_, .cons (e := (_, _)) (k.1 ▸ w) m, rfl, by simp [view, e, wds]⟩
  | more k e m _ i => rintro u w rfl; simpa [view, e, wds, add_assoc, add_comm 1] using i _ (.cons (e := (_, _)) (k.1 ▸ w) m) rfl
theorem Run.nil : N.Run C x 0 [] N.key := ⟨[], .nil, rfl, rfl⟩
theorem Run.snoc {i G s o c} (r : N.Run C x i G s) (g : N.Seg C x i s o c) : N.Run C x (i + o.length) (G ++ [(wds o, c)]) (c 0).lo := by obtain ⟨u, a, b, e⟩ := r; simpa [e] using g.walk u a b
theorem Walk.mono (h : ∀ e, C e → C' e) {u s} (w : N.Walk C u s) : N.Walk C' u s := by induction w with | nil => exact .nil | cons _ m i => exact .cons i (h _ m)
/-- an accepted run shows its steps -/
theorem Ex.run {p : IOP (List K) Cell (List K) α} {i s o b r f G a} (h : N.Ex C x p i s o b r f G a) : ∀ F, N.Run C x i F s → ∃ j, N.Run C x j (F ++ G) ((G.map fun y => (y.2 0).lo).getLastD s) := by
  induction h with
  | ret => exact fun F r => ⟨_, by simpa using r⟩
  | send _ i | commit _ i | read _ _ _ i => exact i
  | coin o g _ i => intro F r; rw [List.map_cons, List.getLastD_cons]; simpa using i _ (r.snoc g)
variable (np : ∀ e, C e → dg e ≠ N.key)
include np
theorem Seg.tx {i s o c} (h : N.Seg C x i s o c) : ∀ L, L.length = i → (∀ z, N.Lk x i s z → N.Tx C x L z) → ∃ L' z, N.Tx C x L' z ∧ C (z, c) ∧
    L'.length + 1 = i + o.length ∧ (N.st x L').1 = (N.st x L).1 ∧ (N.st x L').2 ++ [z] = (N.st x L).2 ++ o ∧ N.en x L'.length = true := by
  induction h with
  | last k e m => rintro L rfl t; exact ⟨L, _, t _ k, m, rfl, rfl, rfl, e⟩
  | @more i s z c o c' k e m g ih =>
    rintro L rfl t
    obtain ⟨L', z', a1, a2, a4, a5, a6, a7⟩ := ih ((z, c) :: L) rfl fun _ q => .more (t _ k) m q.1 (np _ m)
    simp only [st, e, Bool.false_eq_true, if_false, List.append_assoc, List.singleton_append] at a5 a6
    exact ⟨L', z', a1, a2, by rw [a4, List.length_cons]; omega, a5, a6, a7⟩
theorem Ex.acc {p : IOP (List K) Cell (List K) α} {i s o b r f G a} (h : N.Ex C x p i s o b r f G a) :
    ∀ L, L.length = i → (N.st x L).2 = [] → r = roots ((N.st x L).1 ++ seg f o) → (∀ z, N.Lk x i s z → N.Tx C x L z) → ∃ suf, N.fmt.Acc C x (norm p b) ((N.st x L).1 ++ seg f o) suf a ∧ coins suf = G.map (·.2) := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret, rfl⟩
  | send _ ih => exact ih
  | @commit n k i s z o b r G a _ ih =>
    intro L l e q t
    obtain ⟨suf, u⟩ := ih L l e (by simp [q, seg, roots_append, roots]) t
    exact ⟨_, .commit (r := z) (by simpa [seg] using u.1), u.2⟩
  | @coin n k i s o b r G a c o' g _ ih =>
    intro L l e q t
    obtain ⟨L', z, a1, a2, a4, a5, a6, a7⟩ := g.tx np L l t
    rw [e, List.nil_append] at a6
    rw [← a4, Nat.add_sub_cancel] at q ⊢
    have s1 : N.st x ((z, c) :: L') = ((N.st x L).1 ++ seg (N.cm x L'.length) o ++ [.coin c], []) := by rw [st, if_pos a7, a5, a6]
    obtain ⟨suf, u⟩ := ih ((z, c) :: L') a4 (by rw [s1]) (by rw [s1, q]; simp [seg, roots_append, roots]) fun u v => .more a1 a2 v.1 (np _ a2)
    rw [s1] at u
    exact ⟨_, .coin ⟨L', a1, by rw [a5, a6]⟩ a2 (.send u.1), congrArg (c :: ·) u.2⟩
  | read m o _ ih => exact fun L a b c t => (ih L a b c t).imp fun _ k => ⟨.read (c ▸ m) o k.1, k.2⟩
theorem Acc.tr {p : IOP (List K) Cell (List K) α} {G a} (h : N.Acc C x p G a) : ∃ tr, N.fmt.Acc C x (ver p) [] tr a ∧ coins tr = G.map (·.2) := let ⟨_, t⟩ := h; let ⟨_, k⟩ := t.acc np [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1; ⟨_, .send k.1, k.2⟩
omit np
variable (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
/-- The good event: no two calls with one digest, no digest is the key, and every accepted transcript has its conclusion on the tables of the log -/
def Good (D : Finset (Wi × Cell)) : Prop := ¬ sig.Col (· ∈ D) ∧ (∀ e ∈ D, dg e ≠ N.key) ∧ ∀ x tr a, N.fmt.Acc (· ∈ D) x (ver (p x)) [] tr a → Φ x (N.fmt.tabs (· ∈ D) x tr) a
variable {N p Φ}
theorem Good.acc {D G a} (g : N.Good p Φ D) (h : N.Acc (· ∈ D) x (p x) G a) : ∃ tr, (N.fmt.Acc (· ∈ D) x (ver (p x)) [] tr a ∧ coins tr = G.map (·.2)) ∧ Φ x (N.fmt.tabs (· ∈ D) x tr) a := (h.tr g.2.1).imp fun _ t => ⟨t, g.2.2 _ _ _ t.1⟩
theorem or_key {q : Cell → Prop} {ε : ℝ} (z k) (h : (#{y | q y} : ℝ) ≤ ε * Fintype.card Cell) : (#{y | q y ∨ dg (z, y) = k} : ℝ) ≤ (ε + 1 / 2 ^ 256) * Fintype.card Cell := by
  rw [add_mul]; refine le_trans ?_ (add_le_add h (wt.hp z k)); rw [← Nat.cast_add]
  exact Nat.cast_le.2 ((card_le_card fun y m => by simpa only [mem_union, mf, mem_univ, true_and] using m).trans (card_union_le _ _))
/-- One step, any Q -/
theorem rare {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) (Q : ℕ) : (rf Wi Cell).Rare (¬ N.Good p Φ ·) ∅ Q (Q * ε + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) := Ideal.rare _ (fun _ => id) fun A a => by
  rw [Ideal.PrC_empty]
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c ⟨fun k => n (.inl k), fun e m k => n (.inr ⟨e, m, .inr k⟩), fun x tr b k => N.fmt.readout (ver := fun x => ver (p x)) (fun _ _ => .inl) n (fun _ => norm_safe _ (s x)) k⟩).trans
    ((rb_bound (Bad := fun B e => N.fmt.Bad ε (fun x => ver (p x)) Φ B e ∨ dg e = N.key) (ε := ε + 1 / 2 ^ 256) wt (by positivity) (fun B z => by convert or_key z N.key (N.fmt.bad_density _ _ e0 B z)) A a).trans (le_of_eq (by push_cast; ring)))
#print axioms rare
end Lay
end RecursiveVerifier.WholeMessageStep
