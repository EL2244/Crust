import Aggregate.Kernel.Proof.Literals
import Aggregate.Kernel.Proof.ProductDefs
/-! # A run cut into pieces

`Ev p c a c'` says that the program `p`, run from the state `c`, gives `a` and leaves `c'`. The kernel tests each
piece, and the rules join pieces. -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths

structure Ev {α : Type} (p : M Q α) (c : Sh Q) (a : α) (c' : Sh Q) : Prop where
  eq : p c = (a, c')

def stt (pend : List (Lc Q)) (nP nG nL words units nand : Nat) : Sh Q :=
  ⟨[], [], [], pend, [], [], nP, nG, nL, words, units, nand, false⟩

@[reducible] def iA : Add Q := ⟨fAdd⟩
@[reducible] def iM : Mul Q := ⟨fMul⟩

noncomputable section

def none' {α : Type} (l : List α) : Bool := List.rec true (fun _ _ _ => false) l

theorem none'_eq {α : Type} : ∀ {l : List α}, none' l = true → l = []
  | [], _ => rfl
  | _ :: _, h => nomatch h

def stEq (s : Sh Q) (pend : List (Lc Q)) (nP nG nL words units nand : Nat) : Bool :=
  both (cond s.bad false true) <| both (none' s.plain) <| both (none' s.grp) <| both (none' s.lin) <|
  both (Eqb.test s.pend pend) <| both (none' s.ran) <| both (none' s.ands) <| both (Nat.beq s.nP nP) <|
  both (Nat.beq s.nG nG) <| both (Nat.beq s.nL nL) <| both (Nat.beq s.words words) <|
  both (Nat.beq s.units units) (Nat.beq s.nand nand)

theorem stEq_eq {s : Sh Q} {pend nP nG nL words units nand}
    (h : stEq s pend nP nG nL words units nand = true) : s = stt pend nP nG nL words units nand := by
  simp only [stEq, both_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc⟩ := h
  cases s
  simp only [stt, Sh.mk.injEq]
  refine ⟨none'_eq h1, none'_eq h2, none'_eq h3, Eqb.sound _ _ h4, none'_eq h5, none'_eq h6,
    Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9,
    Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hc, ?_⟩
  rename_i b; cases b
  · rfl
  · exact nomatch h0

variable {α β ι : Type}

def chk (I : Lit α) (p : M Q α) (c : Sh Q) (l : α) (pend : List (Lc Q)) (nP nG nL words units nand : Nat) : Bool :=
  Prod.rec (fun a s => both (stEq s pend nP nG nL words units nand) (I.test a l)) (p c)

theorem piece (I : Lit α) (p : M Q α) (c : Sh Q) (l : α) {pend nP nG nL words units nand}
    (h : chk I p c l pend nP nG nL words units nand = true) :
    Ev p c (I.put (p c).1 l) (stt pend nP nG nL words units nand) :=
  ⟨Prod.ext (I.sound _ _ (both_iff.1 h).2).symm (stEq_eq (both_iff.1 h).1)⟩

theorem pieceT (I : Lit α) (p : T Q α) (t : Tr Q) (c : Sh Q) (l : α) (lt : Tr Q)
    {pend nP nG nL words units nand}
    (h : chk (@litProd _ _ I inferInstance) (p t) c (l, lt) pend nP nG nL words units nand = true) :
    Ev (p t) c (I.put (p t c).1.1 l, Lit.put (p t c).1.2 lt) (stt pend nP nG nL words units nand) :=
  piece _ (p t) c (l, lt) h

theorem litEq (I : Lit α) (a l : α) (h : I.test a l = true) : a = I.put a l := (I.sound a l h).symm

end

variable {α β ι : Type} {c c₁ c₂ : Sh Q} {t t₁ : Tr Q}

theorem Ev.of_eq {p q : M Q α} {a} (e : p = q) (h : Ev q c a c₁) : Ev p c a c₁ := e ▸ h
theorem Ev.of_eqT {p q : T Q α} {a} (e : p = q) (h : Ev (q t) c a c₁) : Ev (p t) c a c₁ := e ▸ h
theorem Ev.sub (B : β → M Q α) {x y : β} {a} (e : x = y) (h : Ev (B y) c a c₁) : Ev (B x) c a c₁ := e ▸ h
theorem Ev.val {p : M Q α} {a b} (h : Ev p c a c₁) (e : a = b) : Ev p c b c₁ := e ▸ h
theorem Ev.pureM {a : α} : Ev (pure a : M Q α) c a c := ⟨rfl⟩
theorem Ev.pureT {a : α} : Ev ((pure a : T Q α) t) c (a, t) c := ⟨rfl⟩

theorem Ev.bindM {p : M Q α} {f : α → M Q β} {a b} (h : Ev p c a c₁) (k : Ev (f a) c₁ b c₂) :
    Ev (p >>= f) c b c₂ := ⟨by
  show (match p c with | (a, s) => f a s) = _
  rw [h.eq]; exact k.eq⟩

theorem Ev.bindT {p : T Q α} {f : α → T Q β} {a b} (h : Ev (p t) c (a, t₁) c₁)
    (k : Ev (f a t₁) c₁ b c₂) : Ev ((p >>= f) t) c b c₂ :=
  ⟨(Ev.bindM (f := fun x : α × Tr Q => f x.1 x.2) h k).eq⟩

theorem Ev.liftT {p : M Q α} {a} (h : Ev p c a c₁) : Ev (lift p t) c (a, t) c₁ := Ev.bindM h Ev.pureM

theorem Ev.pos {b : Prop} [Decidable b] {p q : M Q α} {a} (e : b) (h : Ev p c a c₁) :
    Ev (ite b p q) c a c₁ := (if_pos e).symm ▸ h
theorem Ev.neg {b : Prop} [Decidable b] {p q : M Q α} {a} (e : ¬ b) (h : Ev q c a c₁) :
    Ev (ite b p q) c a c₁ := (if_neg e).symm ▸ h
theorem Ev.posT {b : Prop} [Decidable b] {p q : T Q α} {a} (e : b) (h : Ev (p t) c a c₁) :
    Ev (ite b p q t) c a c₁ := (if_pos e).symm ▸ h
theorem Ev.negT {b : Prop} [Decidable b] {p q : T Q α} {a} (e : ¬ b) (h : Ev (q t) c a c₁) :
    Ev (ite b p q t) c a c₁ := (if_neg e).symm ▸ h

theorem drop_cut (l : List ι) (i n : Nat) : l.drop i = (l.drop i).take n ++ l.drop (i + n) := by
  rw [← List.drop_drop, List.take_append_drop]

theorem drop_one {l : List ι} {i : Nat} {x : ι} (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons a

theorem seq_app {f : ι → M Q α} : ∀ {l m : List ι} {c a b}, Ev (seq f l) c a c₁ → Ev (seq f m) c₁ b c₂ →
    Ev (seq f (l ++ m)) c (a ++ b) c₂
  | [], _, _, _, _, h, k => by cases h.eq; exact k
  | i :: l, m, c, a, b, h, k => by
    have e : a = (f i c).1 :: (seq f l (f i c).2).1 := (congrArg Prod.fst h.eq).symm
    have e' : (seq f l (f i c).2).2 = c₁ := congrArg Prod.snd h.eq
    subst e
    exact Ev.bindM ⟨rfl⟩ (Ev.bindM (seq_app ⟨Prod.ext rfl e'⟩ k) Ev.pureM)

theorem seqT_app {f : ι → T Q α} : ∀ {l m : List ι} {t c a b t₂}, Ev (seqT f l t) c (a, t₁) c₁ →
    Ev (seqT f m t₁) c₁ (b, t₂) c₂ → Ev (seqT f (l ++ m) t) c (a ++ b, t₂) c₂
  | [], _, _, _, _, _, _, h, k => by cases h.eq; exact k
  | i :: l, m, t, c, a, b, t₂, h, k => by
    have e : a = (f i t c).1.1 :: (seqT f l (f i t c).1.2 (f i t c).2).1.1 :=
      (congrArg (fun x => x.1.1) h.eq).symm
    have e₁ : (seqT f l (f i t c).1.2 (f i t c).2).1.2 = t₁ := congrArg (fun x => x.1.2) h.eq
    have e' : (seqT f l (f i t c).1.2 (f i t c).2).2 = c₁ := congrArg Prod.snd h.eq
    subst e
    exact Ev.bindT ⟨rfl⟩ (Ev.bindT (seqT_app ⟨Prod.ext (Prod.ext rfl e₁) e'⟩ k) Ev.pureT)

theorem turns_app {f : α → ι → M Q α} : ∀ {l m : List ι} {c x a b}, Ev (turns f l x) c a c₁ →
    Ev (turns f m a) c₁ b c₂ → Ev (turns f (l ++ m) x) c b c₂
  | [], _, _, _, _, _, h, k => by cases h.eq; exact k
  | i :: l, m, c, x, a, b, h, k => Ev.bindM ⟨rfl⟩ (turns_app (x := (f x i c).1) ⟨h.eq⟩ k)

theorem turnsT_app {f : α → ι → T Q α} : ∀ {l m : List ι} {t c x a b}, Ev (turnsT f l x t) c (a, t₁) c₁ →
    Ev (turnsT f m a t₁) c₁ b c₂ → Ev (turnsT f (l ++ m) x t) c b c₂
  | [], _, _, _, _, _, _, h, k => by cases h.eq; exact k
  | i :: l, m, t, c, x, a, b, h, k =>
    Ev.bindT ⟨rfl⟩ (turnsT_app (x := (f x i t c).1.1) (t := (f x i t c).1.2) ⟨h.eq⟩ k)

variable {l : List ι} {i j : Nat} {x : ι}

theorem Ev.seq0 {f : ι → M Q α} {a} (h : Ev (seq f (l.drop 0)) c a c₁) : Ev (seq f l) c a c₁ := h
theorem Ev.seqT0 {f : ι → T Q α} {a} (h : Ev (seqT f (l.drop 0) t) c a c₁) : Ev (seqT f l t) c a c₁ := h
theorem Ev.turns0 {f : α → ι → M Q α} {z a} (h : Ev (turns f (l.drop 0) z) c a c₁) :
    Ev (turns f l z) c a c₁ := h
theorem Ev.turnsT0 {f : α → ι → T Q α} {z a} (h : Ev (turnsT f (l.drop 0) z t) c a c₁) :
    Ev (turnsT f l z t) c a c₁ := h

theorem Ev.seqCut (n : Nat) {f : ι → M Q α} {a b} (h : Ev (seq f ((l.drop i).take n)) c a c₁)
    (e : j = i + n) (k : Ev (seq f (l.drop j)) c₁ b c₂) : Ev (seq f (l.drop i)) c (List.append a b) c₂ := by
  subst e; rw [drop_cut l i n]; exact seq_app h k
theorem Ev.seqOne {f : ι → M Q α} {a b} (g : l[i]? = some x) (h : Ev (f x) c a c₁)
    (e : j = i + 1) (k : Ev (seq f (l.drop j)) c₁ b c₂) : Ev (seq f (l.drop i)) c (a :: b) c₂ := by
  subst e; rw [drop_one g]; exact Ev.bindM h (Ev.bindM k Ev.pureM)
theorem Ev.seqTCut (n : Nat) {f : ι → T Q α} {a b t₂} (h : Ev (seqT f ((l.drop i).take n) t) c (a, t₁) c₁)
    (e : j = i + n) (k : Ev (seqT f (l.drop j) t₁) c₁ (b, t₂) c₂) :
    Ev (seqT f (l.drop i) t) c (List.append a b, t₂) c₂ := by
  subst e; rw [drop_cut l i n]; exact seqT_app h k
theorem Ev.seqTOne {f : ι → T Q α} {a b t₂} (g : l[i]? = some x) (h : Ev (f x t) c (a, t₁) c₁)
    (e : j = i + 1) (k : Ev (seqT f (l.drop j) t₁) c₁ (b, t₂) c₂) :
    Ev (seqT f (l.drop i) t) c (a :: b, t₂) c₂ := by
  subst e; rw [drop_one g]; exact Ev.bindT h (Ev.bindT k Ev.pureT)
theorem Ev.turnsCut (n : Nat) {f : α → ι → M Q α} {z a b} (h : Ev (turns f ((l.drop i).take n) z) c a c₁)
    (e : j = i + n) (k : Ev (turns f (l.drop j) a) c₁ b c₂) : Ev (turns f (l.drop i) z) c b c₂ := by
  subst e; rw [drop_cut l i n]; exact turns_app h k
theorem Ev.turnsOne {f : α → ι → M Q α} {z a b} (g : l[i]? = some x) (h : Ev (f z x) c a c₁)
    (e : j = i + 1) (k : Ev (turns f (l.drop j) a) c₁ b c₂) : Ev (turns f (l.drop i) z) c b c₂ := by
  subst e; rw [drop_one g]; exact Ev.bindM h k
theorem Ev.turnsTCut (n : Nat) {f : α → ι → T Q α} {z a b}
    (h : Ev (turnsT f ((l.drop i).take n) z t) c (a, t₁) c₁)
    (e : j = i + n) (k : Ev (turnsT f (l.drop j) a t₁) c₁ b c₂) : Ev (turnsT f (l.drop i) z t) c b c₂ := by
  subst e; rw [drop_cut l i n]; exact turnsT_app h k
theorem Ev.turnsTOne {f : α → ι → T Q α} {z a b} (g : l[i]? = some x) (h : Ev (f z x t) c (a, t₁) c₁)
    (e : j = i + 1) (k : Ev (turnsT f (l.drop j) a t₁) c₁ b c₂) : Ev (turnsT f (l.drop i) z t) c b c₂ := by
  subst e; rw [drop_one g]; exact Ev.bindT h k

end Aggregate.Iop.Fidelity.Kernel
