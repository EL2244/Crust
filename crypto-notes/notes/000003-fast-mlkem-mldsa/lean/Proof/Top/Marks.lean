import Proof.Top.Quiet
/-! # Atoms computed from public atoms are public -/
namespace PQ.Top
open NistP.Edge Isa.Sym

/-- The strings and atoms on which a term depends, as the value of an atom and as a condition. -/
structure Deps (N : Type) where
  made : N → Option (List Str × List Nat)
  holds : N → Option (List Str × List Nat)

variable {N : Type}

def openStr (D : List Seg) (m : Trie Unit) : Str → Bool
  | [] => true
  | .const .. :: r => openStr D m r
  | .seg s :: r => ((m.get s.a).isSome || D.any fun d => Nat.beq d.a s.a && Nat.ble d.lo s.lo && Nat.ble (s.lo + s.n) (d.lo + d.n)) && openStr D m r
  | _ => false

def openDeps (D : List Seg) (m : Trie Unit) : Option (List Str × List Nat) → Bool
  | some x => x.1.all (openStr D m) && x.2.all fun a => (m.get a).isSome
  | none => false

def openNode (G : Deps N) (D : List Seg) (m : Trie Unit) : Node N → Bool
  | .free => false
  | .bin _ _ a b => openStr D m a && openStr D m b
  | .cast _ _ a => openStr D m a
  | .ext n => openDeps D m (G.made n)

def marksOf (G : Deps N) (S : St N) (D : List Seg) : List (Nat × Node N) → Trie Unit
  | [] => D.foldr (fun d m => bif Nat.beq d.n 0 then m.set d.a () else m) .nil
  | e :: r => let m := marksOf G S D r
    bif (S.tab.get e.1).any (openNode G D m ·.node) then m.set e.1 () else m

def Deps.str (G : Deps N) (S : St N) (D : List Seg) (x : Str) : Bool := openStr D (marksOf G S D S.rev) x

def openCond (G : Deps N) (D : List Seg) (m : Trie Unit) : Cond N → Bool
  | .tt => true
  | .zero x => openStr D m x
  | .same x y | .lt x y | .eq x y => openStr D m x && openStr D m y
  | .sat n => openDeps D m (G.holds n)
  | .not c => openCond G D m c
  | .and c d => openCond G D m c && openCond G D m d

def Deps.cond (G : Deps N) (S : St N) (D : List Seg) (c : Cond N) : Bool := openCond G D (marksOf G S D S.rev) c

def Agree (τ υ : List Bytes) (x : List Str × List Nat) : Prop :=
  (∀ l ∈ x.1, l.bytes τ = l.bytes υ) ∧ ∀ a ∈ x.2, τ.getD a [] = υ.getD a []

structure Deps.Ok (G : Deps N) (Y Y' : Sem N) (A : List Bytes → List Bytes → Prop) : Prop where
  made : ∀ {n x τ υ a b}, G.made n = some x → A τ υ → Agree τ υ x → Y.Sat n τ a → Y'.Sat n υ b → a = b
  holds : ∀ {n x τ υ}, G.holds n = some x → A τ υ → Agree τ υ x → (Y.Sat n τ [] ↔ Y'.Sat n υ [])

variable [DecidableEq N] {G : Deps N} {Y Y' : Sem N} {A : List Bytes → List Bytes → Prop} {S : St N} {D : List Seg} {τ υ : List Bytes}

def Marked (τ υ : List Bytes) (m : Trie Unit) : Prop := ∀ a, (m.get a).isSome = true → τ.getD a [] = υ.getD a []

theorem bytes_opt {l : Str} (h : l.opt τ = l.opt υ) : l.bytes τ = l.bytes υ := by rw [Str.bytes_eq, Str.bytes_eq, h]

theorem openStr_opt (h : Both Y Y' A S D τ υ) {m} (k : Marked τ υ m) : ∀ {l : Str}, openStr D m l = true → l.opt τ = l.opt υ
  | [], _ => rfl
  | .const .. :: r, e => by rw [Str.opt_cons, Str.opt_cons, openStr_opt h k (l := r) e]; rfl
  | .seg s :: r, e => by
    simp only [openStr, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Nat.beq_eq, Nat.ble_eq] at e
    rw [Str.opt_cons, Str.opt_cons, openStr_opt h k e.2]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi : i < s.n := List.mem_range.1 hi
    rcases e.1 with e | ⟨d, hd, ⟨e1, e2⟩, e3⟩
    · simp only [Piece.byte, k _ e]
    · have := congrArg (·[s.lo + i - d.lo]?) (h.same d hd).2.1
      have lt : s.lo + i - d.lo < d.n := by omega
      simp only [Str.bytes, Str.len, Piece.len, Nat.add_zero, List.getElem?_map, List.getElem?_range lt, Option.map_some, Str.byte, lt,
        ite_true, Piece.byte, Option.getD_some, Option.some.injEq, show d.lo + (s.lo + i - d.lo) = s.lo + i by omega, e1] at this
      simp only [Piece.byte, this]
  | .junk _ :: _, e | .any _ :: _, e | .link .. :: _, e => nomatch e

theorem openDeps_agree (h : Both Y Y' A S D τ υ) {m} (k : Marked τ υ m) {o} (e : openDeps D m o = true) : ∃ x, o = some x ∧ Agree τ υ x := by
  cases o with
  | none => cases e
  | some x =>
    simp only [openDeps, Bool.and_eq_true, List.all_eq_true] at e
    exact ⟨x, rfl, fun l hl => bytes_opt (openStr_opt h k (e.1 l hl)), fun a ha => k a (e.2 a ha)⟩

theorem marked (ok : G.Ok Y Y' A) (h : Both Y Y' A S D τ υ) : ∀ l, Marked τ υ (marksOf G S D l)
  | [] => by
    have : ∀ l : List Seg, (∀ d ∈ l, d ∈ D) → Marked τ υ (l.foldr (fun d m => bif Nat.beq d.n 0 then m.set d.a () else m) .nil) := fun l => by
      induction l with
      | nil => exact fun _ _ e => by simp at e
      | cons d r ih =>
        intro s a e
        have ih := ih fun d hd => s d (List.mem_cons_of_mem _ hd)
        simp only [List.foldr] at e
        cases z : Nat.beq d.n 0 <;> simp only [z, Bool.cond_true, Bool.cond_false, Trie.get_set] at e
        · exact ih a e
        · split at e
          · subst a; exact (h.same d (s d (List.mem_cons_self ..))).2.2 (Nat.eq_of_beq_eq_true z)
          · exact ih a e
    exact this D fun _ h => h
  | x :: r => fun a e => by
    have k := marked ok h r
    simp only [marksOf] at e
    cases z : (S.tab.get x.1).any (openNode G D (marksOf G S D r) ·.node) <;>
      simp only [z, Bool.cond_true, Bool.cond_false, Trie.get_set] at e
    · exact k a e
    split at e
    case isFalse => exact k a e
    subst a
    obtain ⟨⟨n, w⟩, hd, z⟩ := (Option.any_eq_true ..).1 z
    have s1 := (h.one.tab _ _ hd).2.sat
    have s2 := (h.two.tab _ _ hd).2.sat
    cases n with
    | free => cases z
    | bin o t a b =>
      simp only [openNode, Bool.and_eq_true] at z
      obtain ⟨r1, e1, s1⟩ := s1
      obtain ⟨r2, e2, s2⟩ := s2
      rw [Str.nat, Str.nat, bytes_opt (openStr_opt h k z.1), bytes_opt (openStr_opt h k z.2)] at e1
      cases e1.symm.trans e2
      exact s1.trans s2.symm
    | cast s t a => exact s1.trans (by rw [Str.nat, bytes_opt (openStr_opt h k z)]; exact s2.symm)
    | ext n => obtain ⟨y, e, ag⟩ := openDeps_agree h k z; exact ok.made e h.look ag s1 s2

theorem Deps.str_ok (ok : G.Ok Y Y' A) {x} (e : G.str S D x = true) (h : Both Y Y' A S D τ υ) : x.bytes τ = x.bytes υ :=
  bytes_opt (openStr_opt h (marked ok h _) e)

theorem Deps.cond_ok (ok : G.Ok Y Y' A) {c} (e : G.cond S D c = true) (h : Both Y Y' A S D τ υ) : c.Holds Y τ ↔ c.Holds Y' υ := by
  have k := marked ok h S.rev
  have s {l} (e : openStr D (marksOf G S D S.rev) l = true) := bytes_opt (openStr_opt h k e)
  unfold Deps.cond at e
  induction c with
  | tt => rfl
  | zero x => simp only [Cond.Holds, Str.nat, s e]
  | same x y | lt x y | eq x y => simp only [openCond, Bool.and_eq_true] at e; simp only [Cond.Holds, Str.nat, s e.1, s e.2]
  | sat n => obtain ⟨y, e, ag⟩ := openDeps_agree h k e; exact ok.holds e h.look ag
  | not c ih => exact not_congr (ih e)
  | and c d i1 i2 => simp only [openCond, Bool.and_eq_true] at e; exact and_congr (i1 e.1) (i2 e.2)

/-! ## Loops whose first new atom counts the iterations -/

/-- The count is the same under all semantics `Ys`. -/
def Counted {L : Type} (R : Rules N L) (Ys : Sem N → Prop) : Prop :=
  ∀ {S init S' φ l}, R.enter S init = some (S', φ, l) → ∃ t0 step, ∀ Y, Ys Y → ∀ {τ v}, Inv Y τ S → Mts τ init v →
    ∃ I : List Bytes → Nat → Prop, I v t0 ∧ ∀ w t, I w t → ∃ ρ, Inv Y (τ ++ List.replicate t 0 :: ρ) S' ∧
      Mts (τ ++ List.replicate t 0 :: ρ) φ w ∧ ∀ S'' u ρ' w', R.again l S'' u = true →
        Inv Y (τ ++ List.replicate t 0 :: ρ ++ ρ') S'' → Mts (τ ++ List.replicate t 0 :: ρ ++ ρ') u w' → I w' (t + step)

def Deps.open (G : Deps N) (sig : List Nat → Sig) (shows : List Nat → List Arg → St N → List Seg → Bool) : Open N where
  sig := sig
  str := G.str
  cond := G.cond
  shows := shows
  enter S D _ := ⟨S.n, 0, 0⟩ :: D

theorem Deps.open_ok {L : Type} {R : Rules N L} {M M' sig shows Ys} (ok : G.Ok Y Y' A) (count : Counted R Ys) (y : Ys Y) (y' : Ys Y')
    (grows : ∀ {τ υ ρ π}, A τ υ → A (τ ++ ρ) (υ ++ π))
    (hs : ∀ {tag a S x}, R.call tag a S = some x → (M tag).sig.params = (sig tag).params ∧ (M' tag).sig.params = (sig tag).params)
    (sh : ∀ {tag a S D τ υ i j}, shows tag a S D = true → Both Y Y' A S D τ υ → Args τ a i → Args υ a j → (M tag).shows i = (M' tag).shows j) :
    (G.open sig shows).Ok R Y Y' M M' A where
  grows := grows
  sig := hs
  str e h _ := G.str_ok ok e h
  cond e h _ := G.cond_ok ok e h
  shows := sh
  loop {S D init S' φ l τ υ v w} e h a b := by
    obtain ⟨t0, step, k⟩ := count e
    obtain ⟨I1, i1, k1⟩ := k Y y h.one a
    obtain ⟨I2, i2, k2⟩ := k Y' y' h.two b
    refine ⟨fun v w => ∃ t, I1 v t ∧ I2 w t, ⟨t0, i1, i2⟩, fun v w ⟨t, i1, i2⟩ => ?_⟩
    obtain ⟨ρ, a1, m1, n1⟩ := k1 v t i1
    obtain ⟨π, a2, m2, n2⟩ := k2 w t i2
    refine ⟨_, _, ⟨a1, a2, fun s hs => ?_, grows h.look⟩, m1, m2, fun _ _ _ _ _ _ e b1 b2 c1 c2 => ⟨_, n1 _ _ _ _ e b1 c1, n2 _ _ _ _ e b2 c2⟩⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · refine ⟨by simp [h.one.n], rfl, fun _ => ?_⟩
      rw [h.one.n]; conv => rhs; rw [h.len]
      simp
    · have lt := (h.same s hs).1
      exact ⟨by simp; omega, by
        rw [Str.bytes_mono (by simpa [Str.below] using lt), Str.bytes_mono (by simpa [Str.below, ← h.len] using lt), (h.same s hs).2.1],
        fun z => by rw [getD_old lt, getD_old (h.len ▸ lt), (h.same s hs).2.2 z]⟩

/-- The argument is a public string. -/
def Deps.arg (G : Deps N) (S : St N) (D : List Seg) : Option Arg → Bool
  | some (.part l) => l.solid && G.str S D l
  | _ => false

theorem Deps.arg_ok (ok : G.Ok Y Y' A) (h : Both Y Y' A S D τ υ) : ∀ {a : List Arg} {i j : List Bytes} {n : Nat}, G.arg S D a[n]? = true → Args τ a i → Args υ a j →
    i[n]! = j[n]!
  | .part l :: _, _ :: _, _ :: _, 0, e, a, b => by
    simp only [Deps.arg, List.getElem?_cons_zero, Bool.and_eq_true] at e
    exact (Mt.eq a.1 e.1).trans ((G.str_ok ok e.2 h).trans (Mt.eq b.1 e.1).symm)
  | _ :: _, _ :: _, _ :: _, n + 1, e, a, b => by simpa using arg_ok ok h (n := n) e a.2 b.2

/-- From the checker to the premise of `whole_blind`. -/
theorem calm_of_quiet {ι L α : Type} {R : Rules N L} {Q : Open N} {T S E D y} (Y : ι → Sem N) (M : ι → List Nat → Meaning)
    (A : ι → ι → List Bytes → List Bytes → Prop) (okR : ∀ w, R.Ok (Y w) (M w)) (ok : ∀ w w', Q.Ok R (Y w) (Y w') (M w) (M w') (A w w'))
    (e : quiet R Q T S E D = some y) (C : ι → List Bytes → Prop) (look : ι → List Bytes → α)
    (h : ∀ w w' σ κ, C w σ → C w' κ → look w σ = look w' κ → ∃ τ υ, Both (Y w) (Y w') (A w w') S D τ υ ∧ Named τ σ E ∧ Named υ κ E) :
    ∃ ω : α → Nat → Obs, ∀ w σ Φ, C w σ → Good (M w) T σ Φ → Calm (M w) (some (ω (look w σ))) T σ 0 fun c v _ => Φ c v :=
  calm_of_twin M C look fun w w' σ κ a b s => let ⟨_, _, k, r, r'⟩ := h w w' σ κ a b s
    (quiet_sound (okR w) (okR w') (ok w w') T e k r r').mono fun _ _ _ _ => trivial

end PQ.Top
