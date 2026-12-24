import Cost.Proof.Wire
import Rime.Counted.Proof.Library.Programs.Plan
import Rime.Counted.Proof.Outer.Box
import Rime.Counted.Proof.Samplers.Sets
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' : Code} {n n' s b : ℕ} {r : Cost.Rep α} {r' : Cost.Rep β}

theorem Var.by {a : α} (e : ∀ E, run E c v = pure (w, n)) (h : r a w) : Var v a r c n := ⟨fun E => ⟨w, n, e E, h, le_rfl⟩⟩
theorem Ev.by {a : α} {m : ℕ} (e : run E c v = pure (w, m)) (h : r a w) (hm : m ≤ n := by decide) : Ev E v a r c n := ⟨w, m, e, h, hm⟩
theorem ex_down {U : Port Q R} {z : Q} {a : α} (h : Ev E v a r c n) (H : ∀ w, r a w → U.call z (.inl w) ∧ w.size ≤ s) :
    Cost.Ex E δ (atop E U) v (.ask (.inl z) .ret : Prog _ (Two R Nothing) (R z)) (U.reply z) (.comp .ask c) (n + s + U.fee z + 71) := by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  obtain ⟨h4, h5⟩ := H w h2
  refine ⟨?_⟩
  rw [run, h1]
  exact .ask h4 fun y u hy => .ret ⟨hy, by simp only [Chain.onto]; omega⟩
variable {J : Port Q R}
theorem ex_map {p : Prog Q R α} {f : α → β} (h : Cost.Ex E δ J v p r c n) (h' : ∀ a w, r a w → Ev E (pair v w) (f a) r' c' n') :
    Cost.Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.map (s := fun _ => r') (h' := fun z => h' z.a z.w z.ok)
theorem ex_bind {p : Prog Q R α} {k : α → Prog Q R β} (h : Cost.Ex E δ J v p r c n) (h' : ∀ a w, r a w → Cost.Ex E δ J (pair v w) (k a) r' c' n') :
    Cost.Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.bind (f := fun _ => r') (h' := fun z => h' z.a z.w z.ok)
theorem ex_if {P : Prop} {d : Decidable P} {p p' : Prog Q R β} {c'' : Code} (h : Ev E v P (sized b) c n) (yes : P → Cost.Ex E δ J v p r' c' n')
    (no : ¬ P → Cost.Ex E δ J v p' r' c'' n') : Cost.Ex E δ J v (if P then p else p') r' (.ite c c' c'') (n + n' + 1) :=
  (Ex.dite (p := fun _ => p) (p' := fun _ => p') (f := fun _ => r') (f' := fun _ => r') (h' := fun e => yes e.down)
    (h'' := fun e => no e.down) (r' := r')).mono (fun _ _ => id) (by omega)
theorem ex_yes {P : Prop} {p : Prog Q R β} {c'' : Code} (h : Ev E v P (sized b) c n) (hP : P) (e : Cost.Ex E δ J v p r' c' n') :
    Cost.Ex E δ J v p r' (.ite c c' c'') (n + n' + 1) :=
  ⟨Sim.test h (fun m hm _ => e.out.mono fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩) fun _ _ u => absurd hP u⟩
theorem ex_no {P : Prop} {p : Prog Q R β} {c'' : Code} (h : Ev E v P (sized b) c n) (hP : ¬ P) (e : Cost.Ex E δ J v p r' c'' n') :
    Cost.Ex E δ J v p r' (.ite c c' c'') (n + n' + 1) :=
  ⟨Sim.test h (fun _ _ u => absurd u hP) fun m hm _ => e.out.mono fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem not_marked {k : ℕ} {u : Val} : (pair (num (k + 1)) u).fst = num 0 ↔ false = true := iff_of_false (fun h => by cases h) nofun
abbrev keeping (c : Code) : Code := .pair (.comp c .snd) (.comp .snd .fst)
theorem ev_keep {σ : Type} {a : α} {s : σ} {S : Cost.Rep σ} {u t} (h : Ev E w a r c n) (hs : S s t) :
    Ev E (pair (pair u t) w) (a, s) (both r S) (keeping c) (n + 6) := by
  have : Ev E (pair (pair u t) w) a r (.comp c .snd) (n + 2) := evAfter h rfl
  have : Ev E (pair (pair u t) w) s S (.comp .snd .fst) 3 := Ev.by rfl hs
  exact Ev.le inferInstance (by omega)
abbrev body' : Code := .comp .snd (.comp .snd .fst)
abbrev andKeep (c c' : Code) : Code := .comp (keeping c') (.pair .id c)
def whole (a : α) : α := a
instance [Cost.Data α] {a : α} [h : WantCode E v a b c n] : Ev E v (whole a) (sized b) c n := h.out
theorem sized_maybe [Cost.Data α] {o : Option α} (h : maybe (sized b) o w) : sized (b + 3) o w := by
  cases o with
  | none => obtain rfl : w = num 0 := h; exact ⟨rfl, show 1 ≤ _ by omega⟩
  | some a =>
    obtain ⟨h1, h2, h3⟩ := h
    cases w with
    | num k => cases h1
    | pair p q => obtain rfl : p = num 1 := h1; exact ⟨congrArg _ h2, size_tag le_rfl h3⟩
theorem maybe_mono {r₁ : Cost.Rep α} (H : ∀ a w, r a w → r₁ a w) {o : Option α} (h : maybe r o w) : maybe r₁ o w := by
  cases o with
  | none => exact h
  | some a => exact ⟨h.1, H _ _ h.2⟩
theorem size_pair [Cost.Data α] [Cost.Data β] (a : α) (y : β) : (code (a, y)).size = (code a).size + (code y).size + 1 := rfl
theorem size_nat (a : ℕ) : (code a).size = a.size + 1 := rfl
theorem wd_small : wd 1 = 2 ∧ wd 2 = 3 ∧ wd 3 = 3 ∧ wd 4 = 4 ∧ wd 5 = 4 ∧ wd 6 = 4 := by simp only [wd_eq]; decide
theorem size_small : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 := by
  decide
theorem size_pos : ∀ u : Val, 1 ≤ u.size | num _ | pair .. => Nat.le_add_left _ _
theorem wd_le {j k : ℕ} (h : j < 2 ^ k) : wd j ≤ k + 1 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 h)
section
variable {Q' : Type} {R' : Q' → Type} (g : (z : Q) → Prog Q' R' (R z))
theorem via_fmap (f : α → β) (p : Prog Q R α) : (f <$> p).via g = f <$> p.via g := Cost.via_bind _ _ _
theorem via_seq (p : Prog Q R α) (k : α → Prog Q R β) : (p >>= k).via g = p.via g >>= fun a => (k a).via g := Cost.via_bind _ _ _
theorem via_every : ∀ {n : ℕ} (f : Fin n → Prog Q R β), (each n f).via g = each n fun i => (f i).via g
  | 0, _ => rfl
  | _ + 1, f => (Cost.via_bind _ _ _).trans (congrArg _ (funext fun _ => (via_fmap _ _ _).trans (congrArg _ (via_every _))))
theorem via_elim (o : Option α) (p : Prog Q R β) (k : α → Prog Q R β) : (o.elim p k).via g = o.elim (p.via g) fun a => (k a).via g := by
  cases o <;> rfl
end
section
variable {x : Caps} {κ : Dues} {g : (z : Hash) → Prog Q R (Ans x.L z)} {d : Code} {m : ℕ} [Scheme E x κ] [A : Handles E δ J v x g d m]
instance {xi : Key} [h : WantCode E v xi b c n] :
    Cost.Ex E δ J v ((x.S.key xi).via g) (sized 20738) (boxBy 5 c d) (n + κ.key + x.b * (m + 7) + 265) := key_by A (h.out.as fun _ e => e.1)
instance {xi rnd : Key} {a y : Bytes} [l : Fact (a.length + y.length ≤ 128)] [h : WantCode E v (xi, a, y, rnd) b c n] :
    Cost.Ex E δ J v ((x.S.sign xi a y rnd).via g) (sized (2 ^ 16)) (boxBy 6 c d) (n + κ.sign + x.b * (m + 7) + 1554) :=
  sign_by A l.out (h.out.as fun _ e => e.1)
instance {vk : B 2592} {a y t : Bytes} [l : Fact (a.length + y.length ≤ 128)] [ht : WantCode E v t s c' n'] [h : WantCode E v (vk, a, y, t) b c n] :
    Cost.Ex E δ J v ((x.S.verify vk a y t).via g) (sized 2) (boxBy 7 c d) (n + s + κ.verify + x.b * (m + 7) + 21776) :=
  verify_by A l.out (let ⟨_, _, _, e, _⟩ := ht.out.out; e.1 ▸ e.2) (h.out.as fun _ e => e.1)
end
theorem rows_n {x : Caps} (h : x.ρ ∈ Rime.rows) : x.ρ.n ≤ 5 := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5) _ h
theorem parties_size {x : Caps} [h : Fact (x.ρ ∈ Rime.rows)] [Cost.Data α] [s : Cost.Small α b] (f : Fin x.ρ.n → α) : (code f).size ≤ 5 * (b + 1) + 1 :=
  (Cost.Met.fun_size f fun i => s.out (f i)).trans (by have := Nat.mul_le_mul_right (b + 1) (rows_n h.out); omega)
abbrev stored (x : Caps) (c : Code) : Code := .comp (upToBy .snd (.num 0) storeRound) (.pair c (cst 3 x.ρ.n))
theorem ev_stored {x : Caps} [Fact (x.ρ ∈ Rime.rows)] [Cost.Data α] {f : Fin x.ρ.n → α} (h : Ev E v f (table (sized b)) c n) :
    Ev E v f exact (stored x c) (n + 357) := (Ev.store h).le (by simp only [size_small]; omega)
end Rime.Counted.Outer
namespace Rime.Counted
export Rime.Counted.Outer (size_pair size_nat rows_n)
end Rime.Counted
