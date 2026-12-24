import Common.Hops.Proof.Eval
import Cost.Proof.LogicParts
import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.Absorb.Find
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Stream.Code
import Rime.Counted.Proof.Library.Stream.Lazy
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Cost.Circuit Cost.Circuit.Shape Cost.Circuit.Lazy
open Cost.Circuit.Ab (nat kn)

def Num (w s : ℕ) (t : Shape) : Prop := (∃ n, t = known (num n) ∧ n.size ≤ s ∧ n.size ≤ w) ∨ ∃ k, 1 ≤ k ∧ k ≤ w ∧ t = .cell k (known (num 0)) (known (num 0))
def Reg (l w : ℕ) (t : Shape) : Prop := ∃ k, (1 ≤ k ∧ l ≤ k) ∧ k ≤ w ∧ t = .cell k (known (num 0)) (known (num 0))
def Nd (P Q : Shape → Prop) (t : Shape) : Prop := (match t with | node .. | known (pair ..) => True | _ => False) ∧ P t.left ∧ Q t.right
def Is (n : ℕ) (t : Shape) : Prop := t = known (num n)
variable {L : Lent} {a g : ℕ} {b c c' : Code} {P P' Q Q' U : Shape → Prop} {F F' G : Need → ℕ} {N N' M : Need → Need}
  {i k m n p q s s' w w' : ℕ} {t u : Shape}
theorem Num.has (h : Num w s t) : (Ab.nat w s).Has t := by
  rcases h with ⟨n, rfl, h⟩ | ⟨k, -, h, rfl⟩
  exacts [h, ⟨h, rfl, rfl⟩]
theorem Num.mono (h : Num w s t) (e : w ≤ w') (e' : s ≤ s') : Num w' s' t :=
  h.imp (fun ⟨n, h1, h2, h3⟩ => ⟨n, h1, h2.trans e', h3.trans e⟩) fun ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2.trans e, h3⟩
theorem Num.zero (h : Num 0 s t) : t = known (num 0) := by
  rcases h with ⟨n, rfl, -, h⟩ | ⟨k, h1, h2, -⟩
  exacts [by rw [Nat.size_eq_zero.1 (Nat.le_zero.1 h)], by omega]
theorem num_zero : Num w s (known (num 0)) := .inl ⟨0, rfl, Nat.zero_le _, Nat.zero_le _⟩
theorem num_bits (h : k ≤ w) : Num w s (bits k) := by
  cases k; exacts [num_zero, .inr ⟨_, Nat.succ_pos _, h, rfl⟩]
theorem Reg.num {l} (h : Reg l w t) : Num w s t := let ⟨k, h1, h2, h3⟩ := h; .inr ⟨k, h1.1, h2, h3⟩
theorem Num.join (h : Num p s t) (h' : Num q s' u) : Num (max p q) (min s s') (t.join u) := by
  rcases h with ⟨n, rfl, h1, h2⟩ | ⟨k, h1, h2, rfl⟩ <;> rcases h' with ⟨m, rfl, k1, k2⟩ | ⟨j, k1, k2, rfl⟩
  · show Num _ _ (if m = n then _ else _)
    split_ifs with e
    exacts [.inl ⟨m, rfl, by subst e; omega, by omega⟩, num_bits (by omega)]
  · exact .inr ⟨max j n.size, by omega, by omega, rfl⟩
  · exact .inr ⟨max k m.size, by omega, by omega, rfl⟩
  · exact .inr ⟨max k j, by omega, by omega, rfl⟩
theorem Num.text (h : Num w s t) : t.text ≤ s + 3 + w / 2 ^ 64 := h.has.text.trans (Txt.out (A := Ab.nat w s))
theorem Num.text' (h : Num p s t) (h' : Num q s' u) : min t.text u.text ≤ min s s' + 3 + max p q / 2 ^ 64 := by
  have := h.text; have := h'.text; omega
theorem nd_both (h : P t) (h' : Q u) : Nd P Q (Shape.both t u) := by unfold Shape.both; split; exacts [⟨trivial, h, h'⟩, ⟨trivial, h, h'⟩]
theorem Nd.part (h : Nd P Q t) (v : Shape) : t.part v = (v, 0) := by
  cases t; exacts [rfl, rfl, h.1.elim, rfl]
theorem Nd.mono (h : Nd P Q t) (e : ∀ t, P t → P' t) (e' : ∀ t, Q t → Q' t) : Nd P' Q' t := ⟨h.1, e _ h.2.1, e' _ h.2.2⟩

def Fine (o : Option Laid) (Q : Shape → Prop) (F : Need → ℕ) (N : Need → Need) : Prop :=
  ∃ x, o = some x ∧ Q x.out ∧ ∀ d D : Need, d.Le D → x.pre + (x.back d).1 ≤ F D ∧ (x.back d).2.Le (N D)
variable (L a g) in
def Lp (c : Code) (P Q : Shape → Prop) (F : Need → ℕ) (N : Need → Need) : Prop := ∀ t, P t → Fine (lay L a g c t) Q F N
variable (L a g) in
abbrev Gp (c : Code) (P Q : Shape → Prop) (n : ℕ) : Prop := Lp L a g c P Q (fun _ => n) (ask · .all)
theorem fine_laid {f : Need → ℕ × Need} (h : Q u) (h0 : ∀ D, m + 1 ≤ F D)
    (h1 : ∀ d D : Need, d.Le D → d ≠ .none → u.value = none → m + 1 + (f d).1 ≤ F D ∧ (f d).2.Le (N D)) : Fine (laid u m f) Q F N := by
  refine ⟨_, rfl, h, fun d D e => ?_⟩
  dsimp only
  cases v : u.value with
  | some _ => exact ⟨h0 D, none_le _⟩
  | none => cases d; exacts [⟨h0 D, none_le _⟩, h1 _ D e nofun v, h1 _ D e nofun v]
theorem Lp.into (h : Lp L a g c P Q F N) (e : ∀ t, Q t → Q' t) : Lp L a g c P Q' F N := fun t p =>
  let ⟨x, h1, h2, h3⟩ := h t p; ⟨x, h1, e _ h2, h3⟩
theorem Lp.from (h : Lp L a g c P Q F N) (e : ∀ t, P' t → P t) : Lp L a g c P' Q F N := fun t p => h t (e t p)
theorem Lp.gp (h : Lp L a g c P Q F N) (e : ∀ D, F D ≤ n) : Gp L a g c P Q n := fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h t p
  refine ⟨x, h1, h2, fun d D l => ⟨(h3 d D l).1.trans (e D), ?_⟩⟩
  by_cases z : d = .none
  · rw [z, back_none h1]; exact none_le _
  · exact ask_le l z (Need.le_all _)
theorem Lp.of {A B : Circuit.Ab} (h : Lz L a g c A B F N) (e : ∀ t, P t → A.Has t) (e' : ∀ t x, P t → lay L a g c t = some x → B.Has x.out → Q x.out) :
    Lp L a g c P Q F N := fun t p => let ⟨x, h1, h2, h3⟩ := h.out t (e t p); ⟨x, h1, e' t x p h1 h2, h3⟩
theorem lp_id : Lp L a g .id P P (fun _ => 1) id := fun _ p => fine_laid p (fun _ => le_rfl) fun _ _ e _ _ => ⟨le_rfl, e⟩
theorem lp_num : Lp L a g (.num i) P (Is i) (fun _ => 1) fun _ => .none := fun _ _ => fine_laid rfl (fun _ => le_rfl) fun _ _ _ _ v => nomatch v
theorem lp_fst : Lp L a g .fst (Nd P Q) P (fun _ => 1) fun D => ask D (.part 1 D .none) := fun t p => by
  rw [lay, p.part]; exact fine_laid p.2.1 (fun _ => le_rfl) fun _ _ e z _ => ⟨le_rfl, ask_le e z ⟨le_rfl, e, trivial⟩⟩
theorem lp_snd : Lp L a g .snd (Nd P Q) Q (fun _ => 1) fun D => ask D (.part 1 .none D) := fun t p => by
  rw [lay, p.part]; exact fine_laid p.2.2 (fun _ => le_rfl) fun _ _ e z _ => ⟨le_rfl, ask_le e z ⟨le_rfl, trivial, e⟩⟩
theorem Lp.pair (h : Lp L a g c P Q F N) (h' : Lp L a g c' P Q' F' N') :
    Lp L a g (.pair c c') P (Nd Q Q') (fun D => F D.fst + F' D.snd + 1) fun D => (N D.fst).union (N' D.snd) := fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h t p; obtain ⟨y, k1, k2, k3⟩ := h' t p
  simp only [lay, h1, k1, Option.bind_eq_bind, Option.bind_some]
  refine fine_laid (nd_both h2 k2) (fun D => ?_) fun d D e _ _ => ?_
  · have := (h3 _ _ (none_le D.fst)).1; have := (k3 _ _ (none_le D.snd)).1; omega
  · have u := h3 _ _ (fst_le e); have v := k3 _ _ (snd_le e)
    exact ⟨by have := u.1; have := v.1; dsimp only; omega, union_mono u.2 v.2⟩
theorem Lp.comp (h' : Lp L a g c' P Q F' N') (h : Lp L a g c Q U F N) :
    Lp L a g (.comp c c') P U (fun D => F D + F' (N D) + 1) fun D => N' (N D) := fun t p => by
  obtain ⟨x, h1, h2, h3⟩ := h' t p; obtain ⟨y, k1, k2, k3⟩ := h _ h2
  simp only [lay, h1, k1, Option.bind_eq_bind, Option.bind_some]
  refine fine_laid k2 (fun D => ?_) fun d D e _ _ => ?_
  · have := (h3 _ _ (none_le (N D))).1; have := (k3 _ _ (none_le D)).1; omega
  · have v := k3 _ _ e; have u := h3 _ _ v.2
    exact ⟨by have := u.1; have := v.1; dsimp only; omega, u.2⟩
theorem lp_no (hb : Lp L a g b P (Num 0 s) G M) (h : Lp L a g c' P U F N) : Lp L a g (.ite b c c') P U (fun D => G .none + F D + 1) N := fun t p => by
  obtain ⟨k, e1, e2, e3⟩ := hb t p; obtain ⟨y, k1, k2, k3⟩ := h t p
  rw [lay_else e1 e2.zero k1]
  have := (e3 _ _ (none_le .none)).1
  refine fine_laid k2 (fun D => ?_) fun d D e _ _ => ⟨?_, (k3 _ _ e).2⟩
  · have := (k3 _ _ (none_le D)).1; omega
  · have := (k3 _ _ e).1; omega
theorem lp_ite {r : ℕ} (hb : Lp L a g b P (Num w r) G M) (hx : Lp L a g c P (Num p s) F N) (hy : Lp L a g c' P (Num q s') F' N') :
    Lp L a g (.ite b c c') P (Num (max p q) (if r = 0 then s' else max s s')) (fun D => G (ask D (.part (w + 1) .none .none)) + F (up D) + F' (up D) +
      (w + 1) + (D.cut (max p q + 1) + 1) + 2 * (min s s' + 3 + max p q / 2 ^ 64) + 1)
      fun D => (M (ask D (.part (w + 1) .none .none))).union ((N (up D)).union (N' (up D))) := fun t u => by
  obtain ⟨z, e1, e2, e3⟩ := hb t u; obtain ⟨x, h1, h2, h3⟩ := hx t u; obtain ⟨y, k1, k2, k3⟩ := hy t u
  have z0 (D) := (e3 _ _ (none_le (ask D (.part (w + 1) .none .none)))).1
  have x0 (D) := (h3 _ _ (none_le (up D))).1
  have y0 (D) := (k3 _ _ (none_le (up D))).1
  rcases e2 with ⟨n, ez, n1, n2⟩ | ⟨j, j1, j2, ez⟩
  · by_cases c0 : n = 0
    · subst c0
      rw [lay_else e1 ez k1]
      exact fine_laid (k2.mono (le_max_right ..) (by split_ifs <;> omega)) (fun D => by have := z0 D; have := y0 D; omega) fun d D e _ _ =>
        have u := k3 _ _ (Lazy.le_trans e (le_up D))
        ⟨by have := z0 D; have := u.1; omega, Lazy.le_trans u.2 (Lazy.le_trans (le_right ..) (le_right ..))⟩
    · have : r ≠ 0 := fun e => c0 (Nat.size_eq_zero.1 (by omega))
      rw [lay_then e1 (by rw [ez]; nofun) (by rw [ez]; exact fun e => c0 (num.inj (Option.some.inj e))) h1]
      exact fine_laid (h2.mono (le_max_left ..) (by split_ifs <;> omega)) (fun D => by have := z0 D; have := x0 D; omega) fun d D e _ _ =>
        have u := h3 _ _ (Lazy.le_trans e (le_up D))
        ⟨by have := z0 D; have := u.1; omega, Lazy.le_trans u.2 (Lazy.le_trans (le_left ..) (le_right ..))⟩
  · have J := h2.join k2
    have t1 := J.text; have t2 := h2.text' k2
    rw [lay_both e1 ez h1 k1]
    refine fine_laid (J.mono le_rfl (by split_ifs <;> omega)) (fun D => by have := z0 D; have := x0 D; have := y0 D; omega) fun d D e nz _ => ?_
    have u := e3 (.part (j + 1) .none .none) _ (ask_le e nz (Y := .part (w + 1) .none .none) ⟨by omega, trivial, trivial⟩)
    have q := trim_up (x.out.join y.out) e
    have := (has_reads J.has e).trans (rd_nat D); have := u.1; have := (h3 _ _ q).1; have := (k3 _ _ q).1
    exact ⟨by dsimp only; omega, union_mono u.2 (union_mono (h3 _ _ q).2 (k3 _ _ q).2)⟩
theorem op_out {o : Op} {x : Laid} (h : lay L a g (.op o) t = some x) (h1 : o ≠ .get) :
    (∃ v v', t.left.value = some v ∧ t.right.value = some v' ∧ x.out = known (o.run v v').1) ∨ ∃ w, x.out = bits w := by
  unfold lay at h
  split at h
  · cases h
  · rename_i e e'; cases h; exact .inl ⟨_, _, e, e', rfl⟩
  · right
    unfold wired at h
    dsimp only at h
    split at h <;> first | exact absurd rfl h1 | (cases h; dsimp only; exact ⟨_, Eq.refl _⟩) | cases h
theorem op_num {o : Op} {x : Laid} (h : lay L a g (.op o) t = some x) (h1 : o ≠ .get) (h2 : o ≠ .put) (e : (Ab.nat w s).Has x.out) : Num w s x.out := by
  rcases op_out h h1 with ⟨v, v', -, -, q⟩ | ⟨k, q⟩ <;> rw [q] at e ⊢
  · cases o <;> first | exact .inl ⟨_, rfl, e⟩ | contradiction
  · exact num_bits (by cases k; exacts [Nat.zero_le _, e.1])
theorem Lp.op {o : Op} {r : ℕ} (h : Lz L a g (.op o) (.node (Ab.nat p s) (Ab.nat q s')) (Ab.nat w r) F N) (h1 : o ≠ .get := by nofun) (h2 : o ≠ .put := by nofun) :
    Lp L a g (.op o) (Nd (Num p s) (Num q s')) (Num w r) F N :=
  .of h (fun _ u => ⟨u.1, u.2.1.has, u.2.2.has⟩) fun _ _ _ e => op_num e h1 h2
theorem Lp.opBy {o : Op} {r : ℕ} (h : Lz L a g (.op o) (.node (Ab.nat p s) (kn (num i))) (Ab.nat w r) F N) (h1 : o ≠ .get := by nofun) (h2 : o ≠ .put := by nofun) :
    Lp L a g (.op o) (Nd (Num p s) (Is i)) (Num w r) F N :=
  .of h (fun _ u => ⟨u.1, u.2.1.has, u.2.2⟩) fun _ _ _ e => op_num e h1 h2
end Rime.Counted.Answers
