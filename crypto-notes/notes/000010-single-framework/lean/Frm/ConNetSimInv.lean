import Frm.ConNetMid
namespace Frm.Con
open Classical Lean.Grind Frm.Sig Frm.Lss
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y]

theorem odd_inj {a b n m : Nat} (h : 2 ^ a * (2 * n + 1) = 2 ^ b * (2 * m + 1)) : a = b ∧ n = m := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h; omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h; omega
    | succ b =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, Nat.mul_assoc] at h
      have := ih (b := b) (by omega); omega
theorem code_inj {l l' : List Nat} (h : code l = code l') : l = l' := by
  have pos : ∀ a n : Nat, 2 ^ a * (2 * n + 1) ≠ 0 := fun a n => Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos a)) (by omega)
  induction l generalizing l' with
  | nil => cases l' with | nil => rfl | cons b l' => exact absurd h.symm (pos _ _)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd h (pos _ _)
    | cons b l' =>
      obtain ⟨k, e⟩ := odd_inj h
      have ha : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
      have hb : b < 2 ^ (a.log2 + 1) := k ▸ Nat.lt_log2_self
      rw [← k] at e
      have ab := congrArg (· % 2 ^ (a.log2 + 1)) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ab
      subst ab
      rw [ih (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e))]
theorem code_short : ∀ l : List Nat, code l < 2 ^ (l.map fun a => 2 * a.log2 + 3).sum
  | [] => Nat.one_pos
  | a :: l => by
    have ih := code_short l
    have ha : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
    show 2 ^ (a.log2 + 1) * (2 * (a + 2 ^ (a.log2 + 1) * code l) + 1) < 2 ^ (2 * a.log2 + 3 + (l.map fun a => 2 * a.log2 + 3).sum)
    generalize (l.map fun a => 2 * a.log2 + 3).sum = k at *
    have e : 2 ^ (2 * a.log2 + 3 + k) = 2 ^ (a.log2 + 1) * (2 * (2 ^ (a.log2 + 1) * 2 ^ k)) := by
      rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos _)
    have s := Nat.mul_le_mul_left (2 ^ (a.log2 + 1)) (show code l + 1 ≤ 2 ^ k from ih)
    rw [Nat.mul_succ] at s
    omega
theorem sub_inj {s s' : Sess Pt In} {L L' : Pt → Nat} (h : sub s L = sub s' L') : s = s' ∧ ∀ j ∈ s.2.1, L j = L' j := by
  obtain ⟨n, w⟩ := s; obtain ⟨n', w'⟩ := s'
  obtain ⟨a, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, b⟩ := List.cons.inj (code_inj a)
  exact ⟨rfl, List.map_inj_left.1 b⟩
/-- **The simulator's name for a session is short**: at most 2 log₂ a + 3 bits for the session number and for each number a of
a commitment. -/
theorem sub_short (s : Sess Pt In) (L : Pt → Nat) : (sub s L).1 < 2 ^ ((s.1 :: s.2.1.map L).map fun a => 2 * a.log2 + 3).sum :=
  code_short _
theorem sub_congr {s : Sess Pt In} {L L' : Pt → Nat} (h : s.2.1.map L = s.2.1.map L') : sub s L = sub s L' := by
  unfold sub; rw [h]
theorem msum_split (P : Pol Pt) (W : List Pt) (B : Pt → Y) : msum K W B = msum K (hon P W) B + msum K (bad P W) B := by
  induction W with
  | nil => exact (Mod.zero_add (K := K) _).symm
  | cons j W ih =>
    cases c : P.cor j with
    | true =>
      have a : hon P (j :: W) = hon P W := by simp [hon, c]
      have b : bad P (j :: W) = j :: bad P W := by simp [bad, c]
      rw [a, b, msum_cons, msum_cons, ih, ← Mod.add_assoc (K := K), Mod.add_comm (K := K) (B j), Mod.add_assoc (K := K)]
    | false =>
      have a : hon P (j :: W) = j :: hon P W := by simp [hon, c]
      have b : bad P (j :: W) = bad P W := by simp [bad, c]
      rw [a, b, msum_cons, msum_cons, ih, Mod.add_assoc (K := K)]
theorem hon_mem {P : Pol Pt} {W : List Pt} {j : Pt} : j ∈ hon P W ↔ j ∈ W ∧ P.cor j = false := by simp [hon]
theorem bad_mem {P : Pol Pt} {W : List Pt} {j : Pt} : j ∈ bad P W ↔ j ∈ W ∧ P.cor j = true := by simp [bad]
theorem put2 {α β γ : Type} (g : α → β → γ) (a : α) (b : β) (c : γ) (a' b') :
    put g a (put (g a) b c) a' b' = if a' = a ∧ b' = b then c else g a' b' := by
  by_cases e : a' = a
  · subst e; by_cases e' : b' = b <;> simp [put, e']
  · simp [put, e]

def Rnd.lst : Rnd Pt Unit → Option (Pt → Nat) | .listed _ L => some L | .shown _ L => some L | .done L => some L | _ => none
def Rnd.opn : Rnd Pt Unit → Bool | .shown _ _ => true | .done _ => true | _ => false
theorem Rnd.own_lst {g : Rnd Pt Unit} {L} (h : g.lst = some L) (j : Pt) : g.own j = some (L j) := by
  cases g <;> first | (cases h; rfl) | cases h

variable (S : Sigma K X Y In HX HY) (early : Bool) (P : Pol Pt) (f : V → Y)
structure FI (F : Front Pt In Y) (kk : Sess Pt In → Pt → X) (pre : Nat → V) (gv : List Pt) (ap : List (Appr Pt In)) : Prop where
  act : ∀ s i, F.st s i ≠ .idle → P.cor i = false ∧ i ∈ gv ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved ap i s.2.1 s.2.2
  own : ∀ s i h, (F.st s i).own i = some h → F.cs[h]? = some ((i, s), if (F.st s i).opn then some (S.φ (kk s i)) else none)
  lab : ∀ s i L, (F.st s i).lst = some L → F.Labels s L
  log : ∀ j s l, (j, (s, l)) ∈ F.log → ∃ L, (F.st s j).lst = some L ∧ s.2.1.map L = l
  ech : early = false → ∀ s i L, (F.st s i).lst = some L → (F.st s i).opn = true → F.Echoed P s L
  adv : ∀ h c, F.cs[h]? = some c → P.cor c.1.1 = true → c.2 = some (f (pre h))
structure LI (F : Front Pt In Y) (kk : Sess Pt In → Pt → X) (pre : Nat → V) (st : Sess Pt In → Pt → Stage Pt Y)
    (kc : Sess Pt In → Pt → X) : Prop where
  op : ∀ s i L, (F.st s i).lst = some L → (F.st s i).opn = true → F.Genuine P s L →
    (st (sub s L) i).open = true ∧ kc (sub s L) i = kk s i
  sh : ∀ s i L, F.st s i = .shown () L → F.Genuine P s L → ∃ d, st (sub s L) i = .shown d
  back : ∀ s i L, (st (sub s L) i).open = true → (F.st s i).opn = true
  one : ∀ s L, (∀ j ∈ hon P s.2.1, st (sub s L) j = .idle) ∨
    ∃ d, (∀ j ∈ hon P s.2.1, (st (sub s L) j).list = some d) ∧ ∀ j ∈ bad P s.2.1, d j = f (pre (L j)) ∧ L j < F.cs.length

variable {S early P f} {F : Front Pt In Y} {kk : Sess Pt In → Pt → X} {pre : Nat → V} {gv ap}
  {st : Sess Pt In → Pt → Stage Pt Y} {kc : Sess Pt In → Pt → X}
theorem get_lt {α : Type} {l : List α} {h : Nat} {c} (e : l[h]? = some c) : h < l.length := (List.getElem?_eq_some_iff.1 e).1
theorem get_app {α : Type} {l : List α} {h : Nat} {c} (e : l[h]? = some c) (x : α) : (l ++ [x])[h]? = some c := by
  rw [List.getElem?_append_left (get_lt e), e]
theorem get_new {α : Type} {l : List α} {h : Nat} {c x : α} (e : (l ++ [x])[h]? = some c) : l[h]? = some c ∨ (h = l.length ∧ c = x) := by
  by_cases a : h < l.length
  · rw [List.getElem?_append_left a] at e; exact .inl e
  · have := get_lt e
    have b : h = l.length := by simp at this; omega
    subst b; simp at e; exact .inr ⟨rfl, e.symm⟩
theorem Front.Labels.lt {s : Sess Pt In} {L} (h : F.Labels s L) {j} (hj : j ∈ s.2.1) : L j < F.cs.length := by
  have := h j hj
  cases e : F.cs[L j]? with
  | none => rw [e] at this; cases this
  | some c => exact get_lt e
theorem Front.Labels.app {s : Sess Pt In} {L} (h : F.Labels s L) {F' : Front Pt In Y} {x} (e : F'.cs = F.cs ++ [x]) : F'.Labels s L :=
  fun j hj => by rw [e, List.getElem?_append_left (h.lt hj)]; exact h j hj

theorem FI.mono (h : FI S early P f F kk pre gv ap) {gv' ap'} (a : ∀ x ∈ gv, x ∈ gv') (b : ∀ x ∈ ap, x ∈ ap') :
    FI S early P f F kk pre gv' ap' :=
  ⟨fun s i c => let ⟨p, q, r, t, u⟩ := h.act s i c; ⟨p, a _ q, r, t, u.imp (b _) (b _)⟩, h.own, h.lab, h.log, h.ech, h.adv⟩
theorem FI.commit (h : FI S early P f F kk pre gv ap) (c : CLab Pt In × V) :
    FI S early P f { F with cs := F.cs ++ [(c.1, some (f c.2))] } kk (put pre F.cs.length c.2) gv ap :=
  ⟨h.act, fun s i n e => get_app (h.own s i n e) _, fun s i L e => (h.lab s i L e).app rfl, h.log, h.ech, fun n d e k => by
    rcases get_new e with a | ⟨rfl, rfl⟩
    · rw [put_ne _ _ (Nat.ne_of_lt (get_lt a))]; exact h.adv n d a k
    · rw [put_self]⟩
theorem LI.commit (h : LI P f F kk pre st kc) (x) (v : V) : LI P f { F with cs := F.cs ++ [x] } kk (put pre F.cs.length v) st kc :=
  ⟨h.op, h.sh, h.back, fun s L => (h.one s L).imp id fun ⟨d, a, b⟩ => ⟨d, a, fun j hj =>
    ⟨by rw [put_ne _ _ (Nat.ne_of_lt (b j hj).2)]; exact (b j hj).1, by have := (b j hj).2; simp; omega⟩⟩⟩

end Frm.Con
