import Potluck.Quantum.Pair
import Faest.Proof.Encode
/-! Averages over parts of the oracle, and the grinding loop as a visit to one block. -/
namespace Faest.Quantum
open Prog hiding pure bind
open Single (sigOf lastOf openingOf)
variable {m d : Nat} {α : Type} {C : Ctx}

theorem Es_ev (L) (G H : Fn m) (p : Prog (RO m) α) (f : α → Fn m → Rat) :
    Es L (fun H => p.ev G fun a => f a H) H = p.ev G fun a => Es L (f a) H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, ev_avg]

theorem Es_ovr {L} {ov : Query → Option (BitVec m)} (h : ∀ q ∈ L, ov q = none) (f) (H : Fn m) :
    Es L f (ovr ov H) = Es L (fun H => f (ovr ov H)) H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih =>
    simp only [Es_cons]
    refine avg_congr fun a => ?_
    rw [← ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    congr 1; funext q
    by_cases e : q = x
    · subst e; simp [ovr, upd_same, h q List.mem_cons_self]
    · simp only [ovr, upd_ne _ _ e]

/-- The average of `F` over any set of points that contains `U` is not negative. -/
def Pos (U : Query → Prop) (F : Fn m → Rat) : Prop := ∀ L, (∀ q, U q → q ∈ L) → ∀ H, 0 ≤ Es L F H

theorem Pos.mono {U} {F G : Fn m → Rat} (h : Pos U F) (e : ∀ H, F H ≤ G H) : Pos U G :=
  fun L hL H => Rat.le_trans (h L hL H) (Es_mono e)

theorem Pos.fix {U x} (hx : ¬ U x) {F : BitVec m → Fn m → Rat} (h : ∀ y, Pos U (F y)) : Pos U fun H => F (H x) H := by
  intro L hL H
  rw [Es_filter L (· ≠ x)]
  refine Es_nonneg fun G => ?_
  rw [Es_congr_on (g := F (G x)) fun G' s => by rw [s x (by simp)]]
  exact h _ _ (fun q hq => List.mem_filter.2 ⟨hL q hq, by simp; rintro rfl; exact hx hq⟩) _

theorem Es_sq (L) (f : Fn m → Rat) (c : Rat) (H) :
    Es L (fun G => (f G - c) * (f G - c)) H = Es L (fun G => f G * f G) H - 2 * c * Es L f H + c * c := by
  rw [← Es_mul_left, ← Es_sub, ← Es_const L (c * c) H, ← Es_add]; exact Es_congr fun _ => by grind

/-- Projecting `φ` moves it away from `ψ` by at most the weight of the block in `ψ`. -/
theorem project_le (S) (ψ φ : PState m d) (H) : Es S (fun G => dist2 (ψ G) (PiS S φ G)) H ≤
    Es S (fun G => dist2 (ψ G) (φ G)) H + 1 / 2 * Es S (fun G => Es S (fun G' => dist2 (ψ G) (ψ G')) G) H := by
  simp only [dist2, qnorm_eq, Es_lsum, ← lsum_mul_left, ← lsum_add, qsub, PiS]
  refine lsum_mono fun w _ => ?_
  generalize hf : (fun G => ψ G w) = f
  have e1 : Es S (fun G => (ψ G w - Es S (fun G => φ G w) G) * (ψ G w - Es S (fun G => φ G w) G)) H = _ :=
    (Es_congr_on fun G s => by rw [Es_inv _ s]).trans (Es_sq S (fun G => ψ G w) (Es S (fun G => φ G w) H) H)
  have e2 : Es S (fun G => Es S (fun G' => (ψ G w - ψ G' w) * (ψ G w - ψ G' w)) G) H =
      Es S (fun G => Es S (fun G => ψ G w * ψ G w) H - 2 * Es S (fun G => ψ G w) H * ψ G w + ψ G w * ψ G w) H := by
    refine Es_congr_on fun G s => ?_
    rw [Es_inv _ s, Es_congr (g := fun G' => (ψ G' w - ψ G w) * (ψ G' w - ψ G w)) (fun _ => by grind), Es_sq]; grind
  rw [Es_add, Es_sub, Es_mul_left, Es_const] at e2
  have e3 := Es_sq S (fun G => ψ G w - φ G w) (Es S (fun G => ψ G w - φ G w) H) H
  have e4 : (0 : Rat) ≤ _ := e3 ▸ Es_nonneg fun _ => sq_pos _
  rw [Es_sub] at e4
  rw [e1, e2]; clear e1 e2 e3 hf; grind

section grind
variable (ch2 : C.Ch2) (a : Vector C.K 7) (mu : C.Mu)

def pt (c : Nat) : Query := ⟨.H23, C.z3' ch2 a.toList mu (BitVec.ofNat 32 c)⟩
def tbl (c : Nat) (l : List C.Ans) : Cache C.P.M := (l.zipIdx c).map fun e => (pt ch2 a mu e.2, e.1)
def found : Nat → List C.Ans → Option (C.Key × BitVec 32)
  | _, [] => none
  | c, y :: l => if C.admissible (y.setWidth _) then some (y.setWidth _, BitVec.ofNat 32 c) else found (c + 1) l

theorem block_pt (c) : block C ch2 a (pt ch2 a mu c) = true := by
  simp only [block, pt, decide_true, Bool.true_and, List.isPrefixOf_iff_prefix, Ctx.z3']
  exact ⟨_, (List.append_assoc _ _ _).symm⟩

theorem block_tag {ch2 : C.Ch2} {a q} (h : block C ch2 a q = true) : q.tag = .H23 := by
  simp only [block, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem block_inj {c c' : C.Ch2} {a a' q} (h : block C c a q = true) (h' : block C c' a' q = true) : c = c' ∧ a = a' := by
  simp only [block, Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h h'
  obtain ⟨r, h⟩ := h.2; obtain ⟨r', h'⟩ := h'.2
  rw [← h', List.append_assoc, List.append_assoc] at h
  exact ⟨(toBits_append_inj h).1, (bitsK_vec_append_inj (toBits_append_inj h).2).1⟩

theorem tbl_lookup {c l q} (h : ∀ c, pt ch2 a mu c ≠ q) : (tbl ch2 a mu c l).lookup q = none := by
  rw [lookup_eq_none_iff']
  intro y hy
  obtain ⟨e, -, he⟩ := List.mem_map.1 hy
  exact h _ (congrArg Prod.fst he)

theorem grind_avoids {V : Query → Bool} (fuel ctr) (h : ∀ c, ctr ≤ c → c < ctr + fuel → V (pt ch2 a mu c) = false) :
    (C.grind' ch2 a.toList mu fuel ctr).AtMost V 0 := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ n ih =>
    have := h ctr (by omega) (by omega)
    simp only [pt] at this
    simp only [Ctx.grind', Ctx.hash, ask, Prog.bind, Prog.AtMost, this, Bool.false_eq_true, ite_false]
    intro r; split
    · trivial
    · exact ih _ fun c _ _ => h c (by omega) (by omega)

theorem grind_resample {L} (hL : ∀ c, pt ch2 a mu c ∈ L) (H0 : Fn C.P.M) (fuel ctr) (hf : ctr + fuel ≤ 2 ^ 32)
    (g : Option (C.Key × BitVec 32) → Fn C.P.M → Rat) :
    Es L (fun H => (C.grind' ch2 a.toList mu fuel ctr).ev H fun r => g r H) H0 =
      (C.sampleUntil fuel).ev H0 fun l => Es L (fun H => g (found ctr l) (ovr ((tbl ch2 a mu ctr l).lookup ·) H)) H0 := by
  induction fuel generalizing ctr g with
  | zero => rfl
  | succ n ih =>
    have e : ∀ y l (H : Fn C.P.M), ovr ((tbl ch2 a mu ctr (y :: l)).lookup ·) H =
        upd (ovr ((tbl ch2 a mu (ctr + 1) l).lookup ·) H) (pt ch2 a mu ctr) y := fun y l H => by
      funext q
      show (((pt ch2 a mu ctr, y) :: tbl ch2 a mu (ctr + 1) l).lookup q).getD _ = _
      by_cases h : q = pt ch2 a mu ctr
      · subst h; rw [lookup_cons_self, upd_same]; rfl
      · rw [lookup_cons_ne h, upd_ne _ _ h]; rfl
    simp only [Ctx.grind', Ctx.sampleUntil, ev_bind, Ctx.ev_hash, ev_bits]
    refine (Es_read (hL ctr) (fun y H => Prog.ev H (if C.admissible (y.setWidth _) then
      .pure (some (y.setWidth _, BitVec.ofNat 32 ctr)) else C.grind' ch2 a.toList mu n (ctr + 1)) fun r => g r H) H0).trans ?_
    refine avg_congr fun y => ?_
    by_cases h : C.admissible (y.setWidth _) = true
    · simp only [ite_eq_left h, ev_pure, found, e]; rfl
    · simp only [ite_eq_right h, ev_pure, ev_bind, found, e]
      rw [← ih (ctr + 1) (by omega) fun r H => g r (upd H (pt ch2 a mu ctr) y)]
      refine Es_congr fun H => ev_agree (V := (· = pt ch2 a mu ctr)) (grind_avoids _ _ _ _ _ fun c h1 h2 => ?_)
        (fun q hq => upd_ne _ _ (by simpa using hq)) _
      refine decide_eq_false fun e => ?_
      have := ofNat32_inj (a := c) (b := ctr) (by omega) (by omega) (append_toBits_inj (congrArg Query.inp e)).2
      omega

theorem sample_noQ (V) (n) : (C.sampleUntil (S := C.O) n).AtMost V 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Prog.AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun y => ?_
    split
    · trivial
    · exact ih.map _

theorem found_last (n c) : All (fun l => l ≠ [] ∧ found c l = if C.admissible (lastOf C l) then
    some (lastOf C l, BitVec.ofNat 32 (c + (l.length - 1))) else none) (C.sampleUntil (S := C.O) (n + 1)) := by
  induction n generalizing c with
  | zero =>
    simp only [Ctx.sampleUntil, all_bind]
    refine all_of_forall (fun y => ?_) _
    split <;> simp [found, lastOf, all_pure]
  | succ n ih =>
    rw [Ctx.sampleUntil, all_bind]
    refine all_of_forall (fun y => ?_) _
    split <;> rename_i h
    · simp [found, lastOf, all_pure]
    · refine (ih (c + 1)).bind fun l hl => ⟨by simp, ?_⟩
      obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil hl.1
      rw [found, ite_eq_right h, hl.2, show lastOf C (y :: z :: l) = lastOf C (z :: l) by simp [lastOf],
        show c + 1 + ((z :: l).length - 1) = c + ((y :: z :: l).length - 1) by simp; omega]
end grind

theorem finish_avoids {V : Query → Bool} (p : C.Presig) (mu) (h : ∀ c, V (pt p.pub.ch2 p.a mu c) = false) :
    (C.finish p mu).AtMost V 0 := by
  unfold Ctx.finish Ctx.challenge
  generalize 2 ^ 32 = n
  exact (grind_avoids _ _ _ n 0 fun c _ _ => h c).map _

theorem finish_resample (p : C.Presig) (mu) {L} (hL : ∀ c, pt p.pub.ch2 p.a mu c ∈ L) (H0 : Fn C.P.M)
    (g : Option (Signature C.P) → Fn C.P.M → Rat) :
    Es L (fun H => (C.finish p mu).ev H fun r => g r H) H0 = (C.sampleUntil (2 ^ 32)).ev H0 fun l =>
      Es L (fun H => g (sigOf C (tokenOf C p l) mu) (ovr ((tbl p.pub.ch2 p.a mu 0 l).lookup ·) H)) H0 := by
  unfold Ctx.finish Ctx.challenge
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ 32 = n + 1 := ⟨2 ^ 32 - 1, by omega⟩
  rw [hn]
  simp only [bind_eq, pure_eq, ev_bind, ev_pure]
  rw [grind_resample _ _ _ hL H0 _ _ (by omega)]
  refine ev_congr_on (found_last n 0) fun l hl => Es_congr fun H => ?_
  rw [hl.2]; congr 1
  by_cases h : C.admissible (lastOf C l) = true <;> simp [sigOf, tokenOf, openingOf, h]

end Faest.Quantum
