import Faest.Proof.SepPrpCore
/-! The chance of a call under the hidden key, or with the trapdoor while that key is weak. -/
namespace Faest.Sep.Perm
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat} {S : Sig} {α : Type}

theorem avg_weak (ha : a ≤ C.P.lam) : avg (fun r => ind (C.weak a r = true)) = 1 / 2 ^ a := avg_low ha

abbrev Full (C : Ctx) (a : Nat) (S : Sig) := (S.plus (C.BrkSig a)).cipher C.P.lam 128
abbrev Trap (C : Ctx) (a : Nat) := BitVec (C.P.lam - a)

def brkE (a : Nat) (E : C.Ciph) (s : Trap C a) : (C.BrkSig a).Fn := (C.withE E).brk a s fun _ => true

def atTrap (s : Trap C a) : (Full C a S).Q → Prop
  | .inl (.inr q) => q.s = s
  | _ => False

theorem brkE_ne {E : C.Ciph} {s : Trap C a} {q : BrkQ C.P a} (h : q.s ≠ s) : brkE a E s q = none := ite_eq_right h

theorem brkE_put {E : C.Ciph} {k} (h : ¬C.weak a k = true) (F s q) : brkE a (put E k F) s q = brkE a E s q := by
  unfold brkE brk
  refine congrArg (fun p => if q.s = s then some (if C.aligned q.iv then (allBits _).find? p else none) else none)
    (funext fun r => ?_)
  by_cases e : r = k
  · have : (C.withE E).weak a r = false := by rw [e]; exact Bool.eq_false_iff.2 h
    have h' : (C.withE (put E k F)).weak a r = false := this
    rw [this, h']; rfl
  · have : ∀ t m, (C.withE (put E k F)).prg r q.iv t m = (C.withE E).prg r q.iv t m := fun t m => by
      simp only [prg, put, ite_eq_right e]
    simp only [leafCommit, this]; rfl

variable (E : C.Ciph) (c : S.Fn)

theorem trap_le {B : Prog (Full C a S) α} {t : Nat} (h : B.Asks Sum.isRight t) {l : List (Trap C a)} (hl : l.Nodup) :
    lsum l (fun s => hit (atTrap s) (world E (brkE a E s) c) B) ≤ t := by
  induction B generalizing t with
  | pure x => simp only [hit, lsum_zero]; exact Rat.natCast_nonneg
  | unif m k ih => simp only [hit]; rw [← avg_lsum]; exact avg_le fun i => ih i (h i)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    rcases q with (q | q) | q
    · exact Rat.le_trans (lsum_mono fun s _ => by rw [hit_good not_false]; exact Rat.le_refl) (ih (c q) (h2 _))
    · have h1 := h1 rfl
      have := ih none (h2 _)
      refine Rat.le_trans (lsum_mono (g := fun s => ind (s = q.s) + hit (atTrap s) (world E (brkE a E s) c) (k none))
        fun s _ => ?_) ?_
      · have := hit_range (atTrap s) (world E (brkE a E s) c) (k none)
        by_cases e : q.s = s
        · rw [hit_bad e, ind_true e.symm]; grind
        · rw [hit_good e, ind_false (Ne.symm e), Rat.zero_add]
          show hit _ _ (k (brkE a E s q)) ≤ _
          rw [brkE_ne e]; exact Rat.le_refl
      · rw [lsum_add, lsum_ind_eq_of_nodup hl]
        have h3 := ind_le_one (q.s ∈ l)
        have h4 : ((t - 1 : Nat) : Rat) + 1 = t := by exact_mod_cast Nat.sub_add_cancel h1
        simp only [Sum.elim_inl, Sum.isRight_inr, ite_true] at this
        grind
    · exact Rat.le_trans (lsum_mono fun s _ => by rw [hit_good not_false]; exact Rat.le_refl) (ih (E.answer q) (h2 _))

noncomputable def cost (B : Prog (Full C a S) α) (s : Trap C a) : Rat :=
  2 ^ C.P.lam * avg (fun r => hit (atKey r) (world E (brkE a E s) c) B) +
    2 ^ (C.P.lam - a) * hit (atTrap s) (world E (brkE a E s) c) B

theorem pow_cancel {n : Nat} {x y : Rat} (h : x ≤ y / 2 ^ n) : 2 ^ n * x ≤ y := by
  have p : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt p)
  rwa [Rat.mul_comm _ (_ / _), Rat.div_mul_cancel (by grind)] at this

theorem div_le_of_le_mul {x y p : Rat} (hp : 0 < p) (h : x ≤ y * p) : x / p ≤ y := by
  have := div_le_div_right' (Rat.le_of_lt hp) h
  rwa [Rat.mul_div_cancel (by grind)] at this

/-- A potential in the remaining calls and the trapdoors not yet excluded. -/
theorem cost_le (Φ : Nat → Nat → Rat) (U : Nat) (h0 : ∀ t u, u ≤ U → 0 ≤ Φ t u)
    (hE : ∀ t u, u ≤ U → u + Φ t u ≤ Φ (t + 1) u)
    (hB : ∀ t u, u + 1 ≤ U → t + 2 ^ (C.P.lam - a) + Φ t u ≤ Φ (t + 1) (u + 1))
    {B : Prog (Full C a S) α} {t : Nat} (h : B.Uses t) {l : List (Trap C a)} (hl : l.Nodup) (hU : l.length ≤ U) :
    lsum l (cost E c B) ≤ Φ t l.length := by
  have up (t u) (hu : u ≤ U) : Φ t u ≤ Φ (t + 1) u := by
    have := hE t u hu; have : (0 : Rat) ≤ u := Rat.natCast_nonneg; grind
  have keep (q) (k : _ → Prog (Full C a S) α) (s r) (h1 : ¬q.isRight) (h2 : ¬atTrap s q)
      (e : world E (brkE a E s) c q = r) : cost E c (.query q k) s = cost E c (k r) s := by
    unfold cost
    rw [hit_good h2, e]
    congr 2; refine avg_congr fun r' => ?_
    rw [hit_good (by cases q <;> simp_all [atKey]), e]
  induction B generalizing t l with
  | pure x => 
    rw [show cost E c (.pure x) = fun _ => 0 by funext s; simp [cost, hit], lsum_zero]; exact h0 _ _ hU
  | unif m k ih =>
    have : cost E c (.unif m k) = fun s => avg fun i => cost E c (k i) s := by
      funext s; simp only [cost, hit, avg_add, avg_mul_left]; rw [avg_comm]
    rw [this, ← avg_lsum]; exact avg_le fun i => ih i (h i) hl hU
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    rcases q with (q | q) | q
    · rw [lsum_congr fun s _ => keep _ k s (c q) (by simp) not_false rfl]; exact ih _ (h2 _) hl hU
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := h1 rfl; omega⟩
      replace h2 : ∀ r, (k r).Uses t := h2
      by_cases hm : q.s ∈ l
      · have hp := List.perm_cons_erase hm
        have hn := List.nodup_cons.1 (hp.nodup_iff.1 hl)
        have ne (s) (hs : s ∈ l.erase q.s) : q.s ≠ s := fun e => hn.1 (by subst e; exact hs)
        have hlen := hp.length_eq
        rw [List.length_cons] at hlen
        rw [lsum_perm hp, hlen]
        refine Rat.le_trans ?_ (hB _ _ (hlen ▸ hU))
        have a1 : lsum (l.erase q.s) (cost E c (.query (.inl (.inr q)) k)) ≤ Φ t (l.erase q.s).length := by
          rw [lsum_congr fun s hs => keep _ k s none (by simp) (ne s hs) (brkE_ne (ne s hs))]
          exact ih _ (h2 _) hn.2 (by omega)
        have a2 := pow_cancel (Rat.le_trans (key_step (world E (brkE a E q.s) c) (.inl (.inr q)) k)
          (show _ ≤ (t : Rat) / 2 ^ C.P.lam by
            have := key_le (fun _ => rfl) (world E (brkE a E q.s) c) (h2 (world E (brkE a E q.s) c (.inl (.inr q))))
            simpa [Rat.div_def] using this))
        simp only [lsum, cost] at a1 ⊢
        rw [hit_bad (bad := atTrap q.s) (q := .inl (.inr q)) rfl]
        grind
      · rw [lsum_congr fun s hs => keep _ k s none (by simp) (fun e : q.s = s => hm (e ▸ hs))
          (brkE_ne fun e => hm (e ▸ hs))]
        exact Rat.le_trans (ih _ (h2 _) hl hU) (up _ _ hU)
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := h1 rfl; omega⟩
      refine Rat.le_trans (lsum_mono (g := fun s => 1 + cost E c (k (E.answer q)) s) fun s _ => ?_) ?_
      · have p : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
        have := Rat.mul_le_mul_of_nonneg_left (key_step (world E (brkE a E s) c) (.inr q) k) (Rat.le_of_lt p)
        rw [Rat.mul_add, Rat.mul_comm _ (_ / _), Rat.div_mul_cancel (by grind)] at this
        unfold cost
        rw [hit_good (bad := atTrap s) (q := .inr q) not_false, ← Rat.add_assoc]
        exact Rat.add_le_add_right.2 this
      · rw [lsum_add, lsum_const, Rat.mul_one]
        exact Rat.le_trans (Rat.add_le_add_left.2 (ih _ (h2 _) hl hU)) (hE _ _ hU)

theorem cost_joint {B : Prog (Full C a S) α} {t : Nat} (h : B.Uses t) :
    avg (cost E c B) ≤ t + (min t (2 ^ (C.P.lam - a)) : Nat) / 2 := by
  have hc : (Enum.elems : List (Trap C a)).length = 2 ^ (C.P.lam - a) := card_bitVec _
  have h1 := cost_le E c (fun t u => u * t + 2 ^ (C.P.lam - a) * u - u * (u + 1) / 2) (2 ^ (C.P.lam - a)) ?_ ?_ ?_ h
    Enum.nodup (Nat.le_of_eq hc)
  have h2 := cost_le E c (fun t _ => t * 2 ^ (C.P.lam - a) + t * t / 2) (2 ^ (C.P.lam - a)) ?_ ?_ ?_ h
    Enum.nodup (Nat.le_of_eq hc)
  all_goals
    have p : (0 : Rat) < 2 ^ (C.P.lam - a) := Rat.pow_pos (by decide)
    have e : ((2 ^ (C.P.lam - a) : Nat) : Rat) = 2 ^ (C.P.lam - a) := Rat.natCast_pow ..
  · unfold avg
    rw [card_bitVec, e]
    refine div_le_of_le_mul p ?_
    rw [hc, e] at h1
    rcases Nat.le_total t (2 ^ (C.P.lam - a)) with m | m
    · have := Rat.mul_le_mul_of_nonneg_left (e ▸ Rat.natCast_le_natCast.2 m) (Rat.natCast_nonneg (a := t))
      rw [Nat.min_eq_left m]; grind
    · rw [Nat.min_eq_right m, e]; grind
  · intro t u _
    have z : (0 : Rat) ≤ t := Rat.natCast_nonneg
    have := Rat.mul_nonneg z z; have := Rat.mul_nonneg z (Rat.le_of_lt p); grind
  · intro t u hu
    have := e ▸ Rat.natCast_le_natCast.2 hu
    have z : (0 : Rat) ≤ t := Rat.natCast_nonneg
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro t u _
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro t u hu
    have z : (0 : Rat) ≤ u := Rat.natCast_nonneg
    have := Rat.mul_nonneg z (Rat.natCast_nonneg (a := t))
    have h3 : ((u + 1 : Nat) : Rat) ≤ (2 * 2 ^ (C.P.lam - a) : Nat) :=
      Rat.natCast_le_natCast.2 (by have := Nat.two_pow_pos (C.P.lam - a); omega)
    rw [Rat.natCast_add, Rat.natCast_mul, e] at h3
    have := Rat.mul_le_mul_of_nonneg_left h3 z
    simp only [show ((1 : Nat) : Rat) = 1 from rfl, show ((2 : Nat) : Rat) = 2 from rfl] at this
    grind
  · intro t u _
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  · intro t u _
    simp only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind

theorem cost_split {B : Prog (Full C a S) α} {tE tB : Nat} (h1 : B.Calls tE) (h2 : B.Asks Sum.isRight tB) :
    avg (cost E c B) ≤ tE + tB := by
  unfold cost
  rw [avg_add, avg_mul_left (2 ^ (C.P.lam - a))]
  have a1 : avg (fun s : Trap C a => 2 ^ C.P.lam * avg fun r => hit (atKey r) (world E (brkE a E s) c) B) ≤ tE :=
    avg_le fun s => pow_cancel (key_le (fun _ => rfl) _ h1)
  have a2 : 2 ^ (C.P.lam - a) * avg (fun s : Trap C a => hit (atTrap s) (world E (brkE a E s) c) B) ≤ tB := pow_cancel (by
    unfold avg
    rw [card_bitVec, Rat.natCast_pow]
    exact div_le_div_right' (Rat.pow_nonneg (by decide)) (trap_le E c h2 Enum.nodup))
  grind

end Faest.Sep.Perm
