import Faest.QProof.RecMain
namespace Faest
variable {m d : Nat} {α : Type}
theorem recordF {tags : List Tag} (hn : tags.Nodup) {P : Fn m → Cache m → Prop} {n : Nat} {δ r : Tag → Rat}
    {r0 : Rat} (hP : RecP tags P n δ) (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t)
    (hr0 : 0 < r0 ∧ (n : Rat) / 2 ^ m ≤ r0 * r0) (p : QProg (FRO m) m d Bool) (nt : Tag → Nat)
    (ht : ∀ t ∈ tags, p.AtMost (fun q : Query × Bool => !q.2 && q.1.tag = t) (·.tag = t) (nt t))
    (htot : p.AtMost (fun q : Query × Bool => q.1.tag ∈ tags) (·.tag ∈ tags) n)
    (hleaf : ∀ H, p.AllLogF H [] [] fun b c ign => b = true → P H (c.filter fun e => e.1 ∉ ign)) :
    probQROM p.erase ≤ (lsum tags (fun t => nt t * r t) + r0) ^ 2 := by
  obtain ⟨L, hL, _, w, _⟩ := exists_list p.erase p.erase 0
  have _ := hn
  have k := Rc.main hL hP hr hr0 p [] [] nt 0 n (fun _ => qinit d) w ht htot (by omega)
    (by rw [Rc.pot_init fun H => ind_false (by simp)]; exact Rat.le_refl) (by simp) (by simp)
    fun H _ _ => ⟨by simp, hleaf H⟩
  rw [Rc.pot_init fun H => ind_false (hP.nil H)] at k
  have z := k.zero (Rc.NL_nonneg _)
  have n1 : Rc.NL L (fun _ : Fn m => qinit d) ≤ 1 := Es_le fun _ => by
    rw [Rat.one_mul]; exact qnorm_init_le d
  have := Rat.mul_le_mul_of_nonneg_left n1 (sq_pos (Rc.cost tags r r0 nt))
  rw [probQROM_eq w]
  unfold Rc.Val Rc.cost at *
  grind

/-- All queries counted. -/
def QProg.flag : QProg (RO m) m d α → QProg (FRO m) m d α
  | .pure a => .pure a
  | .unif n k => .unif n fun i => flag (k i)
  | .query q k => .query (q, false) fun r => flag (k r)
  | .gate U h k => .gate U h (flag k)
  | .measure b k => .measure b fun r => flag (k r)
  | .qquery x put h k => .qquery x put h (flag k)

theorem QProg.erase_flag (p : QProg (RO m) m d α) : p.flag.erase = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (QProg.unif n) (funext ih)
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | gate U h k ih => exact congrArg (QProg.gate U h) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put h k ih => exact congrArg (QProg.qquery x put h) ih

theorem QProg.atMost_flag {a : Query × Bool → Bool} {b : Query → Bool} (p : QProg (RO m) m d α) (n : Nat) :
    p.flag.AtMost a b n ↔ p.AtMost (fun q => a (q, false)) b n := by
  induction p generalizing n <;> simp only [flag, AtMost, *]

theorem QProg.allLog_flag (H : Fn m) (p : QProg (RO m) m d α) (c : Cache m) (Q : α → Cache m → Prop)
    (h : p.AllLog H c Q) : p.flag.AllLogF H c [] fun a c i => i = [] ∧ Q a c := by
  induction p generalizing c with
  | pure a => exact ⟨rfl, h⟩
  | unif n k ih => exact fun i => ih i c (h i)
  | query q k ih => exact ih _ _ h
  | gate U _ k ih => exact ih c h
  | measure b k ih => exact fun i => ih i c (h i)
  | qquery x put _ k ih => exact ih c h

theorem sum_pred {tags : List Tag} {nt : Tag → Nat} {b : Tag → Bool} {t n} (ht : t ∈ tags) (e : b t = true)
    (h : ∀ t ∈ tags, b t = true → 1 ≤ nt t) (s : (tags.map nt).sum ≤ n) :
    1 ≤ n ∧ (tags.map fun t => if b t then nt t - 1 else nt t).sum ≤ n - 1 := by
  have le : ∀ l : List Tag, (l.map fun t => if b t then nt t - 1 else nt t).sum ≤ (l.map nt).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega
  suffices (tags.map fun t => if b t then nt t - 1 else nt t).sum + 1 ≤ (tags.map nt).sum by omega
  clear s
  induction tags with
  | nil => cases ht
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · have := h t ht e; have := le l; rw [ite_eq_left e]; omega
    · have := ih ht fun t k => h t (List.mem_cons_of_mem _ k); split <;> omega

theorem QProg.atMost_tags {tags : List Tag} (p : QProg (RO m) m d α) (nt : Tag → Nat) (n : Nat)
    (ht : ∀ t ∈ tags, p.AtMost (fun q : Query => q.tag = t) (·.tag = t) (nt t)) (hsum : (tags.map nt).sum ≤ n) :
    p.AtMost (fun q : Query => q.tag ∈ tags) (·.tag ∈ tags) n := by
  induction p generalizing nt n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i nt n (fun t h => ht t h i) hsum
  | gate U _ k ih => exact ih nt n ht hsum
  | measure b k ih => exact fun i => ih i nt n (fun t h => ht t h i) hsum
  | query q k ih =>
    simp only [AtMost] at ht ⊢
    let b : Tag → Bool := fun t => q.tag = t
    have h1 : ∀ t ∈ tags, (b t = true → 1 ≤ nt t) ∧ ∀ y, (k y).AtMost (fun q : Query => q.tag = t) (·.tag = t)
        (if b t then nt t - 1 else nt t) := fun t h => by
      have := ht t h
      by_cases e : b t = true
      · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
      · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
    split
    · rename_i e
      have := sum_pred (b := b) (of_decide_eq_true e) (by simp [b]) (fun t h => (h1 t h).1) hsum
      exact ⟨this.1, fun y => ih y _ _ (fun t h => (h1 t h).2 y) this.2⟩
    · rename_i e
      refine fun y => ih y nt n (fun t h => ?_) hsum
      have := ht t h
      rw [ite_eq_right fun k => e (by rw [of_decide_eq_true k]; simpa)] at this
      exact this y
  | qquery x put _ k ih =>
    simp only [AtMost] at ht ⊢
    let b : Tag → Bool := fun t => (List.finRange d).any fun w => (x w).tag = t
    have h1 : ∀ t ∈ tags, (b t = true → 1 ≤ nt t) ∧ k.AtMost (fun q : Query => q.tag = t) (·.tag = t)
        (if b t then nt t - 1 else nt t) := fun t h => by
      have := ht t h
      by_cases e : b t = true
      · rw [ite_eq_left e] at this ⊢; exact ⟨fun _ => this.1, this.2⟩
      · rw [ite_eq_right e] at this ⊢; exact ⟨fun k => (e k).elim, this⟩
    split
    · rename_i e
      obtain ⟨w, e⟩ : ∃ w, (x w).tag ∈ tags := by simpa using e
      have := sum_pred (b := b) e (by simp [b]) (fun t h => (h1 t h).1) hsum
      exact ⟨this.1, ih _ _ (fun t h => (h1 t h).2) this.2⟩
    · rename_i e
      refine ih nt n (fun t h => ?_) hsum
      have := ht t h
      rwa [ite_eq_right fun k => e (by
        obtain ⟨w, k⟩ : ∃ w, (x w).tag = t := by simpa using k
        simpa using ⟨w, k ▸ h⟩)] at this

theorem QProg.allLog_bind {β : Type} (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (c : Cache m)
    (Q : β → Cache m → Prop) :
    (p.bind g).AllLog H c Q ↔ p.AllLog H c fun a c' => (g a).AllLog H c' Q := by
  induction p generalizing c with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' fun i => ih i c
  | query q k ih => exact ih _ _
  | gate U h k ih => exact ih c
  | measure b k ih => exact forall_congr' fun i => ih i c
  | qquery x put h k ih => exact ih c

theorem QProg.AllLog.mono {H : Fn m} {p : QProg (RO m) m d α} {c : Cache m} {Q Q' : α → Cache m → Prop}
    (h : p.AllLog H c Q) (hq : ∀ a c, Q a c → Q' a c) : p.AllLog H c Q' := by
  induction p generalizing c with
  | pure a => exact hq _ _ h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ h
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h

theorem QProg.allLogF_bind {β : Type} (H : Fn m) (p : QProg (FRO m) m d α) (g : α → QProg (FRO m) m d β)
    (c : Cache m) (ign : List Query) (Q : β → Cache m → List Query → Prop) :
    (p.bind g).AllLogF H c ign Q ↔ p.AllLogF H c ign fun a c' i' => (g a).AllLogF H c' i' Q := by
  induction p generalizing c ign with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' fun i => ih i c ign
  | query q k ih =>
    simp only [QProg.bind, QProg.AllLogF]
    split
    · exact ih _ _ _
    · exact ih _ _ _
  | gate U h k ih => exact ih c ign
  | measure b k ih => exact forall_congr' fun i => ih i c ign
  | qquery x put h k ih => exact ih c ign

theorem QProg.AllLogF.mono {H : Fn m} {p : QProg (FRO m) m d α} {c : Cache m} {ign : List Query}
    {Q Q' : α → Cache m → List Query → Prop}
    (h : p.AllLogF H c ign Q) (hq : ∀ a c i, Q a c i → Q' a c i) : p.AllLogF H c ign Q' := by
  induction p generalizing c ign with
  | pure a => exact hq _ _ _ h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih =>
    simp only [QProg.AllLogF] at h ⊢
    split
    · rename_i e; rw [ite_eq_left e] at h; exact ih _ h
    · rename_i e; rw [ite_eq_right e] at h; exact ih _ h
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h

theorem record {tags : List Tag} (hn : tags.Nodup) {P : Fn m → Cache m → Prop} {n : Nat} {δ r : Tag → Rat}
    {r0 : Rat} (hP : RecP tags P n δ) (hr : ∀ t ∈ tags, 0 < r t ∧ 5 * δ t ≤ r t * r t)
    (hr0 : 0 < r0 ∧ (n : Rat) / 2 ^ m ≤ r0 * r0) (p : QProg (RO m) m d Bool) (nt : Tag → Nat)
    (ht : ∀ t ∈ tags, p.AtMost (fun q : Query => q.tag = t) (·.tag = t) (nt t))
    (hsum : (tags.map nt).sum ≤ n)
    (hleaf : ∀ H, p.AllLog H [] fun b c => b = true → P H c) :
    probQROM p ≤ (lsum tags (fun t => nt t * r t) + r0) ^ 2 := by
  rw [← p.erase_flag]
  refine recordF hn hP hr hr0 p.flag nt (fun t h => (p.atMost_flag _).2 (by simpa using ht t h))
    ((p.atMost_flag _).2 (p.atMost_tags nt n ht hsum)) fun H => ?_
  exact (p.allLog_flag H [] _ (hleaf H)).mono fun b c i ⟨e, k⟩ hb => by
    subst e; rw [List.filter_eq_self.2 (by simp)]; exact k hb

end Faest
