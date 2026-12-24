import Faest.QProof.RunK
/-! From lazy sampling to the eager semantics. -/
namespace Faest
variable {m d : Nat} {α β : Type}
open QProg

theorem wp_eq_Es {L} {p : Prog (RO m) α} (hp : p.Within L) (c : Cache m) (f : α → Rat) (H0 : Fn m) :
    wp p c (fun r => f r.1) = Es L (fun H => p.ev (ovr (c.lookup ·) H) f) H0 := by
  induction p generalizing c with
  | pure a => simp
  | unif n k ih => rw [wp_unif]; simp only [Prog.ev_unif, Es_avg]; exact avg_congr fun i => ih i (hp i) c
  | query q k ih =>
    have e : (Prog.query q k : Prog (RO m) α) = (Prog.ask (S := RO m) q).bind k := rfl
    rw [e, wp_bind, ← e]
    cases h : c.lookup q with
    | some a =>
      rw [wp_ask_hit h, ih a (hp.2 a)]
      exact Es_congr fun H => by rw [Prog.ev_query]; simp only [ovr, h, Option.getD_some]
    | none =>
      rw [wp_ask_miss h]
      have : ∀ H : Fn m, Prog.ev (ovr (c.lookup ·) H) (Prog.query q k : Prog (RO m) α) f =
          Prog.ev (ovr (c.lookup ·) H) (k (H q)) f := fun H => by
        rw [Prog.ev_query]; simp only [ovr, h, Option.getD_none]
      simp only [this]
      rw [Es_read hp.1 fun a H => Prog.ev (ovr (c.lookup ·) H) (k a) f]
      refine avg_congr fun a => (ih a (hp.2 a) _).trans (Es_congr fun H => ?_)
      congr 1; funext y
      by_cases e : y = q
      · subst e; simp [ovr, h]
      · simp only [ovr, lookup_cons_ne e, upd_ne _ _ e]
theorem probROM_eq_Es {L} {p : Prog (RO m) Bool} (hp : p.Within L) :
    probROM p = E0 L fun H => p.ev H b2r := by
  rw [probROM_eq, ← funext fun r : Bool × Cache m => b2r_eq r.1]
  exact wp_eq_Es hp [] b2r _

theorem within_mapList {L} {g : α → Prog (RO m) β} {l : List α} (h : ∀ a ∈ l, (g a).Within L) :
    (Prog.mapList g l).Within L := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact (h a (by simp)).bind fun _ => (ih fun b hb => h b (by simp [hb])).bind fun _ => trivial
theorem weight_within {L} {p : QProg (RO m) m d Bool} (h : p.Within L) (ψ) : (p.weight ψ).Within L := by
  induction p generalizing ψ with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i) ψ
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r) ψ⟩
  | gate U _ k ih => exact ih h _
  | measure b k ih => exact (ih _ (h _) _).bind fun _ => (ih _ (h _) _).bind fun _ => trivial
  | qquery x put _ k ih =>
    exact (within_mapList (g := fun w => Prog.ask (S := RO m) (x w)) fun w _ => ⟨h.1 w, fun _ => trivial⟩).bind fun _ => ih h.2 _
theorem ev_weight (H : Fn m) (p : QProg (RO m) m d Bool) (ψ) (c : Rat) :
    (p.weight ψ).ev H (fun x => c + x) = c + p.run H ψ b2r := by
  unfold QProg.run
  induction p generalizing ψ c with
  | pure a => cases a <;> simp [weight, b2r]
  | unif n k ih => simp only [weight, Prog.ev_unif, ih, runK_unif, avg_add, avg_const]
  | query q k ih => exact ih _ _ _
  | gate U _ k ih => exact ih _ _
  | measure b k ih =>
    simp only [weight, Prog.ev_bind, Prog.ev_pure, ← Rat.add_assoc, ih, runK_measure]
    rw [Prog.ev_add, ih, Prog.ev_const]
    have e1 : (fun w => if b w = true then ψ w else 0) = cut b true ψ := rfl
    have e2 : (fun w => if b w = true then 0 else ψ w) = cut b false ψ := by
      funext w; unfold cut; cases b w <;> simp
    rw [e1, e2]
  | qquery x put _ k ih =>
    rw [weight, Prog.ev_bind, Prog.ev_mapList (v := fun w => H (x w)) fun _ _ _ => rfl, ih, runK_qquery]
    congr 2; funext w; simp

theorem probQROM_eq {L} {p : QProg (RO m) m d Bool} (h : p.Within L) :
    probQROM p = E0 L fun H => p.run H (qinit d) b2r := by
  have := wp_eq_Es (weight_within h (qinit d)) [] (fun x => 0 + x) fun _ => 0
  simp only [ev_weight] at this
  simp only [Rat.zero_add] at this
  exact this

theorem exists_bound [Enum β] {P : β → Nat → Prop} (h : ∀ b, ∃ N, ∀ N', N ≤ N' → P b N') :
    ∃ N, ∀ N', N ≤ N' → ∀ b, P b N' := by
  have : ∀ l : List β, ∃ N, ∀ N', N ≤ N' → ∀ b ∈ l, P b N' := fun l => by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨M, hM⟩ := h a
      refine ⟨max N M, fun N' e b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hM _ (by omega)
      · exact hN _ (by omega) b hb
  obtain ⟨N, hN⟩ := this Enum.elems
  exact ⟨N, fun N' e b => hN N' e b (Enum.complete b)⟩
theorem Covers.mono {L N N'} (h : Covers L N') (e : N ≤ N') : Covers L N := fun q k => h q (by omega)
theorem exists_within (p : QProg (RO m) m d α) : ∃ N, ∀ L, Covers L N → p.Within L := by
  suffices ∃ N, ∀ N', N ≤ N' → ∀ L, Covers L N' → p.Within L from
    let ⟨N, h⟩ := this; ⟨N, h N (Nat.le_refl _)⟩
  induction p with
  | pure a => exact ⟨0, fun _ _ _ _ => trivial⟩
  | unif n k ih => obtain ⟨N, h⟩ := exists_bound ih; exact ⟨N, fun N' e L c i => h N' e i L c⟩
  | query q k ih =>
    obtain ⟨N, h⟩ := exists_bound (β := BitVec m) ih
    exact ⟨max N q.inp.length, fun N' e L c => ⟨c q (by omega), fun r => h N' (by omega) r L c⟩⟩
  | gate U _ k ih => exact ih
  | measure b k ih => obtain ⟨N, h⟩ := exists_bound ih; exact ⟨N, fun N' e L c i => h N' e i L c⟩
  | qquery x put _ k ih =>
    obtain ⟨N, h⟩ := ih
    obtain ⟨M, hM⟩ := exists_bound (P := fun w N => (x w).inp.length ≤ N) fun w => ⟨_, fun _ e => e⟩
    exact ⟨max N M, fun N' e L c => ⟨fun w => c _ (hM N' (by omega) w), h N' (by omega) L c⟩⟩
theorem within_ofProg {L} {p : Prog (RO m) α} : (QProg.ofProg p : QProg (RO m) m d α).Within L ↔ p.Within L := by
  induction p <;> simp [ofProg, QProg.Within, Prog.Within, *]

theorem exists_nodup (l : List α) : ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨l', h, k⟩ := ih
    by_cases e : a ∈ l'
    · exact ⟨l', h, fun b => by rw [List.mem_cons, ← k]; exact ⟨Or.inr, fun x => x.elim (· ▸ e) id⟩⟩
    · exact ⟨a :: l', List.nodup_cons.2 ⟨e, h⟩, fun b => by simp [k]⟩
theorem exists_covers (N : Nat) : ∃ L : List Query, L.Nodup ∧ Covers L N := by
  have hb : ∀ N, ∃ B : List Bits, ∀ b : Bits, b.length ≤ N → b ∈ B := fun N => by
    induction N with
    | zero => exact ⟨[[]], fun b h => by simpa using h⟩
    | succ N ih =>
      obtain ⟨B, h⟩ := ih
      refine ⟨[] :: (B.map (true :: ·) ++ B.map (false :: ·)), fun b e => ?_⟩
      cases b with
      | nil => simp
      | cons x b => cases x <;> simpa using h b (by simpa using e)
  obtain ⟨B, h⟩ := hb N
  obtain ⟨L, h1, h2⟩ := exists_nodup
    ([Tag.H0, .H1, .H20, .H21, .H22, .H23, .H3, .H4, .H5, .H7, .Hlbl].flatMap fun t => B.map fun b => (⟨t, b⟩ : Query))
  refine ⟨L, h1, fun q e => (h2 q).2 (List.mem_flatMap.2 ⟨q.tag, by cases q.tag <;> simp, ?_⟩)⟩
  exact List.mem_map.2 ⟨q.inp, h _ e, rfl⟩
/-- One list for two programs and any length bound. -/
theorem exists_list {d' : Nat} (p : QProg (RO m) m d α) (p' : QProg (RO m) m d' β) (N : Nat) :
    ∃ L : List Query, L.Nodup ∧ Covers L N ∧ p.Within L ∧ p'.Within L := by
  obtain ⟨a, ha⟩ := exists_within p; obtain ⟨b, hb⟩ := exists_within p'
  obtain ⟨L, h, c⟩ := exists_covers (max N (max a b))
  exact ⟨L, h, c.mono (by omega), ha L (c.mono (by omega)), hb L (c.mono (by omega))⟩
/-- For all large enough lists, `probQROM` is the eager value. -/
theorem probQROM_large (p : QProg (RO m) m d Bool) :
    ∃ N, ∀ L, Covers L N → probQROM p = E0 L fun H => p.run H (qinit d) b2r :=
  let ⟨N, h⟩ := exists_within p; ⟨N, fun L c => probQROM_eq (h L c)⟩
/-- Pointwise comparison. -/
theorem probQROM_mono {p p' : QProg (RO m) m d Bool}
    (h : ∀ H, p.run H (qinit d) b2r ≤ p'.run H (qinit d) b2r) : probQROM p ≤ probQROM p' := by
  obtain ⟨L, _, _, a, b⟩ := exists_list p p' 0
  rw [probQROM_eq a, probQROM_eq b]; exact Es_mono h
theorem probQROM_congr {p p' : QProg (RO m) m d Bool}
    (h : ∀ H, p.run H (qinit d) b2r = p'.run H (qinit d) b2r) : probQROM p = probQROM p' :=
  Rat.le_antisymm (probQROM_mono fun H => h H ▸ Rat.le_refl) (probQROM_mono fun H => h H ▸ Rat.le_refl)
theorem probQROM_unif (n) (k : Fin (n + 1) → QProg (RO m) m d Bool) :
    probQROM (.unif n k) = avg fun i => probQROM (k i) := by
  obtain ⟨L, _, _, a, _⟩ := exists_list (.unif n k) (.unif n k) 0
  rw [probQROM_eq a]
  simp only [fun i => probQROM_eq (a i), E0, ← Es_avg]; rfl
theorem probQROM_coins (p : Prog (RO m) α) (hp : p.AtMost (fun _ => true) 0) (k : α → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg p).bind k) = p.ev (fun _ => 0) fun a => probQROM (k a) := by
  induction p with
  | pure a => rfl
  | unif n g ih => exact (probQROM_unif n _).trans (avg_congr fun i => ih i (hp i))
  | query q g ih => simp [Prog.AtMost] at hp
theorem probQROM_bits (n) (k : BitVec n → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg (Prog.bits n)).bind k) = avg fun a => probQROM (k a) := by
  rw [probQROM_coins _ (Prog.atMost_bits _ _), Prog.ev_bits]
theorem probQROM_keyGen (C : Ctx) (k : C.Key × PK C.P → QProg C.O C.P.M d Bool) :
    probQROM ((QProg.ofProg C.keyGen).bind k) =
      (C.keyGen (S := Sig.empty)).expect fun kp => probQROM (k kp) := by
  rw [probQROM_coins C.keyGen (fun _ _ _ => trivial), Prog.ev_eq_expect]; rfl
theorem probQROM_nonneg (p : QProg (RO m) m d Bool) : 0 ≤ probQROM p := by
  obtain ⟨L, _, _, a, _⟩ := exists_list p p 0
  rw [probQROM_eq a]; exact Es_nonneg fun H => (run_QF H p b2r_range).nonneg _
theorem probQROM_le_one (p : QProg (RO m) m d Bool) : probQROM p ≤ 1 := by
  obtain ⟨L, _, _, a, _⟩ := exists_list p p 0
  rw [probQROM_eq a]
  exact Es_le fun H => Rat.le_trans ((run_QF H p b2r_range).le _) (qnorm_init_le d)

end Faest
