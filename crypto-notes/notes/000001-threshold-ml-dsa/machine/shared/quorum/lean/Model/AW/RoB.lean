import Model.AW.RoA
/-! Strings that were ever closed, the weight that is left, and the steps. -/
namespace E2E.AW.Ro
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab Rare batchDraw form phNo Hit keyO partAt textOf xorY usePts str
set_option exponentiation.threshold 600
variable {N n Q : Nat} {s s' : SE} {r r' : StS} {L L' : Lg N} {M M' a b a' b' : Nat} {E : Env} {k : FKey} {u : Us N}

def code (σ : Str) : Nat := ((σ.1 * 24 + phNo σ.2.1) * 128 + σ.2.2.1.val) * 8 + σ.2.2.2
def Was (s : SE) (c : Nat) : Prop := ∃ σ x y, code σ = c ∧ s.rd σ.1 = some x ∧ look s.dat (σ.1, σ.2.1) = some y ∧ σ.2.2.1.val < 128 ∧ σ.2.2.2 < 8 ∧
  ((∃ e ∈ s.shut, e.1 = σ) ∨ σ.2.2.1 ∈ s.C x.m)
/-- G holds the numbers of the strings that were ever closed; a and b are the budgets that are left of Q. -/
structure All (n Q : Nat) (G : List Nat) (s : SE) (r : StS) (L : Lg N) (M a b : Nat) : Prop where
  lnk : Lnk N n s r
  kept : Kept s L
  shut : ∀ e ∈ s.shut, Closed s e.1
  was : G.Nodup ∧ s.shut.length ≤ G.length ∧ ∀ c ∈ G, Was s c
  tb : s.tb.length + 268 * s.shut.length + a ≤ Q
  left : a * (3072 * n) + (3072 * n - G.length) * Q + 128 * b ≤ M
theorem count (h : Lnk N n s r) {G : List Nat} (nd : G.Nodup) (w : ∀ c ∈ G, Was s c) : G.length ≤ 3072 * n := by
  have := nd.length_le_of_subset (l₂ := List.range (3072 * n)) fun c m => by
    obtain ⟨σ, x, y, rfl, e, d, l, v, -⟩ := w c m
    obtain ⟨B, -, p, -⟩ := h.rdy _ x e
    have p := (List.getElem?_eq_some_iff.1 p).1
    have q := (h.good.dat _ x _ y e d).1
    have z := h.bat.2.2
    unfold code; rw [List.mem_range]; omega
  rwa [List.length_range] at this
theorem look_mem {T : Table Str (List Y)} {e} (m : e ∈ T) : look T e.1 ≠ none := by
  induction T with
  | nil => cases m
  | cons x T ih => unfold look; split; nofun; next v => exact ih ((List.mem_cons.1 m).resolve_left fun k => v (k ▸ rfl))
variable {G : List Nat} (h : All n Q G s r L M a b)
include h
theorem All.inv : Inv s L := ⟨h.lnk.good, h.kept, h.shut⟩
theorem All.le : s.shut.length ≤ 3072 * n := Nat.le_trans h.was.2.1 (count h.lnk h.was.1 h.was.2.2)
theorem All.pay {c : Nat} (hc : c ≤ a) : c * s.shut.length + (a - c) * (3072 * n) ≤ a * (3072 * n) := by
  have := Nat.mul_le_mul_left c h.le
  have e : a * (3072 * n) = c * (3072 * n) + (a - c) * (3072 * n) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hc]
  omega
theorem All.grow (l : Lnk N n s' r') (rd : ∀ b x, s.rd b = some x → s'.rd b = some x ∧ s.C x.m ⊆ s'.C x.m)
    (dat : ∀ x y, look s.dat x = some y → look s'.dat x = some y)
    (s1 : ∀ e ∈ s'.shut, e ∈ s.shut ∧ ∀ x, s.rd e.1.1 = some x → e.1.2.2.1 ∉ s.C x.m → e.1.2.2.1 ∉ s'.C x.m)
    (s2 : ∀ e ∈ s.shut, e ∈ s'.shut ∨ ∀ x, s.rd e.1.1 = some x → e.1.2.2.1 ∈ s'.C x.m) (s3 : s'.shut.length ≤ s.shut.length)
    (t : s'.tb.length + 268 * s'.shut.length ≤ s.tb.length + 268 * s.shut.length) (ha : a' ≤ a) (hb : b' ≤ b) : All n Q G s' r' L M a' b' := by
  refine ⟨l, fun o m t t' q => h.kept o m t t' (q.mono rd dat), fun e m => ?_, ⟨h.was.1, Nat.le_trans s3 h.was.2.1, fun c m => ?_⟩,
    by have := h.tb; omega, by have := h.left; have := Nat.mul_le_mul_right (3072 * n) ha; omega⟩
  · obtain ⟨x, y, c1, c2, c3, c4⟩ := h.shut e (s1 e m).1
    exact ⟨x, y, (rd _ x c1).1, dat _ y c2, ⟨c3.1, (s1 e m).2 x c1 c3.2⟩, c4⟩
  · obtain ⟨σ, x, y, c1, c2, c3, c4, c5, c6⟩ := h.was.2.2 c m
    refine ⟨σ, x, y, c1, (rd _ x c2).1, dat _ y c3, c4, c5, c6.elim (fun ⟨e, p, q⟩ => ?_) fun p => .inr ((rd _ x c2).2 p)⟩
    subst q
    exact (s2 e p).imp (fun z => ⟨e, z, rfl⟩) fun z => z x c2
theorem All.keep (l : Lnk N n s' r') (rd : ∀ b x, s.rd b = some x → s'.rd b = some x ∧ s'.C x.m = s.C x.m)
    (dat : ∀ x y, look s.dat x = some y → look s'.dat x = some y) (e1 : s'.shut = s.shut) (e2 : s'.tb = s.tb) (c d : Nat) :
    All n Q G s' r' L M (a - c) (b - d) :=
  h.grow l (fun b x e => ⟨(rd b x e).1, (rd b x e).2 ▸ List.Subset.refl _⟩) dat (fun e m => ⟨e1 ▸ m, fun x p q => (rd _ x p).2 ▸ q⟩)
    (fun e m => .inl (e1 ▸ m)) (e1 ▸ Nat.le_refl _) (by rw [e1, e2]; exact Nat.le_refl _) (Nat.sub_le ..) (Nat.sub_le ..)
theorem All.idle (l : Lnk N n s r') (c d : Nat) : All n Q G s r' L M (a - c) (b - d) := h.keep l (fun _ _ e => ⟨e, rfl⟩) (fun _ _ e => e) rfl rfl c d
theorem All.grew {c : Nat} (hc : c ≤ a) (g : Grew s M c s' L' M') (d : Nat) : All n Q G s' r L' M' (a - c) (b - d) := by
  obtain ⟨i, e, t, m⟩ := g
  rw [e] at i ⊢
  exact ⟨h.lnk, i.k, i.c, h.was, by have := h.tb; dsimp only; omega, by have := h.left; have := h.pay hc; omega⟩
theorem All.spend (i : Inv s L') (hb : 1 ≤ b) (m : M ≤ M' + 128) : All n Q G s r L' M' (a - 0) (b - 1) :=
  ⟨h.lnk, i.k, i.c, h.was, h.tb, by have := h.left; rw [Nat.sub_zero]; omega⟩
theorem go_str {x c I y i v} (h1 : s.rd c = some x) (h2 : look s.dat (c, I) = some y) (hi : i ∈ x.B.H ∧ i ∉ s.C x.m) (hv : v < 8) (ha : 268 ≤ a) :
    Go E k n u (fun z r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - 268) (b - 1)) (str s x y (c, I, i, v)) r L M := by
  have g := h.lnk.good
  have ok := (g.rd c x h1).2.1
  have lt : i.val < 128 := ok.sets.2.2.1 i (List.mem_append_left _ (List.mem_filter.1 (ok.sets.2.2.2.2.2 ▸ hi.1)).1)
  have new : look s.shut (c, I, i, v) = none → code (c, I, i, v) ∉ G := fun e m => by
    obtain ⟨⟨c', I', i', v'⟩, x', y', c1, c2, c3, c4, c5, c6⟩ := h.was.2.2 _ m
    have p := (g.dat _ x' _ y' c2 c3).1; have q := g.dat _ x _ y h1 h2
    simp only [code] at c1 c2 c3 c4 c5 c6 p
    obtain rfl : c' = c := by omega
    obtain rfl : I' = I := q.2.1 I' y' c3 (by omega)
    obtain rfl : i' = i := Fin.ext (by omega)
    obtain rfl : v' = v := by omega
    obtain rfl : x' = x := Option.some.inj (c2.symm.trans h1)
    exact c6.elim (fun ⟨z, p, q⟩ => look_mem p (q ▸ e)) hi.2
  have was : ∀ t, look s.shut (c, I, i, v) = none → ∀ d ∈ code (c, I, i, v) :: G, Was { s with shut := ((c, I, i, v), t) :: s.shut } d := fun t _ d m =>
    (List.mem_cons.1 m).elim (fun e => ⟨_, x, y, e.symm, h1, h2, lt, hv, .inl ⟨_, List.mem_cons_self, rfl⟩⟩) fun m =>
      let ⟨σ, x, y, c1, c2, c3, c4, c5, c6⟩ := h.was.2.2 d m
      ⟨σ, x, y, c1, c2, c3, c4, c5, c6.imp_left fun ⟨e, p, q⟩ => ⟨e, List.mem_cons_of_mem _ p, q⟩⟩
  have one : look s.shut (c, I, i, v) = none → (3072 * n - G.length) * Q = (3072 * n - (G.length + 1)) * Q + Q := fun e => by
    have := count (s := { s with shut := ((c, I, i, v), []) :: s.shut }) h.lnk (List.nodup_cons.2 ⟨new e, h.was.1⟩) (was [] e)
    rw [List.length_cons] at this
    rw [← Nat.succ_mul]; congr 1; omega
  have l := h.left; have t := h.tb; have p := h.pay ha
  refine go_walk (fun z L' M' w => ?_) (walk_str h.inv h1 h2 hi hv (by omega) fun e => by have := one e; omega)
  rcases w with w | ⟨j, e, m, t', w⟩
  · exact ⟨G, h.grew ha w 1⟩
  · rw [w] at j ⊢
    have := one e
    exact ⟨_, h.lnk, j.k, j.c, ⟨List.nodup_cons.2 ⟨new e, h.was.1⟩, Nat.succ_le_succ h.was.2.1, was t' e⟩,
      by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
theorem go_read {α : Type} {o} (e : ∀ t t', Same s t t' → o t' = o t) {P : α → StS → Lg N → Nat → Prop} {f}
    (c : ∀ v L', All n Q G s r L' M a b → Go E k n u P (f v) r L' M) : Go E k n u P (read o f) r L M :=
  ⟨(rare_none _ _ Rat.le_refl).imp (fun _ z => (@of_decide_eq_true _ (propDecidable _) z).elim) (le_of_eq' (Rat.zero_mul _).symm), Nat.zero_le _,
    fun _ => c _ _ ⟨h.lnk, (h.inv.see fun t t' q => congrArg (·, []) (e t t' q)).k, h.shut, h.was, h.tb, h.left⟩⟩
theorem go_late {x c y i} {w : Job} (h1 : s.rd c = some x) (h2 : look s.dat (c, w.codes) = some y) (hi : i ∈ x.B.H ∧ i ∉ s.C x.m) (hw : w.Late)
    (ha : QS.isHash (.job c i w) ≤ a) (hb : 1 ≤ b) :
    Go E k n u (fun z r' L' M' => ∃ G, All n Q G z.2 r' L' M' (a - QS.isHash (.job c i w)) (b - 1)) (late s x c y i w) r L M := by
  obtain ⟨⟨φ, m, -, e⟩, -⟩ := h.lnk.dt _ _ y h2
  have n3 := e ▸ Tp.nonces_le (h.lnk.ph φ m).1.1
  have l := h.left
  cases w with
  | psi I M => exact hw.elim
  | test I cs => exact hw.elim
  | row I =>
    simp only [late]
    refine go_read h (fun t t' q => ((q c x h1).2 I y h2 i hi.1).1 0 (by omega)) fun v L' g => ?_
    exact ⟨G, g.idle g.lnk 0 1⟩
  | part I j => exact go_str h h1 h2 hi (by have := hw.2; simp only [Job.codes] at n3; omega) ha
  | encResp I g => exact go_str h h1 h2 hi (by have : g < _ := hw; simp only [Job.codes] at n3; omega) ha
  | key I g z =>
    have lt : g < 8 := by have : g < _ := hw; simp only [Job.codes] at n3; omega
    simp only [late]; split
    · next o =>
      refine go_read h (fun t t' q => ((q c x h1).2 I y h2 i hi.1).2.1 g lt o) fun v L' g => ?_
      split
      · exact fun _ _ c => ⟨G, g.idle (lnk_job g.lnk c) 0 1⟩
      · exact ⟨G, g.idle g.lnk 0 1⟩
    · next o =>
      exact ⟨(rare_test h.inv.g h.kept (σ := (c, I, i, g)) ⟨x, y, h1, h2, hi, lt, o⟩ z).imp (fun _ z => by simpa only [decide_eq_true_eq] using z) Rat.le_refl,
        by dsimp only; omega, fun _ => ⟨G, h.spend (h.inv.see fun _ _ _ => rfl) hb (by dsimp only; omega)⟩⟩
  | chk I j ys =>
    obtain ⟨B, F, -, -, -, -, p, -⟩ := h.lnk.rdy c x h1
    exact go_walk (fun z L' M' ⟨e, j, m⟩ => ⟨G, e ▸ h.spend j hb m⟩) (walk_chk h.inv h1 h2 hi (by have : j < _ := hw; simp only [Job.codes] at n3; omega)
      (h.lnk.same.2.1 ▸ (h.lnk.sh _ F p).2) (by omega) ys)

end E2E.AW.Ro
