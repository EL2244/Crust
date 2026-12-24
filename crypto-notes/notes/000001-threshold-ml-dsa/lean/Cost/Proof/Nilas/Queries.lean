import Cost.Proof.Nilas.Circuits
import Cost.Proof.Nilas.Certify
/-! # The three routines for queries -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Circuit Shape
open Common.Ladder (Written)
variable {Λ : Lent} {a g L : ℕ} {P : Params} {M : Reduction}

abbrev point : Code := .comp .snd .fst
abbrev kind : Code := .comp .fst point
/-- The call below that a query becomes, where no table is read. -/
def route : Code := .ite kind (.pair (.num 1) point) point
def plainAns : Code := .comp .ask route
def eufAns : Code := .comp .ask (.pair (.num 0) route)
abbrev kindIs (j : ℕ) : Code := ap .eq kind (.num j)
def shareAns : Code := .comp (cellRead 7 8 askSide) (.pair (.comp .snd point) (.comp .fst (.comp .fst (.comp .snd .snd))))
def nonceAns : Code := .comp (cellRead 9 10 askSide) (.pair (.comp .snd point) (.comp .snd (.comp .fst (.comp .snd .snd))))
def tableAns : Code := .ite kind (.ite (kindIs 2) shareAns (.ite (kindIs 5) nonceAns (.comp askSide point))) (.comp readCode (.pair point (.comp .fst .snd)))
instance : Sized plainAns 30 := ⟨by decide +kernel⟩
instance : Sized eufAns 30 := ⟨by decide +kernel⟩
instance : Sized tableAns 500 := ⟨by decide +kernel⟩
theorem plain_plain : Cost.Plain anyCall plainAns 1 := Plain.mono (by unfold plainAns route; infer_instance) (by decide)
theorem plain_euf : Cost.Plain leftCall eufAns 1 := Plain.mono (by unfold eufAns route; infer_instance) (by decide)
theorem plain_table : Cost.Plain anyCall tableAns 2 :=
  Plain.mono (by unfold tableAns shareAns nonceAns cellRead cellFresh cellLook; infer_instance) (by decide)

/-! ## As circuits -/
theorem Lays.pos {b c c' : Code} {t u : Shape} {j m m' : ℕ} {n n' K K'} (hj : j ≠ 0) (h : Lays Λ a g b t (known (num j)) m n K) (h' : Lays Λ a g c t u m' n' K') :
    Lays Λ a g (.ite b c c') t u (m + m' + 1) n' K' := by
  obtain ⟨⟨_, i, k⟩, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact lays_of (by simp only [lay, h1, h5, Option.bind_eq_bind, Option.bind_some]; rfl) (by simp only at h3; omega) fun d _ => h8 d
theorem lays_called {t : Shape} {x : Laid} (hx : x ∈ called Λ g none t) : Lays Λ a g .ask t x.out 1 (fun d => (x.back d).1) fun _ => .all := by
  refine ⟨x, hx, rfl, ?_, fun d => ⟨le_rfl, Need.sub_all _⟩⟩
  obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 hx
  cases e; exact le_rfl
theorem wired_of {φ t u : Shape} {s : Val} {m : ℕ} {n N : Need → ℕ} {K c} (hs : (φ.fill s).Holds s) (ec : M.ans = c) (h : Lays Λ a g c (node t (φ.fill s)) u m n K)
    (e : ∀ d, m + n d ≤ N d) : Wired Λ a g M φ t N s :=
  let ⟨z, h1, _, h3, h4⟩ := h; ⟨hs, z, ec ▸ h1, fun d => (add_le_add h3 (h4 d).1).trans (e d)⟩
abbrev asked (j : ℕ) (t z : Shape) : Shape := node (node (known (num 0)) (node (known (num j)) t)) z
theorem lays_point (j t z) : Lays Λ a g point (asked j t z) (node (known (num j)) t) 3 (fun _ => 0) fun _ => .all := lays_free lays_fst lays_snd
theorem lays_kind (j t z) : Lays Λ a g kind (asked j t z) (known (num j)) 5 (fun _ => 0) fun _ => .all := lays_free (lays_point j t z) lays_fst
theorem lays_kindIs (i : ℕ) (j t z) (hi : i < 8) (hj : j < 8) :
    Lays Λ a g (kindIs i) (asked j t z) (known (num (if j = i then 1 else 0))) 17 (fun _ => 0) fun _ => .all := by
  have : i.size ≤ 3 := Nat.size_le.2 hi; have : j.size ≤ 3 := Nat.size_le.2 hj
  have e : Lays Λ a g (.op .eq) (known (pair (num j) (num i))) (known (num (if j = i then 1 else 0))) 9 (fun _ => 0) fun _ => .all :=
    lays_of (i := j.size + 1 + (i.size + 1)) (k := (0, ·)) (by simp [lay, Shape.left, Shape.right, Shape.value, Op.run, Val.fst, Val.snd, Val.size]) (by omega)
      fun _ _ => ⟨le_rfl, Need.sub_all _⟩
  exact (lays_free ((lays_kind j t z).pair (lays_num (k := i))) e).mono le_rfl (fun _ => le_rfl) fun _ => trivial
theorem lays_route (j t z) : Lays Λ a g route (asked j t z) (below j t) 11 (fun _ => 0) fun _ => .all := by
  by_cases h : j = 0
  · subst h; exact ((lays_kind 0 t z).zero (lays_point 0 t z)).mono (by omega) (fun _ => le_rfl) fun _ => trivial
  · rw [below, if_neg h]
    exact (Lays.pos h (lays_kind j t z) ((lays_num (k := 1)).pair (lays_point j t z))).mono le_rfl (fun _ => le_rfl) fun _ => Need.sub_all _
theorem run_pos {E : Library} {c t e : Code} {v x : Val} {m : ℕ} (h : run E c v = pure (x, m)) (hx : x ≠ num 0) :
    run E (.ite c t e) v = (run E t v).bind fun y => .ret (y.1, m + y.2 + 1) := by
  rw [run, h]; exact congrArg (Prog.bind · _) (if_neg hx)
theorem run_zero {E : Library} {c t e : Code} {v : Val} {m : ℕ} (h : run E c v = pure (num 0, m)) :
    run E (.ite c t e) v = (run E e v).bind fun y => .ret (y.1, m + y.2 + 1) := by
  rw [run, h]; exact congrArg (Prog.bind · _) (if_pos rfl)
theorem run_asks {E : Library} {c : Code} {v w : Val} {m : ℕ} (h : run E c v = pure (w, m)) : run E (.comp .ask c) v = .ask (.inl w) fun r => .ret (r, m + w.size + 1) := by
  rw [run, h]; rfl
theorem run_route (E : Library) (j : ℕ) (v s : Val) : ∃ w k, (below j (known v)).Holds w ∧ k ≤ 12 ∧ run E route (pair (pair (num 0) (pair (num j) v)) s) = pure (w, k) := by
  cases j with
  | zero => exact ⟨pair (num 0) v, 5 + 3 + 1, ⟨rfl, rfl⟩, by decide, run_else rfl rfl⟩
  | succ j => exact ⟨pair (num 1) (pair (num (j + 1)) v), 5 + 6 + 1, ⟨rfl, rfl, rfl⟩, le_rfl, run_then (x := num (j + 1)) rfl (by simp) rfl⟩
theorem passes_plain (e : M.ans = plainAns) (s : Val) : Passes g M (known (num 0)) (List.range 7) below s := fun j _ =>
  ⟨fun v => let ⟨w, k, a, b, c⟩ := run_route (prices g).library j v s; ⟨w, k + w.size + 1, a, by omega, by rw [e]; exact run_asks c⟩, fun Λ a t x hx =>
    wired_of rfl e (lays_free (lays_route j t _) (lays_called hx)) fun d => by omega⟩
theorem passes_euf (e : M.ans = eufAns) (s : Val) : Passes g M (known (num 0)) (List.range 7) (fun j t => node (known (num 0)) (below j t)) s :=
  fun j _ => ⟨fun v => by
    obtain ⟨w, k, a, b, c⟩ := run_route (prices g).library j v s
    refine ⟨pair (num 0) w, 1 + k + 1 + (pair (num 0) w).size + 1, ⟨rfl, a⟩, by omega, ?_⟩
    rw [e]; refine run_asks ?_
    rw [run]; change Prog.bind (run _ route _) _ = _; rw [c]; rfl, fun Λ a t x hx => by
    have h := ((lays_num (L := Λ) (a := a) (g := g) (k := 0)).pair (lays_route j t (known s))).mono le_rfl (n' := fun _ => 0) (fun _ => le_rfl) fun _ => Need.sub_all _
    rw [show Shape.both (known (num 0)) (below j t) = node (known (num 0)) (below j t) by unfold below; split_ifs <;> rfl] at h
    exact wired_of rfl e (lays_free h (lays_called hx)) fun d => by omega⟩
section
variable {b n : ℕ} {T : Written} {tbl rest t t' rest' : Val} {f : Dig × ℕ × Seed → Option (Dig × Vec 6 Fq)} {f' : Dig × ℕ × Seed → Option (Dig × Pad b)}
theorem tables_hold (h : Tbl n T tbl) (h₁ : cells 23 f t) (h₂ : cells b f' t') :
    ((tables b).fill (pair (pair tbl rest) (pair (pair t t') rest'))).Holds (pair (pair tbl rest) (pair (pair t t') rest')) :=
  ⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ⟨⟨rfl, h₁.2.1⟩, rfl, h₂.2.1⟩, rfl⟩
theorem passes_table (e : M.ans = tableAns) {s : Val} (hs : ((tables b).fill s).Holds s) : Passes g M (tables b) [1, 3, 4, 6] below s := fun j hj => by
  have j0 : j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 5 ∧ j < 8 := by simp at hj; omega
  refine ⟨fun v => ?_, fun Λ a t x hx => ?_⟩
  · have sz : j.size ≤ 3 := Nat.size_le.2 j0.2.2.2
    have no (i : ℕ) (h : j ≠ i) : run (prices g).library (kindIs i) (pair (pair (num 0) (pair (num j) v)) s) =
        pure (num 0, 5 + (i.size + 1) + 1 + (j.size + 1 + (i.size + 1)) + 1) := by
      have r : run (prices g).library (kindIs i) (pair (pair (num 0) (pair (num j) v)) s) =
        pure (num (if num j = num i then 1 else 0), 5 + (i.size + 1) + 1 + (j.size + 1 + (i.size + 1)) + 1) := rfl
      rw [r, if_neg fun x => h (num.inj x)]
    refine ⟨pair (num 1) (pair (num j) v), 5 + (5 + (Nat.size 2 + 1) + 1 + (j.size + 1 + (Nat.size 2 + 1)) + 1 + (5 + (Nat.size 5 + 1) + 1 + (j.size + 1 + (Nat.size 5 + 1)) + 1 +
      (3 + (Nat.size 1 + 1 + 1 + 1 + (pair (num 1) (pair (num j) v)).size + 1) + 1) + 1) + 1) + 1, by rw [below, if_neg j0.1]; exact ⟨rfl, rfl, rfl⟩, ?_, by
      rw [e, tableAns, run_pos (x := num j) (m := 5) rfl fun x => j0.1 (num.inj x), run_zero (no 2 j0.2.1), run_zero (no 5 j0.2.2.1)]; rfl⟩
    rw [show Nat.size 2 = 2 by decide, show Nat.size 5 = 3 by decide, Nat.size_one]; omega
  have two := lays_kindIs (Λ := Λ) (a := a) (g := g) 2 j t ((tables b).fill s) (by decide) j0.2.2.2
  have five := lays_kindIs (Λ := Λ) (a := a) (g := g) 5 j t ((tables b).fill s) (by decide) j0.2.2.2
  rw [if_neg j0.2.1] at two; rw [if_neg j0.2.2.1] at five
  rw [below, if_neg j0.1] at hx
  have ask := lays_free (lays_point j t ((tables b).fill s)) (lays_free ((lays_num (k := 1)).pair lays_id) (lays_called (a := a) hx))
  exact wired_of hs e (Lays.pos j0.1 (lays_kind ..) (two.zero (five.zero ask))) fun d => by omega
theorem wired_table_hash (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : ((tables b).fill (pair (pair tbl rest) t)).Holds (pair (pair tbl rest) t)) (ℓ : ℕ) :
    Wired hashLent a g M (tables b) (hashQuery ℓ) (fun d => lookUnits a g ℓ (d.cut 2050) + 20) (pair (pair tbl rest) t) := by
  obtain ⟨-, z, h1, h2⟩ := wired_read (M := ⟨.id, readCode, .id, .id⟩) (rest := rest) rfl h a g ℓ
  have r : Lays hashLent a g readCode _ z.out z.pre (fun d => (z.back d).1) fun _ => .all := ⟨z, h1, rfl, le_rfl, fun d => ⟨le_rfl, Need.sub_all _⟩⟩
  have x := lays_free ((lays_point (Λ := hashLent) (a := a) (g := g) 0 (bits (ℓ + 1)) ((tables b).fill (pair (pair tbl rest) t))).pair (lays_free lays_snd lays_fst)) r
  exact wired_of hs e ((lays_kind ..).zero x) fun d => by have := h2 d; beta_reduce at *; omega
theorem kept_hash {E : Library} (e : M.ans = tableAns) (h : Tbl n T tbl) (hs : ((tables b).fill (pair (pair tbl rest) t)).Holds (pair (pair tbl rest) t)) :
    KeptTable E g M (tables b) (.comp .fst .fst) (fun x => code (.point (.h x) : Move P (stock L))) (pair (pair tbl rest) t) :=
  kept_table h hs rfl (fun _ => ⟨_, (lays_free lays_fst lays_fst).mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) fun f x => by
    rw [e, tableAns, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (pair (num 0) (code x)) (pair tbl rest)) rfl]
    exact value_comp (c := overlayCode) rfl
theorem wired_share (e : M.ans = tableAns) {s : Val} (hs : ((tables b).fill s).Holds s) (ℓ : ℕ) :
    Wired (cellLent b) a g M (tables b) (cellQuery 2 ℓ) (fun d => cellUnits 25 1 a g ℓ (depth 1536 d.snd)) s := by
  let F (m : ℕ) := 26 * m + (g + 2 ^ 15) * ((25 * m + 1087) / 1088 + 1)
  have fresh := fresh_lays (Λ := cellLent b) (a := a) (g := g) (n := 1536) (k := 23) ℓ (.table s.snd.fst.fst (place 1536 23)) (dig := 7) (pad := 8) (F := F) (by decide) (by decide)
    (fun y => ⟨rfl, fun d => ⟨reads_reg' 513 d, rfl⟩⟩) fun y => ⟨rfl, fun d => by
      have := reads_entries (k := 23) 1536 d
      change (entries 1536 (reg 23)).reads d + 2 ^ 15 * ((25 * depth 1536 d + 1087) / 1088 + 1) + g * max 1 ((25 * depth 1536 d + 1087) / 1088 + 1) ≤ _
      rw [Nat.max_eq_right (Nat.le_add_left _ _)]; simp only [F, Nat.add_mul g]; omega⟩
  obtain ⟨u, r⟩ := read_lays (N := fun m => g * (2 * ((ℓ + 1040) / 1088) + 1) + F m + 2 * ℓ + ℓ / 2 ^ 62 + 3000) (by decide) le_rfl ℓ _ (fun x y h => by
    have := Nat.mul_le_mul_left (g + 2 ^ 15) (show (25 * x + 1087) / 1088 + 1 ≤ (25 * y + 1087) / 1088 + 1 by omega); simp only [F]; omega) fresh
  have x := lays_free ((lays_free (lays_point (Λ := cellLent b) (a := a) (g := g) 2 (fields ℓ) ((tables b).fill s)) lays_snd).pair
    (lays_free (lays_free (lays_free lays_snd lays_snd) lays_fst) lays_fst)) r
  refine wired_of hs e (Lays.pos (by decide) (lays_kind ..) (Lays.pos one_ne_zero (lays_kindIs 2 2 _ _ (by decide) (by decide)) x)) fun d => ?_
  generalize depth 1536 d.snd = m
  have := Nat.mul_le_mul_right a (show 1450 + (23 + 3) * m + 2 * a ≤ 1500 + (25 + 3) * m + 2 * a by omega)
  simp only [cellUnits, F, Nat.one_mul, Nat.max_eq_right (Nat.le_add_left 1 _)]; omega
theorem wired_nonce (hb : 0 < b ∧ b ≤ 16) (e : M.ans = tableAns) {s : Val} (hs : ((tables b).fill s).Holds s) (ℓ : ℕ) :
    Wired (cellLent b) a g M (tables b) (cellQuery 5 ℓ) (fun d => cellUnits b 0 a g ℓ (depth 1536 d.snd)) s := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  let F (m : ℕ) := (b + 1 + 3) * m + g * max 1 (((b + 1) * m + 1087) / 1088)
  have fresh := fresh_lays (Λ := cellLent (b + 1)) (a := a) (g := g) (n := 1536) (k := b + 1) ℓ (.table s.snd.fst.snd (place 1536 (b + 1))) (dig := 9) (pad := 10) (F := F)
    (by decide) (by decide) (fun y => ⟨rfl, fun d => ⟨reads_reg' 513 d, rfl⟩⟩) fun y => ⟨rfl, fun d =>
      Nat.add_le_add_right (reads_entries (k := b + 1) 1536 d) _⟩
  obtain ⟨u, r⟩ := read_lays (N := fun m => g * (2 * ((ℓ + 1040) / 1088) + 1) + F m + 2 * ℓ + ℓ / 2 ^ 62 + 3000) (by omega) le_rfl ℓ _ (fun x y h => by
    have := Nat.mul_le_mul_left (b + 1) h; have := Nat.mul_le_mul_left (b + 1 + 3) h
    have := Nat.mul_le_mul_left g (show max 1 (((b + 1) * x + 1087) / 1088) ≤ max 1 (((b + 1) * y + 1087) / 1088) by omega); simp only [F]; omega) fresh
  have x := lays_free ((lays_free (lays_point (Λ := cellLent (b + 1)) (a := a) (g := g) 5 (fields ℓ) ((tables (b + 1)).fill s)) lays_snd).pair
    (lays_free (lays_free (lays_free lays_snd lays_snd) lays_fst) lays_snd)) r
  refine wired_of hs e (Lays.pos (by decide) (lays_kind ..) ((lays_kindIs 2 5 _ _ (by decide) (by decide)).zero
    (Lays.pos one_ne_zero (lays_kindIs 5 5 _ _ (by decide) (by decide)) x))) fun d => ?_
  generalize depth 1536 d.snd = m
  have := Nat.mul_le_mul_right a (show 1450 + (b + 1 + 3) * m + 2 * a ≤ 1500 + (b + 1 + 3) * m + 2 * a by omega)
  simp only [cellUnits, F, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc 4]; omega
end
end Cost.Nilas
