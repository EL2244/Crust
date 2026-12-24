import Aggregate.Outer.Proof.Reader.RefPure
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Iop.Keccak

namespace Aggregate.Reader.Wit
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

def y0 (i : ℕ) : Word := if i % 4 = 1 ∧ i ≤ 21 then Fin.ofNat _ (i / 4 * 2 ^ 28) else 0
def u0 : Val := fun j => if 8 ≤ j.val then y0 (j.val - 8) else 0
def g0 : Cell Srt → Val := fun _ => u0

def Took (w : ℕ) (t t' : Tx) : Prop :=
  t'.taken = t.taken + w ∧ t'.block = t.block ∧ (t.link.past.isSome ∨ w ≠ 0 → t'.link.past.isSome)

theorem Took.zero {t t' : Tx} (h1 : t'.taken = t.taken) (h2 : t'.block = t.block)
    (h3 : t'.link.past = t.link.past) : Took 0 t t' :=
  ⟨h1, h2, fun h => h3 ▸ h.resolve_right fun h => h rfl⟩

theorem Took.trans {w w' : ℕ} {t t1 t2 : Tx} (h : Took w t t1) (h' : Took w' t1 t2) : Took (w + w') t t2 := by
  refine ⟨by rw [h'.1, h.1, Nat.add_assoc], h'.2.1.trans h.2.1, fun hp => h'.2.2 ?_⟩
  by_cases hw : w' = 0
  · exact .inl (h.2.2 (hp.imp_right fun h => by omega))
  · exact .inr hw

def Z {A : Type} (a : Act A) (n w : ℕ) (P : A → Prop) : Prop :=
  ∀ t r, t.rest = List.replicate n 0 ++ r → t.taken + w ≤ 64 * t.block.length →
    ∃ x t', a.on g0 t = some (x, t') ∧ P x ∧ t'.rest = r ∧ Took w t t'

variable {A B : Type}

theorem Z.ret {x : A} {P : A → Prop} (h : P x) : Z (pure x) 0 0 P :=
  fun t _ ht _ => ⟨x, t, rfl, h, ht, .zero rfl rfl rfl⟩

theorem Z.bind {a : Act A} {k : A → Act B} {n w m v : ℕ} {P : A → Prop} {Q : B → Prop} (n' w' : ℕ)
    (ha : Z a n w P) (hk : ∀ x, P x → Z (k x) n' w' Q) (hn : m = n + n') (hw : v = w + w') :
    Z (a >>= k) m v Q := by
  intro t r ht hb
  rw [hn, List.replicate_add, List.append_assoc] at ht
  obtain ⟨x, t1, h1, h2, h3, h4⟩ := ha t _ ht (by omega)
  obtain ⟨y, t2, h5, h6, h7, h8⟩ := hk x h2 t1 r h3 (by rw [h4.1, h4.2.1]; omega)
  exact ⟨y, t2, by rw [Act.on_bind, h1]; exact h5, h6, h7, hw ▸ h4.trans h8⟩

theorem Z.mono {a : Act A} {n w : ℕ} {P Q : A → Prop} (ha : Z a n w P) (h : ∀ x, P x → Q x) : Z a n w Q :=
  fun t r ht hb => let ⟨x, t', h1, h2, h3⟩ := ha t r ht hb; ⟨x, t', h1, h x h2, h3⟩

theorem z_need {p : Prop} (h : p) : Z (need p) 0 0 fun _ => True := by
  unfold need
  rw [if_pos h]
  exact Z.ret trivial

theorem z_absorb (w : List Word) : Z (absorb w) 0 0 fun _ => True :=
  fun _ _ ht _ => ⟨(), _, rfl, trivial, ht, .zero rfl rfl rfl⟩

theorem z_hint (n : ℕ) : Z (hint n) n 0 (· = List.replicate n 0) := by
  intro t r ht _
  refine ⟨_, { t with rest := r }, ?_, rfl, rfl, .zero rfl rfl rfl⟩
  show (if _ then _ else _) = _
  rw [if_pos (by simp [ht])]
  simp [ht]

theorem getD_zeros (n i : ℕ) : (List.replicate n (0 : Word)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem z_recv {M : Type} (d : Decode M) : Z (recv d) d.w 0 (· = d.run 0) := by
  refine Z.bind 0 0 (z_hint d.w) (fun w hw => Z.bind 0 0 (z_absorb w) (fun _ _ => Z.ret ?_) rfl rfl) rfl rfl
  subst hw
  exact congrArg d.run (funext fun i => getD_zeros _ _)

theorem z_draws {C : Type} (gv : ℕ) (d : Decode C) (h : d.w ≤ 102) :
    Z (draws gv d) 0 (width gv) (· = d.run fun i => y0 i) := by
  intro t r ht hb
  obtain ⟨t1, h1, h2, h3, h4⟩ : ∃ t1, (nonce gv).on g0 t = some ((), t1) ∧ t1.rest = r ∧
      t1.taken = t.taken + width gv ∧ t1.block = t.block :=
    ⟨_, congrArg (Calls.on g0) (if_neg fun h => by omega), ht, rfl, rfl⟩
  refine ⟨_, { t1 with link := t1.link.closed u0 (8 + d.w) }, ?_, rfl, h2, h3, h4, fun _ => rfl⟩
  refine (Act.on_bind (nonce gv) _ g0 t).trans ?_
  rw [h1]
  show Calls.on g0 (dite _ _ _) = _
  rw [dif_pos h]
  refine congrArg (fun x => some (x, _)) (congrArg d.run (funext fun i => ?_))
  simp [g0, u0]

theorem passes_zero {gv : ℕ} (h : gv / 64 < 8) : passes gv (y0 0).val := by
  refine ⟨by simp [y0], ?_⟩
  have : (y0 0).val = 0 := rfl
  rw [this, Nat.zero_div]
  generalize gv / 64 = e at h
  interval_cases e <;> decide

theorem z_ground {C : Type} {gv : ℕ} (d : Decode C) (hg : gv / 64 < 8) (h : 1 + d.w ≤ 102) :
    Z (Ref.ground gv d) 0 (width gv) (· = d.run fun i => y0 (1 + i)) := by
  refine Z.bind 0 0 (z_draws gv (Decode.word.pair d) h) (fun x hx => ?_) rfl rfl
  subst hx
  exact Z.bind 0 0 (z_need (passes_zero hg)) (fun _ _ => Z.ret rfl) rfl rfl

theorem e2_zero : e2 (0, 0) = 0 := by simp [e2_apply, of2, Fields.word]
theorem e4_zero : e4 0 = 0 := by simp [e4_apply, of4, Fields.word]

theorem z_round {M : Type} (d : Decode M) {deg : ℕ} (hg : powG deg / 64 < 8) :
    Z (Ref.round d deg) d.w (width (powG deg)) fun x => x = (d.run 0, 0) := by
  refine Z.bind 0 _ (z_recv d) (fun m hm => Z.bind 0 0 (z_ground (Decode.elem e2) hg (by decide))
    (fun r hr => Z.ret ?_) rfl rfl) rfl (Nat.zero_add _).symm
  rw [hm, hr, ← e2_zero]
  rfl

theorem z_points : Z Ref.points 0 0 fun _ => True := by
  refine Z.bind 0 0 (z_draws 0 (Decode.points e2 5) (by decide)) (fun x hx =>
    Z.bind 0 0 (z_need ?_) (fun _ _ => Z.ret trivial) rfl rfl) rfl rfl
  subst hx
  intro a b hab
  have := e2.injective hab
  revert this
  fin_cases a <;> fin_cases b <;> decide

theorem two_zero : (two e2).run 0 = 0 := Prod.ext e2_zero e2_zero
theorem three_zero : (three e2).run 0 = 0 := Prod.ext e2_zero two_zero
theorem four_zero : (four e2).run 0 = 0 := Prod.ext e2_zero three_zero
theorem reads_zero (n : ℕ) : (reads e2 n).run 0 = 0 := funext fun _ => e2_zero
theorem list_zero (n : ℕ) : (list e2 n).run 0 = 0 := funext fun _ => e2_zero
theorem points_zero : (Decode.points e2 5).run 0 = 0 := funext fun _ => Prod.ext e2_zero e2_zero

theorem z_cubic : Z (Ref.cubic 0) 6 (width (powG 3)) (·.1 = 0) :=
  Z.bind 0 0 (z_round (three e2) (by decide)) (fun x hx => by
    subst hx; exact Z.ret (by simp [three_zero])) rfl rfl

theorem z_eqRound {n : ℕ} (hn : powG n / 64 < 8) (o : E2) :
    Z (Ref.eqRound n o 0) (n * 2) (width (powG n)) (·.1 = 0) :=
  Z.bind 0 0 (z_round (reads e2 n) hn) (fun x hx => by
    subst hx; exact Z.ret (by simp [reads_zero])) rfl rfl

theorem z_close (w : Fin 5 → E2) : Z (Ref.close w 0) 10 (width (powG 5)) (·.1 = 0) :=
  Z.bind 0 0 (z_round (reads e2 5) (by decide)) (fun x hx => by
    subst hx; exact Z.ret (by simp [reads_zero])) rfl rfl

theorem z_column (c : E2) : Z (Ref.column c) 4 (width (powG 2)) (·.1 = 0) :=
  Z.bind 0 0 (z_round (two e2) (by decide)) (fun x hx => by
    subst hx; exact Z.ret (by simp [two_zero])) rfl rfl

def upTo (n : ℕ) (a : ℕ → ℕ) : ℕ := ((List.range n).map a).sum

theorem z_rounds {rnd : ℕ → E2 → Act (E2 × E2)} {a b : ℕ → ℕ} {I : ℕ → E2 → Prop} {c : E2} (h0 : I 0 c)
    (h : ∀ k c, I k c → Z (rnd k c) (a k) (b k) fun x => I (k + 1) x.1) :
    ∀ n, Z (Ref.rounds rnd c n) (upTo n a) (upTo n b) fun x => I n x.1
  | 0 => Z.ret h0
  | n + 1 => Z.bind (a n) (b n) (z_rounds h0 h n)
      (fun o ho => Z.bind 0 0 (h n o.1 ho) (fun _ hd => Z.ret hd) rfl rfl)
      (by simp [upTo, List.range_succ]) (by simp [upTo, List.range_succ])

def topDeg (ly : Layout) (k : ℕ) : ℕ :=
  if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2
def topWords (ly : Layout) : ℕ := upTo (9 + ly.fv) (fun k => topDeg ly k * 2) + 10
def topBits (ly : Layout) : ℕ :=
  width (powG (13 + ly.fv)) + (upTo (9 + ly.fv) (fun k => width (powG (topDeg ly k))) + width (powG 5))
def lowWords (ly : Layout) : ℕ := upTo (9 + ly.fv) (fun k => if k < 9 then 6 else 4) + 10
def lowBits (ly : Layout) : ℕ :=
  upTo (9 + ly.fv) (fun k => width (powG (if k < 9 then 3 else 2))) + width (powG 5)

theorem z_top (ly : Layout) (h1 : powG (13 + ly.fv) / 64 < 8) (h2 : ly.fv ≤ 32) :
    Z (Ref.top ly) (topWords ly) (topBits ly) (·.claim = 0) := by
  refine Z.bind _ _ (z_ground _ h1 (show 1 + (2 + (9 + ly.fv) * 2) ≤ 102 by omega)) (fun d _ => ?_)
    (Nat.zero_add _).symm rfl
  refine Z.bind 10 _ (z_rounds (I := fun _ c => c = 0) rfl (fun k c hc => ?_) _) (fun o ho => ?_) rfl rfl
  · subst hc
    exact z_eqRound (n := topDeg ly k) (by unfold topDeg; split <;> decide) _
  · rw [show o.1 = 0 from ho]
    exact Z.bind 0 0 (z_close _) (fun c hc => Z.ret hc) rfl rfl

theorem z_lower (ly : Layout) (i : ℕ) (f : Form E2) (hf : f.claim = 0) :
    Z (Ref.lower ly i f) (lowWords ly) (lowBits ly) (·.claim = 0) := by
  refine Z.bind 10 _ (z_rounds (I := fun _ c => c = 0) hf (fun k c hc => ?_) _) (fun o ho => ?_) rfl rfl
  · subst hc
    split
    · exact z_cubic
    · exact z_eqRound (n := 2) (by decide) _
  · rw [show o.1 = 0 from ho]
    exact Z.bind 0 0 (z_close _) (fun c hc => Z.ret hc) rfl rfl

theorem z_lowers (ly : Layout) : ∀ (is : List ℕ) (f : Form E2), f.claim = 0 →
    Z (is.foldlM (fun f i => Ref.lower ly i f) f) (is.length * lowWords ly) (is.length * lowBits ly) (·.claim = 0)
  | [], _, hf => by simpa using Z.ret (P := fun f : Form E2 => f.claim = 0) hf
  | i :: is, f, hf => Z.bind _ _ (z_lower ly i f hf) (z_lowers ly is)
      (by simp [Nat.succ_mul, Nat.add_comm]) (by simp [Nat.succ_mul, Nat.add_comm])

theorem z_lincheck (ly : Layout) (f : Form E2) :
    Z (Ref.lincheck ly f) (upTo (6 + ly.lf) (fun _ => 4) + 128) (upTo (6 + ly.lf) fun _ => width (powG 2))
      (·.2 = 0) := by
  refine Z.bind 128 0 (z_rounds (I := fun k c => k ≠ 0 → c = 0) (fun h => (h rfl).elim)
    (fun k c _ => (z_column c).mono fun _ h _ => h) _) (fun o ho => ?_) rfl rfl
  refine Z.bind 0 0 (z_recv (list e2 64)) (fun s hs => ?_) rfl rfl
  rw [hs, list_zero]
  refine Z.bind 0 0 (z_need ?_) (fun _ _ => Z.ret rfl) rfl rfl
  rw [ho (by omega)]
  simp [lastSum, Ga, Gb, shifted]

def words3 (ly : Layout) : ℕ := topWords ly + (5 * lowWords ly + (upTo (6 + ly.lf) (fun _ => 4) + 128))
def bits3 (ly : Layout) : ℕ := topBits ly + (5 * lowBits ly + upTo (6 + ly.lf) fun _ => width (powG 2))

theorem z_step3 (ly : Layout) (h1 : powG (13 + ly.fv) / 64 < 8) (h2 : ly.fv ≤ 32) :
    Z (Ref.step3 ly) (words3 ly) (bits3 ly) (·.2 = 0) :=
  Z.bind _ _ (z_top ly h1 h2) (fun f hf => Z.bind _ _ (z_lowers ly [4, 3, 2, 1, 0] f hf)
    (fun f _ => z_lincheck ly f) rfl rfl) rfl rfl

theorem z_rowRounds (τ : ℕ → E2) : ∀ (k : ℕ) (st : E2 × (ℕ → E2)), st.1 = 0 →
    Z (Ref.rowRounds τ k st) (upTo k fun k => if 5 ≤ k then 4 else 6)
      (upTo k fun k => width (powG (if 5 ≤ k then 3 else 4))) (·.1 = 0)
  | 0, _, h => Z.ret h
  | k + 1, st, h => by
    rw [Ref.rowRounds]
    split
    · refine Z.bind _ _ (z_round (two e2) (by decide)) (fun x hx => ?_)
        (show _ = 4 + upTo k fun k => if 5 ≤ k then 4 else 6 by simp [upTo, List.range_succ, *, Nat.add_comm])
        (show _ = _ + upTo k fun k => width (powG (if 5 ≤ k then 3 else 4)) by
          simp [upTo, List.range_succ, *, Nat.add_comm])
      subst hx
      exact z_rowRounds τ k _ (by simp [two_zero, h])
    · refine Z.bind _ _ (z_round (three e2) (by decide)) (fun x hx => ?_)
        (show _ = 6 + upTo k fun k => if 5 ≤ k then 4 else 6 by simp [upTo, List.range_succ, *, Nat.add_comm])
        (show _ = _ + upTo k fun k => width (powG (if 5 ≤ k then 3 else 4)) by
          simp [upTo, List.range_succ, *, Nat.add_comm])
      subst hx
      exact z_rowRounds τ k _ (by simp [three_zero, h])

def words6 (ly : Layout) : ℕ := upTo ly.m (fun k => if 5 ≤ k then 4 else 6) + 12
def bits6 (ly : Layout) (gm : ℕ) : ℕ :=
  width (powG (ly.m + 7)) + (upTo ly.m (fun k => width (powG (if 5 ≤ k then 3 else 4))) + width gm)

theorem z_steps456 (S : Sys K E2 E4) (rp : ℕ → E2) (h1 : powG (S.ly.m + 7) / 64 < 8) (h2 : S.ly.m ≤ 35)
    (h3 : S.gm / 64 < 8) (h4 : S.ly.sl ≤ 37) (h5 : 8 ≤ S.ly.sl) :
    Z (Ref.steps456 S rp 0) (words6 S.ly) (bits6 S.ly S.gm) (·.1 = 0) := by
  refine Z.bind _ _ (z_ground _ h1 (show 1 + (S.ly.m + 7) * 2 ≤ 102 by omega)) (fun d _ => ?_)
    (Nat.zero_add _).symm rfl
  refine Z.bind 12 _ (z_rowRounds _ _ _ rfl) (fun st hst => ?_) rfl rfl
  refine Z.bind 0 _ (z_recv _) (fun v hv => ?_) rfl (Nat.zero_add _).symm
  have hv0 : v = 0 := hv.trans (Prod.ext e4_zero (Prod.ext e4_zero e4_zero))
  subst hv0
  refine Z.bind 0 _ (z_need (by simp [Sys.lam, show st.1 = 0 from hst])) (fun _ _ => ?_) rfl (Nat.zero_add _).symm
  refine Z.bind 0 0 (z_ground _ h3 (show 1 + (S.ly.sl + 5) * 2 ≤ 102 by omega)) (fun d' hd => Z.ret ?_) rfl rfl
  have hm : drop 3 (pt0 d') (S.ly.sl + 1) = 0 := by
    rw [drop, pt0, dif_pos (by omega), hd, ← e2_zero]
    refine congrArg e2 (Prod.ext ?_ ?_) <;> exact if_neg (by simp [Decode.elem]; omega)
  simp [hm, Sys.switchClaim, Sys.rowClaim, Sys.lam]

def foldBits : ℕ → ℕ
  | 0 => width (powG 4)
  | c + 1 => width (powG 4) + (width (powG 1) + foldBits c)

theorem z_folds : ∀ (c : ℕ) (st : St E2 5), st.claim = 0 → st.hv = 0 →
    Z (Ref.folds c st) (8 + c * 28) (foldBits c) fun s => s.claim = 0 ∧ s.V = 0
  | 0, st, h1, h2 => by
    refine Z.bind 0 _ (z_recv (four e2)) (fun m hm => ?_) rfl (Nat.zero_add _).symm
    refine Z.bind 0 0 (z_ground _ (by decide) (by decide)) (fun d hd => ?_) rfl rfl
    have hd' : d = 0 := hd.trans (Prod.ext e2_zero e2_zero)
    subst hd'
    refine Z.bind 0 0 (z_need (by simp)) (fun _ _ => Z.ret ?_) rfl rfl
    rw [hm, four_zero]
    exact ⟨by simp [St.fold, newClaim], by funext s; simp [St.fold, h2]⟩
  | c + 1, st, h1, h2 => by
    refine Z.bind (20 + (8 + c * 28)) _ (z_recv (four e2)) (fun m hm => ?_) (show _ = 8 + _ by omega)
      (Nat.zero_add _).symm
    refine Z.bind _ _ (z_ground _ (by decide) (by decide)) (fun d hd => ?_) (Nat.zero_add _).symm rfl
    have hd1 : d.1 = 0 := (congrArg Prod.fst hd).trans (Prod.ext e2_zero e2_zero)
    have hd2 : Distinct d.2 := by
      subst hd
      intro a b hab
      have := e2.injective hab
      revert this
      fin_cases a <;> fin_cases b <;> decide
    refine Z.bind _ _ (z_need ⟨by simp [hd1], hd2⟩) (fun _ _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
    refine Z.bind _ _ (z_recv (Decode.points e2 5)) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
    refine Z.bind _ _ (z_ground _ (by decide) (by decide)) (fun η _ => ?_) (Nat.zero_add _).symm rfl
    rw [hm, four_zero, hh, points_zero, hd1]
    exact z_folds c _ (by simp [St.merge, St.fold, newClaim, h2]) rfl

theorem z_final (om0 : (ℕ → E2) → E2) (n : ℕ) : ∀ (i : ℕ) (st : St E2 5), st.claim = 0 →
    Z (Ref.final om0 n 0 i st) (i * 4) (i * width (powG 2)) fun _ => True
  | 0, st, h => by simpa [Ref.final, h] using z_need (p := True) trivial
  | i + 1, st, h => by
    refine Z.bind (i * 4) (i * width (powG 2)) (z_round (two e2) (by decide)) (fun x hx => ?_)
      (show _ = 4 + _ by omega) (by rw [Nat.succ_mul, Nat.add_comm])
    subst hx
    exact z_final om0 n i _ (by simp [two_zero])

theorem dig_u0 : dig u0 = 0 := by funext j; fin_cases j <;> rfl

theorem z_up (tree : Compile.Tree) : ∀ (depth s : ℕ), Z ((List.range' s depth).foldlM
    (fun known h => do (← paired known).mapM (hashNode tree h)) [(0, 0)]) (depth * 4) 0 (· = [(0, 0)])
  | 0, _ => Z.ret rfl
  | d + 1, s => by
    refine Z.bind (P := (· = [(0, 0)])) (n := 4) (w := 0) (d * 4) 0 ?_ (fun x hx => ?_) (by omega) rfl
    · refine Z.bind (P := fun l => ∃ x, l = [(0, x)]) (n := 4) (w := 0) 0 0 ?_ ?_ rfl rfl
      · exact Z.bind (P := fun a => a.1 = 0) 0 0 (Z.bind 0 0 (z_hint 4) (fun _ _ => Z.ret rfl) rfl rfl)
          (fun a ha => Z.ret ⟨a.2, by rw [← ha]⟩) rfl rfl
      · rintro _ ⟨x, rfl⟩ t r ht _
        exact ⟨_, _, rfl, by rw [← dig_u0]; rfl, ht, .zero rfl rfl rfl⟩
    · subst hx
      exact z_up tree d (s + 1)

theorem z_climb (tree : Compile.Tree) (depth : ℕ) (w : List Word) :
    Z (climb tree depth [(0, w)] 0) (depth * 4) 0 fun _ => True := by
  refine Z.bind (P := (· = [(0, 0)])) (n := 0) (w := 0) _ 0
    (fun t r ht _ => ⟨_, _, rfl, by rw [← dig_u0]; rfl, ht, .zero rfl rfl rfl⟩) (fun x hx => ?_)
    (Nat.zero_add _).symm rfl
  subst hx
  exact Z.bind 0 0 (z_up tree depth 1) (fun x hx => z_need (by rw [hx]; rfl)) rfl rfl

end Aggregate.Reader.Wit
