import Common.Ladder.Proof.RulesBase
/-! # The four games at fixed oracles, and the steps between them that need no rule -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable (H : Bytes → Out) (k : Key) (m : ℕ)

/-! ## The signing loops -/
def realLoop (mu : Bytes) (φ : Option Sig → Unit → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => φ none ()
  | L + 1 => mean nonce fun y => (result k (H (pt k.1.2 mu y)) (H (take 48 (H (pt k.1.2 mu y)))) y).elim
      (realLoop mu φ L) fun s => φ (some s) ()
/-- The real signer. -/
def semReal (L : ℕ) : Sem Unit := ⟨fun _ => H, fun mu _ φ => realLoop H k mu φ L⟩
abbrev Over := ℕ × (Bytes → Option Out)
def rdF (F : Bytes → Option Out) (x : Bytes) : Out := (F x).getD (H x)
def put (new : Bool) (s : Over) (x : Bytes) (o : Out) : Over := (s.1 + 1, if new then update s.2 x (some o) else s.2)
def redLoop (new : Bool) (mu : Bytes) (φ : Option Sig → Over → ℝ≥0∞) : ℕ → Over → ℝ≥0∞
  | 0, s => φ none s
  | L + 1, s => if Room m s.1 k.1.2 mu then mean nonce fun y => mean (unif Out) fun o =>
      (result k (rdF H (put new s (pt k.1.2 mu y) o).2 (pt k.1.2 mu y))
        (rdF H (put new s (pt k.1.2 mu y) o).2 (take 48 (rdF H (put new s (pt k.1.2 mu y) o).2 (pt k.1.2 mu y)))) y).elim
        (redLoop new mu φ L (put new s (pt k.1.2 mu y) o)) fun r => φ (some r) (put new s (pt k.1.2 mu y) o)
    else φ none s
/-- The signer whose points get new values if `new` holds. -/
def semRed (new : Bool) (L : ℕ) : Sem Over := ⟨fun s => rdF H s.2, fun mu s φ => redLoop H k m new mu φ L s⟩
abbrev Entry := Bytes × Out × Option Sig
/-- All written points, or those of accepted attempts alone. -/
def view (all : Bool) (l : List Entry) : List Entry := if all then l else l.filter (·.2.2.isSome)
def rdL {β : Type} (l : List (Bytes × Out × β)) (x : Bytes) : Out := (l.lookup x).elim (H x) (·.1)
def hidLoop (all : Bool) (mu : Bytes) (φ : Option Sig → ℕ × List Entry → ℝ≥0∞) : ℕ → ℕ × List Entry → ℝ≥0∞
  | 0, s => φ none s
  | L + 1, s => mean (unif Out) fun o => if Room m s.1 k.1.2 mu then mean nonce fun y =>
      (result k o (rdL H (view all s.2) (take 48 o)) y).elim
        (hidLoop all mu φ L (s.1 + 1, (pt k.1.2 mu y, o, none) :: s.2))
        fun r => φ (some r) (s.1 + 1, (pt k.1.2 mu y, o, some r) :: s.2)
    else φ none s
def semHid (all : Bool) (L : ℕ) : Sem (ℕ × List Entry) :=
  ⟨fun s => rdL H (view all s.2), fun mu s φ => hidLoop H k m all mu φ L s⟩
def simLoop (p : Pub) (mu : Bytes) (T : Written) (φ : Option Sig → Written → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => φ none T
  | L + 1 => mean (unif Out) fun o => mean nonce fun z => if Passes p.1.2 p.2 (rdL H T (take 48 o)) z then
      φ (some (sigOf p.1.2 p.2 o (rdL H T (take 48 o)) z))
        ((point p.1.2 p.2 mu (rdL H T (take 48 o)) z, o, sigOf p.1.2 p.2 o (rdL H T (take 48 o)) z) :: T)
    else simLoop p mu T φ L
/-- The simulator. -/
def semSim (p : Pub) (L : ℕ) : Sem Written := ⟨rdL H, fun mu T φ => simLoop H p mu T φ L⟩
variable {H k m}

theorem rdL_cons {β : Type} (l : List (Bytes × Out × β)) (x : Bytes) (e : Out × β) :
    rdL H ((x, e) :: l) = update (rdL H l) x e.1 := funext fun y => by
  by_cases c : y = x
  · subst c; simp [rdL]
  · simp [rdL, List.lookup_cons, beq_false_of_ne c, update_of_ne c]
theorem rdF_update (F : Bytes → Option Out) (x : Bytes) (o : Out) : rdF H (update F x (some o)) = update (rdF H F) x o :=
  funext fun y => by
    by_cases c : y = x
    · subst c; simp [rdF]
    · simp [rdF, update_of_ne c]
theorem take_ne_pt {mu : Bytes} (hmu : mu.length = 64) (A y) (o : Out) : take 48 o ≠ pt A mu y := fun e => by
  have := congrArg List.length e
  rw [take_length _ (by omega), pt, List.length_append, hmu] at this; omega
theorem room {A : Mat} (hA : Regularity.fine A ≤ 1) {c : ℕ} (hc : c < m) (mu : Bytes) : Room m c A mu := by
  refine ⟨hc, fun x => ?_⟩
  rw [← mean_ind_true, mean_map, pts, mean_map', one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  by_cases h : ∃ y, x = pt A mu y
  · obtain ⟨y₀, rfl⟩ := h
    refine le_trans (mean_mono _ fun y _ => ind_mono fun e => ?_) (w1_mass hA (highBits (A.app y₀)))
    exact (w1Encode_injective (List.append_cancel_left (List.mem_singleton.1 e))).symm
  · exact mean_le _ fun y _ => (ind_neg fun e => h ⟨y, List.mem_singleton.1 e⟩).le.trans zero_le

/-! ## From the real signer to the first box -/
theorem real_red (hA : Regularity.fine k.1.2 ≤ 1) {mu φ φ'} {r : ℕ}
    (h : ∀ x (s : Over), s.2 = (fun _ => none) → s.1 + r ≤ m → φ x () ≤ φ' x s) (j : ℕ) (s : Over)
    (e : s.2 = fun _ => none) (b : s.1 + j + r ≤ m) : realLoop H k mu φ j ≤ redLoop H k m false mu φ' j s := by
  induction j generalizing s with
  | zero => exact h _ _ e b
  | succ j ih =>
    rw [realLoop, redLoop, if_pos (room hA (by omega) mu)]
    refine mean_mono _ fun y _ => le_mean _ fun o _ => ?_
    have q : rdF H (put false s (pt k.1.2 mu y) o).2 = H := by funext x; simp [put, rdF, e]
    rw [q]
    cases result k (H (pt k.1.2 mu y)) (H (take 48 (H (pt k.1.2 mu y)))) y with
    | none => exact ih _ e (by simp only [put]; omega)
    | some x => exact h _ _ e (by simp only [put]; omega)
/-! ## From the first box to the second -/
theorem red_hid {mu φ φ'} (hmu : mu.length = 64)
    (h : ∀ x (s : Over) (t : ℕ × List Entry), s.1 = t.1 → rdF H s.2 = rdL H t.2 → φ x s ≤ φ' x t) (j : ℕ) (s : Over)
    (t : ℕ × List Entry) (e : s.1 = t.1) (e' : rdF H s.2 = rdL H t.2) :
    redLoop H k m true mu φ j s ≤ hidLoop H k m true mu φ' j t := by
  induction j generalizing s t with
  | zero => exact h _ _ _ e e'
  | succ j ih =>
    rw [redLoop, hidLoop, ← e]
    by_cases c : Room m s.1 k.1.2 mu
    · simp only [if_pos c]
      rw [mean_comm]
      refine mean_mono _ fun o _ => mean_mono _ fun y _ => ?_
      have q : rdF H (put true s (pt k.1.2 mu y) o).2 = update (rdL H t.2) (pt k.1.2 mu y) o := by
        rw [← e', ← rdF_update]; rfl
      rw [q, update_self, update_of_ne (take_ne_pt hmu _ _ _), view, if_pos rfl]
      cases result k o (rdL H t.2 (take 48 o)) y with
      | none => exact ih _ _ rfl (q.trans (rdL_cons t.2 _ (o, none)).symm)
      | some x => exact h _ _ _ rfl (q.trans (rdL_cons t.2 _ (o, some x)).symm)
    · simp only [if_neg c, mean_const]; exact h _ _ _ e e'
/-! ## From the second box to the simulator -/
theorem rejected_law (A : Mat) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (o : Out) :
    mean nonce (fun y => ind ¬ Passes A (image A s) o (y + scale (sampleInBall o) (modq s.1))) =
      mean nonce fun z => ind ¬ Passes A (image A s) o z := by
  have e := accepted_law A hs o (scale (sampleInBall o) (modq (low (image A s)))) fun _ _ => 1
  simp only [mul_one] at e
  have a := mean_ind_add_not nonce fun y => Passes A (image A s) o (y + scale (sampleInBall o) (modq s.1))
  have b := mean_ind_add_not nonce fun z => Passes A (image A s) o z
  simp only [Sim.Passes, rest_eq] at a b ⊢
  rw [e] at a
  exact (ENNReal.add_right_inj (mean_ind_ne_top _ _)).1 (a.trans b.symm)
theorem hid_sim (hA : Regularity.fine k.1.2 ≤ 1) (hs : size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4) {mu φ φ'} {r : ℕ}
    (h : ∀ x (t : ℕ × List Entry) (T : Written), rdL H (view false t.2) = rdL H T → t.1 + r ≤ m → φ x t ≤ φ' x T) (T : Written)
    (j : ℕ) (t : ℕ × List Entry) (e : rdL H (view false t.2) = rdL H T) (b : t.1 + j + r ≤ m) :
    hidLoop H k m false mu φ j t ≤ simLoop H (pub k) mu T φ' j := by
  induction j generalizing t with
  | zero => exact h _ _ _ e b
  | succ j ih =>
    rw [hidLoop, simLoop]
    refine mean_mono _ fun o _ => ?_
    rw [if_pos (room hA (by omega) mu), e]
    generalize rdL H T (take 48 o) = o'
    let g (z : Vec 5 Fq) (w : Vec 6 (ZMod 16)) := φ' (some (sigOf k.1.2 (image k.1.2 k.2) o o' z))
      ((mu ++ w1Encode w, o, sigOf k.1.2 (image k.1.2 k.2) o o' z) :: T)
    have a := accepted_law k.1.2 hs o' (scale (sampleInBall o') (modq (low (image k.1.2 k.2)))) g
    calc _ ≤ mean nonce fun y => ind (Passes k.1.2 (image k.1.2 k.2) o' (y + scale (sampleInBall o') (modq k.2.1))) *
          g (y + scale (sampleInBall o') (modq k.2.1)) (highBits (k.1.2.app y)) +
          ind (¬ Passes k.1.2 (image k.1.2 k.2) o' (y + scale (sampleInBall o') (modq k.2.1))) * simLoop H (pub k) mu T φ' j := by
          refine mean_mono _ fun y _ => ?_
          rw [← ite_eq, result]
          split_ifs
          · refine h _ _ _ ?_ (by simp only; omega)
            simp only [view, Bool.false_eq_true, if_false, List.filter_cons, Option.isSome_some, if_true] at e ⊢
            rw [rdL_cons, rdL_cons, e]; rfl
          · refine ih _ ?_ (by simp only; omega)
            simpa only [view, Bool.false_eq_true, if_false, List.filter_cons, Option.isSome_none] using e
      _ = _ := by
          simp only [ite_eq, mean_add, mean_mul_const]
          rw [rejected_law _ hs]
          simp only [Sim.Passes, rest_eq] at a ⊢
          rw [a]; rfl

/-! ## A forgery under the simulator -/
theorem simLoop_mono {p : Pub} {mu T φ φ'} (h0 : φ none T ≤ φ' none T)
    (h : ∀ o z, Passes p.1.2 p.2 (rdL H T (take 48 o)) z → let s := sigOf p.1.2 p.2 o (rdL H T (take 48 o)) z
      φ (some s) ((point p.1.2 p.2 mu (rdL H T (take 48 o)) z, o, s) :: T) ≤
        φ' (some s) ((point p.1.2 p.2 mu (rdL H T (take 48 o)) z, o, s) :: T)) (j : ℕ) :
    simLoop H p mu T φ j ≤ simLoop H p mu T φ' j := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    refine mean_mono _ fun o _ => mean_mono _ fun z _ => ?_
    split_ifs with c
    exacts [h o z c, ih]
theorem simLoop_add (p : Pub) (mu T φ φ') (j : ℕ) :
    simLoop H p mu T (fun r s => φ r s + φ' r s) j = simLoop H p mu T φ j + simLoop H p mu T φ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [simLoop, ← mean_add, ih]
    congr! 4; split_ifs <;> rfl
variable (H) in
/-- Each written point comes from a logged signature. -/
def Fine (K : PK) (l : Log) (T : Written) : Prop := ∀ e ∈ T, ∃ m, (m, some e.2.2) ∈ l ∧ e.2.2.ct = take 48 e.2.1 ∧
  size (centred e.2.2.z) < 524288 - 196 ∧ e.1 = digestF H K m ++ w1Encode (w1At K e.2.2 (H (take 48 e.2.1)))
variable (H) in
/-- The `μ` of a logged message equals `tr`. -/
def Clash (K : PK) (l : Log) : Prop := ∃ e ∈ l, digestF H K e.1 = take 64 (H K.encode)
variable {K : PK} {l : Log} {T : Written}
theorem Fine.rd (g : Fine H K l T) {x : Bytes} (h : x.length ≠ 832) : rdL H T x = H x := by
  cases e : T.lookup x with
  | none => rw [rdL, e]; rfl
  | some v =>
    obtain ⟨m, -, -, -, c⟩ := g _ (mem_of_lookup e)
    exact absurd (by rw [show x = _ from c, List.length_append, digestF_length, w1Encode_length]) h
theorem Fine.digest (g : Fine H K l T) (m : Bytes) : Clash H K l ∨ digestF (rdL H T) K m = digestF H K m := by
  rw [digestF, g.rd (x := K.encode) (by rw [encode_length]; omega)]
  cases e : T.lookup (take 64 (H K.encode) ++ m) with
  | none => right; rw [rdL, e]; rfl
  | some v =>
    obtain ⟨m', a, -, -, c⟩ := g _ (mem_of_lookup e)
    exact .inl ⟨_, a, (List.append_inj c (by rw [take_length _ (by omega), digestF_length])).1.symm⟩
theorem sim_keeps {p : Pub} {φ φ' : Option Sig → Written → ℝ≥0∞} {msg : Bytes} (L : ℕ)
    (g : Clash H (pkOf p) l ∨ Fine H (pkOf p) l T)
    (h : ∀ r T', Clash H (pkOf p) ((msg, r) :: l) ∨ Fine H (pkOf p) ((msg, r) :: l) T' → φ r T' ≤ φ' r T') :
    simLoop H p (digestF (rdL H T) (pkOf p) msg) T φ L ≤ simLoop H p (digestF (rdL H T) (pkOf p) msg) T φ' L := by
  have up {r} (c : Clash H (pkOf p) l) : Clash H (pkOf p) ((msg, r) :: l) := let ⟨e, a, b⟩ := c; ⟨e, List.mem_cons_of_mem _ a, b⟩
  obtain c | g := g
  · exact simLoop_mono (h _ _ (.inl (up c))) (fun _ _ _ => h _ _ (.inl (up c))) L
  obtain c | d := g.digest msg
  · exact simLoop_mono (h _ _ (.inl (up c))) (fun _ _ _ => h _ _ (.inl (up c))) L
  have old {r} : Fine H (pkOf p) ((msg, r) :: l) T := fun e he =>
    let ⟨m, a, b⟩ := g e he; ⟨m, List.mem_cons_of_mem _ a, b⟩
  refine simLoop_mono (h _ _ (.inr old)) (fun o z c => h _ _ (.inr fun e he => ?_)) L
  obtain rfl | he := List.mem_cons.1 he
  · have q := g.rd (x := take 48 o) (by rw [take_length _ (by omega)]; omega)
    have w := w1At_sigOf (o := o) c
    have z1 : size (centred z) < 524288 - 196 := c.1
    rw [d]
    generalize hs : sigOf p.1.2 p.2 o (rdL H T (take 48 o)) z = s at w
    have s1 : s.ct = take 48 o := hs ▸ rfl
    have s2 : s.z = z := hs ▸ rfl
    rw [← s2] at z1
    refine ⟨msg, List.mem_cons_self, s1, z1, ?_⟩
    show point _ _ _ _ _ = _ ++ w1Encode (w1At (pkOf p) s (H (take 48 o)))
    rw [← q, pkOf, w, point]
  · exact old e he
variable (H) in
/-- The inputs of `tr` and of each `μ`. -/
def inputs {γ : Type} (tr : Bytes) (K : PK) (f : Bytes × γ) (l : Log) : List Bytes := K.encode :: (tr ++ f.1) :: l.map (tr ++ ·.1)
variable (H) in
/-- Their values have distinct first 64 bytes, and the key does not begin with its own hash. -/
def Clear {γ : Type} (K : PK) (f : Bytes × γ) (l : Log) : Prop := take 64 (H K.encode) ≠ K.encode.take 64 ∧
  ∀ x ∈ inputs (take 64 (H K.encode)) K f l, ∀ x' ∈ inputs (take 64 (H K.encode)) K f l, take 64 (H x) = take 64 (H x') → x = x'
variable (H) in
/-- The solver's output solves MSIS. -/
def Solves (p : Pub) (f : Bytes × Sig) (T : Written) : Prop :=
  let x := f.2.z - ((T.lookup (digestF (rdL H T) (pkOf p) f.1 ++ w1Encode (w1At (pkOf p) f.2 (rdL H T f.2.ct)))).elim f.2.z
    fun e => e.2.z)
  (x, -p.1.2.app x) ≠ 0 ∧ p.1.2.app x + -p.1.2.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-p.1.2.app x)) ≤ 1047554
theorem mem_inputs {γ : Type} {tr} {f : Bytes × γ} {e} (he : e ∈ l) : tr ++ e.1 ∈ inputs tr K f l :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩))
theorem Clear.no {γ : Type} {f : Bytes × γ} (c : Clear H K f l) : ¬ Clash H K l := fun ⟨_, he, q⟩ => c.1 (by
  rw [← c.2 _ (mem_inputs he) _ List.mem_cons_self q, List.take_left' (take_length _ (by omega))]
  rw [c.2 _ (mem_inputs he) _ List.mem_cons_self q])
theorem forged {p : Pub} {strong : Bool} {f : Bytes × Sig} (g : Clash H (pkOf p) l ∨ Fine H (pkOf p) l T)
    (w : wins (stock strong) (rdL H T) p f l) (c : Clear H (pkOf p) f l) :
    (stock strong).val H (pkOf p) f ∨ strong ∧ Solves H p f T := by
  replace g := g.resolve_left c.no
  have d := (g.digest f.1).resolve_left c.no
  simp only [wins, Test.val, stock] at w ⊢
  obtain ⟨⟨⟨hz, hc⟩, hw⟩, fr, -⟩ := w
  have q := g.rd (x := f.2.ct) (by rw [hc, take_length _ (by omega)]; omega)
  rw [d, q] at hc
  cases e : T.lookup (digestF H (pkOf p) f.1 ++ w1Encode (w1At (pkOf p) f.2 (H f.2.ct))) with
  | none => rw [rdL, e] at hc; exact .inl ⟨⟨hz, hc⟩, hw⟩
  | some v =>
    rw [rdL, e] at hc
    obtain ⟨m, a, b, hz', pe⟩ := g _ (mem_of_lookup e)
    obtain ⟨p1, p2⟩ := List.append_inj pe (by rw [digestF_length, digestF_length])
    obtain rfl : f.1 = m := List.append_cancel_left
      (c.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (mem_inputs a) p1)
    cases strong with
    | false => exact absurd (List.mem_map.2 ⟨_, a, rfl⟩) fr
    | true =>
      refine .inr ⟨rfl, ?_⟩
      simp only [Solves, d, q, e, Option.elim_some]
      have ct : f.2.ct = v.2.ct := hc.trans b.symm
      exact msis_of_two (k := pkOf p) hz hz' (fun u => fr (u ▸ a)) ct ((w1Encode_injective p2).trans (by rw [← b, ← ct]))
end Common.Ladder.Rules
