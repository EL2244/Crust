import Selection.Proof.Uniform.GamesInstances
/-! Calls of the reductions, the sizes, and the two games on trivial programs. -/
namespace Selection.Mqom.Uniform
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {S S' : Sig} {α σ : Type}

/-! ## Calls -/

theorem atMost_simulate₁ {c : S.Q → Bool} {c' : S'.Q → Bool} {h : Handler S S' σ}
    (hh : ∀ q s, AtMost c' (h q s) (if c q then 1 else 0)) {p : Prog S α} {n : Nat} (hp : p.AtMost c n) (s : σ) :
    (p.simulate h s).AtMost c' n :=
  (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q s => (hh q s).mono (Nat.le_add_right ..)) hp hp s).mono (by omega)

theorem atMost_tabulate {c : S.Q → Bool} {n m : Nat} {g : Fin n → Prog S α} (h : ∀ i, (g i).AtMost c m) :
    (tabulate n g).AtMost c (n * m) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Nat.succ_mul n m ▸ (ih fun i => h i.castSucc).bind fun _ => (h _).map _

section
variable {hash : (t : Tag) → Bits → Prog S (BitVec (t.len P))} {c : S.Q → Bool} {k : Nat}
  (h : ∀ t x, (hash t x).AtMost c k)
include h

theorem atMost_setUp (s y) : (setUp hash s y).AtMost c (P.m * k) :=
  ((atMost_bits 256 0).bind fun _ => (atMost_tabulate fun _ => h .xof0 _).map _).mono (by omega)

theorem atMost_lazyFn (q t) : (lazyFn hash q t).AtMost c (if q.isHash then k else 0) := by
  cases q with
  | enc => exact (atMost_coinsOnly c _).map _
  | dec => exact (atMost_coinsOnly c _).map _
  | hash => exact (h _ _).map _
end

theorem atMost_elim {c : S.Q → Bool} {β : Type} {a : α} {k : β → Prog S α} {n : Nat} (h : ∀ b, (k b).AtMost c n)
    (r : Option β) : (r.elim (.pure a) k).AtMost c n := by
  cases r with
  | none => trivial
  | some b => exact h b

theorem uniformCalls : UniformCalls := by
  intro P s y q
  refine ⟨fun A => ⟨fun hA => ?_, fun hA => ?_⟩, fun A hA => ?_⟩
  · have h (t x) : (ask (S := UniformSig P) (.hash t x)).AtMost UniformQ.isGuess 0 := atMost_ask _
    rw [pgowUniform_eq]
    refine ((atMost_setUp h s y).bind (atMost_elim fun r => (atMost_simulate₁ (fun g t => ?_) (hA _) _).map _)).mono
      (by omega)
    cases g with
    | fn g => exact (atMost_lazyFn h g t).mono (by split <;> exact Nat.zero_le _)
    | guess g => exact (atMost_ask _).map _
  · have h (t x) : (ask (S := UniformSig P) (.hash t x)).AtMost UniformQ.isHash 1 := atMost_ask _
    rw [pgowUniform_eq]
    refine ((atMost_setUp h s y).bind (atMost_elim fun r => (atMost_simulate₁ (fun g t => ?_) (hA _) _).map _)).mono
      (by omega)
    cases g with
    | fn g => exact atMost_lazyFn h g t
    | guess g => exact (atMost_ask _).map _
  · have h (t x) : (ask (S := HashSig P) (t, x)).AtMost (fun _ => true) 1 := atMost_ask _
    rw [mqUniform_eq]
    exact ((atMost_setUp h s y).bind (atMost_elim fun r =>
      (atMost_simulate₁ (atMost_lazyFn h) (hA _) _).map _)).mono (by omega)

/-! ## Sizes -/

theorem pr_not_nodup {β γ : Type} (p : Prog Sig.empty α) (f : α → β → γ) {ε : Rat}
    {l : List β} (h : ∀ x ∈ l, ∀ x' ∈ l, x ≠ x' → pr p (fun a => f a x = f a x') ≤ ε) (hl : l.Nodup) :
    pr p (fun a => ¬(l.map (f a)).Nodup) ≤ choose l.length 2 * ε := by
  induction l with
  | nil =>
    refine Rat.le_trans (expect_le _ fun a => Ratio.le_of_eq' (ite_eq_right (by simp))) (Ratio.le_of_eq' ?_)
    simp
  | cons x l ih =>
    have ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have h₁ := Ratio.pr_mono p (P := fun a => ¬((x :: l).map (f a)).Nodup)
      (Q := fun a => (∃ x' ∈ l, f a x = f a x') ∨ ¬(l.map (f a)).Nodup) fun a => by grind
    have h₂ := Ratio.pr_or_le p (fun a => ∃ x' ∈ l, f a x = f a x') fun a => ¬(l.map (f a)).Nodup
    have h₃ := Rat.le_trans (Ratio.pr_exists_le p l fun x' a => f a x = f a x')
      (lsum_le_length_mul fun x' hx' => h x (.head _) x' (.tail _ hx') fun e => hx (e ▸ hx'))
    have := ih (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)) hl
    rw [List.length_cons, choose.eq_3, Ratio.choose_one, Rat.natCast_add]
    grind

theorem nodup_keyInputs (seed) : ((List.finRange P.m).map fun i : Fin P.m => keyInput seed i).Nodup :=
  nodup_map_of_inj (List.nodup_finRange _) fun i j h => by
    have h := congrArg BitVec.toNat (toBits_injective (List.append_cancel_left h))
    have : P.m ≤ 32 := by cases P <;> decide
    simp only [BitVec.toNat_ofNat] at h
    omega

theorem entries_agree {M a b : Nat} (ha : a < M) (h : a ≠ b) :
    (vec (bits 128) M).expect (fun T => ind (T.getD a 0 = T.getD b 0)) ≤ 1 / 2 ^ 128 := by
  rw [expect_eq_ex, ex_vec (ex_bits _), avg_set ha]
  refine avg_le fun T => Ratio.le_of_eq' ?_
  simp only [Vector.getD, Vector.toArray_set, Array.getD_eq_getD_getElem?, Array.getElem?_set_ne _ h,
    Array.getElem?_set_self, Option.getD_some]
  rw [avg_ind_eq, card_bitVec]; push_cast; rfl

theorem pr_randomKeys (H : Hashes P) {x x' : Bits} (hx : x.length = 272) (hx' : x'.length = 272) (h : x ≠ x') :
    pr (randomKeys H) (fun H => key H x = key H x') ≤ 1 / 2 ^ 128 := by
  rw [Ratio.pr_eq, randomKeys, bind_eq, expect_bind]
  have hM : ∀ x : BitVec 272, x.toNat < 2 ^ 272 := fun x => x.isLt
  generalize 2 ^ 272 = M at hM ⊢
  simp only [pure_eq, expect_pure, key, hx, hx']
  refine entries_agree (hM _) fun e => h ?_
  rw [← toBits_ofBits hx, BitVec.eq_of_toNat_eq e, toBits_ofBits hx']

theorem uniformLevels : UniformLevels := by
  refine fun P => ⟨fun H => ?_, delta_le, by cases P <;> decide +kernel⟩
  rw [funext keysAgree_eq, expect_avg_comm]
  refine avg_le fun seed => ?_
  have len {x} (h : x ∈ (List.finRange P.m).map fun i : Fin P.m => keyInput seed i) : x.length = 272 := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; simp [keyInput, toBits]
  have := pr_not_nodup (randomKeys H) key (fun _ h _ h' => pr_randomKeys H (len h) (len h')) (nodup_keyInputs (P := P) seed)
  rw [List.length_map, List.length_finRange, Ratio.pr_eq] at this
  simp only [List.finRange, List.map_ofFn] at this
  simp only [keys, Vector.toList_ofFn]
  refine Rat.le_trans this (Ratio.le_of_eq' ?_)
  grind

/-! ## The games -/

theorem simulate_guesses (H : Hashes P) (x : Point P) (gs : List K) (won : Bool) :
    ∃ l, (mapList (β := Bool) (fun g => ask (S := UniformSig P) (.guess g)) gs).simulate (uniformOracles H x) won =
      .pure (l, won || gs.contains x.head) := by
  induction gs generalizing won with
  | nil => exact ⟨[], by simp [mapList]⟩
  | cons g gs ih =>
    obtain ⟨l, h⟩ := ih (won || g == x.head)
    refine ⟨(g == x.head) :: l, ?_⟩
    rw [mapList, simulate_bind]
    show (Prog.simulate _ (Prog.bind _ _) (won || g == x.head)) = _
    rw [simulate_bind, h, List.contains_cons, BEq.comm (a := x.head), Bool.or_assoc]; rfl

theorem pgow_blind (hP : PointUniform) (P) (H : Hashes P) (gs : List K) (hn : gs.Nodup) :
    advPgowUniform H (fun _ _ => do
      let _ ← mapList (β := Bool) (fun g => ask (S := UniformSig P) (.guess g)) gs) = gs.length / 2 ^ 128 := by
  have this (x : Point P) : ((mapList (β := Bool) (fun g => ask (S := UniformSig P) (.guess g)) gs).simulate
      (uniformOracles H x) false).expect (fun r => ind (r.2 = true)) = ind (x.head ∈ gs) := by
    obtain ⟨l, h⟩ := simulate_guesses H x gs false
    rw [h, expect_pure, Bool.false_or, List.contains_iff_mem]
  simp only [advPgowUniform, prob_eq, bind_eq, pure_eq, expect_bind, simulate_bind, simulate_pure, expect_pure,
    this, expect_const, expect_point hP, (hP P).2]
  refine (avg_vec_entry (0 : Fin 2) fun a : K => ind (a ∈ gs)).trans ?_
  simp only [← lsum_ind_eq_of_nodup hn, avg_lsum]
  rw [lsum_congr fun c _ => (avg_congr fun a => ind_congr eq_comm).trans (avg_ind_eq c), lsum_const, card_gf]
  grind

theorem mq_none (P) (H : Hashes P) : advMqUniform H (fun _ _ => pure none) = 0 := by
  simp only [advMqUniform, Prog.prob, bind_eq, pure_eq, expect_bind, Ratio.withFns_pure, expect_pure]
  exact (congrArg _ (funext fun _ => expect_const _ 0)).trans (expect_const _ 0)

end Selection.Mqom.Uniform
