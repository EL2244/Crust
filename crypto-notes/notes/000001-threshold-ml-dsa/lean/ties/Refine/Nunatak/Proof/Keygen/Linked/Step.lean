import Refine.Nunatak.Proof.Keygen.Linked.Called
/-! # Each move gives one reply on the public calls and on advance -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Rec inputAt value_of_spec rustRoles party_val isRoles_rust)

variable {B : Hashes} {Yb : Type} {C : Outside B} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field} {c : Party}
  {keys : Identity}
theorem Inv.set {w N N' v} (h : Inv C T c w N v) {k : ℕ} {t' n' u'} (R : Rel C T c t' n' u') (e : N' = N.set k n') :
    Inv C T c { w with runs := w.runs.set k t' } N' { v with runs := v.runs.set k u' } := by
  subst e
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨h₁, h₂, by simp [h₃], by simp [h₄], fun j t n u a b d => ?_⟩
  by_cases e : k = j
  · subst e
    rw [List.getElem?_set_self'] at a b d
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 d
    exact R
  · rw [List.getElem?_set_ne e] at a b d
    exact h₅ j t n u a b d
variable (L : Laws C T) (K : Keyed keys)
include L K
theorem call_agrees {t n u i x} (R : Rel C T c t n u) (z : i ≠ c) (live : t.phase i = .live x) {bad : Bytes} (l : ¬ 2 ^ 30 ≤ bad.length)
    (honest : Bool) : let y := if honest then t.sent (x.step.val - 1) (third i c) else none
    Agrees c C T keys n i bad (called c C T keys t i x (if x.step.val ≠ 1 then bad else y.elim [] fun y =>
        1 :: (List.finRange 3).flatMap fun j => if j = c then bad else if j = third i c then y else []) (y.getD []))
      (Game.step C.toOutside T c u i x (n.input c i bad honest).1 (n.input c i bad honest).2) := by
  obtain ⟨ρ, fresh, coins, phase, sent⟩ := u
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ : ρ = t.roles ∧ fresh = t.fresh ∧ coins = t.coins ∧ phase = t.phase ∧ _ := R.same
  obtain ⟨st, H, me, ro, s, own, bound⟩ := R.live i z x live
  have xs := H.place.2.1
  intro y
  by_cases two : st.stage = 2
  · obtain ⟨d, m, e⟩ := bound two
    have := checked_step (honest := honest) (keys := keys) L R H me ro s l z two m e
    simpa only [y, xs, two, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, if_true] using this
  rw [show n.input c i bad honest = (bad, honest) from if_neg (s ▸ two)]
  by_cases one : st.stage = 1
  · have := bind_step (honest := honest) L R H me ro s l z K one (own one) (y.getD [])
    rw [if_neg (by omega)]
    simp only [y, xs, one] at this ⊢
    exact this
  · rw [if_pos (by omega)]
    exact plain_step L R H me ro s l one two _
theorem matched_deliver (k i bad honest) : Matched C T F c keys (.deliver k i bad honest) := fun w N v I => by
  unfold host strip
  rcases I.cases k with ⟨a, b, -⟩ | ⟨t, n, u, a, b, d, R⟩ <;> simp only [a, b]
  · exact .pure ⟨rfl, I⟩
  by_cases l : 2 ^ 30 ≤ bad.length
  · simp only [l, or_true, if_true]
    split <;> exact .pure ⟨rfl, I⟩
  have l' : ¬ 2 ^ 30 ≤ (n.input c i bad honest).1.length := by
    unfold Memo.input; split
    · rw [List.length_drop]; omega
    · exact l
  simp only [l, or_false, if_false, serve_map, serve_call, Game.host, d, R.same.2.2.2.1, l']
  rcases live : t.phase i with x | y | _
  swap; · exact .ret ⟨rfl, I⟩
  swap; · exact .ret ⟨rfl, I⟩
  by_cases z : i = c
  · simp only [z, if_true]; exact .ret ⟨rfl, I⟩
  obtain ⟨o, t', u', e, e', R'⟩ := call_agrees L K R z live l honest
  simp only [z, if_false, e, e']
  rcases o with _ | o
  · exact .ret ⟨rfl, I.set R' (Game.set_same b).symm⟩
  · exact .ret ⟨rfl, I.set R' rfl⟩
theorem matched_start (ρ) : Matched C T F c keys (.start ρ) := fun w N v I => by
  rw [host_start C T F c K.2]
  have made (fresh coins) (i : Party) := value_of_spec (@Calls.new _ (C.X T fresh coins) (L fresh coins).1 ⟨BitVec.ofNat _ i⟩
    (rustRoles ρ) Game.zeros 0#u64)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := I
  refine .draw _ fun fresh => .draw _ fun coins => .ret ⟨rfl, ?_⟩
  have whole : decide (∃ i : Party, (Game.value (@nunatak.keygen.Keygen.new (C.X T (fresh i) (coins i)) ⟨BitVec.ofNat _ i⟩
      (rustRoles ρ) Game.zeros 0#u64)).join = none) = false := by
    refine decide_eq_false fun ⟨i, e⟩ => ?_
    obtain ⟨x, e', -⟩ := Game.made_some (C := C.toOutside) (fun n cs => (L n cs).1) (fresh i) (coins i) i ρ
    cases e'.symm.trans e
  refine ⟨by simp only [h₁, whole]; rfl, by simp only [h₂, whole]; rfl, by simp [h₃], by simp [h₄], fun k t n u a b d => ?_⟩
  by_cases l : k < w.runs.length
  · rw [List.getElem?_append_left (by first | exact l | simpa [h₃, h₄] using l)] at a b d
    exact h₅ k t n u a b d
  rw [List.getElem?_append_right (by first | omega | simpa [h₃, h₄] using l)] at a b d
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? b)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? d)
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, fun _ _ _ e => nomatch e⟩, fun _ _ => .inl ⟨rfl, rfl, rfl⟩, fun i _ x e => ?_⟩
  obtain ⟨r, er, p⟩ := made (fresh i) (coins i) i
  dsimp only at e
  rw [er] at e
  rcases r with _ | x' <;> cases e
  obtain ⟨j, σ, a, b, p⟩ := p
  obtain rfl : i = j := Fin.ext ((party_val i).symm.trans a)
  obtain rfl : ρ = σ := Equiv.ext fun r => Fin.ext (by
    have := isRoles_rust ρ
    fin_cases r
    exacts [this.1.symm.trans b.1, this.2.1.symm.trans b.2.1, this.2.2.symm.trans b.2.2])
  exact ⟨_, p, rfl, rfl, rfl, nofun, nofun⟩
omit L K in
theorem read_same {α : Type} {w N v} (I : Inv C T c w N v) (k : ℕ) (f : (Party → Game.Phase) → Option α) :
    ((w.plain.runs[k]?).bind fun t => f t.phase) = (v.runs[k]?).bind fun t => f t.phase := by
  have := congrArg (·.bind f) (I.phase k)
  simpa only [Option.bind_map, Function.comp_def] using this
omit L K in
theorem steps_of (b : Keygen.Bound) : Steps := fun W B C T Yb F c keys P K m => by
  have L : Laws C T := fun n cs => ⟨(@generates W (C.X T n cs) _ (C.runs T n cs P)).2.1, (@b W (C.X T n cs) _ (C.runs T n cs P)).1⟩
  cases m with
  | start ρ => exact matched_start L K ρ
  | deliver k i bad honest => exact matched_deliver L K k i bad honest
  | share k i => exact fun w N v I => .ret ⟨congrArg (if i = c then none else ·) (read_same (α := Game.Seen) I k fun ph => match ph i with
      | .kept y => some (bytes y.pk.val, nats y.t0.val, fun p => (nats (y.s1.val[p.val]!).val, nats (y.s2.val[p.val]!).val))
      | _ => none), I⟩
  | batch k i p x => exact fun w N v I => .ret ⟨congrArg (if i = c ∨ p = i then none else ·) (read_same I k fun ph => match ph i with
      | .kept y => some (F (read32 (bytes (y.keys.val[p.val]!).val)) (.inl x)).1.1
      | _ => none), I⟩
  | oracle z => exact fun w N v I => .ret ⟨rfl, I⟩

end Refine.Nunatak.Keygen.Linked
