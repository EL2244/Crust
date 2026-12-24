import Model.S2.Draw1
namespace E2E.S2.Dr
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
variable {K : Kem1} {R : OReg K} {α β : Type}
attribute [local irreducible] lazy unifT

def tagsO (v : Nat → Bytes) (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → (List Bytes → OP K α) → OP K α
  | [], f => f []
  | x :: l, f => .ask (.key (v x.2) (.vtag x.1 i th w)) fun a => tagsO v th i w l fun r => f (a.take 64 :: r)
noncomputable def pubP (v : Nat → Bytes) (cd : Codec) : BQ K → OP K (BA K ⊕ Bytes)
  | .ro c => .ask c fun b => .ret (.inl (.big b))
  | .derive h c => .ask (.key (v h) c) fun x => .ret (.inr (x.take c.len))
  | .pair a b i j cx lo hi => .ask (.key (v a) (.pair i j cx lo hi)) fun x => .ask (.key (v b) (.pair j i cx lo hi)) fun y =>
      .ret (.inr (xorB (x.take 64) (y.take 64)))
  | .eval h c => .ask (.key (v h) c) fun x => .ret (.inl (.big x))
  | .check h c n tag => .ask (.key (v h) c) fun x => .ret (.inl (.bit (decide (tag = x.take n))))
  | .vkey th i w l => tagsO v th i w l fun tg => .ret (.inr (sumOf tg))
  | .seal sk th i w m hs => .ask (.key (v sk) (.stream th i w)) fun z =>
      .ret (.inl (.bytes (xorB (cd.plain m (hs.map v)) (z.take (cd.plain m (hs.map v)).length))))
  | .sum sk b => .ret (.inl (.bit (decide (b = v sk))))
  | _ => .ret (.inl (.bit true))
def finR (s : BSt K) : BA K ⊕ Bytes → BA K × BSt K | .inl a => (a, s) | .inr v => (.h s.vals.length, D.pushV s v)
def finJ (s : ISt K) : BA K ⊕ Bytes → BA K × ISt K | .inl a => (a, s) | .inr v => (.h s.names.length, D.push s (.val v))
def reads : BQ K → Prop
  | .ro _ => True | .derive .. => True | .pair .. => True | .eval .. => True | .check .. => True | .vkey .. => True | .seal .. => True
  | .sum .. => True | _ => False
theorem tags_up (fin : β → α) (v th i w) (l : List (Id × Nat)) (f : List Bytes → OP K β) :
    tagsP v th i w l (fun r => upO fin (f r)) = upO fin (tagsO v th i w l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp only [tagsP, tagsO, upO]; exact congrArg _ (funext fun a => ih _)
theorem boxP_pub (cd : Codec) (cm : Nat) (s : BSt K) {q : BQ K} (h : reads q) : boxP cd cm s q = upO (finR s) (pubP s.val cd q) := by
  cases q with
  | vkey th i w l => exact tags_up (finR s) s.val th i w l fun tg => .ret (.inr (sumOf tg))
  | _ => first | exact h.elim | rfl
def open' (s : ISt K) : BQ K → Prop | .derive h _ => ∃ v, s.name h = .val v | .eval h _ => ∃ v, s.name h = .val v | q => reads q
theorem open_reads {s : ISt K} {q : BQ K} (h : open' s q) : reads q := by cases q <;> first | exact h | trivial
theorem boxJP_pub (cd : Codec) (s : ISt K) {q : BQ K} (h : open' s q) : boxJP cd s q = upO (finJ s) (pubP (jval s) cd q) := by
  cases q with
  | derive a c => obtain ⟨v, e⟩ := h; simp only [boxJP, pubP, jval, e]; rfl
  | eval a c => obtain ⟨v, e⟩ := h; simp only [boxJP, pubP, jval, e]; rfl
  | vkey th i w l => exact tags_up (finJ s) (jval s) th i w l fun tg => .ret (.inr (sumOf tg))
  | _ => first | exact h.elim | rfl
theorem boxJP_other (cd : Codec) (s : ISt K) {q : BQ K} (h : ¬ open' s q) : boxJP cd s q = upK (boxJ cd s q) := by
  cases q with
  | derive a c => simp only [boxJP]; cases e : s.name a <;> first | rfl | exact absurd ⟨_, e⟩ h
  | eval a c => simp only [boxJP]; cases e : s.name a <;> first | rfl | exact absurd ⟨_, e⟩ h
  | _ => first | exact absurd trivial h | rfl

variable {st : KStep K} {γ : Call K → Big} {ok : Call K → Prop}
theorem boxJ_ro (cd : Codec) (s : ISt K) {q : BQ K} (h : ¬ open' s q) (k : S2.KS K) (X : (BA K × ISt K) × S2.KS K → Rat) :
    D.V st (boxJ cd s q) k (fun y => X ((y.1.1, { y.1.2 with ro := s.ro }), y.2)) = D.V st (boxJ cd s q) k X := by
  cases q with
  | derive a c =>
    simp only [boxJ]
    cases e : s.name a with
    | val v => exact absurd ⟨v, e⟩ h
    | _ => cases c <;> first | exact (D.V_ret ..).trans (D.V_ret ..).symm | (simp only [ISt.under, ISt.give, D.V_coin, D.V_ret]; rfl)
  | eval a c =>
    have key : ∀ n : KN K, D.V st (.coin (lazy (univ Big) s.priv (n, c)) fun r => .ret (BA.big r.1, { s with priv := r.2 })) k
        (fun y => X ((y.1.1, { y.1.2 with ro := s.ro }), y.2)) =
        D.V st (.coin (lazy (univ Big) s.priv (n, c)) fun r => .ret (BA.big r.1, { s with priv := r.2 })) k X := fun n => by
      simp only [D.V_coin, D.V_ret]
    simp only [boxJ]
    cases e : s.name a with
    | val v => exact absurd ⟨v, e⟩ h
    | _ => exact key _
  | hash x => simp only [boxJ, boxI, D.V_coin, D.V_ret]
  | mention y => simp only [boxJ, D.V_ret]
  | tell a => simp only [boxJ, D.V_ret]
  | hedge p => simp only [boxJ, boxI, ISt.give, ISt.push, D.V_ret]
  | ek p => simp only [boxJ, boxI, D.V_ask]; exact E_congr _ fun y => by cases y.1 <;> simp only [D.V_fail, D.V_ret]
  | dec p ct =>
    simp only [boxJ, boxI, D.V_ask]
    exact E_congr _ fun y => by split <;> simp only [D.V_fail, ISt.give, ISt.push, D.V_ret]
  | encTo cv tk i j e => simp only [boxJ, boxI]; split <;> simp only [ISt.again, ISt.push, D.V_coin, D.V_ret]
  | enc cv tk i j p =>
    simp only [boxJ, boxI]; split
    · simp only [ISt.again, ISt.push, D.V_ret]
    · simp only [D.V_ask]
      refine E_congr _ fun y => ?_
      cases y.1 <;> simp only [D.V_fail]
      split <;> simp only [D.V_fail, ISt.again, ISt.push, D.V_ret]
  | _ => exact absurd trivial h
def quiet : BQ K → Prop | .hash _ => True | .ek _ => True | .hedge _ => True | .dec .. => True | .mention _ => True | .tell _ => True | _ => False
theorem box_quiet (cd : Codec) (cm : Nat) (s : BSt K) {q : BQ K} (h : quiet q) (k : S2.KS K) (Φ : (BA K × BSt K) × S2.KS K → Rat) :
    EG γ st ok (fun y t k' => Φ ((y.1, { y.2 with ro := t }), k')) (boxP cd cm s q) s.ro k = D.V st (box cd cm s q) k Φ := by
  have e : boxP cd cm s q = upK (box cd cm s q) := by cases q <;> first | exact h.elim | rfl
  rw [e, EG_upK]
  cases q with
  | hash x => simp only [box, D.V_coin, D.V_ret]
  | mention y => simp only [box, D.V_ret]
  | tell a => simp only [box, D.V_ret]
  | hedge p => simp only [box, BSt.give, D.V_coin, D.V_ret]
  | ek p => simp only [box, D.V_ask]; exact E_congr _ fun y => by cases y.1 <;> simp only [D.V_fail, D.V_ret]
  | dec p ct => simp only [box, D.V_ask]; exact E_congr _ fun y => by cases y.1 <;> simp only [D.V_fail, BSt.give, D.V_ret]
  | _ => exact h.elim

theorem same_put {s s' : BSt K} (h : D.Same s s') {t t' : Tab K} (ht : ∀ c, look t c = look t' c) :
    D.Same { s with ro := t } { s' with ro := t' } := ⟨h.τ, ht, h.vals, h.hedges, h.cnt⟩
theorem encP_up (s : BSt K) (cv tk i j e) : encP s cv tk i j e = upO (fun x : Big => (BA.ct (K.encI e (coinsOf x)).1 s.vals.length,
    D.pushV s (bytesOf (K.encI e (coinsOf x)).2))) (.ask (.key (s.val cv) (.coins tk i j e)) .ret) := rfl
theorem step_same (cd : Codec) (cm : Nat) {s s' : BSt K} (h : D.Same s s') (q : BQ K) (k : S2.KS K) {Φ : (BA K × BSt K) × S2.KS K → Rat}
    (hΦ : ∀ a u u' k, D.Same u u' → Φ ((a, u), k) = Φ ((a, u'), k)) :
    EG γ st ok (fun y t k' => Φ ((y.1, { y.2 with ro := t }), k')) (boxP cd cm s q) s.ro k =
      EG γ st ok (fun y t k' => Φ ((y.1, { y.2 with ro := t }), k')) (boxP cd cm s' q) s'.ro k := by
  have hv : s.val = s'.val := funext h.val
  have enc : ∀ (u u' : BSt K), D.Same u u' → ∀ cv tk i j e k, EG γ st ok (fun y t k' => Φ ((y.1, { y.2 with ro := t }), k')) (encP u cv tk i j e) s.ro k =
      EG γ st ok (fun y t k' => Φ ((y.1, { y.2 with ro := t }), k')) (encP u' cv tk i j e) s'.ro k := fun u u' z cv tk i j e k => by
    rw [encP_up, encP_up, EG_upO, EG_upO, z.val, z.vals]
    refine EP_congr (fun a t t' ht => ?_) _ _ _ h.ro
    exact hΦ _ _ _ _ (same_put (z.push _) ht)
  by_cases c : reads q
  · rw [boxP_pub cd cm s c, boxP_pub cd cm s' c, EG_upO, EG_upO, hv]
    refine EP_congr (fun a t t' ht => ?_) _ _ _ h.ro
    cases a with
    | inl a => exact hΦ _ _ _ _ (same_put h ht)
    | inr v => simp only [finR, h.vals]; exact hΦ _ _ _ _ (same_put (h.push v) ht)
  by_cases c' : quiet q
  · rw [box_quiet cd cm s c', box_quiet cd cm s' c']
    cases q with
    | hash x => simp only [box, D.V_coin, D.V_ret, h.τ]; exact E_congr _ fun y => hΦ _ _ _ k ⟨rfl, h.ro, h.vals, h.hedges, h.cnt⟩
    | mention y => simp only [box, D.V_ret]; exact hΦ _ _ _ k h
    | tell a => simp only [box, D.V_ret, hv]; exact hΦ _ _ _ k h
    | ek p => simp only [box, D.V_ask]; exact E_congr _ fun y => by cases y.1 <;> simp only [D.V_fail, D.V_ret]; exact hΦ _ _ _ _ h
    | dec p ct =>
      simp only [box, D.V_ask]
      exact E_congr _ fun y => by cases y.1 <;> simp only [D.V_fail, BSt.give, D.V_ret, h.vals]; exact hΦ _ _ _ _ ⟨h.τ, h.ro, rfl, h.hedges, h.cnt⟩
    | hedge p =>
      simp only [box, D.V_coin, BSt.give, D.V_ret, h.vals]
      cases e : look s.hedges p with
      | some y => rw [E_lazy_some e, E_lazy_some (h.hedges p ▸ e)]; exact hΦ _ _ _ _ ⟨h.τ, h.ro, rfl, h.hedges, h.cnt⟩
      | none =>
        rw [E_lazy_none e, E_lazy_none (h.hedges p ▸ e)]
        exact E_congr _ fun y => hΦ _ _ _ _ ⟨h.τ, h.ro, rfl, fun p' => by
          show look (_ :: s.hedges) p' = look (_ :: s'.hedges) p'
          rw [D.look_cons, D.look_cons, h.hedges], h.cnt⟩
    | _ => exact c'.elim
  cases q with
  | encTo cv tk i j e => exact enc s s' h cv tk i j e k
  | enc cv tk i j p =>
    simp only [boxP, EG]
    refine E_congr _ fun y => ?_
    cases y.1 <;> simp only [EG_fail]
    rw [hv, h.ro, h.cnt]
    split
    · exact enc s s' h ..
    · split
      · simp only [EG_fail]
      · exact enc { s with cnt := upd s'.cnt p (s'.cnt p + 1) } { s' with cnt := upd s'.cnt p (s'.cnt p + 1) }
          ⟨h.τ, h.ro, h.vals, h.hedges, rfl⟩ ..
  | _ => first | exact absurd trivial c | exact absurd trivial c'

abbrev putR (s : BSt K) (t : Tab K) : BSt K := { s with ro := t }
abbrev putJ (s : ISt K) (t : Tab K) : ISt K := { s with ro := t }
theorem TV_same (cd : Codec) (cm : Nat) (T : QP R (BQ K) (BA K) Bool) (h : BH K) {s s' : BSt K} (z : D.Same s s') (k : S2.KS K) (v : R.V) :
    TV cd (boxP cd cm) (·.ro) putR st ok γ T h s k v = TV cd (boxP cd cm) (·.ro) putR st ok γ T h s' k v := by
  induction T generalizing h s s' k v with
  | ret b => rfl
  | coin d f ih => exact E_congr _ fun b => ih b h z k v
  | meas I f ih => exact lsum_congr fun o _ => ih o h z k _
  | ask q f ih =>
    simp only [TV]; split
    · exact step_same cd cm z q k (Φ := fun y => TV cd (boxP cd cm) (·.ro) putR st ok γ (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2 v)
        fun a u u' k w => ih a _ w k v
    · rfl
  | qry u T ih =>
    have e : Q.over (u ++ s.ro) γ = Q.over (u ++ s'.ro) γ := by
      rw [over_append, over_append]; congr 1; funext x; unfold Q.over; rw [z.ro]
    simp only [TV]; rw [e]; exact ih h z k _

theorem fullB : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩
theorem hid1 {zs : List (Call K)} (hn : zs.Nodup) {e : Rat} (he : 0 < e) (Ψ : Fam R) {x : Call K} (t : Tab K)
    (C : (Call K → Big) → Big → Tab K → R.V → Rat) (nn : ∀ γ b t v, 0 ≤ C γ b t v)
    (near : ∀ γ b t v w, C γ b t v ≤ (1 + e) * C γ b t w + (1 + e⁻¹) * R.nrm (fun b => v b - w b))
    (ins : ∀ γ y b t v, look t x ≠ none → C (setAt γ x y) b t v = C γ b t v) :
    (tabs (univ Big) R.y0 zs).E (fun γ => EP γ (· ∈ zs) (fun b t' => C γ b t' (Ψ γ)) (.ask x .ret) t) ≤
      (1 + e) * (lazy (univ Big) t x).E (fun z => (tabs (univ Big) R.y0 zs).E fun γ => C γ z.1 z.2 (Ψ γ)) +
        (1 + e⁻¹) * (if x ∈ zs then Dx (univ Big) zs x Ψ else 0) := by
  have e1 : (0 : Rat) ≤ 1 + e := Rat.add_nonneg zero_le_one' (Rat.le_of_lt he)
  have e2 : (0 : Rat) ≤ 1 + e⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he))
  have L0 : 0 ≤ (lazy (univ Big) t x).E (fun z => (tabs (univ Big) R.y0 zs).E fun γ => C γ z.1 z.2 (Ψ γ)) :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => nn ..
  simp only [EP]
  by_cases hz : x ∈ zs
  · simp only [hz, not_true, if_false, if_true]
    have d0 := Rat.mul_nonneg e2 (Dx_nonneg (uY := univ Big) (zs := zs) x Ψ)
    cases c : look t x with
    | some b =>
      rw [E_lazy_some c] at L0 ⊢
      have := Rat.mul_nonneg (Rat.le_of_lt he) L0
      simp only at this L0 ⊢
      grind
    | none =>
      rw [E_lazy_none c, tabs_resample fullB R.y0 hn hz, E_comm (unif (univ Big))]
      unfold Dx
      rw [← E_mul_left, ← E_mul_left, ← E_add]
      refine E_mono _ fun γ => ?_
      rw [← E_mul_left, ← E_mul_left, ← E_add]
      refine E_mono _ fun y => ?_
      simp only [setAt_self]
      rw [ins γ y y _ _ (by rw [D.look_cons, if_pos rfl]; exact Option.some_ne_none _), Reg.nrm_sub_comm]
      exact near ..
  · simp only [hz, not_false_eq_true, if_true, if_false, E_zero, Rat.mul_zero, Rat.add_zero]
    exact Rat.mul_nonneg e1 L0

end E2E.S2.Dr
