import Sylvanite.Witness.MoreGames
import Sylvanite.Witness.ClientWins
/-!
Under a fixed hash function the attacks of Witness/MoreGames.lean win with probability at least `1 / |Γ|` times that of
complete sessions in which `distinct` holds.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal

namespace Sylvanite.Final.Scheme
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {S : Scheme Q R Leak} {H : ∀ q, R q}
  {mk : Comp Q R (Option (K × Bytes))} {t : Bytes} {Γ : Type} [Fintype Γ] [Nonempty Γ]

theorem oneExp_ge {xs ok judge} {rep : K → Bytes → Γ → Comp Q R Bytes}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support → true ∈ ((ok k).eval H).support →
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        ∃ y, o.1.2 = some y ∧ (judge k y).eval H = PMF.pure true) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (S.completes mk t [xs] ok).eval H true
      ≤ (S.oneExp mk t xs (guessing rep) judge).eval H true := by
  simp only [completes, oneExp, eval_bind]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [List.map, every, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine bind_le ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩ hb
  · simp
  simp only [pure_def, eval_pure, PMF.pure_bind, Option.isSome_some, Bool.and_self, if_true, guessing, eval_bind, eval_coin, PMF.bind_bind]
  refine le_of_true fun ho => ?_
  obtain ⟨g, hg⟩ := h _ _ _ _ _ _ hk hb ho
  refine guess_le g (le_bind_of fun r hr => ?_)
  refine (bind_congr_support _ fun o ho => ?_).trans (PMF.bind_const ..)
  obtain ⟨y, e, j⟩ := hg r hr o ho
  simp [e, j]

theorem oneExp_false {xs judge} {rep : K → Bytes → Comp Q R Bytes}
    (h : ∀ k pk ck l req st y, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support →
      ∀ r ∈ ((rep k req).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        o.1.2 = some y → true ∉ ((judge k y).eval H).support) :
    true ∉ ((S.oneExp mk t xs rep judge).eval H).support := by
  simp only [oneExp, eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro ⟨l, _ | ⟨req, st⟩⟩ hb
  · simp
  simp only [eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro r hr ⟨⟨a, _ | y⟩, s⟩ ho
  · simp
  · exact h _ _ _ _ _ _ y hk hb r hr _ ho rfl

theorem mem_pick {a b p} (h : p ∈ (pick a [b]).support) : p.1 = a ∨ p.1 = b := by
  simp only [pick, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨i, -, _, -, rfl⟩ := h
  fin_cases i <;> simp

theorem unlinkExp_ge {D : PMF Bytes} {n i} (hi : i < n) {ok : List Bytes → List Bytes → K → Comp Q R Bool}
    {rep : K → Bytes → Γ → Comp Q R Bytes} {rep' judge}
    (h : ∀ xs ∈ (draws D n).support, ∀ xs' ∈ (draws D n).support, ∀ k pk ck l req st l' req' st',
      some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support →
      (l', some (req', st')) ∈ ((S.blind ck t xs').eval H).support → true ∈ ((ok xs xs' k).eval H).support →
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ r' ∈ ((rep' k req').eval H).support,
        ∀ o ∈ ((S.finalize st r).eval H).support, ∀ o' ∈ ((S.finalize st' r').eval H).support,
        ∃ y y', o.1.2 = some y ∧ o'.1.2 = some y' ∧
          (judge k (xs.getD i [], y.getD i [])).eval H = PMF.pure false ∧
          (judge k (xs'.getD i [], y'.getD i [])).eval H = PMF.pure true) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (coin (draws D n) >>= fun xs => coin (draws D n) >>= fun xs' =>
        S.completes mk t [xs, xs'] (ok xs xs')).eval H true
      ≤ (S.unlinkExp mk t D n i (guessing rep) rep' judge).eval H true := by
  simp only [completes, unlinkExp, eval_bind, eval_coin]
  simp only [PMF.bind_comm (draws D n) ((S.loaded mk).eval H)]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [List.map, every, eval_bind, eval_coin, eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine bind_le fun xs hxs => ?_
  rw [PMF.bind_comm]
  refine bind_le ?_
  rintro ⟨l, o⟩ hb
  refine bind_le fun xs' hxs' => bind_le ?_
  rintro ⟨l', o'⟩ hb'
  rcases o with _ | ⟨req, st⟩
  · simp
  rcases o' with _ | ⟨req', st'⟩
  · simp
  simp only [pure_def, eval_pure, PMF.pure_bind, Option.isSome_some, Bool.and_self, if_true, guessing, eval_bind, eval_coin, PMF.bind_bind]
  refine le_of_true fun ho => ?_
  obtain ⟨g, hg⟩ := h _ hxs _ hxs' _ _ _ _ _ _ _ _ _ hk hb hb' ho
  refine guess_le g (le_bind_of fun r hr => ?_)
  refine (bind_congr_support _ fun r' hr' => ?_).trans (PMF.bind_const ..)
  refine (bind_congr_support _ fun o ho => ?_).trans (PMF.bind_const ..)
  refine (bind_congr_support _ fun o' ho' => ?_).trans (PMF.bind_const ..)
  obtain ⟨y, y', e, e', j, j'⟩ := hg r hr r' hr' o ho o' ho'
  simp only [e, e', eval_bind, eval_coin]
  refine (bind_congr_support _ fun p hp => ?_).trans (PMF.bind_const ..)
  have e0 : i / n = 0 := Nat.div_eq_of_lt hi
  have e1 : (n + i) / n = 1 := by rw [Nat.add_div_left _ (by omega), e0]
  have m0 : i % n = i := Nat.mod_eq_of_lt hi
  have m1 : (n + i) % n = i := by rw [Nat.add_mod_left, m0]
  rcases mem_pick hp with a | a
  · simp only [a, Issued.token, e0, m0, eval_map]
    erw [j]; simp [PMF.pure_map]
  · simp only [a, Issued.token, e1, m1, eval_map]
    erw [j']; simp [PMF.pure_map]

end Sylvanite.Final.Scheme

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme
open _root_.Sylvanite.Comp hiding pure
open Function (partialInv)
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {Q : Type} {R : Q → Type} {Leak : Type}
  {T : ∀ q, Z.R q}

/-- The output at `x` when the symbol is multiplied by `u`. -/
noncomputable def outAt (H : ∀ q, S.R q) (tag : S.H.Tag) (sk : S.ServerKey) (x : S.H.Input) (u : S.P.F) :
    S.H.Out :=
  H (.inl (.h2 sk.kid tag x (u * S.P.chi (S.P.tagKey sk.coins.k
    ((S.H.toH (H (.inl (.ht sk.kid tag)))).getD 0) + S.H.toX (H (.inl (.h1 sk.kid tag x)))))))

theorem outAt_eq {H : ∀ q, S.R q} {tag sk inp h x} (hh : S.H.toH (H (.inl (.ht sk.kid tag))) = some h)
    (hx : x = S.H.toX (H (.inl (.h1 sk.kid tag inp)))) (u) : outAt H tag sk inp u =
      H (.inl (.h2 sk.kid tag inp (u * S.P.chi (S.P.tagKey sk.coins.k h + x)))) :=
  congrArg (fun F => (H (.inl (.h2 sk.kid tag inp F)) : S.H.Out)) (by rw [hh, hx]; rfl)

theorem outAt_ne {H : ∀ q, S.R q} {tag xs δ i sk} (e : true ∈ ((distinct tag xs δ i sk).eval H).support) :
    outAt H tag sk (xs i) (δ i) ≠ outAt H tag sk (xs i) 1 := by
  have hf : (forFin fun j => S.H.toX <$> hash (.h1 sk.kid tag (xs j))).eval H =
      PMF.pure fun j => S.H.toX (H (.inl (.h1 sk.kid tag (xs j)))) :=
    eval_forFin fun j => by simp [PMF.pure_map]
  simp only [distinct, eval_bind, eval_hash, PMF.pure_bind] at e
  rcases hh : S.H.toH (H (.inl (.ht sk.kid tag))) with _ | h <;> rw [hh] at e
  · simp at e
  simp only [eval_bind, hf, eval_hash, PMF.pure_bind, pure_def, eval_pure, PMF.mem_support_pure_iff,
    true_eq_decide_iff] at e
  rw [outAt_eq hh rfl, outAt_eq hh rfl, one_mul]; exact e.2

open Classical in
/-- `y` is the output at `xs i`, and would not be had it been shifted. -/
noncomputable def rightAt (eo : S.H.Out → Final.Bytes) (tag : S.H.Tag) (xs : S.Inputs)
    (δ : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain) (sk : S.ServerKey) (y : Option Final.Bytes) : S.M Bool := do
  let b ← distinct tag xs δ i sk
  let o ← S.direct sk tag (xs i)
  pure (b && decide (y = o.map eo))

variable (W) in
open Classical in
/-- The token passes the server's check. -/
noncomputable def redeems (eo : S.H.Out → Final.Bytes) (tag : S.H.Tag) (sk : S.ServerKey) (k : Token) :
    S.M Bool :=
  match partialInv W.input k.1 with
  | some x => (fun o => decide (o.map eo = some k.2)) <$> S.direct sk tag x
  | none => pure false

variable (W) in
/-- `distinct` on two lists of encoded inputs. -/
noncomputable def distinct₂ (tag : S.H.Tag) (δ : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain)
    (xs xs' : List Final.Bytes) (sk : S.ServerKey) : S.M Bool :=
  match partialInv W.inputs xs, partialInv W.inputs xs' with
  | some x, some x' => every [distinct tag x' δ i sk, distinct tag x δ i sk]
  | _, _ => pure false

theorem both_distinct {H : ∀ q, S.R q} {tag x₀ x₁ δ i sk}
    (h : true ∈ ((every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk]).eval H).support) :
    (distinct tag x₀ δ i sk).eval H = PMF.pure true ∧ (distinct tag x₁ δ i sk).eval H = PMF.pure true := by
  obtain ⟨b₀, e₀⟩ := val_distinct H tag x₀ δ i sk
  obtain ⟨b₁, e₁⟩ := val_distinct H tag x₁ δ i sk
  simp [every, eval_of_val e₀, eval_of_val e₁] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨eval_of_val e₀, eval_of_val e₁⟩

theorem draws_inputs {D : PMF Final.Bytes} (hD : D.support ⊆ Set.range W.input) {xs}
    (h : xs ∈ (draws D S.P.nMain).support) : ∃ x, xs = W.inputs x := by
  have : ∀ n xs, xs ∈ (draws D n).support → xs.length = n ∧ ∀ x ∈ xs, x ∈ Set.range W.input := by
    intro n
    induction n with
    | zero => intro xs h; simp [draws] at h; simp [h]
    | succ n ih =>
      intro xs h
      simp only [draws, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨x, hx, l, hl, rfl⟩ := h
      exact ⟨by simp [(ih l hl).1], List.forall_mem_cons.2 ⟨hD hx, (ih l hl).2⟩⟩
  obtain ⟨e, m⟩ := this _ _ h
  refine ⟨fun j => (m (xs[j.val]'(j.2.trans_eq e.symm)) (List.getElem_mem (j.2.trans_eq e.symm))).choose, List.ext_getElem (by simp [Codec.inputs, e]) ?_⟩
  intro j a b
  simp only [Codec.inputs, List.getElem_ofFn]
  exact (m xs[j] (List.getElem_mem a)).choose_spec.symm

theorem mem_of_pure {α} {p : PMF α} {a} (h : p = PMF.pure a) : a ∈ p.support := by simp [h]

variable {C : Scheme Q R Leak} {H : ∀ q, R q} {eo : S.H.Out → Final.Bytes} {D fin}
  {g : ∀ q, Comp Q R (Z.R q)} (hg : ∀ q, (g q).eval H = PMF.pure (T q))
  (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
  (hreq : Function.Injective W.req) (heo : Function.Injective eo)
  (L : Runs Z W C H T eo S.checkKey D fin)
  {gen : Z.M (Option S.ServerKey)} (hgen : ∀ sk, some sk ∈ (gen.eval T).support → Made T id sk)
  {tag : S.H.Tag} {δ : Fin S.P.nMain → S.P.F} {i : Fin S.P.nMain}
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin S.P.nGrp → S.P.F}
include hg hZ hN hB hreq L hgen

section
variable {sk pk ck l req s xs δ' i'}
  (hk : some (sk, pk, ck) ∈ ((C.loaded ((publish Z W gen).subst g)).eval H).support)
  (hb : (l, some (req, s)) ∈ ((C.blind ck (W.tag tag) (W.inputs xs)).eval H).support)
  (hd : true ∈ ((distinct tag xs δ' i' sk).eval (induced T)).support)
include hk hb hd

theorem live_session : ∃ r h x t γ, req = W.req r ∧
      S.H.toH (induced T (.inl (.ht sk.kid tag))) = some h ∧
      (∀ i, x i = S.H.toX (induced T (.inl (.h1 sk.kid tag (xs i))))) ∧
      (∀ i, x i ≠ 0 ∧ S.P.tagKey sk.coins.k h + x i ≠ 0) ∧ (∀ j, γ j ≠ 0) ∧
      decrypt sk.coins.S r.ct = slotVals (S.P.tagKey sk.coins.k h) x (Z.sel t) γ ∧
      L.Holds s ⟨sk.kid, tag, xs, r.ct, Z.sel t, S.blindOf (S.slotX x (Z.sel t)) γ⟩ := by
  obtain ⟨h1, l', h2⟩ := mem_loaded hk
  rw [eval_subst_of _ _ _ hg] at h1
  obtain ⟨h3, rfl⟩ := mem_publish h1
  have m := hgen _ h3
  obtain ⟨rnd, -, r, st, e, rfl, hs⟩ := L.blind _ _ _ _ _ _ hb
  rw [m.checkKey (L.validate _ _ _ _ h2), m.full] at e
  obtain ⟨t, ht⟩ := sel_mem e
  obtain ⟨h, x, sel, γ, a, b, c, d, rfl⟩ := request_facts hZ hN hB m.K2 e
  obtain rfl : sel = Z.sel t := ht
  exact ⟨r, h, x, t, γ, rfl, a, fun i => (b i).1, (of_distinct hd a b).1, c, d, hs⟩

/-- Some bet makes the client accept the shift by `δ`. -/
theorem cheat_accepted {fits} (ha : Accepts fin δ fits) (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g)) :
    ∃ b, ∀ r ∈ (((cheat Z W tag δ (pat b) sk req).subst g).eval H).support,
      ∀ o ∈ ((C.finalize s r).eval H).support,
        o.1.2 = some (List.ofFn fun j => eo (outAt (induced T) tag sk (xs j) (δ j))) := by
  obtain ⟨r, h, x, t, γ, rfl, hh, hx, hz, hγ, e, hs⟩ := live_session hg hZ hN hB hreq L hgen hk hb hd
  obtain ⟨b, hb⟩ := hpat t
  obtain ⟨o, e1, e2⟩ := ha sk.kid tag xs r.ct (Z.sel t) _ _ x γ hb hz hγ (induced T)
  refine ⟨b, fun resp hr res hres => ?_⟩
  obtain rfl := mem_cheat hg hreq (by rw [e]; exact e1) hr
  simp only [L.finalize _ _ _ _ hs e2 _ hres, outAt_eq hh (hx _), Option.map_some]

/-- Whatever the bet, accepted outputs are the shifted ones. -/
theorem cheat_outs (hu : Unblinds fin) {p r o y}
    (hr : r ∈ (((cheat Z W tag δ p sk req).subst g).eval H).support)
    (ho : o ∈ ((C.finalize s r).eval H).support) (hy : o.1.2 = some y) :
    y = List.ofFn fun j => eo (outAt (induced T) tag sk (xs j) (δ j)) := by
  obtain ⟨r, h, x, t, γ, rfl, hh, hx, hz, hγ, e, hs⟩ := live_session hg hZ hN hB hreq L hgen hk hb hd
  obtain ⟨hc, e'⟩ := val_shifted (induced T) sk.kid tag r.ct (decrypt sk.coins.S r.ct) δ p
  obtain rfl := mem_cheat hg hreq e' hr
  obtain ⟨o, e1, e2⟩ := hu _ _ (induced T)
  obtain ⟨out, rfl, rfl⟩ := Option.map_eq_some_iff.1 ((L.finalize _ _ _ _ hs e1 _ ho).symm.trans hy)
  rw [e2 out rfl, e, unblind_shifted hz hγ]
  simp only [outAt_eq hh (hx _)]

theorem direct_outAt (j) : (S.direct sk tag (xs j)).eval (induced T) =
    PMF.pure (some (outAt (induced T) tag sk (xs j) 1)) := by
  obtain ⟨r, h, x, t, γ, -, hh, hx, hz, -⟩ := live_session hg hZ hN hB hreq L hgen hk hb hd
  rw [eval_of_val (val_direct hh (hx j) (hz j)), outAt_eq hh (hx j), one_mul]
end

variable {fits} (ha : Accepts fin δ fits) (h1 : Accepts fin 1 fun _ p => p = 1) (hu : Unblinds fin)
  (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g))
include heo ha hpat

include h1 in
/-- **Uniqueness is lost**: one session is shifted and the other is not. -/
theorem uniq_won (xs : S.Inputs) :
    let mk := (publish Z W gen).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs xs, W.inputs xs]
        fun sk => (Z.lift (every [distinct tag xs δ i sk, distinct tag xs δ i sk])).subst g).eval H true
      ≤ (C.pairExp mk (W.tag tag) (W.inputs xs) (W.inputs xs)
        (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)
        (fun sk req => (cheat Z W tag 1 1 sk req).subst g) (twoValues (W.inputs xs)) true).eval H true := by
  intro mk
  refine pairExp_ge fun sk pk ck l req s l' req' s' hk hb hb' ho => ?_
  rw [eval_subst_of _ _ _ hg, eval_lift] at ho
  have hd := mem_of_pure (both_distinct ho).1
  obtain ⟨b, e⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb hd ha hpat
  obtain ⟨_, e'⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb' hd h1 (Γ := Unit) (pat := fun _ => 1)
    fun _ => ⟨(), rfl⟩
  refine ⟨b, fun r hr r' hr' o ho o' ho' => ⟨_, _, e r hr o ho, e' r' hr' o' ho', ?_⟩⟩
  refine congrArg PMF.pure (@decide_eq_true _ (_) ⟨W.input (xs i), _, _, ?_, ?_, heo.ne (outAt_ne hd)⟩)
  all_goals exact List.mem_iff_getElem.2 ⟨i, by simp [Codec.inputs], by simp [Codec.inputs]⟩

omit ha hpat in
include hu in
theorem not_rightAt {sk pk ck l req s xs r o y}
    (hk : some (sk, pk, ck) ∈ ((C.loaded ((publish Z W gen).subst g)).eval H).support)
    (hb : (l, some (req, s)) ∈ ((C.blind ck (W.tag tag) (W.inputs xs)).eval H).support)
    (hr : r ∈ ((guessing (fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g) sk req).eval H).support)
    (ho : o ∈ ((C.finalize s r).eval H).support) (hy : o.1.2 = some y) :
    true ∉ (((Z.lift (rightAt eo tag xs δ i sk y[i.val]?)).subst g).eval H).support := fun hj => by
  simp only [guessing, eval_bind, eval_coin, PMF.mem_support_bind_iff] at hr
  obtain ⟨b, -, hr⟩ := hr
  rw [eval_subst_of _ _ _ hg, eval_lift] at hj
  simp only [rightAt, eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff,
    Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨_, hd, o', ho', rfl, hj⟩ := hj
  rw [direct_outAt hg hZ hN hB hreq L hgen hk hb hd, PMF.mem_support_pure_iff] at ho'
  subst ho'
  rw [cheat_outs hg hZ hN hB hreq L hgen hk hb hd hu hr ho hy] at hj
  simp [heo.eq_iff, outAt_ne hd] at hj

include h1 hu in
/-- **The batch game is won** with two sessions whose inputs are swapped. -/
theorem swap_won (x₀ x₁ : S.Inputs) :
    let mk := (publish Z W gen).subst g
    let G := C.pairExp mk (W.tag tag) (W.inputs x₀) (W.inputs x₁)
      (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)
      (fun sk req => (cheat Z W tag 1 1 sk req).subst g)
      fun sk y => (Z.lift (rightAt eo tag x₀ δ i sk y.1[i.val]?)).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs x₁, W.inputs x₀]
        fun sk => (Z.lift (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst g).eval H true
      ≤ (G true).eval H true ∧ true ∉ ((G false).eval H).support := by
  intro mk G
  refine ⟨pairExp_ge fun sk pk ck l req s l' req' s' hk hb hb' ho => ?_,
    pairExp_false fun sk pk ck l req s y y' hk hb r hr o ho hy =>
      not_rightAt hg hZ hN hB hreq heo L hgen hu hk hb hr ho hy⟩
  rw [eval_subst_of _ _ _ hg, eval_lift] at ho
  obtain ⟨d₀, d₁⟩ := both_distinct ho
  obtain ⟨b, e⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb (mem_of_pure d₁) ha hpat
  obtain ⟨_, e'⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb' (mem_of_pure d₀) h1 (Γ := Unit)
    (pat := fun _ => 1) fun _ => ⟨(), rfl⟩
  refine ⟨b, fun r hr r' hr' o ho o' ho' => ⟨_, _, e r hr o ho, e' r' hr' o' ho', ?_⟩⟩
  rw [eval_subst_of _ _ _ hg, eval_lift]
  simp [rightAt, d₀, direct_outAt hg hZ hN hB hreq L hgen hk hb' (mem_of_pure d₀)]

include hu in
/-- **The batch game is won** with one session: an input moves to a position that is not shifted. -/
theorem moved_won {x₀ x₁ : S.Inputs} {j} (hx : x₁ j = x₀ i) (hj : δ j = 1) :
    let mk := (publish Z W gen).subst g
    let G := fun (xs : S.Inputs) (u : Fin S.P.nMain) => C.oneExp mk (W.tag tag) (W.inputs xs)
      (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)
      fun sk y => (Z.lift (rightAt eo tag x₀ δ i sk y[u.val]?)).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs x₁]
        fun sk => (Z.lift (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst g).eval H true
      ≤ (G x₁ j).eval H true ∧ true ∉ ((G x₀ i).eval H).support := by
  intro mk G
  refine ⟨oneExp_ge fun sk pk ck l req s hk hb ho => ?_,
    oneExp_false fun sk pk ck l req s y hk hb r hr o ho hy =>
      not_rightAt hg hZ hN hB hreq heo L hgen hu hk hb hr ho hy⟩
  rw [eval_subst_of _ _ _ hg, eval_lift] at ho
  obtain ⟨d₀, d₁⟩ := both_distinct ho
  obtain ⟨b, e⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb (mem_of_pure d₁) ha hpat
  refine ⟨b, fun r hr o ho => ⟨_, e r hr o ho, ?_⟩⟩
  rw [eval_subst_of _ _ _ hg, eval_lift]
  simp [rightAt, d₀, ← hx, hj, direct_outAt hg hZ hN hB hreq L hgen hk hb (mem_of_pure d₁)]

include h1 in
/-- **UNLINK is won**: the token of the shifted session fails the server's check. -/
theorem unlink_won (hin : Function.Injective W.input) {D : PMF Final.Bytes}
    (hD : D.support ⊆ Set.range W.input) :
    let mk := (publish Z W gen).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (coin (draws D S.P.nMain) >>= fun xs => coin (draws D S.P.nMain) >>= fun xs' =>
        C.completes mk (W.tag tag) [xs, xs']
          fun sk => (Z.lift (distinct₂ W tag δ i xs xs' sk)).subst g).eval H true
      ≤ (C.unlinkExp mk (W.tag tag) D S.P.nMain i
        (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)
        (fun sk req => (cheat Z W tag 1 1 sk req).subst g)
        fun sk k => (Z.lift (redeems W eo tag sk k)).subst g).eval H true := by
  intro mk
  have hi : Function.Injective W.inputs := fun _ _ e =>
    funext fun i => hin (congrFun (List.ofFn_injective e) i)
  refine unlinkExp_ge i.2 fun xs hxs xs' hxs' sk pk ck l req s l' req' s' hk hb hb' ho => ?_
  obtain ⟨x, rfl⟩ := draws_inputs hD hxs
  obtain ⟨x', rfl⟩ := draws_inputs hD hxs'
  rw [eval_subst_of _ _ _ hg, eval_lift, distinct₂, Function.partialInv_left hi,
    Function.partialInv_left hi] at ho
  obtain ⟨d', d⟩ := both_distinct ho
  obtain ⟨b, e⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb (mem_of_pure d) ha hpat
  obtain ⟨_, e'⟩ := cheat_accepted hg hZ hN hB hreq L hgen hk hb' (mem_of_pure d') h1 (Γ := Unit)
    (pat := fun _ => 1) fun _ => ⟨(), rfl⟩
  refine ⟨b, fun r hr r' hr' o ho o' ho' => ⟨_, _, e r hr o ho, e' r' hr' o' ho', ?_, ?_⟩⟩
  · rw [eval_subst_of _ _ _ hg, eval_lift]
    simp [redeems, Codec.inputs, Function.partialInv_left hin, PMF.pure_map, heo.eq_iff,
      direct_outAt hg hZ hN hB hreq L hgen hk hb (mem_of_pure d), (outAt_ne (mem_of_pure d)).symm]
  · rw [eval_subst_of _ _ _ hg, eval_lift]
    simp [redeems, Codec.inputs, Function.partialInv_left hin, PMF.pure_map,
      direct_outAt hg hZ hN hB hreq L hgen hk hb' (mem_of_pure d')]

end Sylvanite.Witness
