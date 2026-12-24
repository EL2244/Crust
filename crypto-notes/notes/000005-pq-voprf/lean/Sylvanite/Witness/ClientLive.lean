import Sylvanite.Witness.ClientRates
import Sylvanite.Witness.ClientFinal
import Sylvanite.Proof.Math.Live.EndFinal
/-! Bounds on the failure of the reference experiments of the client witnesses in the random-oracle model. -/
open ENNReal
namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge Privacy
open _root_.Sylvanite.Comp hiding pure bind
open Function (partialInv)
set_option maxRecDepth 4000

section typed
variable {S : Suite} {Z : Seeding S} {T : ∀ q, Z.R q} {X : Type}

/-- The chance of `false` under `T`. -/
noncomputable abbrev failsAt (T : ∀ q, Z.R q) (c : Z.M Bool) : ℝ≥0∞ := Pr (c.eval T) (· = false)

theorem fails_mono {c c' : Z.M Bool} (h : ∀ T, failsAt T c ≤ failsAt T c') : fails c ≤ fails c' :=
  ro_le_of_eval _ fun T _ => h T

theorem fails_add {c c' c'' : Z.M Bool} (h : ∀ T, failsAt T c ≤ failsAt T c' + failsAt T c'') :
    fails c ≤ fails c' + fails c'' :=
  add_zero (fails c' + fails c'') ▸ out_le_add (unif Z.R) (L := []) (ε := 0) fun T _ => (h T).trans le_self_add

theorem failsAt_bind {c : Z.M X} {f : X → Z.M Bool} {l : List (X → Z.M Bool)}
    (h : ∀ x ∈ (c.eval T).support, failsAt T (f x) ≤ (l.map fun g => failsAt T (g x)).sum) :
    failsAt T (c >>= f) ≤ (l.map fun g => failsAt T (c >>= g)).sum := by
  simp only [failsAt, eval_bind, pr_bind_ex]
  refine (ex_mono _ h).trans_eq ?_
  clear h
  induction l with
  | nil => simpa using ex_const _ 0
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ex_add, ih]

theorem le_typed {c : Z.M X} {f : X → Z.M Bool} {l : List (X → Z.M Bool)}
    (h : ∀ T x, failsAt T (f x) ≤ (l.map fun g => failsAt T (g x)).sum) :
    fails (c >>= f) ≤ (l.map fun g => fails (c >>= g)).sum := by
  refine (Model.Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin l.length)) (a := fun _ => 1) (ε := 0)
    (c := Model.hon (c >>= f)) (d := fun i => Model.hon (c >>= l[i.val])) (F := fun _ => (· = false))
    (E := (· = false)) fun T _ τ e u => ?_).trans_eq' (by rw [rom_hon]; rfl) |>.trans_eq ?_
  · simp only [Model.at_run_hon, one_mul, add_zero]
    exact (failsAt_bind fun x _ => h T x).trans_eq (Fin.sum_univ_fun_getElem l fun g => failsAt T (c >>= g)).symm
  · simp only [rom_hon, one_mul, add_zero]
    exact Fin.sum_univ_fun_getElem l fun g => fails (c >>= g)

theorem cost_of_map {Q α β : Type} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α} {f : α → β} {n}
    (h : (f <$> c).Cost w n) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure _ _
  | query q k ih => exact .query' (fun r => ih r (h.of_query.2 r)) (by have := h.of_query.1; omega)
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)

theorem failsAt_then (a b : Z.M Bool) :
    failsAt T (a >>= fun x => if x then b else pure false) ≤ failsAt T a + failsAt T b := by
  rw [failsAt, eval_bind]
  refine Pr_bind_le_add _ _ _ (· = false) le_rfl fun x hx => ?_
  obtain rfl : x = true := by simpa using hx
  exact le_rfl

theorem failsAt_every (l : List (Z.M Bool)) : failsAt T (every l) ≤ (l.map (failsAt T)).sum := by
  induction l with
  | nil => exact (pr_eq_zero (by simp [every])).le.trans zero_le
  | cons c l ih =>
    rw [every, failsAt, eval_bind]
    refine Pr_bind_le_add _ _ _ (· = false) le_rfl fun x hx => le_trans (le_of_eq ?_) ih
    obtain rfl : x = true := by simpa using hx
    simp

theorem lift_every (l : List (S.M Bool)) : Z.lift (every l) = every (l.map Z.lift) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [every, List.map_cons, ← ih, Seeding.lift, subst_bind]; rfl

theorem failsAt_false {c : Z.M Bool} (h : ∀ b ∈ (c.eval T).support, b = false) : failsAt T c = 1 :=
  le_antisymm (Pr_le_one ..) ((Pr_true _).symm.le.trans (Pr_mono _ fun b hb _ => h b hb))

theorem dead {sk : S.ServerKey} {t xs j} (h : (S.direct sk t (xs j)).val (induced T) = some none) :
    failsAt T (Z.blindOnly sk t xs) = 1 := failsAt_false fun b hb => by
  simp only [blindOnly, verdict, directAll, eval_bind, Witness.eval_lift, eval_map, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hb
  obtain ⟨r, -, _, ⟨v, hv, rfl⟩, rfl⟩ := hb
  have : ∀ i, ∃ o, (S.direct sk t (xs i)).val (induced T) = some o := fun i => by
    simp only [Suite.direct, prf, val_bind, val_hash, Option.bind_some]
    split
    · simp only [val_bind, val_hash, Option.bind_some]; split_ifs <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  choose u hu using this
  rw [eval_of_val (val_forFin hu), PMF.mem_support_pure_iff] at hv
  subst hv
  rw [if_neg fun e => by simpa [Option.some.inj ((hu j).symm.trans h)] using e j]; simp

def valX : ∀ q : Z.Q, Z.R q → Option S.P.F
  | .inl (.inl (.h1 ..)), r => some (S.H.toX r)
  | _, _ => none

def valO : ∀ q : Z.Q, Z.R q → Option S.H.Out
  | .inl (.inl (.h2 ..)), r => some r
  | _, _ => none

theorem clash_one {V} {val : ∀ q, Z.R q → Option V} {c : Z.M _} {q q' v} (hc : c.eval T = PMF.pure (some (q, q')))
    (h : q ≠ q') (a : val q (T q) = some v) (b : val q' (T q') = some v) : failsAt T (noClash val c) = 1 :=
  failsAt_false fun x hx => by simpa [noClash, hc, h, a, b] using hx

/-- The calls of H2 on the shifted and on the right value. -/
noncomputable def pairO (t : S.H.Tag) (x : S.H.Input) (u : S.P.F) (sk : S.ServerKey) :
    Z.M (Option (Z.Q × Z.Q)) := Z.lift do
  let h := (S.H.toH (← hash (.ht sk.kid t))).getD 0
  let F := S.P.chi (S.P.tagKey sk.coins.k h + (← point sk.kid t x))
  pure (some (.inl (.inl (.h2 sk.kid t x (u * F))), .inl (.inl (.h2 sk.kid t x F))))

theorem distinct_le {t xs} {δ : Fin S.P.nMain → S.P.F} {i} (hδ : δ i ≠ 1) (sk : S.ServerKey) :
    failsAt T (Z.lift (distinct t xs δ i sk)) ≤
      failsAt T (Z.blindOnly sk t xs) + failsAt T (noClash valO (pairO t (xs i) (δ i) sk)) := by
  classical
  cases hh : S.H.toH (induced T (.inl (.ht sk.kid t))) with
  | none => exact le_add_right ((Pr_le_one ..).trans (dead (j := i) (by simp [Suite.direct, prf, hh])).ge)
  | some h =>
  by_cases hz : ∃ j, S.P.tagKey sk.coins.k h + S.H.toX (induced T (.inl (.h1 sk.kid t (xs j)))) = 0
  · obtain ⟨j, hj⟩ := hz
    exact le_add_right ((Pr_le_one ..).trans (dead (j := j) (by simp [Suite.direct, prf, hh, hj])).ge)
  refine le_add_left ?_
  have hf : (forFin fun j => S.H.toX <$> hash (.h1 sk.kid t (xs j))).eval (induced T) =
      PMF.pure fun j => S.H.toX (induced T (.inl (.h1 sk.kid t (xs j)))) :=
    eval_forFin fun j => by simp [PMF.pure_map]
  have := not_exists.1 hz
  let F := S.P.chi (S.P.tagKey sk.coins.k h + S.H.toX (induced T (.inl (.h1 sk.kid t (xs i)))))
  by_cases e : (induced T (.inl (.h2 sk.kid t (xs i) (δ i * F))) : S.H.Out) = induced T (.inl (.h2 sk.kid t (xs i) F))
  · refine (Pr_le_one ..).trans (clash_one (q := .inl (.inl (.h2 sk.kid t (xs i) (δ i * F))))
      (q' := .inl (.inl (.h2 sk.kid t (xs i) F))) ?_ (by simp [F, hδ, this i]) (congrArg some e) rfl).ge
    simp only [pairO, eval_bind, Witness.eval_lift, eval_hash, PMF.pure_bind, hh, eval_point]; rfl
  · refine (pr_eq_zero ?_).le.trans zero_le
    simp only [distinct, eval_bind, Witness.eval_lift, eval_hash, PMF.pure_bind, hh, hf]
    simpa [this] using e

theorem apart_le {κ t x₀ x₁} (h : x₀ ≠ x₁) : failsAt T (Z.lift (apart κ t x₀ x₁)) ≤
    failsAt T (noClash valX (pure (some (.inl (.inl (.h1 κ t x₀)), .inl (.inl (.h1 κ t x₁)))))) := by
  by_cases e : S.H.toX (induced T (.inl (.h1 κ t x₀))) = S.H.toX (induced T (.inl (.h1 κ t x₁)))
  · exact (Pr_le_one ..).trans (clash_one rfl (by simp [h]) (congrArg some e) rfl).ge
  · refine (pr_eq_zero ?_).le.trans zero_le
    simp [eval_apart, e]

theorem noClash_elim {V} (val : ∀ q, Z.R q → Option V) (c : Z.M (Option X)) (p : X → Z.M (Option (Z.Q × Z.Q))) :
    (c >>= fun o => o.elim (pure true) fun x => noClash val (p x)) =
      noClash val (c >>= fun o => o.elim (pure none) p) := by
  simp only [noClash, bind_assoc]; congr 1; funext o; cases o <;> rfl

open Classical in
/-- Blind on `r` returns on `x₁`, and not the ciphertext that it makes on `x₀`. -/
noncomputable def differ (r : Z.Sd) (t : S.H.Tag) (x₀ x₁ : S.Inputs) (ck : S.ClientKey) : Z.M Bool := do
  let a ← Z.blind ck t x₀ r
  let b ← Z.blind ck t x₁ r
  pure (decide (b.isSome ∧ a.map (·.1.ct) ≠ b.map (·.1.ct)))

/-- The blind that the request on `x₁` would need to equal the one on `x₀`. -/
noncomputable def target (r : Z.Sd) (t : S.H.Tag) (x₀ x₁ : S.Inputs) (i : Fin S.P.nMain) (sk : S.ServerKey) :
    Z.M (Option (S.ClientKey × S.P.F)) := do
  let a ← Z.blind ⟨sk.kid, sk.full⟩ t x₀ r
  let h ← Z.lift (hash (.ht sk.kid t))
  let x ← Z.lift (point sk.kid t (x₁ i))
  pure (some (⟨sk.kid, sk.full⟩, a.elim 0 (decrypt sk.coins.S ·.1.ct (S.P.main i)) /
    (S.P.tagKey sk.coins.k ((S.H.toH h).getD 0) + x)))

variable (Z) in
/-- Bounds on the failure of each step, after at most `2 ^ 44` typed calls. -/
structure Alive (W : S.Codec) (e α δ : ℝ≥0∞) : Prop where
  honest : ∀ t xs, fails (keyed fun sk => Z.blindOnly sk t xs) ≤ e
  blind : ∀ {X} (c : Z.M (Option X)) (ck : X → _) t xs, c.QBound (2 ^ 44) →
    fails (c >>= fun o => o.elim (pure true) fun x => returns id (ck x) t xs) ≤ e
  fixed : ∀ (c : Z.M (Option _)) t xs r i, c.QBound (2 ^ 44) → c.Cost (wHedge xs) 0 →
    fails (c >>= fun o => o.elim (pure true) (misses r t xs i)) ≤ δ
  aim : ∀ κ t x, fails ((·.isSome) <$> aimed Z W κ t x) ≤ α
  clashX : ∀ c : Z.M _, c.QBound (2 ^ 44) → fails (noClash valX c) ≤ e
  clashO : ∀ c : Z.M _, c.QBound (2 ^ 44) → fails (noClash valO c) ≤ e
end typed

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  (F : Facts W Good) {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R}

theorem le_sum {c : Comp Final.Bytes (RB Final.Bytes Block) Bool} {l : List ((C.seeding N).M Bool)}
    (h : ∀ O, Pr (c.eval O) (· = false) ≤ (l.map (failsAt (β.typedFn O))).sum) :
    Pr ((Final.rom _ _).run (Model.hon c)) (· = false) ≤ (l.map fails).sum := by
  refine (Model.Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin l.length)) (a := fun _ => 1) (ε := 0)
    (d := fun i => Model.hon (l[i.val].subst β.read)) (F := fun _ => (· = false)) fun O _ τ e u => ?_).trans ?_
  · simp only [Model.at_run_hon, one_mul, add_zero, eval_subst_of _ _ _ (β.eval_read O)]
    exact (h O).trans_eq (Fin.sum_univ_fun_getElem ..).symm
  · simp only [rom_hon, one_mul, add_zero]
    refine le_of_eq ((Finset.sum_congr rfl fun i _ => ?_).trans (Fin.sum_univ_fun_getElem l fails))
    have := failure_eq β (liftR l[i.val])
    rw [liftR_lower, liftR_raise, Functor.map_map, failProb, ← Pr_map _ Prod.fst (· = false)] at this
    exact this.trans (by rw [id_map']; rfl)

include F in
/-- A union bound for `completes`, for keys that are accepted whenever they are made. -/
theorem completes_le {K : Type}
    {val : PubKey (C.suite N).H → (C.suite N).pk.Proof → (C.suite N).M (Option (C.suite N).ClientKey)} {fin ρ} {mk : (C.seeding N).M (Option (K × Final.Bytes))}
    (ck : K → (C.suite N).ClientKey)
    (hv : ∀ T k pk, some (k, pk) ∈ (mk.eval T).support → ∃ key, pk = W.pk key ∧ Final.cut pk = pk ∧
      (val key.1 key.2).eval (induced T) = PMF.pure (some (ck k)))
    (t) (xss : List (C.suite N).Inputs) (ok : K → (C.seeding N).M Bool) :
    Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W val fin ρ) Good β).completes (mk.subst β.read) (W.tag t)
        (xss.map W.inputs) fun k => (ok k).subst β.read))) (· = false)
      ≤ fails ((·.isSome) <$> mk) + fails (mk >>= fun o => o.elim (pure true) fun p => ok p.1) +
        (xss.map fun xs => fails (mk >>= fun o => o.elim (pure true) fun p => returns ρ (ck p.1) t xs)).sum := by
  let l : List (Option (K × Final.Bytes) → (C.seeding N).M Bool) := (fun o => pure o.isSome) ::
    (fun o => o.elim (pure true) fun p => ok p.1) ::
    xss.map fun xs o => o.elim (pure true) fun p => returns ρ (ck p.1) t xs
  refine (le_sum (β := β) (l := l.map (mk >>= ·)) fun O => ?_).trans_eq (by
    simp only [l, List.map_cons, List.sum_cons, List.map_map, add_assoc, Function.comp_def]; rfl)
  rw [List.map_map]
  refine le_trans (le_of_eq ?_) (failsAt_bind (f := fun o => o.elim (pure false) fun p =>
    every (xss.map (returns ρ (ck p.1) t)) >>= fun b => if b then ok p.1 else pure false) ?_)
  · have rd : ∀ {α} (c : (C.seeding N).M α), (c.subst β.read).eval (R := RB Final.Bytes Block) O =
        c.eval (β.typedFn O) := fun c => eval_subst_of _ _ _ (β.eval_read O) c
    simp only [failsAt, completes, loaded, eval_bind, rd, PMF.bind_bind]
    refine congrArg (Pr · _) (bind_congr_support _ ?_)
    rintro (_ | ⟨k, pk⟩) hk
    · simp
    obtain ⟨key, rfl, hc, e⟩ := hv _ _ _ hk
    have : ((scheme W (changed W val fin ρ) Good β).validate (W.pk key) none).eval O = PMF.pure (0, some (ck k)) := by
      change ((expect none <$> liftR ((changed W val fin ρ).validate (W.pk key))).subst β.lower).eval O = _
      simp only [subst_map, eval_map, eval_up, changed, hc, Function.partialInv_left F.pk, Witness.eval_lift, e,
        PMF.pure_map, expect]
      rfl
    simp only [eval_map, this, Option.elim_some, eval_bind]
    erw [PMF.pure_map, PMF.pure_bind]
    refine (eval_bind ..).trans (congrArg₂ PMF.bind ?_ ?_)
    · clear hk l
      induction xss with
      | nil => rfl
      | cons xs xss ih =>
        simp only [List.map_cons, every, eval_bind]
        refine congrArg₂ PMF.bind ?_ (funext fun _ => congrArg₂ PMF.bind ih rfl)
        change ((fun o : ℕ × Option (Final.Bytes × Option (C.suite N).ClientState) => o.2.isSome) <$>
          (Comp.coin (PMF.uniformOfFintype Digest) >>= fun rnd => Prod.map id (Option.map (Prod.map id some)) <$>
            (liftR ((C.seeding N).wBlind W (ck k) (W.tag t) (W.inputs xs) (ρ rnd)) :
              Comp (TQ C N) (TR C N) _)).subst β.lower).eval (R := RB Final.Bytes Block) O = _
        simp only [subst_bind, subst_coin, eval_bind, eval_coin, subst_map, eval_map, eval_up, wBlind,
          Function.partialInv_left F.ok.tag, Function.partialInv_left (inputs_inj F), returns, Seeding.blind,
          PMF.map_bind, PMF.map_comp]
        refine congrArg _ (funext fun r => congrArg₂ PMF.map (funext fun o => ?_) rfl)
        simp
    · funext b; cases b
      · rfl
      · exact rd _
  · rintro (_ | p) -
    · exact le_self_add
    simp only [l, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Option.elim_some]
    exact le_add_left ((failsAt_then ..).trans ((add_comm ..).trans_le
      (add_le_add le_rfl ((failsAt_every _).trans_eq (by rw [List.map_map]; rfl)))))

variable {e α δ : ℝ≥0∞} (hs : Small W β) (A : Alive (C.seeding N) W e α δ) (t : (C.suite N).H.Tag)
include F hs A

omit hs A in
theorem accepts_key {T sk} (k : KeyFacts (induced (Z := C.seeding N) T) sk) (pk') :
    Final.cut (W.pk (pk', sk.π)) = W.pk (pk', sk.π) := let ⟨_, h⟩ := k.proof; F.short _ _ _ _ _ _ _ h

omit F hs in
include t in
/-- A program that succeeds whenever KeyGen does. -/
theorem Alive.key {X} {k : Option (C.suite N).ServerKey → (C.seeding N).M (Option X)} (xs : (C.suite N).Inputs)
    (h : ∀ T sk, some sk ∈ ((fullKey _).eval T).support → none ∉ ((k (some sk)).eval T).support) :
    fails ((·.isSome) <$> (fullKey _ >>= k)) ≤ e := by
  refine (fails_mono fun T => ?_).trans (A.honest t xs)
  simp only [failsAt, keyed, _root_.map_bind, eval_bind, pr_bind_ex]
  refine ex_mono _ ?_
  rintro (_ | sk) hk
  · exact (Pr_le_one ..).trans (by simp)
  refine (pr_eq_zero fun b hb e => h T sk hk ?_).le.trans zero_le
  simp only [eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨_ | _, hb, rfl⟩ := hb
  exacts [hb, by cases e]

omit F hs in
theorem Alive.defined {X} (u : (C.suite N).ServerKey → X) (g : X → (C.suite N).ServerKey) (h : ∀ sk, g (u sk) = sk) (xs) :
    fails ((Option.map u <$> fullKey _) >>= fun o => o.elim (pure true) fun p => (C.seeding N).blindOnly (g p) t xs) ≤ e := by
  refine (fails_mono fun T => ?_).trans (A.honest t xs)
  simp only [failsAt, keyed, bind_map_left, eval_bind, pr_bind_ex]
  refine ex_mono _ ?_
  rintro (_ | sk) -
  · exact (Pr_le_one ..).trans (by simp)
  · simp [h]

/-- **Honest sessions complete**, and H2 separates shifted values from right ones, except with a multiple of `e`. -/
theorem shift_fails {fin} {d : Fin P.nMain → P.F} {i} (hd : d i ≠ 1) (x : (C.suite N).Inputs)
    (xss yss : List (C.suite N).Inputs) {ok : _ → (C.suite N).M Bool}
    (hok : ∀ T sk, failsAt T ((C.seeding N).lift (ok sk)) ≤
      (yss.map fun ys => failsAt T ((C.seeding N).lift (distinct t ys d i sk))).sum) :
    Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W (C.suite N).checkKey fin id) Good β).completes (oneKey W β)
        (W.tag t) (xss.map W.inputs) fun sk => ((C.seeding N).lift (ok sk)).subst β.read))) (· = false)
      ≤ (1 + 2 * yss.length + xss.length : ℕ) * e := by
  have hq : (publish _ W (fullKey (C.seeding N))).QBound (2 ^ 43) := hs.full.map _
  refine (completes_le F (val := (C.suite N).checkKey) (mk := publish _ W (fullKey _)) (fun sk => ⟨sk.kid, sk.full⟩)
    (fun T sk pk h => ?_) t xss fun sk => (C.seeding N).lift (ok sk)).trans ?_
  · obtain ⟨h', rfl⟩ := mem_publish h
    have k := facts_fullKey F h'
    exact ⟨(sk.pk, sk.π), rfl, accepts_key F k sk.pk, Seeding.eval_checkKey F.complete k⟩
  rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul, Nat.cast_one, one_mul]
  refine add_le_add (add_le_add (A.key t x fun T sk _ => by simp) ?_)
    ((List.sum_le_card_nsmul _ e ?_).trans (by simp))
  swap
  · simp only [List.mem_map]; rintro _ ⟨xs, -, rfl⟩
    exact A.blind _ _ _ _ (hq.mono (by norm_num))
  have : ∀ l : List (C.suite N).Inputs, ∀ k : _ → (C.seeding N).M Bool, (∀ T sk, failsAt T (k sk) ≤
      (l.map fun ys => failsAt T ((C.seeding N).lift (distinct t ys d i sk))).sum) →
      fails (publish _ W (fullKey _) >>= fun o => o.elim (pure true) fun p => k p.1) ≤ (2 * l.length : ℕ) * e := by
    intro l k hk
    refine (le_typed (l := l.flatMap fun ys => [fun o => o.elim (pure true) fun p => (C.seeding N).blindOnly p.1 t ys,
      fun o => o.elim (pure true) fun p => noClash valO (pairO t (ys i) (d i) p.1)]) fun T o => ?_).trans ?_
    · rcases o with _ | p
      · exact (pr_eq_zero (by simp)).le.trans zero_le
      refine (hk T p.1).trans ?_
      clear hk
      induction l with
      | nil => exact le_rfl
      | cons ys l ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append, List.nil_append, ← add_assoc]
        exact add_le_add (distinct_le hd _) ih
    · refine (List.sum_le_card_nsmul _ e ?_).trans (by simp [mul_comm])
      simp only [List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨_, ⟨ys, -, rfl | rfl⟩, rfl⟩
      · exact A.defined t _ Prod.fst (fun _ => rfl) ys
      · rw [noClash_elim]
        refine A.clashO _ (hq.bind' (m := 6) (fun o => ?_) (by norm_num))
        cases o
        exacts [.pure _ _, BW.qb_lift (n := 2) (.bind' (Cost.ask _)
          (fun _ => .bind' ((Cost.ask _).map _) (fun _ => .pure _ 0) (Nat.le_refl 1)) le_rfl)]
  exact this yss (fun sk => (C.seeding N).lift (ok sk)) hok

omit F hs in
theorem Alive.apart {X} {c : (C.seeding N).M (Option X)} (hc : c.QBound (2 ^ 44)) (κ : X → _) {x₀ x₁} (h : x₀ ≠ x₁) :
    fails (c >>= fun o => o.elim (pure true) fun p => (C.seeding N).lift (apart (κ p) t x₀ x₁)) ≤ e := by
  refine le_trans (fails_mono fun T => ?_) (A.clashX (c >>= fun o => o.elim (pure none) fun p =>
    pure (some (.inl (.inl (.h1 (κ p) t x₀)), .inl (.inl (.h1 (κ p) t x₁))))) (hc.bind' (m := 0) ?_ le_rfl))
  · rw [← noClash_elim]
    simp only [failsAt, eval_bind, pr_bind_ex]
    refine ex_mono _ ?_
    rintro (_ | p) -
    exacts [le_rfl, apart_le h]
  · rintro (_ | _) <;> exact .pure _ _

omit hs A in
theorem facts_attempt {T f sk} (h : some sk ∈ ((attempt (C.seeding N) f).eval T).support) :
    KeyFacts (induced T) sk := by
  have m := made h
  refine ⟨m.hA, m.cert, m.K2, m.mat, ?_, m.kid⟩
  simp only [attempt, eval_bind, eval_coin, Witness.eval_lift, PMF.mem_support_bind_iff, Seeding.keyAttempt,
    eval_hash, PMF.pure_bind] at h
  obtain ⟨τ, -, h⟩ := h
  split at h
  · split_ifs at h
    · split at h
      · simp only [eval_bind, eval_liftPk, PMF.mem_support_bind_iff] at h
        obtain ⟨_ | π, hπ, h⟩ := h
        · simp at h
        · simp at h
          subst h
          exact ⟨_, F.yields _ _ _ _ _ _ hπ⟩
      · simp at h
    · simp at h
  · simp at h

variable {x₀ x₁ : (C.suite N).Inputs} {i : Fin P.nMain}

theorem unbound_fails (hx : x₀ i ≠ x₁ i) (κ) :
    Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W (checkUnbound κ) (C.suite N).finalize id) Good β).completes
      ((aimed _ W κ t (x₁ i)).subst β.read) (W.tag t) [W.inputs x₁]
      fun _ => ((C.seeding N).lift (apart κ t (x₀ i) (x₁ i))).subst β.read))) (· = false) ≤ α + e + e := by
  have hq := (qb_aimed (W := W) hs.key κ t (x₁ i)).mono (show _ ≤ 2 ^ 44 by norm_num)
  have h := completes_le F (β := β) (val := checkUnbound κ) (fin := (C.suite N).finalize) (ρ := id)
    (mk := aimed _ W κ t (x₁ i)) (fun sk => ⟨κ, sk.full⟩) (fun T sk pk h => ?_) t [x₁]
    fun _ => (C.seeding N).lift (apart κ t (x₀ i) (x₁ i))
  · rw [List.map_singleton, List.map_singleton, List.sum_singleton] at h
    exact h.trans (add_le_add (add_le_add (A.aim ..) (A.apart t hq (fun _ => κ) hx))
      (A.blind _ (fun p : (C.suite N).ServerKey × Final.Bytes => ⟨κ, p.1.full⟩) t x₁ hq))
  simp only [aimed, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, -, h⟩ := h
  split at h
  swap; · simp at h
  simp only [eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨a, -, h⟩ := h
  obtain ⟨h', rfl⟩ := mem_publish h
  have k := facts_attempt F h'
  refine ⟨(sk.pk, sk.π), rfl, accepts_key F k sk.pk, ?_⟩
  rw [checkUnbound, eval_map, Seeding.eval_checkKey F.complete k, PMF.pure_map]; rfl

omit hs A in
theorem eval_asClient {val : PubKey (C.suite N).H → (C.suite N).pk.Proof → (C.suite N).M (Option (C.suite N).ClientKey)}
    {u : (C.suite N).ServerKey → PubKey (C.suite N).H} {ck : _ → _ → (C.suite N).ClientKey}
    (hv : ∀ T sk, KeyFacts (induced (Z := C.seeding N) T) sk → (val (u sk) sk.π).eval (induced T) = PMF.pure (some (ck T sk))) (T) :
    (asClient _ W val (Option.map (fun sk => (u sk, sk.π)) <$> fullKey _)).eval T =
      (Option.map (fun sk => (ck T sk, W.pk (u sk, sk.π))) <$> fullKey _).eval T := by
  simp only [asClient, bind_map_left, eval_bind, eval_map]
  refine bind_congr_support _ ?_
  rintro (_ | sk) h
  · rfl
  · simp [hv T sk (facts_fullKey F h), PMF.pure_map]

/-- The union bound of `completes_le` when the server keeps the key as the client holds it. -/
theorem asClient_le {val : PubKey (C.suite N).H → (C.suite N).pk.Proof → (C.suite N).M (Option (C.suite N).ClientKey)}
    {fin ρ n} (hn : ∀ pk π, (val pk π).QBound n) (hn' : n ≤ 2 ^ 12)
    {u : (C.suite N).ServerKey → PubKey (C.suite N).H} {ck : _ → _ → (C.suite N).ClientKey}
    (hv : ∀ T sk, KeyFacts (induced (Z := C.seeding N) T) sk → (val (u sk) sk.π).eval (induced T) = PMF.pure (some (ck T sk)))
    (ok : _ → (C.seeding N).M Bool) :
    let mk := asClient _ W val (Option.map (fun sk => (u sk, sk.π)) <$> fullKey _)
    mk.QBound (2 ^ 44) ∧ Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W val fin ρ) Good β).completes
      (mk.subst β.read) (W.tag t) [W.inputs x₁] fun k => (ok k).subst β.read))) (· = false)
      ≤ e + fails (mk >>= fun o => o.elim (pure true) fun p => ok p.1) +
        fails (mk >>= fun o => o.elim (pure true) fun p => returns ρ p.1 t x₁) := by
  refine ⟨(qb_asClient (hs.full.map _) hn).mono (by omega),
    (completes_le F id (fun T k pk h => ?_) t [x₁] _).trans (add_le_add (add_le_add ?_ le_rfl) (add_zero _).le)⟩
  · rw [eval_asClient F hv] at h
    simp only [eval_map, PMF.mem_support_map_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, h, sk, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, accepts_key F (facts_fullKey F h) _, hv T sk (facts_fullKey F h)⟩
  · refine (fails_mono fun T => le_of_eq ?_).trans (A.key t (k := pure) x₁ fun _ _ _ => by simp)
    simp only [failsAt, eval_map, eval_asClient F hv, bind_pure, PMF.map_comp]
    congr 2; funext o; simp

theorem unchecked_fails (hx : x₀ i ≠ x₁ i) (mat) :
    Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id)
      Good β).completes ((asClient _ W checkNothing (swapped _ mat)).subst β.read) (W.tag t) [W.inputs x₁]
      fun ck => ((C.seeding N).lift (apart ck.kid t (x₀ i) (x₁ i))).subst β.read))) (· = false) ≤ e + e + e := by
  obtain ⟨hq, h⟩ := asClient_le F hs A t (fin := (C.suite N).finalize) (ρ := id) (x₁ := x₁) (n := 2)
    qb_checkNothing (by norm_num)
    (u := fun sk => ⟨sk.pk.seed, mat⟩)
    (ck := fun T sk => ⟨induced T (.inl (.kid ⟨sk.pk.seed, mat⟩ sk.π)), mat, sk.A⟩)
    (fun T sk k => by simp [checkNothing, k.hA]) fun ck => (C.seeding N).lift (apart ck.kid t (x₀ i) (x₁ i))
  exact h.trans (add_le_add (add_le_add le_rfl (A.apart t hq _ hx)) (A.blind _ _ _ _ hq))

/-- **With a known `rnd`, Blind still returns, and other inputs give another ciphertext**, except with probability `δ + e`. -/
theorem differ_fails (hx : x₀ ≠ x₁) (r) :
    fails (keyed fun sk => differ (Z := C.seeding N) r t x₀ x₁ ⟨sk.kid, sk.full⟩) ≤ δ + e := by
  classical
  obtain ⟨_, _, hB⟩ := F.bounded
  let i : Fin (C.suite N).P.nMain := ⟨0, C.hmain⟩
  refine le_trans (fails_add fun T => ?_) (add_le_add (A.fixed (fullKey _ >>= fun o => o.elim (pure none)
    (target r t x₀ x₁ i)) t x₁ r i (hs.full.bind' (m := 2 ^ 40 + 6) (fun o => ?_) (by norm_num))
    ((hedge_fullKey _).bind0 fun o => ?_)) (A.honest t x₁))
  rotate_left
  · cases o
    · exact .pure _ _
    refine .bind ?_ fun _ => .bind' (BW.qb_lift (n := 1) (Cost.ask _)) (fun _ => .bind'
      (BW.qb_lift (n := 1) ((Cost.ask _).map _)) (fun _ => .pure _ 0) (Nat.le_refl 3)) (Nat.le_refl 6)
    exact cost_of_map (hs.blind ..)
  · cases o
    exacts [.pure _ _, .bind0 ((hedge_blindN hx ..).map _) fun _ => .bind0 (hedge_lift ..) fun _ =>
      .bind0 (hedge_lift ..) fun _ => .pure _ _]
  simp only [failsAt, keyed, bind_assoc, eval_bind, pr_bind_ex, ← ex_add]
  refine ex_mono _ ?_
  rintro (_ | sk) hk
  · exact le_add_left (by simp)
  have m := made_fullKey F sk hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ⟨sk.kid, sk.full⟩ t x₀ r)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ⟨sk.kid, sk.full⟩ t x₁ r)
  simp only [Option.elim_some, differ, target, misses, eval_bind, eval_map, eval_of_val ha, eval_of_val hb,
    PMF.pure_bind, Witness.eval_lift, eval_hash, eval_point, pure_def, eval_pure, ex_pure, PMF.pure_map]
  by_cases c : b.isSome ∧ a.map (·.1.ct) ≠ b.map (·.1.ct)
  · exact (pr_eq_zero (by simp [c])).le.trans zero_le
  refine (Pr_le_one ..).trans ?_
  rcases b with _ | ⟨rq, st⟩
  · exact le_add_right (by simp)
  rw [m.full] at hb
  obtain ⟨h, x, sel, γ, hh, hx', -, hd, rfl⟩ := request_facts F.sup F.noWrap hB m.K2 hb
  by_cases z : (C.suite N).P.tagKey sk.coins.k h + x i = 0
  · exact le_add_left (dead (j := i) (by simp [Suite.direct, prf, hh, ← (hx' i).1, z])).ge
  obtain ⟨a, rfl, ea⟩ := Option.map_eq_some_iff.1 (not_not.1 fun n => c ⟨rfl, n⟩)
  refine le_add_right ?_
  simp [hh, ← (hx' i).1, ea, hd, slotVals_main i (hx' i).2, blindOf, slotX, mul_div_cancel_right₀ _ z]

open Classical in
theorem replay_fails (hx : x₀ ≠ x₁) (r) :
    Pr ((Final.rom _ _).run (Model.hon ((scheme W (changed W (C.suite N).checkKey (C.suite N).finalize fun _ => r)
      Good β).completes ((asClient _ W (C.suite N).checkKey (Option.map (fun k => (k.pk, k.π)) <$>
        fullKey _)).subst β.read) (W.tag t) [W.inputs x₁] fun ck => (do
      let a ← replay _ W r t ck x₀
      let b ← replay _ W r t ck x₁
      pure (decide (a ≠ b))).subst β.read))) (· = false) ≤ e + (δ + e) + (δ + e) := by
  have hv := fun T sk (k : KeyFacts (induced (Z := C.seeding N) T) sk) => Seeding.eval_checkKey F.complete k
  have key : ∀ k : _ → (C.seeding N).M Bool, (∀ T ck, failsAt T (k ck) ≤ failsAt T (differ r t x₀ x₁ ck)) →
      fails (asClient _ W (C.suite N).checkKey (Option.map (fun k => (k.pk, k.π)) <$> fullKey _) >>=
        fun o => o.elim (pure true) fun p => k p.1) ≤ δ + e := fun k hk => by
    refine (fails_mono fun T => ?_).trans (differ_fails F hs A t hx r)
    simp only [failsAt, keyed, eval_bind, eval_asClient F hv, eval_map, PMF.bind_map, pr_bind_ex]
    refine ex_mono _ ?_
    rintro (_ | sk) -
    exacts [(Pr_le_one ..).trans (by simp), hk ..]
  let ok := fun ck => (do
    let a ← replay _ W r t ck x₀
    let b ← replay _ W r t ck x₁
    pure (decide (a ≠ b)) : (C.seeding N).M Bool)
  refine (asClient_le F hs A t hs.check le_rfl hv ok).2.trans (add_le_add (add_le_add le_rfl
    (key ok fun T ck => ?_)) (key (fun ck => returns (fun _ => r) ck t x₁) fun T ck => ?_))
  all_goals
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ck t x₀ r)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (isSome_blind F T ck t x₁ r)
    simp only [ok, failsAt, replay, returns, differ, eval_bind, eval_map, eval_of_val ha, eval_of_val hb, PMF.pure_map,
      PMF.pure_bind, eval_coin, PMF.bind_const, pure_def, eval_pure]
    by_cases c : b.isSome ∧ a.map (·.1.ct) ≠ b.map (·.1.ct)
    swap; · exact (Pr_le_one ..).trans (by simp [c])
    refine (pr_eq_zero ?_).le.trans zero_le
  · simp only [PMF.mem_support_pure_iff, forall_eq, Bool.not_eq_false, decide_eq_true_eq]
    refine fun e => c.2 ?_
    rcases a with _ | a <;> rcases b with _ | b <;> simp at e ⊢
    rw [F.req e]
  · simp [c.1]

end Sylvanite.Witness
