import Refine.OwnKeys.Proof.GameCode
import Seed.Proof.Tree
import Common.Tools.Mean
/-! The game on bytes follows the reduction's run of the model's game, until a hash is called at a secret input. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys.OnBytes
open Aeneas Aeneas.Std Rust Classical Finset own_key_timelock Common Seed.Tree
open scoped ENNReal
variable {N : ℕ} (hN : N ≤ 128) (k : MlKem) (cx : Long) (X : Oracles N → Secrets N → Ext) (β : Bool)

/-! ## The reduction's run -/
abbrev Base (N : ℕ) := (Fin N → Word) × Value × Oracles N
def hostM (ω : Base N) (v : ModelCall N) (s : State N) : v.Reply Long × State N :=
  (Seed.OwnKeys.answer point k β ω.1 ω.2.1 ω.2.2 (v.step s) v, v.step s)
def hostI (ω : Base N × Own N) (u : Call N) (s : State N) : u.Reply × State N :=
  (ideal k cx ω.1.2.2 β ω.1.1 ω.1.2.1 ω.2 (u.step s) u, u.step s)
theorem forward_law {α : Type} (ω : Base N) (v : ModelCall N) (f : v.Reply Long → α) (s : State N) :
    lawWith (fun v s => PMF.pure (hostM k β ω v s)) (forward v f s) s =
      PMF.pure ((f (Seed.OwnKeys.answer point k β ω.1 ω.2.1 ω.2.2 (v.step s) v), v.step s), v.step s) :=
  PMF.pure_bind _ _
theorem step_opened {s : State N} {j : Fin N} (h : j ∈ s.opened) : (Seed.OwnKeys.Call.corrupt j : ModelCall N).step s = s := by
  simp only [Seed.OwnKeys.Call.step, insert_eq_of_mem h, ite_self]
theorem host_law (ω : Base N) (y : Own N) (u : Call N) (s : State N) :
    lawWith (fun v s => PMF.pure (hostM k β ω v s)) (host cx y u s) s = PMF.pure (hostI k cx β (ω, y) u s, u.step s) := by
  cases u with
  | fix tb t =>
    show lawWith _ (if _ then _ else _) s = PMF.pure (((), if _ then _ else s), if _ then _ else s)
    split_ifs
    exacts [forward_law k β ω _ _ s, rfl]
  | challenge l M₀ M₁ =>
    show lawWith _ (if _ then _ else _) s = _
    by_cases c : Short l.2 ∨ s.held.isSome
    · have e : (Call.challenge l M₀ M₁ : Call N).step s = (Seed.OwnKeys.Call.challenge l M₀ M₁ : ModelCall N).step s := by
        show (if _ then _ else _) = _
        split_ifs with c2
        · rfl
        · have hh : s.held.isSome := c.resolve_left c2
          show s = (if s.held = none ∧ s.table ≠ none then _ else s)
          rw [if_neg (fun h => by simp [h.1] at hh)]
      rw [if_pos c, forward_law, hostI, e]; rfl
    · have hh : s.held = none := Option.not_isSome_iff_eq_none.1 fun h => c (.inr h)
      have e : (Call.challenge l M₀ M₁ : Call N).step s = s := if_neg fun h => c (.inl h)
      rw [if_neg c, hostI, e]
      show PMF.pure ((none, s), s) = PMF.pure ((((sealedM k ω.2.2 β ω.1 ω.2.1 s).map (·.2)).map encode, s), s)
      simp [sealedM, hh]
  | verdict l x S g rd =>
    show lawWith _ (if h : Short l.2 ∧ ∃ b, Fits s x b then _ else _) s =
      PMF.pure (((if h : Short l.2 ∧ ∃ b, Fits s x b then _ else _), s), s)
    by_cases c : Short l.2 ∧ ∃ b, Fits s x b
    · rw [dif_pos c, dif_pos c, forward_law]; rfl
    · rw [dif_neg c, dif_neg c]; rfl
  | release p =>
    obtain ⟨a, c, j⟩ := p
    show lawWith _ (if j ∈ s.opened ∧ a = y.1.root j then if c = cx then _ else _ else _) s =
      PMF.pure (((if j ∈ s.opened ∧ a = y.1.root j then if c = cx then ω.1 j else _ else _), s), s)
    split_ifs with h h'
    · rw [forward_law, step_opened h.1]
      show PMF.pure ((Option.getD (if j ∈ s.opened then some (ω.1 j) else none) 0, s), s) = _
      rw [if_pos h.1]; rfl
    · rfl
    · rfl
  | other j c => rfl
  | secret p => rfl
  | _ => exact forward_law k β ω _ _ s

theorem lawWith_bind' {Q St α γ : Type} {R : Q → Type} (h : (x : Q) → St → PMF (R x × St)) (p : Prog Q R α)
    (f : α → Prog Q R γ) (s : St) : lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => simp [Prog.bind, lawWith]
  | draw d k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
theorem sim (ω : Base N) (y : Own N) {α : Type} (p : Prog (Call N) Call.Reply α) (s : State N) :
    (lawWith (fun v s => PMF.pure (hostM k β ω v s)) (Prod.fst <$> p.serve (host cx y) s) s).map Prod.fst =
      (lawWith (fun u s => PMF.pure (hostI k cx β (ω, y) u s)) p s).map Prod.fst := by
  show (lawWith _ (Prog.bind _ _) _).map _ = _
  induction p generalizing s with
  | ret a => simp only [Prog.serve, Prog.bind, lawWith, Function.comp, PMF.pure_map]
  | draw d f ih =>
    simp only [Prog.serve, Prog.bind, lawWith, PMF.map_bind]
    congr 1; funext b; exact ih b s
  | ask u f ih =>
    have := ih (hostI k cx β (ω, y) u s).1 (u.step s)
    rw [lawWith_bind'] at this
    simp only [Prog.serve, lawWith]
    rw [PMF.pure_bind, lawWith_bind', lawWith_bind', host_law, PMF.pure_bind]
    exact this
/-- A draw of the adversary is a draw of the game. -/
theorem chance_draw {Ω Y Q Q' St St' : Type} {R : Q → Type} {R' : Q' → Type} [Fintype Ω] [Nonempty Ω] [Fintype Y]
    [Nonempty Y] (h : Ω → (x : Q) → St → R x × St) (s : St) (f : Y → Prog Q R Bool)
    (h' : Ω × Y → (x : Q') → St' → R' x × St') (s' : St') (p : Prog Q' R' Bool)
    (e : ∀ ω y, (lawWith (fun x s => .pure (h ω x s)) (f y) s).map Prod.fst =
      (lawWith (fun x s => .pure (h' (ω, y) x s)) p s').map Prod.fst) :
    Seed.chance h s (.draw (unif Y) f) (fun b _ _ => b) = Seed.chance h' s' p fun b _ _ => b := by
  unfold Seed.chance
  rw [unif_prod, PMF.bind_bind]
  congr 3
  funext ω
  simp only [lawWith, PMF.map_bind, PMF.bind_map]
  congr 1; funext y
  have := congrArg (PMF.map fun b : Bool => (b = true : Prop)) (e ω y)
  rwa [PMF.map_comp, PMF.map_comp] at this

abbrev Draw (N : ℕ) := Base N × Own N
def st (xs : List (Call N)) : State N := after Call.step {} xs
def repI : Rep (Draw N) (Call N) Call.Reply :=
  fun ω xs u => ideal k cx ω.1.2.2 β ω.1.1 ω.1.2.1 ω.2 (st (u :: xs)) u
def repR : Rep (Draw N) (Call N) Call.Reply := fun ω xs u =>
  @answer N hN cx (X ω.1.2.2 ω.2.1) β ω.1.2.2 ω.2.1 (st (u :: xs)) u
theorem ideal_eq (𝒜 : Adversary N) : Seed.OwnKeys.guess point k (reduction cx 𝒜) β =
    (prob (repI k cx β) 𝒜 fun b _ _ => b = true).toReal :=
  (chance_draw (hostM k β) {} _ (hostI k cx β) {} 𝒜 fun ω y => sim k cx β ω y 𝒜 {}).trans
    (chance_eq Call.step {} (fun (ω : Draw N) s u => ideal k cx ω.1.2.2 β ω.1.1 ω.1.2.1 ω.2 s u) 𝒜 _)
def split : Draw N ≃ (Oracles N × Secrets N) × ((Fin N → Word) × Value × (Fin N × Long → Word)) where
  toFun ω := ((ω.1.2.2, ω.2.1), ω.1.1, ω.1.2.1, ω.2.2)
  invFun z := ((z.2.1, z.2.2.1, z.1.1), z.1.2, z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem real_eq (𝒜 : Adversary N) : guess hN cx X 𝒜 β = (prob (repR hN cx X β) 𝒜 fun b _ _ => b = true).toReal := by
  unfold guess
  rw [chance_eq Call.step {} (fun (d : Oracles N × Secrets N) s u => @answer N hN cx (X d.1 d.2) β d.1 d.2 s u),
    ← prob_comp split]
  rfl

/-! ## The code follows the reduction -/
theorem inv_st : ∀ xs : List (Call N), Inv (st xs)
  | [] => inv_start
  | u :: xs => inv_step u (inv_st xs)
theorem step_keeps (u : Call N) (s : State N) : s.opened ⊆ (u.step s).opened ∧ ∀ h ∈ s.held, h ∈ (u.step s).held := by
  cases u <;> simp only [Call.step, Seed.OwnKeys.Call.step] <;> (try split_ifs) <;> simp_all [subset_insert]
theorem st_keeps {xs ys : List (Call N)} (h : ys <:+ xs) :
    (st ys).opened ⊆ (st xs).opened ∧ ∀ h ∈ (st ys).held, h ∈ (st xs).held := by
  obtain ⟨zs, rfl⟩ := h
  induction zs with
  | nil => exact ⟨Subset.refl _, fun _ h => h⟩
  | cons u zs ih => exact ⟨ih.1.trans (step_keeps u _).1, fun h hh => (step_keeps u _).2 h (ih.2 h hh)⟩
/-- Plants the secret at the challenge's input and the releases at the roots, and keeps the old values. -/
def plant (p : Option (Place × Word)) (ω : Draw N) : Draw N :=
  let z := ω.2.1
  let pt := p.map fun q => (q.1, q.2, z.fresh)
  ((fun j => z.release (z.root j, cx, j), pt.elim ω.1.2.1 z.secret, ω.1.2.2),
    ⟨z.root, z.fresh, fun a => if pt = some a then ω.1.2.1 else z.secret a, fun a =>
      if a.1 = z.root a.2.2 then if a.2.1 = cx then ω.1.1 a.2.2 else ω.2.2 (a.2.2, a.2.1) else z.release a⟩,
    fun a => if a.2 = cx then ω.2.2 a else z.release (z.root a.1, a.2, a.1))
theorem plant_inj (p : Option (Place × Word)) : Function.Injective (plant (N := N) cx p) := by
  rintro ⟨⟨r, σ, H⟩, ⟨root, fresh, sec, rel⟩, ρ⟩ ⟨⟨r', σ', H'⟩, ⟨root', fresh', sec', rel'⟩, ρ'⟩ h
  simp only [plant, Prod.mk.injEq, Secrets.mk.injEq] at h
  obtain ⟨⟨h1, h2, rfl⟩, ⟨rfl, rfl, h3, h4⟩, h5⟩ := h
  have e1 : r = r' := funext fun j => by simpa using congrFun h4 (root j, cx, j)
  have e2 : ρ = ρ' := funext fun ⟨j, c⟩ => by
    by_cases e : c = cx
    · simpa [e] using congrFun h5 (j, c)
    · simpa [e] using congrFun h4 (root j, c, j)
  have e3 : rel = rel' := funext fun ⟨a, c, j⟩ => by
    by_cases e : a = root j
    · by_cases e' : c = cx
      · simpa [e, e'] using congrFun h1 j
      · simpa [e, e'] using congrFun h5 (j, c)
    · simpa [e] using congrFun h4 (a, c, j)
  have e4 : σ = σ' ∧ sec = sec' := by
    cases p with
    | none => exact ⟨h2, by simpa using h3⟩
    | some q =>
      refine ⟨by simpa using congrFun h3 (q.1, q.2, fresh), funext fun a => ?_⟩
      by_cases e : (q.1, q.2, fresh) = a
      · exact e ▸ h2
      · simpa [e] using congrFun h3 a
  rw [e1, e2, e3, e4.1, e4.2]
/-- A call of a hash at the fresh bytes, or at the root of a party that is not opened. -/
def hit (ω : Draw N) (xs : List (Call N)) : Call N → Prop
  | .secret p => p.2.2 = ω.2.1.fresh
  | .release p => p.2.2 ∉ (st xs).opened ∧ p.1 = ω.2.1.root p.2.2
  | _ => False
def good (ω : Draw N) (xs : List (Call N)) : Prop := ¬ ∃ u ys, u :: ys <:+ xs ∧ hit ω ys u
theorem plant_release (p : Option (Place × Word)) (ω : Draw N) (a : Word) (c : Long) (j : Fin N) :
    (plant cx p ω).2.1.release (a, c, j) =
      if a = ω.2.1.root j then if c = cx then ω.1.1 j else ω.2.2 (j, c) else ω.2.1.release (a, c, j) := rfl
theorem plant_secret (p : Option (Place × Word)) (ω : Draw N) (a : Place × Word × Long) :
    (plant cx p ω).2.1.secret a =
      if (p.map fun q => (q.1, q.2, ω.2.1.fresh)) = some a then ω.1.2.1 else ω.2.1.secret a := rfl
theorem follows (hX : ∀ H z, Computes k cx (X H z) H z) : Follows (repR hN cx X β) (repI k cx β) good := by
  intro xs
  refine ⟨plant cx ((st xs).held.map fun h => (h.1, msgOf β h)), plant_inj cx _, fun ω hg u ys hu => ?_⟩
  have keep := (st_keeps hu).2
  generalize (st xs).held = held at keep
  generalize hp : (held.map fun h => (h.1, msgOf β h)) = p
  have e0 : (plant cx p ω).2.1.root = ω.2.1.root := rfl
  have e1 : (plant cx p ω).2.1.fresh = ω.2.1.fresh := rfl
  have e2 : (plant cx p ω).1.2.2 = ω.1.2.2 := rfl
  unfold repR repI
  rw [e2]
  refine answer_eq hN β ω.1.1 ω.1.2.1 (hX ω.1.2.2 (plant cx p ω).2.1) ω.2 (inv_st (u :: ys)) (fun j => ?_) (fun h hh => ?_) e0
    (fun j c e => ?_) u (fun a e => ?_) fun a c j e h => ?_
  · rw [plant_release, e0, if_pos rfl, if_pos rfl]
  · obtain rfl : held = some h := keep h hh
    rw [plant_secret, e1, ← hp, if_pos (by simp)]
  · rw [plant_release, e0, if_pos rfl, if_neg e]
  · rw [plant_secret, if_neg fun e' => hg ⟨u, ys, hu, ?_⟩]
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    subst e; exact rfl
  · rw [plant_release, if_neg fun e' => hg ⟨u, ys, hu, ?_⟩]
    subst e; exact ⟨fun h' => h ⟨h', e'⟩, e'⟩

/-! ## The chance of a hit -/
abbrev counted : Call N → Bool :=
  (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .secret _ | .release _ | .verdict ..)
def setRoot (j : Fin N) (ω : Draw N) (a : Word) : Draw N :=
  (ω.1, {ω.2.1 with root := Function.update ω.2.1.root j a}, ω.2.2)
theorem ideal_setRoot (j : Fin N) (ω : Draw N) (a : Word) (xs : List (Call N)) (u : Call N)
    (hj : j ∉ (st (u :: xs)).opened) : repI k cx β (setRoot j ω a) xs u = repI k cx β ω xs u := by
  have h : ∀ i ∈ (st (u :: xs)).opened, Function.update ω.2.1.root j a i = ω.2.1.root i := fun i hi =>
    Function.update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _
  cases u with
  | corrupt i =>
    show Option.map (fun _ => Function.update ω.2.1.root j a i) (if i ∈ (st (.corrupt i :: xs)).opened then _ else none) =
      Option.map _ (if i ∈ (st (.corrupt i :: xs)).opened then _ else none)
    split_ifs with hi
    exacts [congrArg some (h i hi), rfl]
  | release p =>
    obtain ⟨b, c, i⟩ := p
    refine if_congr (and_congr_right fun hi => ?_) rfl rfl
    rw [show (setRoot j ω a).2.1.root i = _ from h i hi]
  | _ => rfl
/-- One place of the draws, which A does not fix, meets a given value on a share 1 / n of A at most. -/
theorem one_place {Ω G : Type} [Fintype Ω] [Fintype G] (get : Ω → G) (set : Ω → G → Ω) (h1 : ∀ ω g, get (set ω g) = g)
    (h2 : ∀ ω, set ω (get ω) = ω) (h3 : ∀ ω g g', set (set ω g) g' = set ω g') (A : Finset Ω)
    (hA : ∀ ω ∈ A, ∀ g, set ω g ∈ A) (g : G) {P : Ω → Prop} {i : DecidablePred P} (hP : ∀ ω, P ω → g = get ω) {n : ℕ}
    (h0 : n ≠ 0) (hn : n ≤ Fintype.card G) : (#(@filter _ P i A) : ℝ≥0∞) ≤ 1 / n * #A := by
  have h := card_meets_le get set h1 h2 h3 A hA (fun _ => {g}) (fun _ _ _ => rfl) 1 fun _ _ => by simp
  rw [one_div, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simpa)) (.inl (by simp))]
  refine le_trans ?_ (h.trans_eq (by simp))
  gcongr with ω
  exact fun h => mem_singleton.2 (hP ω h).symm
theorem bad (𝒜 : Adversary N) (q : ℕ) (hq : 𝒜.Calls counted q) {n : ℕ} (h0 : n ≠ 0) (hw : n ≤ Fintype.card Word)
    (hl : n ≤ Fintype.card Long) : prob (repI k cx β) 𝒜 (fun _ ω xs => ¬ good ω xs) ≤ q * (1 / n) := by
  have := hits_le (repI k cx β) hit (fun _ _ => False) (fun _ => 0) counted (1 / n)
    (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simpa [good] using this
  simp only [zero_mul, add_zero, zero_add]
  cases u with
  | secret p =>
    refine (one_place (fun ω : Draw N => ω.2.1.fresh) (fun ω f => (ω.1, {ω.2.1 with fresh := f}, ω.2.2))
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) A (fun ω hω f => hA ω hω _ fun u _ _ => by cases u <;> rfl)
      p.2.2 (fun _ h => h) h0 hl).trans_eq (by simp)
  | release p =>
    by_cases hj : p.2.2 ∈ (st xs).opened
    · simp [hit, hj]
    refine (one_place (fun ω : Draw N => ω.2.1.root p.2.2) (setRoot p.2.2) (fun _ _ => by simp [setRoot])
      (fun _ => by simp [setRoot]) (fun _ _ _ => by simp [setRoot]) A
      (fun ω hω a => hA ω hω _ fun u ys hs => ideal_setRoot k cx β _ ω a ys u fun h => hj ((st_keeps hs).1 h))
      p.1 (fun _ h => h.2) h0 hw).trans_eq (by simp)
  | _ => rw [filter_false_of_mem]; exacts [by simp, fun _ _ h => h]
/-- The game on bytes and the model's game for the reduction differ by q / 2^256 at most. -/
theorem close (hX : ∀ H z, Computes k cx (X H z) H z) (𝒜 : Adversary N) (q : ℕ) (hq : 𝒜.Calls counted q) :
    |guess hN cx X 𝒜 β - Seed.OwnKeys.guess point k (reduction cx 𝒜) β| ≤ q / 2 ^ 256 := by
  have h := bad k cx β 𝒜 q hq (n := 256 ^ 32) (by positivity) (card_array 32#usize).ge
    ((Nat.pow_le_pow_right (by norm_num) (show 32 ≤ 64 by decide)).trans (card_array 64#usize).ge)
  have e : ((256 ^ 32 : ℕ) : ℝ) = 2 ^ 256 := by norm_num
  have h0 : (256 ^ 32 : ℕ) ≠ 0 := by positivity
  generalize (256 ^ 32 : ℕ) = n at h e h0
  rw [real_eq, ideal_eq, ← e]
  refine (close_of_maps (follows hN k cx X β hX) (fun xs => ⟨id, Function.injective_id, fun _ _ _ _ _ => rfl⟩) 𝒜
    fun b _ => b = true).trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simpa)) h).trans_eq ?_)
  simp [div_eq_mul_inv]

/-! ## The count of calls -/
abbrev countedM : ModelCall N → Bool :=
  (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..)
theorem calls_mono {Q : Type} {R : Q → Type} {α : Type} (c : Q → Bool) :
    ∀ (p : Prog Q R α) {m m' : ℕ}, p.Calls c m → m ≤ m' → p.Calls c m'
  | .ret _, _, _, _, _ => trivial
  | .draw _ f, _, _, h, hm => fun b => calls_mono c (f b) (h b) hm
  | .ask _ f, _, _, h, hm => ⟨h.1.trans hm, fun r => calls_mono c (f r) (h.2 r) (by omega)⟩
theorem calls_map {Q : Type} {R : Q → Type} {α γ : Type} (c : Q → Bool) (g : α → γ) :
    ∀ (p : Prog Q R α) {m : ℕ}, p.Calls c m → (p.bind fun a => .ret (g a)).Calls c m
  | .ret _, _, _ => trivial
  | .draw _ f, _, h => fun b => calls_map c g (f b) (h b)
  | .ask _ f, _, h => ⟨h.1, fun r => calls_map c g (f r) (h.2 r)⟩
theorem one_call (y : Own N) (u : Call N) (s : State N) : (∃ a, host cx y u s = pure a) ∨
    ∃ v f, host cx y u s = forward v f s ∧ (countedM v).toNat ≤ (counted u).toNat := by
  cases u with
  | fix tb t =>
    by_cases c : t ≤ #{j | tb j ≠ .none}
    exacts [.inr ⟨_, _, if_pos c, le_rfl⟩, .inl ⟨_, if_neg c⟩]
  | challenge l M₀ M₁ =>
    by_cases c : Short l.2 ∨ s.held.isSome
    exacts [.inr ⟨_, _, if_pos c, le_rfl⟩, .inl ⟨_, if_neg c⟩]
  | verdict l x S g rd =>
    by_cases c : Short l.2 ∧ ∃ b, Fits s x b
    exacts [.inr ⟨_, _, dif_pos c, le_rfl⟩, .inl ⟨_, dif_neg c⟩]
  | release p =>
    obtain ⟨a, c, j⟩ := p
    by_cases h : j ∈ s.opened ∧ a = y.1.root j
    · by_cases h' : c = cx
      exacts [.inr ⟨_, _, (if_pos h).trans (if_pos h'), Nat.zero_le _⟩, .inl ⟨_, (if_pos h).trans (if_neg h')⟩]
    · exact .inl ⟨_, if_neg h⟩
  | other j c => exact .inl ⟨_, rfl⟩
  | secret p => exact .inl ⟨_, rfl⟩
  | _ => exact .inr ⟨_, _, rfl, le_rfl⟩
theorem calls_serve (y : Own N) {α : Type} : ∀ (p : Prog (Call N) Call.Reply α) (s : State N) (m : ℕ),
    p.Calls counted m → (p.serve (host cx y) s).Calls countedM m
  | .ret _, _, _, _ => trivial
  | .draw _ f, s, m, h => fun b => calls_serve y (f b) s m (h b)
  | .ask u f, s, m, h => by
    show ((host cx y u s).bind fun r => (f r.1).serve (host cx y) r.2).Calls countedM m
    rcases one_call cx y u s with ⟨a, e⟩ | ⟨v, g, e, hv⟩
    · rw [e]; exact calls_mono _ _ (calls_serve y (f a.1) a.2 _ (h.2 _)) (by omega)
    · rw [e]; exact ⟨hv.trans h.1, fun o => calls_mono _ _ (calls_serve y (f (g o)) (v.step s) _ (h.2 _)) (by omega)⟩
theorem calls_reduction (𝒜 : Adversary N) (q : ℕ) (hq : 𝒜.Calls counted q) : (reduction cx 𝒜).Calls countedM q :=
  fun y => calls_map countedM Prod.fst _ (calls_serve cx y 𝒜 {} q hq)
end Refine.OwnKeys.OnBytes
