import Cost.Proof.Range.ListFront
import Cost.Proof.Range.Own
import Cost.Proof.Range.SeedTools
import Cost.Proof.Range.Worlds
/-! # Coins that are drawn at first need and kept -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (size_fn size_nat ex_then)
variable {Q Z Z' α : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

def keptAt (ν : (z : Z) → PMF (V z)) (z : Z) (T : (z : Z) → Option (V z)) : Prog Q R (V z × ((z : Z) → Option (V z))) :=
  (T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T)
/-- Some points go to further oracles with the same laws. -/
structure Sent (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) where
  (out : (z : Z) → Option {z' : Z' // V' z' = V z}) (inj : ∀ z y, ∀ a ∈ out z, ∀ b ∈ out y, a.1 = b.1 → z = y) (law : ∀ z, ∀ a ∈ out z, (ν' a.1).map (cast a.2) = ν z)
def Sent.held (S : Sent ν ν') : (x : Q ⊕ Z) → ((z : Z) → Option (V z)) → Prog (Q ⊕ Z') (Two R V') (Two R V x × ((z : Z) → Option (V z)))
  | .inl x, K => (·, K) <$> call (R := Two R V') (.inl x)
  | .inr z, K => (S.out z).elim (keptAt ν z K) fun a => (fun v => (cast a.2 v, K)) <$> call (R := Two R V') (.inr a.1)
theorem Sent.aside (S : Sent ν ν') (p : Prog (Q ⊕ Z) (Two R V) α) : Ladder.Same (Common.aside ν p) (Common.aside ν' (Prod.fst <$> p.serve S.held fun _ => none)) := by
  have key : ∀ T K U, (∀ z, S.out z = none → T z = K z) → (∀ z, ∀ a ∈ S.out z, T z = (U a.1).map (cast a.2)) →
      Alike (Prod.fst <$> p.serve (keeps ν) T) (Prod.fst <$> (Prod.fst <$> p.serve S.held K).serve (keeps ν') U) := by
    induction p with
    | ret a => exact fun _ _ _ _ _ => .refl _
    | draw l k ih => exact fun T K U a b => Alike.draw l fun y _ => ih y T K U a b
    | ask x k ih =>
      intro T K U a b
      rcases x with x | z
      · exact Alike.ask (R := R) x fun r => ih r T K U a b
      change Alike (Prod.fst <$> (keeps (V := R) ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2)
        (Prod.fst <$> (Prod.fst <$> (S.held (R := R) (.inr z) K).bind fun r => (k r.1).serve S.held r.2).serve (keeps ν') U)
      rw [keeps_own, Sent.held]
      cases e : S.out z with
      | none =>
        rw [Option.elim_none, keptAt, ← a z e]
        cases T z
        · refine Alike.draw _ fun v _ => ih v _ _ U (fun y h => ?_) fun y c h => (update_of_ne (fun u => by subst u; exact nomatch e.symm.trans h) ..).trans (b y c h)
          by_cases u : y = z
          · subst u; simp only [update_self]
          · simp only [update_of_ne u, a y h]
        · exact ih _ T K U a b
      | some c =>
        change Alike _ (Prod.fst <$> (keeps (V := R) ν' (.inr c.1) U).bind fun r => (Prod.fst <$> (k (cast c.2 r.1)).serve S.held K).serve (keeps ν') r.2)
        rw [keeps_own, b z c e, ← S.law z c e]
        cases U c.1
        · refine (Alike.map _ _ fun v _ => (ih _ _ K _ (fun y h => (update_of_ne (fun u : y = z => by subst u; exact nomatch e.symm.trans h) ..).trans (a y h)) fun y d h => ?_).symm).symm
          by_cases u : y = z
          · subst u; obtain rfl : c = d := Option.some.inj (e.symm.trans h); simp only [update_self]; rfl
          · dsimp only; rw [update_of_ne u, update_of_ne fun w => u (S.inj y z d h c e w), b y d h]
        · exact ih _ T K U a b
  exact fun σ h s => (key _ _ _ (fun _ _ => rfl) fun _ _ _ => rfl).lawWith_eq h s
/-- The kept values at the points that `p` marks, under their keys. -/
def keptBy [∀ z, Data (V z)] (p : Z → Prop) (key : Z → Val) : Rep ((z : Z) → Option (V z)) := fun T w => ∀ z, p z → w.get (key z).path = code (T z)
/-- On (a key, the table). -/
abbrev keepCode (d : Code) : Code := orElse (ap .get .snd .fst) (.pair .snd (.comp .snd .fst))
  (.comp (.pair .snd (ap .put (.comp .snd .fst) (.pair (.comp .fst .fst) (.pair (.num 1) .snd)))) (.pair .id (.comp d .fst)))
theorem keep_ex [∀ z, Data (V z)] {p : Z → Prop} {key : Z → Val} (inj : ∀ z y, p z → p y → key z = key y → z = y) {J : Port Q R} {z : Z} (hz : p z) (l : (key z).size ≤ 600)
    {d : Code} {n : ℕ} (hd : Ex lib 0 J (key z) (sample (ν z)) asCode d n) {T w} (h : keptBy p key T w) :
    Ex lib 0 J (pair (key z) w) (keptAt ν z T) (both asCode (keptBy p key)) (keepCode d) (n + 2500) :=
  (Ex.caseOption (r := asCode) (fun o : Option (V z) => (o.elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T) : Prog Q R _)) (n := 1204)
    (Nilas.Core.code_maybe ⟨_, _, rfl, h z hz, by change 1 + 1 + 1 + 2 * (key z).size + 1 ≤ _; omega⟩)
    (Ex.mapBy (hd.after (c' := .fst) (k := 1) rfl) fun c => (⟨pair c.w (w.put (key z).path (pair (num 1) c.w)), _, rfl, ⟨c.ok, fun y hy => by
        change Val.get (Val.put _ (key z).path _) (key y).path = _
        rw [get_put]
        by_cases u : y = z
        · subst u; rw [if_pos rfl, show c.w = _ from c.ok]; simp only [update_self]; rfl
        · rw [if_neg fun x => u (inj y z hy hz x)]; simp only [update_of_ne u]; exact h y hy⟩,
        (by change 1 + (3 + (3 + (Nat.size 1 + 1 + 1 + 1) + 1) + 1 + 2 * (key z).size + 1) + 1 ≤ 1220; rw [Nat.size_one]; omega)⟩ :
      Ev lib (pair (pair (key z) w) c.w) (c.a, update T z (some c.a)) (both asCode (keptBy p key)) _ 1220))
    fun c => Nilas.ex_pure (⟨pair c.w w, _, rfl, ⟨c.ok, h⟩, le_rfl⟩ : Ev lib (pair (pair (key z) w) c.w) (c.a, T) (both asCode (keptBy p key)) (.pair .snd (.comp .snd .fst)) 5)).mono
    (fun _ _ => id) (by omega)
theorem rows_draw {A : Type} [Data A] [Fintype A] [Nonempty A] {c : Code} {k n b : ℕ} [Sized c k] (f : ℕ) (hf : f ≤ 42) (hb : ∀ x : A, (code x).size ≤ b) :
    Made (k + 300) fun d => ∀ (Q : Type) (R : Q → Type) (J : Port Q R), (∀ u, Ex lib 0 J u (sample (unif A)) asCode c n) → ∀ u, Ex lib 0 J u (sample (unif (Fin f → A))) asCode d (42 * n + 10000) := by
  have := sized_num hf
  apply Exists.intro
  refine ⟨fun Q R J h u => ?_, ?_⟩
  · have := up_of hf lib
    have one (u) : Ex lib 0 J u (sample (unif A)) (sized b) c n := (h u).mono (fun x _ p => ⟨p, p ▸ hb x⟩) le_rfl
    exact ((inferInstance : Ex lib 0 J u (sample (unif (Fin f → A))) (table (sized _)) _ _).recode fun z => ev_store hf (ev_id fun i => (z.ok i).1)).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
variable {G : Setting} {X : Full.Dealing G}
theorem coin_inj (z y : Full.Point G X) (hz : Coin z) (hy : Coin y) (e : code z = code y) : z = y := by
  cases z <;> cases y <;> first | exact hz.elim | exact hy.elim | (have u := num.inj (pair.inj e).1; simp at u; done) | skip
  · exact congrArg _ (code_inj (α := Label G) (pair.inj e).2)
  · exact congrArg _ (code_inj (α := Label G) (pair.inj e).2)
  · have := code_inj (α := Fin G.U × Party G) (pair.inj e).2; simp only [Prod.mk.injEq] at this; rw [this.1, this.2]
/-- A coin, on the code of its point. -/
theorem coin_made (f k : ℕ) (hf : f ≤ 42) (hk : k ≤ 16) : Made 4000 fun c => ∀ (G : Setting) (X : Full.Dealing G) [Data X.Bits], G.f = f → X.repeats = k →
    ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (z : Full.Point G X), Coin z → Ex lib 0 J (code z) (sample z.law) asCode c (2 ^ 26 - 2 ^ 13) := by
  have nums {n : ℕ} (h : n ≤ 17) (x : Fin n → Fq) : (code x).size ≤ 426 := (Seeds.nums_size x).trans (by omega)
  let two (c c' : Code) : Code := .comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id c')) (.pair .id c)
  let o := (field_made 17 (by decide)).code; let m := (field_made k (by omega)).code; let d := two o (field_made (5 * 256) (by decide)).code
  have : Sized d 420 := ⟨by unfold d two o; exact Sized.out.trans (by decide)⟩
  let r₁ := rows_draw (c := o) (n := 500000) f hf (nums le_rfl); let r₂ := rows_draw (c := d) (n := 1000011) f hf dealt_size'; let r₃ := rows_draw (c := m) (n := 500000) f hf (nums (hk.trans (by decide)))
  refine ⟨pick .fst [.num 0, .num 0, .num 0, two o r₁.code, r₂.code, two m r₃.code] 0, fun G X _ e e' Q R J z hz => ?_, by unfold two o m; exact Sized.out.trans (by decide +kernel)⟩
  subst e e'
  have close {A : Type} [Data A] {l : PMF A} (j : ℕ) (t : Val) {c : Code} (hj : j < 6) (hc : [.num 0, .num 0, .num 0, two o r₁.code, r₂.code, two m r₃.code][j]? = some c) {n : ℕ}
      (H : ∀ u, Ex lib 0 J u (sample l) asCode c n) (hn : n ≤ 43000000) : Ex lib 0 J (pair (num j) t) (sample l) asCode
        (pick .fst [.num 0, .num 0, .num 0, two o r₁.code, r₂.code, two m r₃.code] 0) (2 ^ 26 - 2 ^ 13) :=
    (Ex.pick (k := j) (m := 1) rfl hc (H _)).mono (fun _ _ => id) (by
      have := Nat.size_le.2 (show j < 2 ^ 3 by omega); have := Nat.mul_le_mul (show j + 1 ≤ 6 by omega) (show 1 + 3 * j.size + 6 ≤ 16 by omega); omega)
  have a (u) : Ex lib 0 J u (sample (unif (Fin 17 → Fq))) asCode o 500000 := (field_made 17 (by decide)).spec Q R J u
  have b (u) : Ex lib 0 J u (sample (unif (Fin X.repeats → Fq))) asCode m 500000 := (field_made _ (by omega)).spec Q R J u
  have c (u) : Ex lib 0 J u (sample (unif Dealt)) asCode d (500000 + 500000 + 11) := ex_two a ((field_made (5 * 256) (by decide)).spec Q R J)
  cases z <;> try exact hz.elim
  · exact close (l := unif ((Fin 17 → Fq) × (Fin G.f → Fin 17 → Fq))) 3 _ (by decide) rfl (fun _ => ex_two a (r₁.spec Q R J a)) (by decide)
  · exact close (l := unif (Fin G.f → Dealt)) 4 _ (by decide) rfl (r₂.spec Q R J c) (by decide)
  · exact close (l := unif ((Fin X.repeats → Fq) × (Fin G.f → Fin X.repeats → Fq))) 5 _ (by decide) rfl (fun _ => ex_two b (r₃.spec Q R J b)) (by decide)
end Cost.Range.Lists
