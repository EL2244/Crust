import Cost.Proof.StepPick
import Rime.Counted.Proof.Protocol.Start
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem flatten_fold : ∀ (l : List (List α)) (t : List α), l.reverse.foldl (fun s y => y ++ s) t = l.flatten ++ t := fun l t => by
  rw [List.foldl_reverse]; induction l with
  | nil => rfl
  | cons y l ih => rw [List.foldr_cons, ih, List.flatten_cons, List.append_assoc]
abbrev inFront : Code := walk (walk .snd (.num 0) (.pair .snd (.comp .snd .fst))) (.comp .snd .fst) (.pair .snd (.comp .snd .fst))
instance (priority := 900) evFlatMap {f : β → List α} {l : List β} {r : _root_.Cost.Rep α} {j : ℕ} [h : Ev E v (l.map f).reverse (many (many r j) k) c m] :
    Ev E v (l.flatMap f) (many r (k * j)) (walk c (.num 0) inFront) (m + 1 + k * (j * (2 * j.size + 56) + 37 + k.size + 23) + 16) :=
  Ev.walk (fun d s => many r (d.length * j) (d.foldl (fun s y => y ++ s) []) s) h (evNil (r := r) (k := 0)) (fun _ g => g.le (by simp))
    (fun d y t e u s g g' => have : Has _ y u := ⟨g⟩
      (((Ev.want (e := y.reverse) (r := many r j)).revAppend (Ev.soFar g')).as fun w q => by
        simpa [List.foldl_append, Nat.succ_mul, Nat.add_comm] using q).le (by nlinarith))
    fun s g => by
      rw [flatten_fold, List.append_nil] at g
      exact g.le (g.1.trans (Nat.mul_le_mul_right j h.long))
def spillTwo (i : Party x.G) (sigma rs V₁ : Dig) (f : Party x.G → SecondEntry x.G × Shake.Mark Bytes) : Y x.T (Message x.G) := do
  let V₂ ← view V₁ 2 fun j => .two (f j).1
  let l ← (above i).mapM fun j => (H (.draw sigma V₂ (.m (number j) (f j).1.ek)) : Y x.T Key)
  let t ← (dealtBy i).mapM fun C => (H (.dealDraw rs (.seed C)) : Y x.T Key)
  let K : Key ← H (.dealDraw rs .root); let si : Seed ← H (.dealDraw rs (.opening V₂))
  pure (.failed (K :: l ++ t) si [])
def spillThree (i : Party x.G) (sigma V₁ : Dig) (f : Party x.G → B 1568 × List Key) : Y x.T (Message x.G) := do
  let d : Dig ← H (.draw sigma V₁ .kem); let dk : B 3168 ← pure (x.k.gen d).2
  pure (.failed ((below i).map fun j => x.k.dec dk (f j).1) 0 [])
def spillFour (i : Party x.G) (rs : Dig) (q : Party x.G → Dig) (got : Party x.G → List Key) : Y x.T (Message x.G) := do
  let t ← (dealtBy i).mapM fun C => (H (.dealDraw rs (.seed C)) : Y x.T Key)
  let K : Key ← H (.dealDraw rs .root)
  pure (.failed (K :: t ++ (below i).flatMap got) 0 ((parties x.G).map q))
theorem spillTwo_made (x : Caps) : Made 1400 fun c => ∀ E φ [Lends E x φ] θ δ (i : Party x.G) sigma rs V₁ e₁ y f, True →
    _root_.Cost.Ex E δ (textPort θ φ) (code (i, (.two sigma rs V₁ e₁ y : Run x.G), (.two f : Rime.Reply x.G)))
                  (Run.spill (T := x.T) i (.two sigma rs V₁ e₁ y) (.two f)).run (maybe message) c ((spillPrice x).at φ - 150) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ i sigma rs V₁ e₁ y f g => ?_, ?_⟩
  · have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has (sized 514) V₁ (code V₁) := ⟨fits _⟩
    have : Has (listed (both (sized 12805) any)) f (code f) := ⟨listed_code fun j => ⟨fits _, trivial⟩⟩
    change _root_.Cost.Ex E δ _ (pair (code i) (pair (pair (num 2) (pair (code sigma) (pair (code rs) (pair (code V₁) (code (e₁, y)))))) (pair (num 2) (code f)))) (spillTwo i sigma rs V₁ f).run _ _ _
    apply Ex.mono (hr := fun _ _ => id)
    case h => unfold spillTwo; apply bindI; intro V₂; apply bindI; intro l; apply bindI; intro t; apply bindI; intro K; apply bindI; intro si; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [spillPrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem spillThree_made (x : Caps) : Made 800 fun c => ∀ E φ [Lends E x φ] θ δ (i : Party x.G) sigma rs V₁ V₂ e₁ rho sid q y e f, True →
    _root_.Cost.Ex E δ (textPort θ φ) (code (i, (.three sigma rs V₁ V₂ e₁ rho sid q y : Run x.G), (.three e f : Rime.Reply x.G)))
                  (Run.spill (T := x.T) i (.three sigma rs V₁ V₂ e₁ rho sid q y) (.three e f)).run (maybe message) c ((spillPrice x).at φ - 150) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ i sigma rs V₁ V₂ e₁ rho sid q y e f g => ?_, ?_⟩
  · have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) sigma (code sigma) := ⟨fits _⟩
    have : Has (sized 514) V₁ (code V₁) := ⟨fits _⟩
    have : Has (listed (both (sized 12546) any)) f (code f) := ⟨listed_code fun j => ⟨fits _, trivial⟩⟩
    change _root_.Cost.Ex E δ _ (pair (code i) (pair (pair (num 3) (pair (code sigma) (pair (code rs) (pair (code V₁) (code (V₂, e₁, rho, sid, q, y)))))) (pair (num 3) (pair (code e) (code f))))) (spillThree i sigma V₁ f).run _ _ _
    apply Ex.mono (hr := fun _ _ => id)
    case h => unfold spillThree; apply bindI; intro d; apply holdI (sized 25346); intro dk; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [spillPrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem spillFour_made (x : Caps) : Made 1650 fun c => ∀ E φ [Lends E x φ] θ δ (i : Party x.G) sigma rs V₂ V₃ rho sid e₃ q got y f, (∀ j, (got j).length ≤ 15) →
    _root_.Cost.Ex E δ (textPort θ φ) (code (i, (.four sigma rs V₂ V₃ rho sid e₃ q got y : Run x.G), (.four f : Rime.Reply x.G)))
                  (Run.spill (T := x.T) i (.four sigma rs V₂ V₃ rho sid e₃ q got y) (.four f)).run (maybe message) c ((spillPrice x).at φ - 150) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ i sigma rs V₂ V₃ rho sid e₃ q got y f g => ?_, ?_⟩
  · have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) rs (code rs) := ⟨fits _⟩
    have : Has (listed (sized 514)) q (code q) := ⟨listed_code fun j => fits _⟩
    have : Has (listed (many (sized 258) 15)) got (code got) := ⟨listed_code fun j => many_snug (E := E) (g j)⟩
    change _root_.Cost.Ex E δ _ (pair (code i) (pair (pair (num 4) (pair (code sigma) (pair (code rs) (pair (code V₂) (pair (code V₃) (pair (code rho) (pair (code sid)
      (pair (code e₃) (pair (code q) (pair (code got) (code y))))))))))) (pair (num 4) (code f)))) (spillFour i rs q got).run _ _ _
    apply Ex.mono (hr := fun _ _ => id)
    case h => unfold spillFour; apply bindI; intro t; apply bindI; intro K; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [spillPrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> omega
  · exact Sized.out.trans (by decide +kernel)

abbrev byTags (t t' : Code) (cs : List Code) (d : Code) : Code := .ite (ap .eq t t') (pick t cs 0) d
section
variable {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {t t' d : Code} {cs : List Code} {j : ℕ}
theorem ev_tags (e : run E t v = pure (num j, m)) (e' : run E t' v = pure (num k, m)) (hj : j < 8) (hk : k < 8) :
    Ev E v (j = k) (sized 2) (ap .eq t t') (2 * m + 10) :=
  ((⟨_, _, e, ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 hj)⟩, le_rfl⟩ : Ev E v j (sized 4) t m).op .eq (k := 8)
    (⟨_, _, e', ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 hk)⟩, le_rfl⟩ : Ev E v k (sized 4) t' m) fun u u' hu hu' =>
    ⟨⟨by simp [Op.run, hu.1, hu'.1, code], by simp only [Op.run]; split_ifs <;> decide⟩, Nat.add_le_add hu.2 hu'.2⟩).le (by omega)
theorem ex_match (e : run E t v = pure (num k, m)) (e' : run E t' v = pure (num k, m)) (hc : cs[k]? = some c) (h : _root_.Cost.Ex E δ J v p r c n)
    (g : n + 150 ≤ N) (hk : k < 5 := by dsimp only; decide) (hm : m ≤ 9 := by decide) : _root_.Cost.Ex E δ J v p r (byTags t t' cs d) N := by
  have : k.size ≤ 3 := Nat.size_le.2 (by omega)
  have : (k + 1) * (m + 3 * k.size + 6) ≤ 5 * 24 := Nat.mul_le_mul hk (by omega)
  exact ⟨Sim.test (ev_tags e e' (by omega) (by omega)) (fun _ _ _ => (Ex.pick e hc h).out.mono fun _ _ _ u =>
    ⟨u.1, by have := u.2; simp only; omega⟩) fun _ _ u => absurd rfl u⟩
theorem ex_miss (e : run E t v = pure (num j, m)) (e' : run E t' v = pure (num k, m)) (h : _root_.Cost.Ex E δ J v p r d n) (g : n + 150 ≤ N)
    (hk : j ≠ k ∧ j < 8 ∧ k < 8 := by dsimp only; decide) (hm : m ≤ 9 := by decide) : _root_.Cost.Ex E δ J v p r (byTags t t' cs d) N :=
  ⟨Sim.test (ev_tags e e' hk.2.1 hk.2.2) (fun _ _ u => absurd u hk.1) fun _ _ _ => h.out.mono fun _ _ _ u =>
    ⟨u.1, by have := u.2; simp only; omega⟩⟩
end
theorem ended_made (x : Caps) : Made 500 fun c => ∀ E φ [Lends E x φ] θ δ v,
    _root_.Cost.Ex E δ (textPort θ φ) v (pure (Message.failed [] 0 []) : Y x.T (Message x.G)).run (maybe message) c 500 :=
  ⟨_, fun _ _ _ _ _ _ => endI.mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem spill_made' (x : Caps) : Made 5000 fun c => ∀ E φ [Lends E x φ] θ δ (i : Party x.G) (a : Run x.G) (r : Rime.Reply x.G),
    InstOk a → _root_.Cost.Ex E δ (textPort θ φ) (code (i, a, r)) (a.spill i r).run (maybe message) c ((spillPrice x).at φ) := by
  refine ⟨byTags (.comp .fst (.comp .fst .snd)) (.comp .fst (.comp .snd .snd)) [.num 0, (ended_made x).code, (spillTwo_made x).code,
    (spillThree_made x).code, (spillFour_made x).code] (ended_made x).code, fun E φ L θ δ i y r g => ?_, Sized.out.trans (by decide +kernel)⟩
  have e : 650 ≤ (spillPrice x).at φ := by simp only [spillPrice, Price.at]; omega
  have z := (ended_made x).spec E φ θ δ
  cases y <;> cases r <;> first
    | exact ex_miss rfl rfl (z _) e
    | exact ex_match rfl rfl rfl (z _) e
    | exact ex_match rfl rfl rfl ((spillTwo_made x).spec E φ θ δ i _ _ _ _ _ _ trivial) (by omega)
    | exact ex_match rfl rfl rfl ((spillThree_made x).spec E φ θ δ i _ _ _ _ _ _ _ _ _ _ _ trivial) (by omega)
    | exact ex_match rfl rfl rfl ((spillFour_made x).spec E φ θ δ i _ _ _ _ _ _ _ _ _ _ _ fun j => (g j).2) (by omega)
end Rime.Counted.Protocol
