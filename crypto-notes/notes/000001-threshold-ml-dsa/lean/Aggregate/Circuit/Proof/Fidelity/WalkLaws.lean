import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.Distributions
import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Outer.Proof.Opening.Stream

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.StreamProof

section
variable {K C D : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

def LawU (w : ℕ) (dec : List K → C) : Prop := Law w dec (PMF.uniformOfFintype C)

theorem LawU.keeps {w : ℕ} {dec : List K → C} (h : LawU w dec) :
    Keeps fun v : Fin w → K => dec (List.ofFn v) := h

theorem LawU.of_keeps {w : ℕ} {dec : List K → C}
    (h : Keeps fun v : Fin w → K => dec (List.ofFn v)) : LawU w dec := h

theorem LawU.law {w w' : ℕ} {dec : List K → C} (h : LawU w dec) (hw : w' = w) {i : Fintype C}
    {j : Nonempty C} : Law w' dec (@PMF.uniformOfFintype C i j) := by
  subst hw; unfold LawU at h; convert h

theorem LawU.cast {w w' : ℕ} {dec : List K → C} (h : LawU w dec) (hw : w = w') : LawU w' dec :=
  hw ▸ h

theorem LawU.congr {w : ℕ} {dec dec' : List K → C} (h : LawU w dec)
    (h' : ∀ ws : List K, ws.length = w → dec ws = dec' ws) : LawU w dec' := by
  refine .of_keeps ?_
  have : (fun v : Fin w → K => dec' (List.ofFn v)) = fun v => dec (List.ofFn v) :=
    funext fun v => (h' _ List.length_ofFn).symm
  rw [this]; exact h.keeps

theorem keeps_bijective {f : C → D} (h : Function.Bijective f) : Keeps f :=
  keeps_equiv (Equiv.ofBijective f h)

theorem LawU.of_bijective {w : ℕ} {dec : List K → C}
    (h : Function.Bijective fun v : Fin w → K => dec (List.ofFn v)) : LawU w dec :=
  .of_keeps (keeps_bijective h)

theorem LawU.comp {w : ℕ} {dec : List K → C} (h : LawU w dec) {f : C → D} (hf : Keeps f) :
    LawU w fun ws => f (dec ws) := .of_keeps (hf.comp h.keeps)

theorem LawU.map {w : ℕ} {dec : List K → C} (h : LawU w dec) (e : C ≃ D) :
    LawU w fun ws => e (dec ws) := h.comp (keeps_equiv e)

theorem LawU.pair {a b : ℕ} {dc : List K → C} {dd : List K → D} (hc : LawU a dc) (hd : LawU b dd) :
    LawU (a + b) fun ws => (dc (ws.take a), dd (ws.drop a)) := by
  refine .of_keeps ?_
  have : (fun v : Fin (a + b) → K => (dc ((List.ofFn v).take a), dd ((List.ofFn v).drop a))) =
      Prod.map (fun v => dc (List.ofFn v)) (fun v => dd (List.ofFn v)) ∘ (Fin.appendEquiv a b).symm := by
    funext v
    obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv a b).surjective v
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    simp [Fin.appendEquiv, List.ofFn_fin_append]
  rw [this]
  exact (hc.keeps.prodMap hd.keeps).comp (keeps_equiv _)

theorem LawU.swap {a b : ℕ} {dc : List K → C} {dd : List K → D} (hc : LawU a dc) (hd : LawU b dd) :
    LawU (a + b) fun ws => (dd (ws.drop a), dc (ws.take a)) := (hc.pair hd).map (Equiv.prodComm C D)

theorem lawU_self [Zero K] (n : ℕ) : LawU n fun (ws : List K) (i : Fin n) => ws.getD i 0 :=
  .of_bijective (by
    have : (fun (v : Fin n → K) (i : Fin n) => (List.ofFn v).getD i 0) = id := by
      funext v i; simp [List.getD_eq_getElem?_getD]
    rw [this]; exact Function.bijective_id)

theorem LawU.pi {a : ℕ} {dec : List K → C} (h : LawU a dec) (n : ℕ) :
    LawU (a * n) fun ws (i : Fin n) => dec ((ws.drop (a * i)).take a) := by
  induction n with
  | zero => exact .of_bijective ⟨fun _ _ _ => funext fun i => (Fin.cast (Nat.mul_zero a) i).elim0,
      fun c => ⟨fun i => (Fin.cast (Nat.mul_zero a) i).elim0, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    refine (((h.pair ih).map (Fin.consEquiv fun _ : Fin (n + 1) => C)).cast (by ring)).congr
      fun ws _ => funext fun i => ?_
    refine Fin.cases (by simp [Fin.consEquiv]) (fun j => ?_) i
    simp [Fin.consEquiv, Nat.mul_succ, Nat.add_comm]

theorem keeps_restrict {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) : Keeps fun (v : κ → C) (i : ι) => v (f i) := by
  have e := Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range f) fun _ : κ => C
  exact (keeps_equiv (Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl C))).comp
    (keeps_fst.comp (keeps_equiv
      (Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range f) fun _ : κ => C)))

variable {S Row : Type}

theorem Follows.drawU {k : C → Prot S} {ss} {now later : List ℕ} {dec : List K → C} {w}
    (h : LawU w dec) (hw : (now ++ later).sum = w) (hk : ∀ c, Follows (k c) ss) {i j} :
    Follows (@Iop.draw S C i j k) (.draw now later dec :: ss) :=
  .draw _ _ _ (by subst hw; unfold LawU at h; convert h) hk

end

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E}

theorem Named.wd_num (N : Named X φ) (k : K) : X.wd (num X k) = k := by
  have h : ∃ n : Word, X.wd n = k := N.words.2 k
  rw [num, dif_pos h]; exact h.choose_spec

theorem Named.num_wd (N : Named X φ) {n : ℕ} (h : n < 2 ^ 64) : (num X (X.wd n) : ℕ) = n :=
  congrArg Fin.val (N.words.1 (a₂ := ⟨n, h⟩) (N.wd_num _))

theorem Named.num_bijective (N : Named X φ) : Function.Bijective (num X) :=
  ⟨fun a b h => by rw [← N.wd_num a, h, N.wd_num], fun n => ⟨X.wd n, Fin.ext (N.num_wd n.2)⟩⟩

section
variable [Fintype K] {C D S : Type} [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

theorem lawU_wordVec (n : ℕ) : LawU n (wordVec n : List K → Fin n → K) := lawU_self n

theorem lawU_word : LawU 1 fun ws : List K => ws.headD 0 :=
  .of_bijective ((Equiv.funUnique (Fin 1) K).bijective)

theorem Named.lawU_num (N : Named X φ) : LawU 1 fun ws : List K => num X (ws.headD 0) :=
  lawU_word.comp (keeps_bijective N.num_bijective)

theorem Named.lawU_nums (N : Named X φ) (n : ℕ) :
    LawU n fun (ws : List K) (i : Fin n) => num X (ws.getD i 0) :=
  (lawU_self n).comp (keeps_bijective N.num_bijective).piMap

theorem Named.lawU_vec [Fintype E] (N : Named X φ) (n : ℕ) : LawU (4 * n) fun ws => vec n (elems X φ ws) :=
  (LawU.of_bijective (dec := fun ws => φ (elem X ws)) N.four).pi n

theorem Named.lawU_first [Fintype E] (N : Named X φ) : LawU 4 fun ws => first (elems X φ ws) :=
  (N.lawU_vec 1).map (Equiv.funUnique (Fin 1) E)

theorem Named.lawU_pair [Fintype E] (N : Named X φ) : LawU 8 fun ws => pair (elems X φ ws) :=
  (N.lawU_vec 2).map (finTwoArrowEquiv E)

theorem Follows.drawE {k : C → Prot S} {ss n} {parse : (ℕ → E) → C}
    (h : LawU (4 * n) fun ws => parse (elems X φ ws)) (hk : ∀ c, Follows (k c) ss) {i j} :
    Follows (@Iop.draw S C i j k) (Walk.drawE X φ n parse :: ss) :=
  .draw _ _ _ (by unfold LawU at h; convert h; simp [mul_comm]) hk

theorem Follows.drawL {k : C × D → Prot S} {ss n later} {parse : (ℕ → E) → C}
    {dec : List K → D} (h : LawU (4 * n) fun ws => parse (elems X φ ws)) (h' : LawU later.sum dec)
    (hk : ∀ c, Follows (k c) ss) :
    ∀ {i j}, Follows (@Iop.draw S (C × D) i j k) (Walk.drawL X φ n parse later dec :: ss) :=
  by
  have h1 := h.pair h'
  intro i j
  exact .draw _ _ _ (by unfold LawU at h1; convert h1; simp [mul_comm]) hk

theorem Follows.msgE {M : Type} {k : M → Prot S} {ss n close} {parse : (ℕ → E) → M}
    (hk : ∀ a, Follows (k a) ss) : Follows (.send M k) (Walk.msgE X φ n close parse :: ss) :=
  .msg _ _ hk

theorem Follows.ground (N : Named X φ) {k : C → Prot S} {ss g now} {dec : List K → C}
    (h : LawU now.sum dec) (hk : ∀ c, Follows (k c) ss) :
    Follows (Iop.ground g C k) (groundSteps X g now dec ++ ss) := by
  unfold groundSteps Iop.ground; split_ifs
  · have h1 := h.swap N.lawU_num
    exact .draw _ _ _ (h1.law (by simp)) fun c => .check _ fun _ => hk _
  · refine .skip _ (.drawU ((N.lawU_num.pair h).congr fun ws _ => ?_) (w := 1 + now.sum) (by simp)
      fun c => .check _ fun _ => hk _)
    cases ws <;> rfl

end

theorem Runs.ground (N : Named X φ) {C S : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    {g now ss m m₁ ws m₂ s m'} {dec : List K → C} (hg : if g = 0 then m₁ = m else Mach.Grinds X g m m₁)
    (hs : squeezes X now m₁ = some (ws, m₂)) (hl : ws.length = now.sum)
    (hk : Runs X (k (dec ws)) ss m₂ s m') :
    Runs X (Iop.ground g C k) (groundSteps X g now dec ++ ss) m s m' := by
  unfold groundSteps Iop.ground Iop.draw; split_ifs at hg ⊢ with h0
  · subst hg h0
    refine .draw hs (.check ⟨Nat.mod_one _, Nat.mod_lt _ (by norm_num)⟩ ?_)
    rwa [← hl, List.take_left]
  · obtain ⟨h64, nonce, w, h1, h2⟩ := hg
    refine .skip [nonce] rfl (.draw (squeezes_cons h1 hs) (.check ?_ ?_))
    · exact N.mask g h64 _ (by simpa [N.wd_num] using h2)
    · simpa using hk

end Aggregate.Iop.Fidelity.Walk
