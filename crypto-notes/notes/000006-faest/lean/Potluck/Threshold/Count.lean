import Potluck.Threshold.Defs
import Potluck.Spec.ThresholdStatement
/-! Query bounds of the threshold reduction and of the collision finder. -/
namespace Faest.Thr.Count
open Prog hiding pure bind
open Group

section Generic
variable {S S' : Sig} {α β σ : Type} {p : S.Q → Bool}

theorem bind0 {a : Prog S α} {f : α → Prog S β} {m : Nat} (h : AtMost p a 0) (hf : ∀ x, AtMost p (f x) m) :
    AtMost p (a.bind f) m := (h.bind hf).mono (by omega)
theorem bind1 {a : Prog S α} {f : α → Prog S β} {m : Nat} (h : AtMost p a m) (hf : ∀ x, AtMost p (f x) 0) :
    AtMost p (a.bind f) m := h.bind hf
theorem vec0 {a : Prog S α} (h : AtMost p a 0) (m : Nat) : AtMost p (vec a m) 0 := atMost_vec h m
theorem random0 {n : Nat} : AtMost p (GF.random : Prog S (GF n)) 0 := (atMost_bits _ _).map _

theorem congr {p₂ : S.Q → Bool} {a : Prog S α} {n : Nat} (h : AtMost p a n) (e : ∀ q, p q = p₂ q) :
    AtMost p₂ a n := funext e ▸ h

theorem sim1 {p' : S'.Q → Bool} {h : Handler S S' σ} (hh : ∀ q s, AtMost p' (h q s) (if p q then 1 else 0))
    {a : Prog S α} {n : Nat} (ha : AtMost p a n) (s : σ) : AtMost p' (a.simulate h s) n :=
  (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q s => (hh q s).mono (Nat.le_add_right _ _)) ha ha s).mono (by omega)

theorem union {p₁ p₂ : S.Q → Bool} {a : Prog S α} {n₁ n₂ : Nat} (h₁ : AtMost p₁ a n₁) (h₂ : AtMost p₂ a n₂) :
    AtMost (fun q => p₁ q || p₂ q) a (n₁ + n₂) := by
  induction a generalizing n₁ n₂ with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i)
  | query q k ih =>
    rw [atMost_query] at h₁ h₂ ⊢
    have e₁ := h₁.1; have e₂ := h₂.1
    refine ⟨?_, fun r => (ih r (h₁.2 r) (h₂.2 r)).mono ?_⟩ <;> revert e₁ e₂ <;> cases p₁ q <;> cases p₂ q <;>
      simp <;> omega

theorem query1 {q : S.Q} {k : S.R q → Prog S α} (h : ∀ r, AtMost p (k r) 0) :
    AtMost p (.query q k) (if p q then 1 else 0) := bind1 (atMost_ask q) h
theorem query0 {q : S.Q} {k : S.R q → Prog S α} {n} (hq : p q = false) (h : ∀ r, AtMost p (k r) n) :
    AtMost p (.query q k) n := by
  rw [atMost_query, hq]; exact ⟨nofun, h⟩
theorem lazily0 [BEq α] {d : Prog S β} (h : AtMost p d 0) (x : α) (tb) : AtMost p (lazily d x tb) 0 := by
  unfold lazily; split
  · trivial
  · exact h.map _

variable (G : Group)
theorem coins0 : AtMost p (G.randomCoins : Prog S _) 0 :=
  bind0 (vec0 random0 _) fun _ => bind0 (vec0 random0 _) fun _ => bind0 random0 fun _ => (vec0 random0 _).map _
theorem deal0 (k) : AtMost p (G.deal k : Prog S _) 0 := bind0 random0 fun _ => (vec0 (vec0 random0 _) _).map _
theorem keyGen0 : AtMost p (G.C.keyGen : Prog S _) 0 := fun _ _ _ => trivial
theorem expandAll0 (sid κ l c tb) : AtMost p (G.expandAll sid κ l c tb : Prog S _) 0 := by
  induction l generalizing c tb with
  | nil => trivial
  | cons a l ih => exact bind0 (lazily0 (coins0 G) _ _) fun _ => ih _ _
theorem masksOf0 (keys r i l tb) : AtMost p (G.masksOf keys r i l tb : Prog S _) 0 := by
  induction l generalizing tb with
  | nil => trivial
  | cons a l ih => exact bind0 (lazily0 (vec0 random0 _) _ _) fun _ => bind0 (ih _) fun _ => trivial
theorem getNet0 (s r) : AtMost p (G.getNet s r : Prog S _) 0 := by
  unfold getNet; split
  · trivial
  · exact (vec0 (vec0 (vec0 random0 _) _) _).map _
end Generic

variable {G : Group} {α : Type}

/-! ## The reduction

`r` selects hash tags, and `sg`, `pr`, `r2` select signing, presigning and Round 2. -/

def topC (r : Tag → Bool) (sg pr r2 : Bool) : Call G → Bool
  | .ro q => r q.tag | .sign .. => sg | .presign .. => pr | .round1 .. => r .H20 | .round2 .. => r2 | _ => false
def baseC (r : Tag → Bool) (sg pr r2 : Bool) : BaseQ G → Bool
  | .ro q => r q.tag | .sign .. => sg | .presign .. => pr | .round2 .. => r2 | _ => false
def midC (r : Tag → Bool) (sg pr r2 : Bool) : MidQ G → Bool
  | .base q => baseC r sg pr r2 q | .round1 .. => r .H20 | _ => false
def coreC (r : Tag → Bool) (sg pr r2 : Bool) : CoreQ G → Bool
  | .base q => baseC r sg pr r2 q | _ => false
def lowC (r : Tag → Bool) (sg pr : Bool) : G.C.PreQ → Bool
  | .ro q => r q.tag | .sign .. => sg | .pre => pr | _ => false

section
variable {r : Tag → Bool} {sg pr r2 : Bool} {n : Nat}

theorem outer_count {A : Prog G.Api α} (h : A.AtMost (topC r sg pr r2) n) (share keys s) :
    (A.simulate (G.outer share keys) s).AtMost (midC r sg pr r2) n := by
  refine sim1 (fun q s => ?_) h s
  cases q
  case mask r ij key =>
    obtain ⟨i, j⟩ := ij
    simp only [outer, bind_eq, pure_eq]
    split
    · exact query0 rfl fun _ => trivial
    · exact bind0 (lazily0 (vec0 random0 _) _ _) fun _ => trivial
  all_goals simp only [outer, bind_eq, pure_eq]
  case expand =>
    split
    · exact query0 rfl fun _ => trivial
    · exact bind0 (lazily0 (coins0 G) _ _) fun _ => trivial
  case corrupt => split; trivial; exact query0 rfl fun _ => trivial
  case presign =>
    split; · trivial
    refine bind0 (vec0 (atMost_bits _ _) _) fun _ => ?_
    split
    · exact query1 fun _ => trivial
    · exact bind0 (expandAll0 G _ _ _ _ _) fun _ => bind0 random0 fun _ => trivial
  all_goals exact query1 fun _ => trivial

theorem settle0 (req old new net e v) : AtMost (S := G.CoreApi) (coreC r sg pr r2) (G.settle req old new net e v) 0 := by
  simp only [settle, pure_eq]
  split; · trivial
  split
  · exact query0 rfl fun _ => trivial
  · trivial

theorem digest_core (pk msg) : AtMost (S := G.CoreApi) (coreC r sg pr r2)
    ((G.C.digest pk msg).lift fun q => ask (S := G.CoreApi) (.base (.ro q))) (if r .H20 then 1 else 0) :=
  (atMost_ask (S := G.CoreApi) (p := coreC r sg pr r2) (.base (.ro ⟨.H20, G.C.z0 pk msg⟩))).map
    fun a : G.C.Ans => a.setWidth (2 * G.C.P.lam)

theorem middle_count {B : Prog G.MidApi α} (h : B.AtMost (midC r sg pr r2) n) (pk s) :
    (B.simulate (G.middle pk) s).AtMost (coreC r sg pr r2) n := by
  refine sim1 (fun q s => ?_) h s
  cases q <;> simp only [middle, bind_eq, pure_eq]
  case base => exact query1 fun _ => trivial
  case mask =>
    refine query0 rfl fun _ => ?_
    split; · trivial
    exact bind0 (getNet0 G _ _) fun _ => bind0 (settle0 _ _ _ _ _ _) fun _ => trivial
  case round1 =>
    refine query0 rfl fun _ => ?_
    split; · trivial
    refine bind1 (digest_core _ _) fun _ => ?_
    split; · trivial
    exact bind0 (getNet0 G _ _) fun _ => bind0 (settle0 _ _ _ _ _ _) fun _ => trivial

theorem core_round2 {A : Prog G.Api α} (h : A.AtMost Call.isRound2 n) (share keys pk) :
    ((A.simulate (G.outer share keys) {}).simulate (G.middle pk) {}).AtMost isCoreRound2 n :=
  congr (middle_count (outer_count (r := fun _ => false) (sg := false) (pr := false) (r2 := true)
    (congr h fun q => by cases q <;> rfl) share keys {}) pk {}) fun q => by
      cases q with
      | base q => cases q <;> rfl
      | _ => rfl

theorem digest_low (pk msg) : AtMost (S := G.C.PreSig) (lowC r sg pr)
    ((G.C.digest pk msg).lift fun q => ask (S := G.C.PreSig) (.ro q)) (if r .H20 then 1 else 0) :=
  (atMost_ask (S := G.C.PreSig) (p := lowC r sg pr) (.ro ⟨.H20, G.C.z0 pk msg⟩)).map
    fun a : G.C.Ans => a.setWidth (2 * G.C.P.lam)

theorem inner_count {B : Prog G.CoreApi α} (h : B.AtMost (coreC r sg pr (r .H20)) n) (pk s) :
    (B.simulate (G.inner pk) s).AtMost (lowC r sg pr) n := by
  refine sim1 (fun q s => ?_) h s
  cases q
  case ready => trivial
  case release =>
    simp only [Group.inner, pure_eq]
    split; · trivial
    refine query0 rfl fun _ => ?_
    split <;> trivial
  case base q =>
    cases q <;> simp only [Group.inner, bind_eq, pure_eq]
    case ro => exact query1 fun _ => trivial
    case sign => exact query1 fun _ => trivial
    case presign =>
      split; · trivial
      exact query1 fun _ => bind0 (vec0 (coins0 G) _) fun _ => bind0 (vec0 (vec0 random0 _) _) fun _ =>
        bind0 (vec0 (vec0 random0 _) _) fun _ => trivial
    case round2 =>
      split; · trivial
      split; · trivial
      exact bind1 (digest_low _ _) fun _ => trivial
    all_goals trivial

theorem simulated_count {A : Prog G.Api α} (h : A.AtMost (topC r sg pr (r .H20)) n) (pk) :
    (G.simulated pk A).AtMost (lowC r sg pr) n :=
  bind0 (deal0 G 0) fun sh => bind0 (vec0 (vec0 (atMost_bits _ _) _) _) fun keys =>
    (inner_count (middle_count (outer_count h sh keys {}) pk {}) pk {}).map _

theorem top_hash {A : Prog G.Api α} {q : Budget} {t} (h : A.AtMost (Call.isRO t) (q.hash t))
    (h1 : A.AtMost Call.isRound1 q.round1) (h2 : A.AtMost Call.isRound2 q.round2) :
    A.AtMost (topC (· = t) false false (Tag.H20 = t)) (qReduction q t) := by
  unfold qReduction; split
  · next e =>
    subst e
    exact congr (union h (union h1 h2)) fun q => by cases q <;> first | rfl | exact Bool.or_false _
  · next e => exact congr h fun q => by cases q <;> first | rfl | exact (decide_eq_false (Ne.symm e)).symm

/-- The bounds of `PreBounded` for the simulator around any program. -/
theorem layers {A : Prog G.Api α} {q : Budget} (hq : ∀ t, A.AtMost (Call.isRO t) (q.hash t))
    (hs : A.AtMost Call.isSign q.sign) (hp : A.AtMost Call.isPresign q.presign)
    (h1 : A.AtMost Call.isRound1 q.round1) (h2 : A.AtMost Call.isRound2 q.round2) (pk) :
    (∀ t, (G.simulated pk A).AtMost (Ctx.PreQ.isRO t) (qReduction q t)) ∧
      (G.simulated pk A).AtMost Ctx.PreQ.isSign q.sign ∧ (G.simulated pk A).AtMost Ctx.PreQ.isPre q.presign :=
  ⟨fun t => congr (simulated_count (r := (· = t)) (top_hash (hq t) h1 h2) pk) fun q => by cases q <;> rfl,
    congr (simulated_count (r := fun _ => false) (sg := true) (pr := false)
      (congr hs fun q => by cases q <;> rfl) pk) fun q => by cases q <;> rfl,
    congr (simulated_count (r := fun _ => false) (sg := false) (pr := true)
      (congr hp fun q => by cases q <;> rfl) pk) fun q => by cases q <;> rfl⟩

theorem reduction_bounded {A : G.Forger} {q} (h : G.Bounded A q) :
    G.C.PreBounded (G.reduction A) (qReduction q) q.sign q.presign := fun pk => by
  obtain ⟨hq, -, hs, hp, h1, h2⟩ := h pk
  have l := layers hq hs hp h1 h2 pk
  have w : ∀ {p n}, (G.simulated pk (A pk)).AtMost p n → (G.reduction A pk).AtMost p n := fun hp =>
    bind1 (sim1 (h := G.recordIssued) (fun q _ => (atMost_ask q).map _) hp []) fun _ => trivial
  exact ⟨fun t => w (l.1 t), w l.2.1, w l.2.2⟩

end

/-! ## The collision finder -/

abbrev is20 (x : Query) : Bool := x.tag = .H20

section
variable (C : Ctx)
theorem hash0 {t inp n} (h : t ≠ .H20) : AtMost (S := C.O) is20 (C.hash t inp n) 0 :=
  ((atMost_ask (S := C.O) (p := is20) ⟨t, inp⟩).mono (by simp [h])).map _
theorem digest1 (pk msg) : AtMost (S := C.O) is20 (C.digest pk msg) 1 :=
  (atMost_ask (S := C.O) (p := is20) ⟨.H20, _⟩).map _
theorem preSign0 (k pk r iv) : AtMost (S := C.O) is20 (C.preSign k pk r iv) 0 := by
  simp only [Ctx.preSign, Ctx.label, Ctx.h5, Ctx.hashComs, bind_eq, pure_eq]
  refine bind0 (hash0 C (by decide)) fun _ => bind0 (hash0 C (by decide)) fun _ => bind0 ?_ fun _ => bind0 ?_ fun _ =>
    bind0 ?_ fun _ => bind0 (hash0 C (by decide)) fun _ => AtMost.map (hash0 C (by decide)) _
  · unfold Ctx.uhash; split; trivial; exact hash0 C (by decide)
  · exact bind0 (atMost_mapList (n := 0) fun _ _ => hash0 C (by decide)) fun _ => hash0 C (by decide)
  · exact atMost_mapList (n := 0) fun _ _ => bind0 (hash0 C (by decide)) fun _ => AtMost.map (hash0 C (by decide)) _
theorem fresh0 (k pk) : AtMost (S := C.O) is20 (C.freshPresig k pk) 0 :=
  bind0 (atMost_bits _ _) fun _ => bind0 (atMost_bits _ _) fun _ => preSign0 C _ _ _ _
theorem grind0 (ch2 a mu n c) : AtMost (S := C.O) is20 (C.grind' ch2 a mu n c) 0 := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => unfold Ctx.grind'; refine bind0 (hash0 C (by decide)) fun _ => ?_; split; trivial; exact ih _
theorem challenge0 (ch2 a mu) : AtMost (S := C.O) is20 (C.challenge ch2 a mu) 0 := grind0 C _ _ _ _ _
theorem sign1 (k pk msg rho) : AtMost (S := C.O) is20 (C.sign' k pk msg rho) 1 := by
  simp only [Ctx.sign', Ctx.finish, bind_eq, pure_eq]
  exact bind1 (digest1 C _ _) fun _ => bind0 (hash0 C (by decide)) fun _ => bind0 (hash0 C (by decide)) fun _ =>
    bind0 (preSign0 C _ _ _ _) fun _ => (challenge0 C _ _ _).map _
end

theorem round20 (c ch2 mu a m) : AtMost (S := G.C.O) is20 (G.round2 c ch2 mu a m) 0 := by
  simp only [Group.round2, bind_eq, pure_eq]
  split; · exact atMost_pure _ _
  refine bind0 (challenge0 G.C _ _ _) fun _ => ?_
  split <;> trivial

theorem oracles_digests {A : Prog G.Api α} {n} (h : A.AtMost (topC (· = .H20) true false true) n) (k pk share keys s) :
    (A.simulate (G.oracles k pk share keys) s).AtMost is20 n := by
  refine sim1 (fun q s => ?_) h s
  cases q <;> simp only [oracles, bind_eq, pure_eq]
  case ro q => exact (atMost_ask (S := G.C.O) (p := is20) q).map _
  case expand => exact bind0 (lazily0 (coins0 G) _ _) fun _ => trivial
  case mask => exact bind0 (lazily0 (vec0 random0 _) _ _) fun _ => trivial
  case sign => exact bind1 (m := 1) (sign1 G.C _ _ _ _) fun _ => trivial
  case corrupt => split <;> trivial
  case presign =>
    split; · trivial
    refine bind0 (vec0 (atMost_bits _ _) _) fun _ => bind0 (expandAll0 G _ _ _ _ _) fun _ => bind0 random0 fun _ => ?_
    split; · trivial
    exact bind0 (fresh0 G.C _ _) fun _ => bind0 (vec0 (vec0 random0 _) _) fun _ =>
      bind0 (vec0 (vec0 random0 _) _) fun _ => trivial
  case round1 =>
    split; · trivial
    split; · trivial
    refine bind1 (m := 1) (digest1 G.C _ _) fun _ => ?_
    split; · trivial
    exact bind0 (masksOf0 G _ _ _ _ _) fun _ => trivial
  case round2 =>
    split; · trivial
    split; · trivial
    exact bind1 (m := 1) (digest1 G.C _ _) fun _ => bind0 (round20 _ _ _ _ _) fun _ => trivial

theorem finder_bounded {A : G.Forger} {q} (h : G.Bounded A q) :
    (G.collisionFinder A).AtMost (fun x : Query => x.tag = .H20) (qReduction q .H20 + q.sign + 1) := by
  have t (pk) : (A pk).AtMost (topC (· = .H20) true false true) (qReduction q .H20 + q.sign) := by
    obtain ⟨hq, -, hs, -, h1, h2⟩ := h pk
    exact congr (union (top_hash (hq _) h1 h2) hs) fun q => by cases q <;> first | rfl | exact Bool.or_false _
  simp only [collisionFinder, play, bind_eq, pure_eq]
  exact AtMost.bind (bind0 (keyGen0 G) fun kp => bind0 (deal0 G _) fun _ => bind0 (vec0 (vec0 (atMost_bits _ _) _) _) fun _ =>
    (oracles_digests (t kp.2) _ _ _ _ _).map _) fun _ => (digest1 G.C _ _).map _

end Faest.Thr.Count
