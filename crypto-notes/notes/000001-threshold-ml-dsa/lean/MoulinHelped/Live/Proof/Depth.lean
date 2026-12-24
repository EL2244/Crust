import MoulinHelped.Live.Faithful
open MoulinMajority
open Moulin MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {S α β O Q : Type} {R : Q → Type}

def Short : Program S α → ℕ → Prop
  | .step _ k, n => 0 < n ∧ ∀ r, Short (k r) (n - 1)
  | _, _ => True
namespace Short
variable {p : Program S α} {n m : ℕ}
theorem mono (h : Short p n) (l : n ≤ m) : Short p m := by
  induction p generalizing n m with
  | step c k ih => exact ⟨h.1.trans_le l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l 1)⟩
  | _ => trivial
theorem pure (a : α) (n) : Short (Pure.pure a : Program S α) n := trivial
theorem bind {f : α → Program S β} (h : Short p n) (hf : ∀ a, Short (f a) m) : Short (p >>= f) (n + m) := by
  induction p generalizing n with
  | done a => exact (hf a).mono (Nat.le_add_left ..)
  | fail => trivial
  | step c k ih => exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem then' {f : α → Program S β} (h : Short p n) (hf : ∀ a, Short (f a) 0) : Short (p >>= f) n := h.bind hf
theorem map (f : α → β) (h : Short p n) : Short (f <$> p) n := h.then' fun _ => trivial
theorem par {q : Program S β} (h : Short p n) (h' : Short q n) : Short (p.par q) n := by
  induction p generalizing q n with
  | done a => exact h'.map _
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b => exact map (p := .step c k) _ h
    | fail => trivial
    | step c' k' => exact ⟨h.1, fun r => ih _ (h.2 _) (h'.2 _)⟩
theorem all [Zero α] {k : ℕ} {p : ℕ → Program S α} (h : ∀ i, Short (p i) n) : Short (MoulinHelped.all k p) n := by
  refine map _ ?_
  induction List.range k with
  | nil => trivial
  | cons i l ih => exact ((h i).par ih).map _
theorem need (p : Prop) : Short (MoulinHelped.need p : Program S Unit) 0 := by unfold MoulinHelped.need; split_ifs <;> trivial
variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem claims (mask k p) (v : ℕ → S) : Short (openRelations mask k p v) 1 := ⟨one_pos, fun _ => trivial⟩
omit [Module Fp S] [One S] in
theorem tell (k p) (v : ℕ → S) : Short (reveal k p v) 1 := (claims ..).map _
omit [Module Fp S] [One S] in
theorem masked (b k p) (v : ℕ → S) : Short (maskedOpen b k p v) 1 := (claims ..).map _
omit [Module Fp S] [One S] in
theorem times (k) (x y : ℕ → S) : Short (mulShared k x y) 1 := masked ..
omit [Module Fp S] [One S] in
theorem round : ∀ l : List (S × S), Short (mergeRound l) 1
  | _ :: _ :: l => ((times ..).par (round l)).map _
  | [] => trivial
  | [_] => trivial
omit [Module Fp S] [One S] in
theorem rounds : ∀ (n) (l : List (S × S)), Short (mergeRounds n l) n
  | 0, _ => trivial
  | n + 1, l => ((round l).bind (rounds n)).mono (by omega)
theorem less (x : Num S) (k) : Short (x.less k) 5 := (rounds ..).map _
omit [Module Fp S] [One S] in
theorem good (k) (lt : ℕ → S) : Short (revealBits k lt) 1 := (tell ..).then' fun _ => (need _).then' fun _ => trivial
omit [Module Fp S] [One S] in
theorem join (st) (m : ℕ → S) : Short (monomials st m) 1 := (times ..).then' fun _ => trivial
theorem hot (x : Num S) : Short x.oneHot 2 := ((join ..).bind (join _)).then' fun _ => trivial
attribute [local irreducible] Num.less Num.oneHot revealBits
theorem coins (K) (b : ℕ → ℕ → S) : Short (noiseAndMasks K b) 7 := by
  unfold noiseAndMasks
  refine bind (n := 1) (m := 6) (all fun _ => times ..) fun p => ?_
  refine bind (n := 5) (m := 1) (par (all fun n => ?_) (all fun _ => (hot _).mono (by omega))) fun ⟨lt, hot⟩ => ?_
  · dsimp only
    split_ifs <;> exact less ..
  · exact then' (par (good ..) (all fun _ => masked ..)) fun ⟨_, _⟩ => pure ..
theorem block (e cx : ℕ → S) : Short (nonceBlock e cx) 2 := by
  unfold nonceBlock
  exact bind (n := 1) (m := 1) (times ..) fun _ => tell ..
theorem batching (r) (kept e : ℕ → S) (K live) : Short (batchProgram r kept e K live) 7 := by
  unfold batchProgram
  refine then' (par (mono (n := 3) ?_ (by omega)) (coins ..)) fun ⟨⟨_, _, _⟩, _⟩ => pure ..
  refine bind (n := 2) (m := 1) (all fun _ => block ..) fun y => ?_
  exact then' (all fun _ => masked ..) fun _ => pure ..
theorem gram (r) (s : ℕ → S) : Short (MoulinHelped.gram r s) 2 := by
  unfold MoulinHelped.gram
  exact bind (n := 1) (m := 1) (masked ..) fun _ => then' (masked ..) fun _ => pure ..
theorem trits (k) (a : ℕ → S) : Short (MoulinHelped.trits k a) 2 := by
  unfold MoulinHelped.trits
  exact bind (n := 1) (m := 1) (times ..) fun _ => then' (tell ..) fun _ => then' (need _) fun _ => pure ..
theorem keyTest (r) (c : ℕ → Num S) (x) : Short (MoulinHelped.keyTest r c x) 6 := by
  unfold MoulinHelped.keyTest
  refine bind (n := 1) (m := 5) (tell ..) fun _ => ?_
  exact bind (n := 4) (m := 1) (all fun _ => (rounds ..).map _) fun _ => masked ..
theorem making (r) (kept e : ℕ → S) : Short (keygenProgram r kept e) 13 := by
  unfold keygenProgram
  refine bind (n := 7) (m := 6) (par (mono (n := 4) ?_ (by omega)) (all fun _ => ?_)) fun ⟨⟨_, _, _⟩, _⟩ => ?_
  · exact bind (n := 2) (m := 2) (trits ..) fun _ => par ((masked ..).mono (by omega)) (gram ..)
  · refine bind (n := 1) (m := 6) (times ..) fun _ => ?_
    exact bind (n := 5) (m := 1) (less ..) fun _ => then' (good ..) fun _ => pure ..
  · exact bind (n := 0) (m := 6) (need _) fun _ => then' (keyTest ..) fun _ => pure ..
end Short
theorem short_plan (t : Task G) (e live) : Short (t.plan.program e live) 13 := by
  rcases t with ρ | ⟨S, key, K, k, w⟩ | ⟨S, key, ρ⟩
  exacts [.making .., (Short.batching ..).mono (by omega), .making ..]

def Deep : PartySteps G O Q R α → ℕ → Prop
  | .send _ k, n => 0 < n ∧ ∀ r l, Deep (k r l) (n - 1)
  | .ask _ k, n => ∀ y, Deep (k y) n
  | _, _ => True
namespace Deep
variable {p : PartySteps G O Q R α} {n m : ℕ}
theorem mono (h : Deep p n) (l : n ≤ m) : Deep p m := by
  induction p generalizing n m with
  | send c k ih => exact ⟨h.1.trans_le l, fun r y => ih r y (h.2 r y) (Nat.sub_le_sub_right l 1)⟩
  | ask x k ih => exact fun y => ih y (h y) l
  | _ => trivial
theorem bind {f : α → PartySteps G O Q R β} (h : Deep p n) (hf : ∀ a, Deep (f a) m) : Deep (p >>= f) (n + m) := by
  induction p generalizing n with
  | done a => exact (hf a).mono (Nat.le_add_left ..)
  | fail => trivial
  | send c k ih => exact ⟨by have := h.1; omega, fun r y => (ih r y (h.2 r y)).mono (by have := h.1; omega)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem then' {f : α → PartySteps G O Q R β} (h : Deep p n) (hf : ∀ a, Deep (f a) 0) : Deep (p >>= f) n := h.bind hf
theorem free {f : α → PartySteps G O Q R β} (h : Deep p 0) (hf : ∀ a, Deep (f a) m) : Deep (p >>= f) m := Nat.zero_add m ▸ h.bind hf
theorem one {f : α → PartySteps G O Q R β} (h : Deep p 1) (hf : ∀ a, Deep (f a) m) : Deep (p >>= f) (m + 1) := Nat.add_comm 1 m ▸ h.bind hf
theorem map (f : α → β) (h : Deep p n) : Deep (f <$> p) n := h.then' fun _ => trivial
theorem flight (s : Outgoing G O) : Deep (exchange s : PartySteps G O Q R _) 1 := ⟨one_pos, fun _ _ => trivial⟩
theorem require (p : Prop) : Deep (MoulinHelped.require p : PartySteps G O Q R _) 0 := by unfold MoulinHelped.require; split_ifs <;> trivial
theorem fitted (s f l) : Deep (MoulinHelped.fitted s f l : PartySteps G O Q R _) 0 := by unfold MoulinHelped.fitted; cases fit G.point s f l <;> trivial
theorem listing (i s e x st) : Deep (MoulinHelped.listing i s e x st : PartySteps G O Q R _) 1 := (flight _).map _
theorem ask (x : Ask) : Deep (MoulinHelped.ask x : PostCommit G _) 0 := fun _ => trivial
variable (t : Task G) (i : Party G)
theorem opened (x st) : Deep (openChecked t i x st) 1 := (listing ..).then' fun _ => (fitted ..).then' fun _ => trivial
theorem spread (c x more st) : Deep (openBatched t i c x more st) 2 :=
  one (flight _) fun _ => free (fitted ..) fun _ => (listing ..).then' fun _ => (fitted ..).then' fun _ => trivial
theorem loading (key word told) : Deep (openMaskedKey t i key word told) 2 := (spread ..).then' fun _ => (ask _).then' fun _ => trivial
theorem signing (p ts m) : Deep (MoulinHelped.signing t i p ts m) 6 :=
  free (ask _) fun _ => one (flight _) fun _ => bind (n := 2) (m := 3) (spread ..) fun _ => free (ask _) fun _ => free (require _) fun _ =>
    one (opened ..) fun _ => one (opened ..) fun _ => free (require _) fun _ => ⟨one_pos, fun _ _ => trivial⟩
theorem tagTest (of n x s more) : Deep (MoulinHelped.tagTest t i of n x s more) 4 :=
  have l (x st) : Deep (do pure ((← MoulinHelped.fitted t.testers (t.degree true) (← MoulinHelped.listing i t.testers t.testers x st)) 0) : PostCommit G Vals) 1 :=
    (listing ..).then' fun _ => (fitted ..).then' fun _ => trivial
  one (l ..) fun _ => one (l ..) fun _ => one (l ..) fun _ => (l ..).then' fun _ => require _
theorem keyTests (rid r) : Deep (Live.keyTests t i rid r) 7 :=
  one (opened ..) fun _ => free (ask _) fun _ => free (ask _) fun _ => bind (n := 2) (m := 4) (spread ..) fun _ => free (require _) fun _ =>
    free (require _) fun _ => tagTest ..
theorem summed (l n x st own holds) : Deep (MoulinHelped.summed l n x st own holds : PostCommit G Vals) 1 := (flight _).map _
theorem fastSigning (p ts m) : Deep (MoulinHelped.fastSigning t i p ts m) 4 :=
  free (ask _) fun _ => one (summed ..) fun _ => free (ask _) fun _ => free (require _) fun _ => one (summed ..) fun _ => one (summed ..) fun _ =>
    (summed ..).then' fun _ => trivial
theorem coin (x) : Deep (openCoin t i x) 1 := (listing ..).then' fun _ => (fitted ..).then' fun _ => trivial
theorem shows (P : Plan) (p : Program Affine β) : ∀ at' seen k x n, Short p n → Deep (P.openings t i p at' seen k x) n := by
  induction p with
  | step c k ih => exact fun _ _ _ _ n h => ⟨h.1, fun _ _ => ih _ _ _ _ _ _ (h.2 _)⟩
  | _ => exact fun _ _ _ _ _ _ => trivial
theorem check (P : Plan) (l n) : Deep (P.check t i l n) 6 :=
  one (coin ..) fun _ => one ((flight _).then' fun _ => trivial) fun _ => one (coin ..) fun _ => one ((flight _).then' fun _ => trivial) fun _ =>
    one (coin ..) fun _ => free (require _) fun _ => (listing ..).then' fun _ => free (fitted ..) fun _ => free (require _) fun _ =>
      (fitted ..).then' fun _ => trivial
theorem packShows (r) (p : Program Affine β) : ∀ n seen u, Deep (openings t i r p n seen u) (11 - n + 1) := by
  induction p with
  | step c k ih =>
    intro n seen u
    rw [openings]
    by_cases h : n < 11
    · rw [if_pos h]; exact ⟨by omega, fun _ _ => (ih _ _ _ _).mono (by omega)⟩
    · rw [if_neg h]; exact ⟨by omega, fun _ _ => by dsimp only; split_ifs <;> trivial⟩
  | _ => exact fun _ _ _ => trivial
theorem packCheck (l l') : Deep (Packed.check t i l l') 6 :=
  one (listing ..) fun _ => free (fitted ..) fun _ => free (require _) fun _ => one ((flight _).then' fun _ => trivial) fun _ =>
    one (coin ..) fun _ => one ((flight _).then' fun _ => trivial) fun _ => one (coin ..) fun _ => free (require _) fun _ =>
      (listing ..).then' fun _ => free (fitted ..) fun _ => free (fitted ..) fun _ => require _
theorem member : Deep (t.plan.party t i) 23 := by
  refine one (flight _) fun _ => ?_
  split_ifs
  · exact mono (n := 17) (one (flight _) fun _ => one (flight _) fun _ => free (require _) fun _ => bind (n := 8) (m := 7) (packShows ..)
      fun _ => bind (n := 6) (m := 1) (packCheck ..) fun _ => (flight _).then' fun _ => (require _).then' fun _ => trivial) (by omega)
  · exact one (flight _) fun _ => one (flight _) fun _ => free (require _) fun _ => bind (n := 13) (m := 7)
      (shows _ _ _ _ _ _ _ _ _ (short_plan ..)) fun _ => bind (n := 6) (m := 1) (check ..) fun _ => (flight _).then' fun _ => trivial
  · exact mono (n := 2) (one (flight _) fun _ => (flight _).then' fun _ => trivial) (by omega)
end Deep
end MoulinHelped.Live
