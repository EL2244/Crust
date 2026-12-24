import Model.PW.Stmt
/-! The calls that the dealers make. -/
namespace E2E.PW.Bd
open MM Fields Classical Skel Skel.Prog PF2

theorem map' {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (g : α → β) : Budget c (T.map g) n :=
  h.bind (m := 0) fun _ => trivial
theorem ask' {Q A α : Type} {c : Q → Nat} {q : Q} {f : A → Prog Q A α} {n : Nat} (h : c q ≤ n) (hf : ∀ a, Budget c (f a) 0) :
    Budget c (.ask q f) n := ⟨h, fun a => (hf a).mono (Nat.zero_le _)⟩
theorem one (x : Bytes) : Budget (fun _ => 1) (askH x) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem all : ∀ l : List Bytes, Budget (fun _ => 1) (askAll l) l.length
  | [] => trivial
  | x :: l => ((one x).bind fun _ => map' (all l) _).mono (by simp only [List.length_cons]; omega)
theorem mu (k : Key) (M : Bytes) : Budget (fun _ => 1) (muProg k M) 2 := (one _).bind (m := 1) fun _ => one _
theorem seedB (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) :
    Budget (fun _ => 1) (pickSeed E A μ ψ l) (33 * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ((one _).bind (m := 32 + 33 * l.length) fun y => ((all _).mono (m := 32) ?_).bind fun o => map' ih _).mono
      (by simp only [List.length_cons]; omega)
    simp only [pickPts, List.length_map, best32, List.length_take]; omega
theorem pickB (E k sh B V M ψ I) : Budget (fun _ => 1) (pickP E k sh B V M ψ I) 101 := by
  unfold pickP; split
  · trivial
  · refine (mu ..).bind (m := 99) fun μ => map' ((seedB ..).mono ?_) _
    simp only [List.length_zipIdx, List.length_map]; omega
theorem fin (E : Env) (k : FKey) (kr : KSt) (o : Sg) (msgs : List Bytes) : Budget (fun _ => 1) (finish E k kr o msgs) 3 := by
  unfold finish; split
  · split
    · trivial
    · unfold verifyProg; split
      · trivial
      · exact (mu ..).bind (m := 1) fun _ => map' (one _) _
  · trivial
theorem pts_len (u x) : (usePts u x).length ≤ 268 := by
  unfold usePts; split <;> simp only [tab, List.length_map, List.length_range] <;> omega
theorem lift2 {c : Q2 → Nat} {a : Nat} (C : ∀ x, c (.hash x) ≤ a) {α : Type} {T : Prog Bytes Y α} {n : Nat}
    (h : Budget (fun _ => 1) T n) : Budget c (liftH2 T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    have l := C x
    simp only [liftH2]
    refine ⟨by rw [Nat.mul_succ]; omega, fun r => ?_⟩
    cases r with
    | y y => exact (ih y (n := m) (h.2 y)).mono (by rw [Nat.mul_succ]; omega)
    | _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)

/-- A cost of a for each call of H and of t for each test. -/
structure Cost (c : Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP) → Nat) (a t : Nat) : Prop where
  h : ∀ x, c (.inl x) ≤ a
  read : ∀ j, c (.inr (.read j)) ≤ 0
  encResp : ∀ j s, c (.inr (.encResp j s)) ≤ 0
  test : ∀ j s x, c (.inr (.test j s x)) ≤ t
theorem cAsk : Cost isAsk 1 0 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
theorem cTry : Cost isTry 0 1 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
theorem each_bud {c : Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP) → Nat} {α β : Type} {f : α → TP β} {t : Nat} (h : ∀ x, Budget c (f x) t) :
    ∀ l : List α, Budget c (eachT f l) (t * l.length)
  | [] => trivial
  | x :: l => ((h x).bind fun _ => map' (each_bud h l) _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
attribute [local irreducible] text partY keyX usePts termA xOf cf slice xorY tab form pickP finish solved
section
variable {c : Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP) → Nat} {a t : Nat} (C : Cost c a t)
include C
theorem liftT_bud {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget c (liftT T) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := h.1; omega⟩
    have l := C.h x
    simp only [liftT]
    refine ⟨by rw [Nat.mul_succ]; omega, fun r => ?_⟩
    cases r with
    | inl y => exact (ih y (n := m) (h.2 y)).mono (by rw [Nat.mul_succ]; omega)
    | inr _ => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem try_bud (j s y x z) : Budget c (tryT j s y x z) t := by
  unfold tryT; split
  · trivial
  · split
    · trivial
    · refine ask' (C.test ..) fun r => ?_
      split
      · trivial
      · exact budget_fail _ _
theorem serveY_bud (B V b y i w) : Budget c (serveY B V b y i w) (a * (QH.job b i w).isHash + t * 128) := by
  cases w with
  | part I j =>
    simp only [serveY, QH.isHash]; split
    · exact (map' (liftT_bud C ((all _).mono (pts_len ..))) _).mono (Nat.le_add_right ..)
    · refine ask' (Nat.le_trans (C.encResp ..) (Nat.zero_le _)) fun r => ?_
      split
      · trivial
      · exact budget_fail _ _
  | encResp I j =>
    simp only [serveY, QH.isHash]; split
    · exact (map' (liftT_bud C ((all _).mono (pts_len ..))) _).mono (Nat.le_add_right ..)
    · refine ask' (Nat.le_trans (C.encResp ..) (Nat.zero_le _)) fun r => ?_
      split
      · trivial
      · exact budget_fail _ _
  | key I g x => simp only [serveY]; exact (map' (try_bud C ..) _).mono (by omega)
  | chk I j ys =>
    simp only [serveY]; split
    · exact budget_fail _ _
    · next l =>
      refine (map' (each_bud (fun _ => try_bud C ..) _) _).mono (Nat.le_trans (Nat.mul_le_mul_left t ?_) (Nat.le_add_left ..))
      rw [List.length_zipIdx]
      exact Nat.le_trans (List.length_filter_le _ V.W) (by omega)
  | _ => simp only [serveY]; trivial
theorem serve_bud (dat E k sh s b B V κ i w) :
    Budget c (serve (srcV dat) E k sh s b B V κ i w) (a * ((QH.job b i w).isHash + 101) + t * 128) := by
  have late := (serveY_bud C B V b · i w)
  have up : a * (QH.job b i w).isHash + t * 128 ≤ a * ((QH.job b i w).isHash + 101) + t * 128 := by rw [Nat.mul_add]; omega
  cases w with
  | psi I M =>
    simp only [serve]; split
    · split
      · trivial
      · exact budget_fail _ _
    · split
      · exact budget_fail _ _
      · exact fun _ _ => trivial
  | test I cs =>
    simp only [serve]; split
    · refine ((liftT_bud C (pickB ..)).bind (m := 0) fun o => ?_).mono (by rw [Nat.mul_add]; omega)
      split
      · exact budget_fail _ _
      · split
        · split
          · trivial
          · exact budget_fail _ _
        · refine map' (ask' (C.read _) fun r => ?_) _
          split
          · trivial
          · exact budget_fail _ _
    · exact budget_fail _ _
  | _ =>
    simp only [serve]; split
    · split
      · exact budget_fail _ _
      · exact (map' (late _) _).mono up
    · exact budget_fail _ _
theorem deal_bud (dat E k n s q) : Budget c (deal (srcV dat) E k n s q) (a * (q.isHash + 101 * q.isMsg) + t * (128 * q.isMsg)) := by
  cases q with
  | hash x => exact (map' (liftT_bud C (one x)) _).mono (by simp [QH.isHash, QH.isMsg])
  | kg q => exact fun _ _ => trivial
  | sample f K H xk =>
    simp only [deal]; split
    · exact budget_fail _ _
    · exact fun _ _ => trivial
  | ready b V =>
    simp only [deal]; split
    · split
      · exact budget_fail _ _
      · exact fun _ _ => trivial
    · exact budget_fail _ _
  | job b i w =>
    simp only [deal]; split
    · split
      · exact serve_bud C ..
      · exact budget_fail _ _
    · exact budget_fail _ _
end

theorem ideal_bud (m q) : Budget (fun _ => 1) ((rowPool 0).ideal (univ Y) m q) (isAsk q) := by
  rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · exact fun _ _ => trivial
  · simp only [TPool.ideal]; split
    · trivial
    · exact fun _ _ => trivial
  · trivial
section
variable {c : Q2 → Nat} {a t : Nat} (h : ∀ q, q.isHash = 0 → c q ≤ t) (h' : ∀ x, c (.hash x) ≤ a)
include h h'
attribute [local irreducible] serveY tbLaw in
theorem lowJob_bud (E s b B V i w) : Budget c (lowJob E s b B V i w) (a * (QH.job b i w).isHash + t) := by
  have late := fun y => lift2 h' (Budget.via ideal_bud ((serveY_bud cAsk B V b y i w).mono
    (m := (QH.job b i w).isHash) (by omega)) s.m)
  cases w with
  | psi I M =>
    simp only [lowJob]; split
    · trivial
    · refine ask' (Nat.le_trans (h _ rfl) (Nat.le_add_left ..)) fun r => ?_
      split
      · trivial
      · exact budget_fail _ _
  | test I cs =>
    simp only [lowJob]; split
    · split
      · trivial
      · refine ask' (Nat.le_trans (h _ rfl) (Nat.le_add_left ..)) fun r => ?_
        split
        · exact fun _ _ => trivial
        · exact budget_fail _ _
    · exact budget_fail _ _
  | _ =>
    simp only [lowJob]; split
    · refine (late _).bind fun r => ?_
      split
      · exact ask' (h _ rfl) fun _ => trivial
      · trivial
    · exact budget_fail _ _
theorem low_bud (E s q) : Budget c (low E s q) (a * q.isHash + t * q.isMsg) := by
  cases q with
  | hash x =>
    refine ask' (Nat.le_trans (h' _) (by simp [QH.isHash])) fun r => ?_
    split
    · trivial
    · exact budget_fail _ _
  | kg q =>
    refine ask' (Nat.le_trans (h _ rfl) (by simp [QH.isMsg])) fun r => ?_
    split
    · trivial
    · exact budget_fail _ _
  | sample f K H xk =>
    refine ask' (Nat.le_trans (h _ rfl) (by simp [QH.isMsg])) fun r => ?_
    split
    · trivial
    · exact budget_fail _ _
  | ready b V => trivial
  | job b i w =>
    simp only [low]; split
    · exact (lowJob_bud h h' ..).mono (by simp [QH.isMsg])
    · exact budget_fail _ _
end

theorem _root_.E2E.PW.bud : StBud :=
  ⟨fun E s q => ⟨(low_bud (a := 1) (t := 0) (fun _ h => Nat.le_of_eq h) (fun _ => Nat.le_refl _) E s q).mono (by omega),
    (low_bud (a := 0) (t := 1) (fun q _ => by cases q <;> simp [Q2.isMsg]) (fun _ => Nat.le_refl _) E s q).mono (by omega)⟩,
   fun dat E k n s q => ⟨(deal_bud cAsk dat E k n s q).mono (by omega), (deal_bud cTry dat E k n s q).mono (by omega)⟩,
   fun E k kr o l => ⟨liftT_bud cAsk (fin E k kr o l), liftT_bud cTry (fin E k kr o l)⟩⟩

end E2E.PW.Bd
