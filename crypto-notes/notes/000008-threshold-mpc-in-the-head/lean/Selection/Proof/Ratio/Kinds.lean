import Selection.Spec.HiddenKinds
import Selection.Proof.Ratio.Log
/-! Hidden calls, for sessions of several kinds. -/
namespace Selection.Ratio
open Faest Scheme
open Faest.Prog hiding pure bind
variable {κ n : Nat} {α β : Type}

theorem expect_vec_cons (p : P0 α) (m : Nat) (g : List α → Rat) :
    (vec p (m + 1)).expect (fun v => g v.toList) = p.expect fun a => (vec p m).expect fun v => g (a :: v.toList) := by
  induction m generalizing g with
  | zero => simp [vec, expect_bind]
  | succ m ih =>
    have e (g : List α → Rat) (k) : (vec p (k + 1)).expect (fun v => g v.toList) =
        (vec p k).expect fun v => p.expect fun a => g (v.toList ++ [a]) := by
      simp only [vec, expect_bind, expect_pure, Vector.toList_push]
    rw [e, ih fun l => p.expect fun a => g (l ++ [a])]
    exact congrArg _ (funext fun a => (e (fun l => g (a :: l)) m).symm)

variable {S : Scheme} {Kind X : Type}

/-- Serve sessions from a list, and collect the hidden calls of the kinds that were named. -/
def collect (τ : X → S.Row × S.Triple) (hid : Kind → X → List (Call κ n)) :
    Handler (S.AskSig Kind) S.O (List X × List (Call κ n))
  | .fn q, s => .query q fun a => .pure (a, s)
  | .session _, ([], H) => .pure (none, [], H)
  | .session k, (x :: xs, H) => .pure (some (τ x), xs, H ++ hid k x)

variable (τ : X → S.Row × S.Triple) (hid : Kind → X → List (Call κ n)) (f : S.Others)

def sessionOf (triple : Option S.Ch → Prog S.O S.Triple) : P0 (S.Row × S.Triple) :=
  (vec (bits S.h) S.c).bind fun R => (withFns f (S.sel R)).bind fun ch => (withFns f (triple ch)).bind fun t => .pure (R, t)

theorem ask_session (triple : Kind → Option S.Ch → Prog S.O S.Triple) (k m) (g) :
    (withFns f (S.askOracles triple (.session k) (m + 1))).expect g =
      (sessionOf f (triple k)).expect fun a => g (some a, m) := by
  simp [askOracles, sessionOf, expect_bind]

theorem collect_le {E : Cipher κ n} {s : P0 X} {triple : Kind → Option S.Ch → Prog S.O S.Triple}
    (h : ∀ k (G : S.Row × S.Triple → Rat), (∀ a, 0 ≤ G a) →
      s.expect (fun x => weight E (hid k x) * G (τ x)) ≤ (sessionOf f (triple k)).expect G)
    {g : Bool → Rat} (hg : ∀ b, 0 ≤ g b) (D : Prog (S.AskSig Kind) Bool) (m : Nat) (H) :
    (vec s m).expect (fun xs => (withFns f (D.simulate (collect τ hid) (xs.toList, H))).expect
      fun r => weight E r.2.2 * g r.1) ≤
    weight E H * (withFns f (D.simulate (S.askOracles triple) m)).expect fun r => g r.1 := by
  induction D generalizing m H with
  | pure a => simp
  | unif j k ih =>
    simp only [simulate_unif, withFns_unif, expect_unif, expect_avg_comm, ← avg_mul_left]
    exact avg_mono fun i => ih i m H
  | query q k ih =>
    cases q with
    | fn q => exact ih _ m H
    | session c =>
      cases m with
      | zero => exact ih none 0 H
      | succ m =>
        rw [expect_vec_cons s m fun l => (withFns f (simulate (collect τ hid) _ (l, H))).expect _]
        simp only [simulate_query, withFns_bind, expect_bind]
        rw [ask_session]
        have e (x l) : collect τ hid (.session c) (x :: l, H) = .pure (some (τ x), l, H ++ hid c x) := rfl
        simp only [e, withFns_pure, expect_pure]
        have h1 := expect_mono s fun x => ih (some (τ x)) m (H ++ hid c x)
        refine Rat.le_trans h1 ?_
        simp only [weight_append, Rat.mul_assoc, expect_mul_left]
        refine Rat.mul_le_mul_of_nonneg_left ?_ (weight_nonneg E H)
        have h2 := h c (fun a => (withFns f ((k (some a)).simulate (S.askOracles triple) m)).expect fun r => g r.1)
          fun _ => expect_nonneg _ fun r => hg r.1
        exact h2

theorem collect_eq {s : P0 X} {triple : Kind → Option S.Ch → Prog S.O S.Triple}
    (h : ∀ k (G : S.Row × S.Triple → Rat), s.expect (fun x => G (τ x)) = (sessionOf f (triple k)).expect G)
    (g : Bool → Rat) (D : Prog (S.AskSig Kind) Bool) (m : Nat) (H) :
    (vec s m).expect (fun xs => (withFns f (D.simulate (collect τ hid) (xs.toList, H))).expect fun r => g r.1) =
    (withFns f (D.simulate (S.askOracles triple) m)).expect fun r => g r.1 := by
  induction D generalizing m H with
  | pure a => simp
  | unif j k ih => simp only [simulate_unif, withFns_unif, expect_unif, expect_avg_comm, ih]
  | query q k ih =>
    cases q with
    | fn q => exact ih _ m H
    | session c =>
      cases m with
      | zero => exact ih none 0 H
      | succ m =>
        rw [expect_vec_cons s m fun l => (withFns f (simulate (collect τ hid) _ (l, H))).expect _]
        simp only [simulate_query, withFns_bind, expect_bind]
        rw [ask_session]
        rw [← h c fun a => (withFns f ((k (some a)).simulate (S.askOracles triple) m)).expect fun r => g r.1]
        exact congrArg _ (funext fun x => ih (some (τ x)) m (H ++ hid c x))

def serve : Handler (S.AskSig Kind) S.O (List (S.Row × S.Triple))
  | .fn q, l => .query q fun a => .pure (a, l)
  | .session _, l => .pure (l.head?, l.tail)

theorem inAdvance_eq (D : S.Asker Kind) (pk ss) :
    S.inAdvance D pk ss = ((D pk).simulate serve ss).bind fun r => .pure r.1 := by
  have : ∀ h : Handler (S.AskSig Kind) S.O _, h = serve → ((D pk).simulate h ss).bind (fun r => .pure r.1) =
    ((D pk).simulate serve ss).bind fun r => .pure r.1 := fun _ e => e ▸ rfl
  exact this _ (by funext q l; cases q <;> rfl)

theorem clashes_sublist {H H' Q : List (Call κ n)} (h : H.Sublist H') (hc : clashes H Q = true) :
    clashes H' Q = true := by
  rw [clashes_iff] at *
  exact hc.imp (mt fun p => p.sublist h) fun ⟨c, hc, r⟩ => ⟨c, h.subset hc, r⟩

theorem collect_clash (C : CipherIn S.O κ n) {all : X → List (Call κ n)} (h : ∀ k x, (hid k x).Sublist (all x))
    (D : Prog (S.AskSig Kind) Bool) (xs H H' Q) (hH : (H ++ xs.flatMap all).Sublist H') :
    (withFns f (loggedFrom C (D.simulate (collect τ hid) (xs, H)) Q)).expect
      (fun r => ind (clashes r.1.2.2 r.2 = true)) ≤
    (withFns f (loggedFrom C (D.simulate serve (xs.map τ)) Q)).expect fun r => ind (clashes H' r.2 = true) := by
  induction D generalizing xs H Q with
  | pure a => exact ind_mono (clashes_sublist ((List.sublist_append_left ..).trans hH))
  | unif j k ih =>
    simp only [loggedFrom, simulate_unif, withFns_unif, expect_unif]
    exact avg_mono fun i => ih i xs H Q hH
  | query q k ih =>
    cases q with
    | fn q => exact ih _ xs H _ hH
    | session c =>
      cases xs with
      | nil => exact ih none [] H Q hH
      | cons x xs =>
        refine ih (some (τ x)) xs (H ++ hid c x) Q (List.Sublist.trans ?_ hH)
        rw [List.flatMap_cons, List.append_assoc]
        exact ((h c x).append_right _).append_left _

variable (T : Transcripts S κ n) (C : CipherIn S.O κ n)

abbrev Full := ((S.Row × S.Triple) × T.Seen) × T.Further

def fullSession (pk : S.PK) (w : S.Key) : Prog S.O (Full T) :=
  (T.idealSession pk w).bind fun x => (coinsOnly (T.further x.2)).bind fun b => .pure (x, b)

theorem draw_early (pk w m Q) (G : List (S.Row × S.Triple) → List (Call κ n) → List (Call κ n) → Rat) :
    (withFns f (loggedFrom C (vec (fullSession T pk w) m) Q)).expect (fun r =>
      G (r.1.toList.map (·.1.1)) (r.1.toList.flatMap fun x => T.hidden pk w x.1.2 x.2) r.2) =
    (withFns f (loggedFrom C (vec (T.idealSession pk w) m) Q)).expect fun r =>
      (T.allHidden pk w (r.1.toList.map (·.2))).expect fun H => G (r.1.toList.map (·.1)) H r.2 := by
  induction m generalizing G with
  | zero => simp [vec, expect_allHidden_nil]
  | succ m ih =>
    simp only [vec, loggedFrom_bind, withFns_bind, expect_bind, loggedFrom_pure, withFns_pure, expect_pure,
      Vector.toList_push, List.map_append, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, fullSession, loggedFrom_coinsOnly, withFns_coinsOnly,
      expect_allHidden_snoc, hiddenAt]
    refine (ih fun l H Q => (withFns f (loggedFrom C (T.idealSession pk w) Q)).expect fun a =>
      (T.further a.1.2).expect fun b => G (l ++ [a.1.1]) (H ++ T.hidden pk w a.1.2 b) a.2).trans ?_
    congr 1; funext r
    exact expect_comm ..

variable (V : Kind → T.Variant)

def namedKinds (qp : Nat) (D : S.Asker Kind) : Prog S.O (Bool × List (Call κ n)) :=
  S.gen.bind fun k => (vec (fullSession T k.1 k.2) qp).bind fun xs =>
    ((D k.1).simulate (collect (·.1.1) fun c (x : Full T) => (V c).hidden k.1 k.2 x.1.2 x.2) (xs.toList, [])).bind
      fun r => .pure (r.1, r.2.2)

variable {T C V} {sim : S.Simulator} {pre : Kind → S.PK → S.Key → Prog S.O S.Presig}

theorem kinds_clash (hs : ∀ k pk w v β, ((V k).hidden pk w v β).Sublist (T.hidden pk w v β)) (E qp D) :
    (withFns (C.fns E) (C.logged (namedKinds T V qp D))).expect (fun r => ind (clashes r.1.2 r.2 = true)) ≤
      T.clashProb C E qp (S.inAdvance D) := by
  simp only [Transcripts.clashProb, Transcripts.idealWorld, namedKinds, prob_eq, logged_eq, loggedFrom_bind, bind_eq,
    pure_eq, withFns_bind, expect_bind, loggedFrom_pure, withFns_pure, expect_pure, inAdvance_eq]
  refine expect_mono _ fun k => ?_
  refine Rat.le_trans (expect_mono _ fun r => collect_clash _ _ _ C (fun c x => hs c k.1.1 k.1.2 x.1.2 x.2) _ _ _ _ _
    (List.Sublist.refl _)) (le_of_eq' ?_)
  refine (draw_early (C.fns E) T C k.1.1 k.1.2 qp k.2 fun l H Q =>
    (withFns (C.fns E) (loggedFrom C ((D k.1.1).simulate serve l) Q)).expect fun r => ind (clashes H r.2 = true)).trans ?_
  congr 1; funext r
  exact expect_comm ..

theorem expect_askGame (f triple qp) (D : S.Asker Kind) (g : Bool → Rat) :
    (withFns f (S.askGame triple qp D)).expect g = (withFns f S.gen).expect fun k =>
      (withFns f ((D k.1).simulate (S.askOracles fun c => triple c k.1 k.2) qp)).expect fun r => g r.1 := by
  simp [askGame, expect_bind]

theorem kinds_ideal (h : ∀ k, (T.vary (V k) (pre k)).Fit C sim) {E} (hE : E.Valid) (qp D) (g : Bool → Rat) :
    (withFns (C.fns E) (namedKinds T V qp D)).expect (fun r => g r.1) =
      (withFns (C.fns E) (S.askGame (fun _ pk _ => sim pk) qp D)).expect g := by
  simp only [expect_askGame, namedKinds, withFns_bind, expect_bind, withFns_pure, expect_pure, withFns_vec]
  refine expect_congr_on (all_mass_pos _) fun k hk => collect_eq _ _ _ (fun c G => ?_) g _ qp []
  simp only [fullSession, sessionOf, Transcripts.idealSession, bind_eq, pure_eq, withFns_bind, expect_bind,
    withFns_pure, expect_pure, withFns_vec, withFns_bits, withFns_coinsOnly, expect_const]
  congr 1; funext R; congr 1; funext ch
  refine Eq.trans ?_ ((h c E k.1 k.2 ch hE hk).ideal fun t => G (R, t)).symm
  simp only [bind_eq, withFns_bind, withFns_coinsOnly, expect_bind]; rfl

theorem kinds_real (h : ∀ k, (T.vary (V k) (pre k)).Fit C sim) {E} (hE : E.Valid) (qp D) (g : Bool → Rat)
    (hg : ∀ b, 0 ≤ g b) : (withFns (C.fns E) (namedKinds T V qp D)).expect (fun r => weight E r.2 * g r.1) ≤
      (withFns (C.fns E) (S.askGame (fun k => (S.withPre (pre k)).realTriple) qp D)).expect g := by
  simp only [expect_askGame, namedKinds, withFns_bind, expect_bind, withFns_pure, expect_pure, withFns_vec]
  refine expect_mono_on (all_mass_pos _) fun k hk =>
    Rat.le_trans (collect_le _ _ _ (triple := fun c => (S.withPre (pre c)).realTriple k.1 k.2)
      (fun c G hG => ?_) hg _ qp []) (le_of_eq' ?_)
  · simp only [fullSession, sessionOf, Transcripts.idealSession, bind_eq, pure_eq, withFns_bind, expect_bind,
      withFns_pure, expect_pure, withFns_vec, withFns_bits, withFns_coinsOnly, expect_mul_right, expect_mul_left]
    exact expect_mono _ fun R => expect_mono _ fun ch =>
      session_dominated (h c E k.1 k.2 ch hE hk) (fun t => G (R, t)) fun _ => hG _
  · simp [weight, ind_true, Cipher.Holds]

theorem hiddenCallsKinds : HiddenCallsKinds := by
  intro S κ n C T sim Kind pre V h hs qp D
  exact adv_le_clash C (namedKinds T V qp D) (fun E hE => kinds_ideal h hE qp D) (fun E hE => kinds_real h hE qp D)
    fun E => kinds_clash hs E qp D

theorem inAdvanceCalls : InAdvanceCalls := by
  intro S Kind D P pk ss q h
  rw [inAdvance_eq]
  refine AtMost.map ?_ _
  generalize D pk = p at h
  induction p generalizing ss q with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i _ _ (h i)
  | query x k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 h
    cases x with
    | fn x => exact atMost_query.2 ⟨h1, fun r => ih r _ _ (h2 r)⟩
    | session c => exact ih _ _ _ (h2 _)

theorem askFirst : AskFirst := by
  intro S f sim qp D
  have key (triple : S.PK → S.Key → Option S.Ch → Prog S.O S.Triple) : S.askGame (fun () => triple) qp (fun pk => do
      let sessions ← vec (ask (S := S.AskSig Unit) (.session ())) qp
      (D pk (sessions.toList.filterMap id)).lift fun q => ask (S := S.AskSig Unit) (.fn q)) = S.zkGame triple qp D := by
    simp only [askGame, zkGame, bind_eq, pure_eq, simulate_bind, simulate_lift, simulate_ask, bind_assoc']
    congr 1; funext k
    have h1 (m l) : (vec (ask (S := S.AskSig Unit) (.session ())) m).simulate
        (S.askOracles fun () => triple k.1 k.2) (l + m) =
        (vec ((vec (bits S.h) S.c).bind fun R => (S.sel R).bind fun ch => (triple k.1 k.2 ch).bind fun t => .pure (R, t))
          m).bind fun v => .pure (v.map some, l) := by
      induction m generalizing l with
      | zero => simp [vec]
      | succ m ih =>
        rw [vec, simulate_bind, show l + (m + 1) = l + 1 + m by omega, ih]
        simp only [vec, bind_assoc', pure_bind', simulate_bind, simulate_pure]
        congr 1; funext v
        erw [simulate_ask]
        simp [askOracles]
    have h2 (p : Prog S.O Bool) (l) : (p.simulate (fun q s => S.askOracles (fun () => triple k.1 k.2) (.fn q) s) l).bind
        (fun r => .pure r.1) = p := by
      have := simulate_forward ask p l
      rw [lift_id] at this
      exact (congrArg (·.bind fun r => .pure r.1) this).trans ((bind_assoc' ..).trans (bind_pure' p))
    have := h1 qp 0
    rw [Nat.zero_add] at this
    rw [this, bind_assoc']
    congr 1; funext v
    simp only [pure_bind', Vector.toList_map, List.filterMap_map]
    exact (h2 _ 0).trans (congrArg _ List.filterMap_some)
  exact congr (congrArg _ (congrArg _ (key S.realTriple))) (congrArg _ (key fun pk _ => sim pk))

end Selection.Ratio
