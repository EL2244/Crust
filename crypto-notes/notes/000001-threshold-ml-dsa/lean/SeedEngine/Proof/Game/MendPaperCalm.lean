import SeedEngine.Proof.Game.MendPaperInv
import SeedEngine.Proof.Game.SwapAdv
import SeedEngine.Proof.Game.SwapJudge
import SeedEngine.Proof.Game.SwapBridge
import SeedEngine.Statement.Secrecy
/-! Both forms of the functionality give the same answers on hidden streams that match. -/
noncomputable section
namespace SeedEngine.Proof.Game.Paper
open Common Finset Function Classical Setting Swap
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {τ : G.Dg → G.Replies} {s : G.Func} {a b : G.Dg → G.Stream}

/-- The streams under a name, for the hidden streams `a` and the program of the batch. -/
def strm (s : G.Func) (a : G.Dg → G.Stream) (P : G.Program) (rid : G.Dg) : G.Sets → G.Stream := (hidF s a).streams P rid

theorem strm_eq {k} (hk : s.known = some k) (a rid) {P : G.Program} : strm s a P rid = pick (a rid) (k P rid) := by
  show pick (a rid) (s.known.getD _ P rid) = _
  rw [hk]; rfl

theorem strm_congr {s' : G.Func} (hk : s.known.isSome) (e : s'.known = s.known) {rid} (h : b rid = a rid) {P : G.Program} :
    strm s' b P rid = strm s a P rid := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  rw [strm_eq hk, strm_eq (e.trans hk), h]

theorem reset_spec (hk : s.known.isSome) {P : G.Program} (N : G.Matching) (rid : G.Dg) (T : (G.Sets → G.Stream) → Prop)
    (h : ∃ c, N.rest (pick c (strm s b P rid)) = N.rest (strm s b P rid) ∧ T (pick c (strm s b P rid))) :
    N.rest (strm s ((hidF s b).reset P N rid T).hid P rid) = N.rest (strm s b P rid) ∧
      T (strm s ((hidF s b).reset P N rid T).hid P rid) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have e : strm s ((hidF s b).reset P N rid T).hid P rid = pick (epsilon fun c =>
      N.rest (pick c (strm s b P rid)) = N.rest (strm s b P rid) ∧ T (pick c (strm s b P rid))) (strm s b P rid) := by
    rw [strm_eq hk _ rid]
    conv_rhs => rw [strm_eq hk b rid, pick_pick, ← strm_eq hk b rid]
    exact congrArg (pick · _) (update_self rid _ b)
  rw [e]
  exact epsilon_spec h

/-- After all have joined, the value that stands for missing private values is not read. -/
theorem val_priv (within : G.corrupt ⊆ G.plus.1) {B : G.Record} (hP : B.req.prog.Shape X) (hj : B.Joined) (t x x') {p}
    (hp : B.req.prog.Veiled p) : val B t x p = val B t x' p := by
  have r : B.run t x = B.run t x' := run_priv hP (fun j c d => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hj j (hP.preparers.1 c) fun k => d (within k))
    simp only [Record.privs, hy, Option.getD_some]) ..
  rw [val, val, r]
  refine truth_priv (fun j v e => ?_) _
  rcases hp with ⟨_, _, _, k⟩ | ⟨_, _, k⟩ <;> rw [k] at e <;> cases e

variable (X M) in
/-- The code of the functionality. -/
def left : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) :=
  fun | .inl c => user X c | .inr c => adversary M c

variable (X M τ) in
/-- The code of its form in `proofs/seed-engine.md`. -/
def right : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) :=
  fun | .inl c => forgetting X M c | .inr c => drawing M τ c

variable (M τ) in
/-- The state before a verdict. -/
def fit (s : G.Func) (i : G.H) (n : ℕ) : G.Func :=
  match s.stand i n with
  | .going rid _ => ((s.records rid).bind fun B => (B.priv i).map fun x => s.reset B.req.prog (M B.req.prog) rid fun t =>
      ∀ p, B.req.prog.Veiled p → val B t x p = τ rid p).getD s
  | _ => s

theorem fit_eq (i n) : fit M τ (hidF s b) i n = hidF s (fit M τ (hidF s b) i n).hid := by
  unfold fit
  split
  · next rid r _ =>
    cases (hidF s b).records rid with
    | none => rfl
    | some B => cases e : B.priv i <;> simp only [Option.bind_some, e] <;> rfl
  · rfl

theorem fit_at {i n rid r B x} (hs : s.stand i n = .going rid r) (hB : s.records rid = some B) (hx : B.priv i = some x) :
    fit M τ (hidF s b) i n =
      (hidF s b).reset B.req.prog (M B.req.prog) rid fun t => ∀ p, B.req.prog.Veiled p → val B t x p = τ rid p := by
  simp only [fit, hidF, hs, hB, hx, Option.bind_some, Option.map_some, Option.getD_some]

variable (X M τ) in
/-- The hidden streams after a call. -/
def after : (c : G.Both) → Both.Ans G c → G.Func → G.Dg → G.Stream
  | .inl (.start _ x _), o, u =>
    (((X.parse x).bind fun y => o.map fun a => u.reset y.prog (M y.prog) a.1 fun _ => True).getD u).hid
  | .inr (.judge i n _), _, u => (fit M τ u i n).hid
  | _, _, u => u.hid

theorem left_hid (c : G.Both) (u : G.Func) : Common.Leaves (fun r => r.2.hid = u.hid) (left X M c u) := by
  cases c with
  | inl c => exact user_hid c u
  | inr c => exact adversary_hid c u

theorem right_hid (c : G.Both) (u : G.Func) : Common.Leaves (fun r => r.2.hid = after X M τ c r.1 u) (right X M τ c u) := by
  rcases c with c | c
  · have hu := user_hid (X := X) c u
    cases c with
    | start i x priv =>
      have : Common.Leaves (fun r => r.2.hid = u.hid ∧ r.2.known = u.known) (user X (.start i x priv) u) := by
        simp only [user]
        split
        · exact ⟨rfl, rfl⟩
        · split_ifs
          · refine leaves_bind (leaves_true _) fun rid _ => ?_
            show _ ∧ _
            split_ifs <;> exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
      refine leaves_map this fun ⟨o, v⟩ ⟨e, e'⟩ => ?_
      simp only [after]
      cases X.parse x with
      | none => exact e
      | some y =>
        cases o with
        | none => exact e
        | some o =>
          dsimp only at e e'
          simp only [Option.bind_some, Option.map_some, Option.getD_some, Func.reset, Func.streams, e, e']
    | _ => exact hu
  · have ha := adversary_hid (M := M) c u
    cases c with
    | «show» => rfl
    | judge i n o => exact adversary_hid (M := M) (.judge i n o) (fit M τ u i n)
    | _ => exact ha

variable (M) in
/-- The streams `a` of the functionality match the streams `b` and the table `τ` of the other form. -/
def Near (s : G.Func) (a b : G.Dg → G.Stream) (τ : G.Dg → G.Replies) : Prop := ∀ rid B, s.records rid = some B →
  (M B.req.prog).rest (strm s a B.req.prog rid) = (M B.req.prog).rest (strm s b B.req.prog rid) ∧
  (B.Joined → ∀ x p, B.req.prog.Veiled p → B.req.prog.round p ≤ B.stage + 1 → val B (strm s a B.req.prog rid) x p = τ rid p) ∧
  (B.first.isSome → ∀ x p, B.req.prog.Veiled p → val B (strm s b B.req.prog rid) x p = τ rid p)

theorem alike {B : G.Record} {N : G.Matching} (hk : s.known.isSome) {rid} {P : G.Program}
    (e : N.rest (strm s a P rid) = N.rest (strm s b P rid)) : N.Alike (B.hand (strm s a P rid)) (B.hand (strm s b P rid)) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  refine ⟨?_, e, rfl, rfl⟩
  show Setting.known (strm s a P rid) = Setting.known (strm s b P rid)
  rw [strm_eq hk, strm_eq hk, known_pick, known_pick]

theorem blank_pure {α : Type} {x y : α × G.Func} (h : blank x = blank y) :
    blank <$> (pure x : Prog G.Hash (Hash.Ans G) _) = blank <$> pure y := congrArg Prog.ret h

variable (good : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) (hs : Inv X s)
include good hs

theorem fit_spec {i n rid r B x} (h₁ : s.stand i n = .going rid r) (hB : s.records rid = some B) (hx : B.priv i = some x) :
    (M B.req.prog).rest (strm s (fit M τ (hidF s b) i n).hid B.req.prog rid) = (M B.req.prog).rest (strm s b B.req.prog rid) ∧
      ∀ p, B.req.prog.Veiled p → val B (strm s (fit M τ (hidF s b) i n).hid B.req.prog rid) x p = τ rid p := by
  have R := hs.each _ _ hB
  rw [fit_at h₁ hB hx]
  obtain ⟨c, e, k⟩ :=
    (run_oneOne (good _ _ R.parse) (R.values (strm s b B.req.prog rid)) (B.privs x) B.named B.stage).surj (τ rid)
  exact reset_spec R.known _ _ _ ⟨c, e, fun p hp => k p (matched_of_ask hp)⟩

theorem calm_user (h : Near M s a b τ) (c : G.User) : blank <$> user X c (hidF s a) = blank <$> user X c (hidF s b) := by
  cases c with
  | draw i =>
    simp only [user]
    by_cases k : i ∉ G.corrupt ∧ s.known.isSome
    · rw [if_pos (by exact k), if_pos (by exact k)]; rfl
    · rw [if_neg (by exact k), if_neg (by exact k)]; rfl
  | start i x priv =>
    simp only [user]
    cases X.parse x with
    | none => rfl
    | some y =>
      dsimp only
      by_cases k : y.Fits i (s.salt i) priv (Promise.addresses s i) (s.stood i)
      · rw [if_pos (by exact k), if_pos (by exact k)]
        refine congrArg (Prog.ask _) (funext fun rid => ?_)
        refine blank_pure (x := started (hidF s a) i x y priv rid) (y := started (hidF s b) i x y priv rid) ?_
        unfold started
        by_cases k' : ((s.records rid).getD (fresh s x y)).x = x ∧ ((s.records rid).getD (fresh s x y)).priv i = none
        · rw [if_pos (by exact k'), if_pos (by exact k')]; rfl
        · rw [if_neg (by exact k'), if_neg (by exact k')]; rfl
      · rw [if_neg (by exact k), if_neg (by exact k)]; rfl
  | peek i n late =>
    simp only [user, map_pure, blank]
    refine congrArg pure (Prod.ext ?_ rfl)
    show (s.went i n).bind _ = (s.went i n).bind _
    cases e : s.went i n with
    | none => rfl
    | some y =>
      obtain ⟨B, hB, hP⟩ := hs.tables.went i n y e
      have R := hs.each _ _ hB
      have g := good _ _ R.parse
      obtain ⟨h₁, h₂, h₃⟩ := h _ _ hB
      simp only [Option.bind_some]
      cases late with
      | false =>
        simp only [Bool.false_eq_true, if_false, ← hP]
        exact congrArg some ((g.unread.1 _ _ (R.values _) (alike R.known h₁)).2.2.2.2 i)
      | true =>
        simp only [if_true]
        by_cases c : ∃ B, s.records y.2 = some B ∧ B.first.isSome
        · rw [if_pos (by exact c), if_pos (by exact c), ← hP]
          obtain ⟨B', hB', f⟩ := c
          obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
          obtain ⟨j, x, -⟩ := R.priv
          exact congrArg some ((runs_agree g (R.values _) (alike R.known h₁) rfl
            (B'.req.prog.depth_le_span.trans (R.first f).2) fun p hp =>
            (h₂ (R.first f).1 x p hp (((g.shape.places p).2.trans (R.first f).2).trans (Nat.le_succ _))).trans
              (h₃ f x p hp).symm).2.2.2.1 i)
        · rw [if_neg (by exact c), if_neg (by exact c)]
  | _ => rfl

theorem calm_show (h : Near M s a b τ) (rid places) :
    blank <$> adversary M (.show rid places) (hidF s a) = blank <$> drawing M τ (.show rid places) (hidF s b) := by
  refine congrArg (fun a => (pure (a, hidF s blankΩ.1) : Prog G.Hash (Hash.Ans G) _)) (funext fun p => ?_)
  by_cases v : ∃ B, s.records rid = some B ∧ B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧ B.req.prog.Veiled p
  · refine Eq.trans ?_ (if_pos v).symm
    obtain ⟨B, k, v⟩ := v
    show (match s.records rid with | some B => _ | none => _) = _
    simp only [k]
    rw [dif_pos ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.imp_right fun o => ⟨_, o⟩, (hs.each _ _ k).priv⟩]
    exact (h _ _ k).2.1 v.1 _ p v.2.2.2 v.2.2.1
  · refine Eq.trans ?_ (if_neg v).symm
    show (match s.records rid with | some B => _ | none => _) = match s.records rid with | some B => _ | none => _
    cases k : s.records rid with
    | none => rfl
    | some B =>
      have R := hs.each _ _ k
      have g := good _ _ R.parse
      have al := alike (B := B) R.known (h _ _ k).1
      simp only
      split_ifs with c
      · rcases c.2.2.2.1 with l | ⟨how, o⟩
        · exact absurd ⟨B, k, c.1, c.2.1, c.2.2.1, .inl l⟩ v
        · cases how with
          | fixed => exact (g.unread.1 _ _ (R.values _) al).1 _ _ _ _ p o
          | covered => exact absurd ⟨B, k, c.1, c.2.1, c.2.2.1, .inr o⟩ v
          | bare =>
            refine (open_runs g (fun z => ?_) (R.values _) al rfl _ _ _ c.2.2.1).1 o
            obtain ⟨S, φ, e⟩ := o
            have := z p
            rw [e] at this
            exact this
      · rfl

theorem calm_judge (h : Near M s a b τ) (i n o) :
    blank <$> adversary M (.judge i n o) (hidF s a) = blank <$> drawing M τ (.judge i n o) (hidF s b) := by
  show _ = blank <$> adversary M (.judge i n o) (fit M τ (hidF s b) i n)
  rw [fit_eq]
  rcases judge_cases (M := M) s i n o with e | e | ⟨rid, r, B, x, g, e, got, y, h₁, hB, hx, rfl, k⟩
  · rw [e, e]; rfl
  · rw [e, e]; rfl
  · rw [k, k]
    refine blank_pure (Prod.ext rfl ?_)
    have R := hs.each _ _ hB
    have gd := good _ _ R.parse
    by_cases d : B.req.prog.span ≤ B.stage
    · obtain ⟨C, hC, hj⟩ := hs.going _ _ _ _ h₁
      obtain rfl := Option.some.inj (hB.symm.trans hC)
      obtain ⟨f₁, f₂⟩ := fit_spec (τ := τ) (b := b) good hs h₁ hB hx
      obtain ⟨n₁, n₂, -⟩ := h _ _ hB
      obtain ⟨a₁, a₂, a₃, -, a₄⟩ := runs_agree gd (R.values _) (alike R.known (n₁.trans f₁.symm)) rfl
        (B.req.prog.depth_le_span.trans d) fun p hp =>
        (n₂ hj x p hp (((gd.shape.places p).2.trans d).trans (Nat.le_succ _))).trans (f₂ p hp).symm
      obtain ⟨p₁, p₂, p₃⟩ := pass_eq (rid := rid) R.own a₁ a₂ a₃ a₄
      unfold strm at p₁ p₂ p₃
      simp only [blank, p₁, p₂, p₃]
      split_ifs <;> rfl
    · simp only [blank]
      rw [if_neg fun c => d c.1.2.1, if_neg fun c => d c.1.2.1]
      rfl

theorem calm_enter (h : Near M s a b τ) (i n e offset) :
    blank <$> adversary M (.enter i n e offset) (hidF s a) = blank <$> adversary M (.enter i n e offset) (hidF s b) := by
  cases k₁ : s.stand i n with
  | going rid r =>
    cases k₂ : s.entry i n with
    | none => simp only [adversary, hidF, k₁, k₂]; rfl
    | some y =>
      cases k : s.records rid with
      | none => simp only [adversary, hidF, k₁, k₂, k]; rfl
      | some B =>
        cases k₃ : B.priv i with
        | none => simp only [adversary, hidF, k₁, k₂, k, k₃]; rfl
        | some x =>
          have R := hs.each _ _ k
          have al := alike (B := B) R.known (h _ _ k).1
          have early := ((good _ _ R.parse).unread.1 _ _ (R.values _) al).2.2.2.2 i
          have en := fun c => enter_eq (good _ _ R.parse) (R.values _) al x i (r := r) c
          simp only [Record.hand] at early
          simp only [adversary, strm, hidF, k₁, k₂, k, k₃] at early en ⊢
          split_ifs with c
          · simp only [early, en c.2.2]
            rfl
          · rfl
  | _ => simp only [adversary, hidF, k₁]; rfl

theorem calm (h : Near M s a b τ) (c : G.Both) : blank <$> left X M c (hidF s a) = blank <$> right X M τ c (hidF s b) := by
  rcases c with c | c
  · refine (calm_user good hs h c).trans ?_
    cases c with
    | start i x priv =>
      show _ = blank <$> (_ <$> _)
      rw [Functor.map_map]
      refine congrArg (· <$> _) (funext fun ⟨o, v⟩ => ?_)
      cases X.parse x <;> cases o <;> rfl
    | _ => rfl
  · cases c with
    | «show» rid places => exact calm_show good hs h rid places
    | judge i n o => exact calm_judge good hs h i n o
    | enter i n e offset => exact calm_enter good hs h i n e offset
    | go i n =>
      simp only [left, right, drawing, adversary, hidF]
      refine blank_pure (Prod.ext rfl ?_)
      dsimp only [blank]
      repeat' split
      all_goals rfl
    | name rid e =>
      simp only [left, right, drawing, adversary, hidF]
      refine blank_pure (Prod.ext rfl ?_)
      dsimp only [blank]
      repeat' split
      all_goals rfl
    | spoil rid =>
      cases k : s.records rid with
      | none => simp only [left, right, drawing, adversary, hidF, k]; rfl
      | some B =>
        have e := (h _ _ k).1
        simp only [left, right, drawing, adversary, strm, hidF, k] at e ⊢
        split_ifs with c
        · rw [e]; rfl
        · rfl
    | _ => rfl

end SeedEngine.Proof.Game.Paper
