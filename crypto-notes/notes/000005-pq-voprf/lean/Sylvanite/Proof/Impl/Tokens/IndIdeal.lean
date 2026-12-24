import Sylvanite.Proof.Impl.Tokens.IndIdealStep
import Sylvanite.Proof.Impl.Tokens.IndIdealValid
import Sylvanite.Proof.Impl.Tokens.IndParts
/-! Over `core`, the ideal tokens behind `top` are the simulator's, until lists select two keys for tokens with one end. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind _root_.Sylvanite.Tok.Whole
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {X : S.ClientSim} {H : ∀ q, R q} {k : Kind} {l : Limits} {slack : ℕ} {code : U8}
  {r : ℕ∞} {secret : accept.Config → ℕ → Array U8 32#usize} {mac : Bytes → Bytes → Comp Q R Bytes}
  {short : Bytes → Comp Q R (Option Bytes)} {ok : accept.Config → Prop} [Secrets]

variable (H k l slack code) in
/-- `m` inputs are left. -/
structure Tie (m : ℕ) (s : Sides) (x : Lo X) (a : ℕ → Whole) (σ : Notes) (c : Blinded S.CK X.St) : Prop where
  glob : Glob H s.2 x σ c
  side : ∀ n, SideOk k l slack code (s.1 n) x σ
  same : ∀ n, a n = (s.1 n).whole
  apart : ∀ n n', n ≠ n' → (s.1 n).whole.cfg.isSome → (s.1 n').whole.cfg.isSome → (s.1 n).no ≠ (s.1 n').no
  room : σ.starts + m < 2 ^ 64

variable {m j : ℕ} {s : ℕ → Side} {h h' : Tally} {x x' : Lo X} {a : ℕ → Whole} {σ σ' : Notes}
  {c c' : Blinded S.CK X.St}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- Client `n` has moved. -/
theorem Tie.move (t : Tie H k l slack code (j + m) (s, h) x a σ c) (n) {u T} (g : Glob H h' x' σ' c')
    (so : SideOk k l slack code u x' σ') (fr : Frame (s n).no T x x' σ σ' j)
    (hT : ∀ y, T y → Touched (s n) y ∨ x.w.objs.length ≤ y) (no : u.no = (s n).no)
    (cf : u.whole.cfg = (s n).whole.cfg) (still : (s n).whole.cfg = none → x' = x ∧ σ' = σ) :
    Tie H k l slack code m (Function.update s n u, h') x' (Function.update a n u.whole) σ' c' := by
  refine ⟨g, fun y => ?_, fun y => ?_, fun y z ne => ?_, by have := fr.same; have := t.room; omega⟩
  · by_cases e : y = n
    · subst e; simpa using so
    simp only [Function.update_of_ne e]
    rcases q : (s n).whole.cfg with _ | c
    · obtain ⟨rfl, rfl⟩ := still q; exact t.side y
    have ne := fun b => t.apart y n e b (by simp [q])
    refine (t.side y).frame fr ne fun lane i z o b => ?_
    obtain ⟨_, _, p, ha⟩ := (t.side y).tabs _ _ _ o
    rcases hT z b with ⟨_, _, o'⟩ | b
    · obtain ⟨_, _, _, hb⟩ := (t.side n).tabs _ _ _ o'
      exact ne (by change (s y).whole.cfg = _ at p; simp [p]) (by have := congrArg (· / 3) (ha.user hb); dsimp only at this ⊢; omega)
    · exact b.not_gt ha.lt
  · by_cases e : y = n
    · subst e; simp
    · simpa only [Function.update_of_ne e] using t.same y
  · have k : ∀ y, (Function.update s n u y).no = (s y).no ∧
        (Function.update s n u y).whole.cfg = (s y).whole.cfg := fun y => by
      by_cases e : y = n
      · subst e; simp [no, cf]
      · simp [Function.update_of_ne e]
    simp only [k]; exact t.apart y z ne

variable (F : Fine X mac short H) (hsec : ∀ c j, secret c j = Ind.secret c (j / 3))
include F hsec

theorem single_rel {u : Side} (g : Glob H h x σ c) (so : SideOk k l slack code u x σ) (sm : σ.starts < 2 ^ 64) {i : In}
    (hi : ∀ c n, i ≠ .setup c n) : Both' H k l slack code r secret mac short ok i u h x σ c := by
  obtain ⟨Ho, v, ⟨w, N⟩, bk⟩ := x
  cases i with
  | setup => exact (hi _ _ rfl).elim
  | begin => exact begin_rel F hsec g so sm _ _ _ _ _ _
  | step => exact step_rel F g so sm _ _ _ _ _
  | close lane i =>
    refine .pure (.inr ⟨rfl, rfl, rfl, rfl, g, so.gone .., .refl, ?_⟩)
    rintro y ⟨a, j, e⟩
    simp only [Side.gone] at e
    by_cases q : a = lane ∧ j = i
    · rw [q.1, q.2, put_same] at e; cases e
    · rw [put_ne _ _ q] at e; exact .inl ⟨_, _, e⟩

omit F hsec in
theorem idle {u : Side} {i} (e : u.whole.cfg = none) (hi : ∀ c n, i ≠ .setup c n) : ∃ o u', u'.no = u.no ∧
    relay1 (M := rom Q R) (Leak := Leak) l slack ok code k i u h = pure (o, u', h) ∧ (u' = u ∨ ∃ a j, u' = u.gone a j) ∧
    simulate (M := rom Q R) (Leak := Leak) l slack ok code k X.one short mac i u.whole σ = pure (o, u'.whole, σ) := by
  cases i <;> simp only [relay1, simulate, e]
  case setup => exact (hi _ _ rfl).elim
  case close => exact ⟨_, u.gone _ _, rfl, rfl, .inr ⟨_, _, rfl⟩, by simp only [Side.gone, e]⟩
  all_goals exact ⟨_, u, rfl, rfl, .inl rfl, rfl⟩

theorem query_rel (q : Obs (leakage)) (t : Tie H k l slack code (weight q + m) (s, h) x a σ c) :
    Lf H (fun o o' => Split o'.2.1.2.chosen ∨ o.1 = o'.1 ∧ Tie H k l slack code m o.2.1 o.2.2 o'.2.1.1 o'.2.1.2 o'.2.2)
      (left k r l slack code secret mac short ok X q ((s, h), x))
      (right k r l slack code (macOf mac) short ok X q ((a, σ), c)) := by
  have less : Tie H k l slack code m (s, h) x a σ c := { t with room := by have := t.room; omega }
  have sh : h.toShared = σ.toShared := t.glob.shared
  rcases q with ⟨n, md, i⟩ | ⟨_, ⟨⟩⟩ | y | ⟨n, md⟩ <;> simp only [left, right, stack, top, Simulator.ideal]
  rotate_left
  · refine .map (.pure (.inr ⟨trivial, { t.glob with base := { t.glob.base with }, shared := by rw [← sh] }, fun n =>
      (t.side n).later (y := { σ.toShared with time := max σ.time y }) (le_max_left ..) le_rfl, t.same, t.apart, less.room⟩))
  · exact .map (.pure (.inr ⟨(t.same n).symm, less⟩))
  rw [if_pos (show leakage.admits md i _ from trivial)]
  have tm : h.time = σ.time ∧ h.users = σ.users := ⟨congrArg (·.time) sh, congrArg (·.users) sh⟩
  have so := t.side n
  have one : ∀ i : In, (∀ c n, i ≠ .setup c n) → Tie H k l slack code (1 + m) (s, h) x a σ c → Lf H (fun o o' =>
      Split o'.1.2.2.chosen ∨ o.1.1 = o'.1.1 ∧ Tie H k l slack code m (Function.update s n o.1.2.1, o.1.2.2)
        o.2 (Function.update a n o'.1.2.1) o'.1.2.2 o'.2)
      (flat (ho k r l slack code secret mac short X) (relay1 l slack ok code k i (s n) h) x)
      (flat (core X false r) (simulate l slack ok code k X.one short (macOf mac) i (s n).whole σ) c) := fun i hi t => by
    rcases e : (s n).whole.cfg with _ | cf
    · obtain ⟨o, u, no, e₁, hu, e₂⟩ := idle (X := X) (l := l) (slack := slack) (ok := ok) (code := code) (k := k)
        (mac := macOf mac) (short := short) (h := h) (σ := σ) e hi
      rw [e₁, e₂]
      refine .pure (.inr ⟨rfl, t.move n (T := fun _ => False) t.glob ?_ .refl nofun no ?_ fun _ => ⟨rfl, rfl⟩⟩) <;>
        rcases hu with rfl | ⟨_, _, rfl⟩
      exacts [so, so.gone .., rfl, rfl]
    · refine (single_rel F hsec t.glob so (by have := t.room; omega) hi).mono fun o o' p => p.imp_right ?_
      rintro ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, -⟩
      exact ⟨p₁, p₂ ▸ t.move n p₅ p₆ p₇ (fun _ => .inl) p₃ (p₂ ▸ p₄) (by simp [e])⟩
  cases i
  case setup cf ah =>
    simp only [simulator, abstract, t.same n, relay1, simulate, map_pure, Ind.flat_pure']
    by_cases g : (s n).whole.cfg = none ∧ Allowed l ok σ.users cf ∧ (admitted code k cf).isSome = true
    swap
    · simp only [if_neg g, if_neg (tm.2 ▸ g :)]
      refine .pure (.inr ⟨rfl, ?_⟩)
      have := t.move n (T := fun _ => False) t.glob so .refl nofun rfl rfl fun _ => ⟨rfl, rfl⟩
      simpa only [abstract, t.same n] using this
    simp only [if_pos g, if_pos (tm.2 ▸ g :)]
    simp only [tm.2]
    obtain ⟨u₁, u₂, u₃⟩ := t.glob.unused σ.users le_rfl
    have up : ∀ y, SideOk k l slack code (s y) x { σ with users := σ.users + 1 } := fun y =>
      (t.side y).later (y := { σ.toShared with users := σ.users + 1 }) le_rfl (Nat.le_succ _)
    have nt : ∀ lane i, (s n).obj lane i = none := fun lane i => Option.eq_none_iff_forall_ne_some.2 fun y e => by
      obtain ⟨_, _, p, -⟩ := so.tabs _ _ _ e; cases g.1.symm.trans p
    refine .pure (.inr ⟨rfl, { t.glob with
      base := { t.glob.base with }, shared := by rw [← sh]
      unused := fun j b => t.glob.unused j (Nat.le_of_succ_le b) }, fun y => ?_, fun y => ?_, fun y z ne => ?_, less.room⟩)
    · by_cases e : y = n
      swap; · simpa only [Function.update_of_ne e] using up y
      subst e
      simp only [Function.update_self]
      refine ⟨nofun, ?_, so.empty, fun _ _ _ e => by simp [nt] at e, so.inj, fun _ _ _ _ _ _ _ _ e => by simp [nt] at e⟩
      rintro _ _ ⟨⟩
      exact ⟨⟨Nat.lt_succ_self _, g.2.1.1⟩, ⟨g.2.1.2.1, rfl, g.2.2⟩, (so.blank g.1).2.trans u₂.symm, by
        rw [u₃]; exact Nat.zero_le _, fun z hz => by
          rw [u₁ _ (by dsimp only; omega)]; exact ⟨⟨stocked_nil, by rintro _ ⟨⟩; nofun⟩, congrFun (so.blank g.1).1 z⟩⟩
    · by_cases e : y = n
      · subst e; simp [abstract, t.same]
      · exact (Function.update_of_ne e ..).trans (by simpa only [Function.update_of_ne e] using t.same y)
    · have lt : ∀ y, (s y).whole.cfg.isSome → (s y).no < σ.users := fun y p =>
        let ⟨_, e⟩ := Option.isSome_iff_exists.1 p; ((t.side y).store _ _ e).num.1
      by_cases e : y = n <;> by_cases e' : z = n
      · exact (ne (e.trans e'.symm)).elim
      · subst e; simp only [Function.update_self, Function.update_of_ne e']; exact fun _ p => (lt z p).ne'
      · subst e'; simp only [Function.update_self, Function.update_of_ne e]; exact fun p _ => (lt y p).ne
      · simpa only [Function.update_of_ne e, Function.update_of_ne e'] using t.apart y z ne
  case close lane i =>
    refine .map (.pure (.inr ⟨rfl, ?_⟩))
    have := Tie.move (j := 0) t n (T := fun _ => False) t.glob (so.gone lane i) .refl nofun rfl rfl fun _ => ⟨rfl, rfl⟩
    simpa only [abstract, t.same n, Side.gone] using this
  all_goals
    simp only [simulator, abstract, t.same n, Ind.flat_map, Functor.map_map]
    exact .map ((one _ (by intro _ _ e; cases e) t).mono fun _ _ p => by
      simpa only [abstract, t.same n, Option.some.injEq] using p)

omit F hsec [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Secrets] in
/-- Related until bad, while a budget lasts; `u` and `v` read result and final state. -/
theorem close_end {ok' : (∀ q, R q) → Prop} {M : Model Q R} (hM : M.Pointwise ok') {G τ τ' α β : Type} {RG : G → Type}
    {f : ∀ q, τ → Comp Q R (RG q × τ)} {g : ∀ q, τ' → Comp Q R (RG q × τ')} {w : G → ℕ}
    (Φ : (∀ q, R q) → ℕ → τ → τ' → Prop) (bad : τ' → Prop) (stay : ∀ H q t o, bad t → May H (g q t) o → bad o.2)
    (step : ∀ H, ok' H → ∀ q m s t, Φ H (w q + m) s t → Lf H (fun o o' => bad o'.2 ∨ o.1 = o'.1 ∧ Φ H m o.2 o'.2) (f q s) (g q t))
    {A : M.Adv G RG α} (hA : Calls A w m) {s t} (h : ∀ H, Φ H m s t) (u : α × τ → β) (v : α × τ' → β)
    (last : ∀ H, ok' H → ∀ a n s t, Φ H n s t → u (a, s) = v (a, t)) :
    Close (Pr (M.run (serve g A t)) fun o => bad o.2) (M.run (u <$> serve f A s)) (M.run (v <$> serve g A t)) := by
  refine hM.close_bad fun H hH τ e t₀ => ?_
  rw [Cl.serve_at H e t₀ f A, Cl.serve_at H e t₀ g A]
  erw [run_map' (M := M.at H e t₀), run_map' (M := M.at H e t₀)]
  refine Close.mono (Lift.close_bad_right (ε := 0) (Φ := fun o o' => bad o'.2 ∨ u o = v o') ?_ fun _ _ x => x) (zero_add _).le
  erw [serve_eq_drive (M := M.at H e t₀), serve_eq_drive (M := M.at H e t₀)]
  refine run_lift_of (M := M.at H e t₀) fun u => ?_
  erw [run_drive (M := M.at H e t₀), run_drive (M := M.at H e t₀)]
  refine Lift.map_iff ((Comp.run_lift_bad (ε := 0) (w := fun _ => 0) (v := wCall M w) (fun m y z => Φ H m y.1 z.1 ∧ y.2 = z.2)
    (fun _ => False) (fun z => bad z.1) (by simp) ?_ ?_ (Comp.Cost.zero A) hA ⟨h H, rfl⟩).mono ?_ (by simp))
  rotate_right
  · rintro ⟨a, s⟩ ⟨_, t⟩ (x | x | ⟨⟨⟩, n, x, -⟩)
    exacts [x.elim, .inl x, .inr (last H hH a n _ _ x)]
  · rintro (q | q) ⟨s, u⟩ b o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    · exact b
    · erw [at_hon' H e t₀] at ho'
      obtain ⟨o, ho'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
      exact stay H q s o b ho''
  · rintro (q | q) m ⟨s, u⟩ ⟨t, _⟩ ⟨p, rfl⟩ - -
    · exact Lift.of_map _ _ _ (fun c _ => .inr (.inr ⟨rfl, by simpa using p, rfl⟩)) _
    · rw [mul_zero]
      refine Lift.map_iff ?_
      erw [at_hon' H e t₀, at_hon' H e t₀]
      exact Lift.map_iff (Lift.mono (step H hH q m s t p) (fun _ _ x => .inr (x.imp_right fun y => ⟨y.1, y.2, rfl⟩)) le_rfl)

omit F hsec [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Secrets] in
theorem close_at {ok' : (∀ q, R q) → Prop} {M : Model Q R} (hM : M.Pointwise ok') {G τ τ' α : Type} {RG : G → Type}
    {f : ∀ q, τ → Comp Q R (RG q × τ)} {g : ∀ q, τ' → Comp Q R (RG q × τ')} {w : G → ℕ}
    (Φ : (∀ q, R q) → ℕ → τ → τ' → Prop) (bad : τ' → Prop) (stay : ∀ H q t o, bad t → May H (g q t) o → bad o.2)
    (step : ∀ H, ok' H → ∀ q m s t, Φ H (w q + m) s t → Lf H (fun o o' => bad o'.2 ∨ o.1 = o'.1 ∧ Φ H m o.2 o'.2) (f q s) (g q t))
    {A : M.Adv G RG α} (hA : Calls A w m) {s t} (h : ∀ H, Φ H m s t) :
    Close (Pr (M.run (serve g A t)) fun o => bad o.2) (M.run (Prod.fst <$> serve f A s)) (M.run (Prod.fst <$> serve g A t)) :=
  close_end hM Φ bad stay step hA h _ _ fun _ _ _ _ _ _ _ => rfl

omit F hsec [Secrets] in
theorem sim_keys {ok' : (∀ q, R q) → Prop} {M : Model Q R} (hM : M.Pointwise ok')
    (hF : ∀ H, ok' H → Fine X mac short H) {ι} [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (sec : Keys ι → Secrets)
    (hz : ∀ keys c j, keyOf own keys c j = @Ind.secret (sec keys) c (j / 3)) (A : Adv M Bool) (m) (hs : 3000 + 2 * slack ≤ l.skew)
    (hA : Calls A weight m) (hm : m < 2 ^ 63) (r : ℕ) :
    Close (Pr ((PMF.uniformOfFintype (Keys ι)).bind fun keys =>
        let Y := simulator l slack ok code k X.one short (@macOf _ _ mac (sec keys)) M Leak
        withCore X false r ((·.2.2.chosen) <$> wrap Y.ideal A (fun _ => abstract.blank, Y.init))) Split)
      (withCore X false r (overCore (idealTokens S k r (Whole.armed mac own l
        (fronted slack code mac short k (topped l slack ok code k A))))))
      ((PMF.uniformOfFintype (Keys ι)).bind fun keys => withCore X false r
        ((simulator l slack ok code k X.one short (@macOf _ _ mac (sec keys)) M Leak).play A)) := by
  have e : ∀ B : M.Adv UQ (UQ.Ans Leak) Bool, armed mac own l B = Comp.coin (PMF.uniformOfFintype (Keys ι)) >>= fun keys =>
      Prod.fst <$> wrap (sealings mac own keys) (kept l false B) ([], []) := fun B => by
    simp only [← Wh.kept_sealings]; rfl
  have j : ∀ keys (B : Up M Leak Bool), Prod.fst <$> wrap (sealings mac own keys)
      (kept l false (fronted slack code mac short k B)) ([], []) =
      Prod.fst <$> wrap (shim code (keyOf own keys) mac short k) (Prod.fst <$> wrap (host l slack) B {}) [] :=
    fun keys B => by
      simp only [kept, fronted, wrap_map, Functor.map_map]
      exact ((Engine.join_all hs B (h := {}) (v := []) (f := {}) (p := []) (κ := {}) (w := ([], []))
        ⟨⟨rfl, rfl⟩, rfl, fun _ => le_rfl, by simp, by simp⟩).map fun _ _ x => x.1).eq.symm
  have l₁ : withCore X false r (overCore (idealTokens S k r (armed mac own l
      (fronted slack code mac short k (topped l slack ok code k A))))) =
      (PMF.uniformOfFintype (Keys ι)).bind fun keys => M.run (Prod.fst <$> serve
        (left k r l slack code (keyOf own keys) mac short ok X) A
        ((fun _ => {}, {}), {}, [], ({}, {}), ([], []), {})) := by
    simp only [← left_eq, ← j, e, withCore, overCore, idealTokens, wrap_bind, serve_bind, wrap_coin, serve_map, serve_coin,
      bind_map_left, map_bind, run_coin_bind]
  rw [l₁, Privacy.Pr_bind]
  refine Close.bind_left_ex _ _ fun keys _ => ?_
  replace hz := hz keys
  dsimp only
  generalize sec keys = sc at hz ⊢
  have l₃ := close_at hM (f := left k r l slack code (keyOf own keys) mac short ok X)
    (g := right k r l slack code (macOf mac) short ok X)
    (fun H m y z => Tie H k l slack code m y.1 y.2 z.1.1 z.1.2 z.2) (fun z => Split z.1.2.chosen)
    (fun _ _ _ _ ⟨t, y, z, a, b, d⟩ o => ⟨t, y, z, right_chosen o a, right_chosen o b, d⟩)
    (fun H hH q m ⟨⟨s, h⟩, x⟩ ⟨⟨a, σ⟩, c⟩ => query_rel (hF H hH) hz q) hA
    (s := ((fun _ => {}, {}), {}, [], ({}, {}), ([], []), {})) (t := ((fun _ => {}, {}), {}))
    fun H => ⟨⟨rfl, ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, .nil⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, fun _ _ => ⟨fun _ _ => rfl, rfl, rfl⟩⟩,
      fun _ => ⟨fun _ => ⟨rfl, rfl⟩, nofun, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ _ _ _ _ e => by cases e⟩, fun _ => rfl, nofun, by change 0 + m < _; omega⟩
  have l₂ := right_eq (M := M) k r l slack code (macOf mac) short ok X A
  rw [withCore, withCore, Simulator.play, serve_map, serve_map]
  erw [l₂]
  generalize serve (right k r l slack code (macOf mac) short ok X) A _ = P at l₃ ⊢
  erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, run_map' (fun o => o.2.1.2.chosen) P, Privacy.Pr_map]
  exact l₃

omit F hsec [Secrets] in
theorem isSimulated {ok' : (∀ q, R q) → Prop} {M : Model Q R} (hM : M.Pointwise ok')
    (hF : ∀ H, ok' H → Fine X mac short H) : IsSimulated S X M k short mac :=
  fun l _ _ _ A m hs _ hA hm => adv_le_of_close (sim_keys hM hF _ (secrets l) (keyOf_secret l) A m hs hA hm _)

end Sylvanite.Tok.Ind
