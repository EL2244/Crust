import MoulinTables.Witness.Engine.Top.World
import MoulinCores.Witness.Engine.Honest.Claims

/-! # A host for the calls of a build -/
noncomputable section
namespace MoulinTables.Top
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness Opened
open Setup.Setting (Serves Gate Look fromRun)
open Setup.Proof.Feed (value fromRun_still)
open Setup.Proof.Stored (lawWith_one Still)
open Keyed.Proof (Inv)
open Keyed (answering)
open MoulinCores.Run.Honest (mem_aside answered mem_unif)
variable {G : Setting} [G.Chosen]

/-- All holders have stored under one name on terms that fit, and all holders of a key read the same answers. -/
def Agree {K : G.Keying} {P : Setup.Setting} (T : Serves G K P) (f : P.Dg → K.Fn) (run : P.H → P.Id) (look : (c : P.Look) → c.Ans) : Prop :=
  (∃ n, ∀ j, ∃ a, look (.result (run (T.same j))) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n) ∧
  ∀ l j j', Has j (K.keyOf l) → Has j' (K.keyOf l) → value T f look j (run (T.same j)) l = value T f look j' (run (T.same j')) l
/-- A host for the set-up, with a point at which it has stored. -/
def Ground {K : G.Keying} {P : Setup.Setting} (T : Serves G K P) (f : P.Dg → K.Fn) (τ : P.Terms) (run : P.H → P.Id) (O : Origin P) : Prop :=
  ∃ (σ : Type) (h : (c : O.Post ⊕ P.Look) → σ → PMF (Two O.Ans Look.Ans c × σ)) (u₀ u : σ) (look : (c : P.Look) → c.Ans),
    (∀ A, (∃ w, (True, w) ∈ (lawWith h A u₀).support) → 0 < O.real A) ∧
    ((), u) ∈ (lawWith h ((messages τ run O).via fun c => .ask (.inl c) .ret) u₀).support ∧ (∀ c, h (.inr c) u = .pure (look c, u)) ∧ Agree T f run look

theorem real_nonneg {P : Setup.Setting} (O : Origin P) (A) : 0 ≤ O.real A := by cases O <;> exact ENNReal.toReal_nonneg
theorem env_pos {Q : Type} {R : Q → Type} (W : Env Q R) {A : Prog Q R Prop} {s w} (hs : s ∈ W.start.support) (h : (True, w) ∈ (lawWith W.answer A s).support) :
    0 < W.Pr A :=
  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩⟩)) (PMF.apply_ne_top _ _)

theorem stage_of (V : Build G) (X : G.Profile) {τ run} (g) (a : (rid : G.Dg) → (U : G.Sets) → V.S.short.Ans (.inl (.seed rid U)))
    (some' : Nonempty G.H) (ground : ∀ f, Ground V.T f τ run V.O) :
    ∃ val κ, (∀ rid U, val (.inl (.seed rid U)) = a rid U) ∧ Nonempty (Stage V X τ run g val κ) := by
  let f : V.P.Dg → V.S.short.Fn := fun _ _ => fun | .inl (.seed rid U) => a rid U | _ => Classical.arbitrary _
  obtain ⟨σ, h, u₀, u, look, pos, opens, still, ⟨n, res⟩, agree⟩ := ground f
  let val : V.S.short.Streams := fun l => if c : ∃ j, Has j (V.S.short.keyOf l) then value V.T f look c.choose (run (V.T.same c.choose)) l else f n (Classical.arbitrary _) l
  have ag (j l) (has : Has j (V.S.short.keyOf l)) : value V.T f look j (run (V.T.same j)) l = val l := by
    have c : ∃ j, Has j (V.S.short.keyOf l) := ⟨j, has⟩
    simp only [val, dif_pos c]
    exact agree l _ _ has c.choose_spec
  let h₁ (c : (V.O.Post ⊕ V.P.Look) ⊕ V.Y.Raw) (u : σ) := lawWith h (answering g c) u
  let W := top V.T X V.I f h₁
  let y (z : V.P.Dg × V.S.short.Key × V.S.short.Label) : V.S.short.Ans z.2.2 := f z.1 z.2.1 z.2.2
  let host (c : V.Call) (s : Gate G V.P × G.Real × σ) := lawWith W (answering y c) s
  have still₁ (c) : h₁ (.inl (.inr c)) u = .pure (look c, u) := (lawWith_call ..).trans (still c)
  generalize ht₀ : Classical.arbitrary G.Table = t₀
  obtain ⟨t, tn, tr, adm⟩ := admit_all (X := X) (I := V.I) (run := fun j => run (V.T.same j)) V.T f still₁ (univ : Finset G.H).toList (fun j _ => res j)
    ⟨none, fun _ => none, fun _ => False⟩ (.first t₀) (.inr ⟨some'.elim fun j => List.ne_nil_of_mem (a := j) (by simp), rfl, id⟩)
  have runs (j) : t.runs j = some (run (V.T.same j)) := (tr j).trans (if_pos (by simp))
  have hash (w : V.Y.Raw) : lawWith h₁ (.ask (.inr w) .ret) u = .pure (g w, u) := lawWith_one ..
  have up (c : Top V.S V.P) (s) : lawWith host (V.top c) s = W (.inr c) s := (lawWith_call ..).trans (lawWith_call ..)
  have read (j m l) : lawWith h₁ (fromRun V.T f (fun c => .ask (.inl (.inr c)) .ret) j m l) u = .pure (value V.T f look j m l, u) :=
    fromRun_still V.T f (h := h₁) (look := fun c => .ask (.inl (.inr c)) .ret) (fun c => (lawWith_one h₁ _ _).trans (still₁ c)) ..
  refine ⟨val, fun e x => V.S.lengthened (book g) (.inr (.inr (.inl e), x)) (val _), fun rid U => ?_, ⟨{
    σ := _, host := host, first := (⟨none, fun _ => none, fun _ => False⟩, .first t₀, u₀), at' := fun x => (t, x, u), idle := t₀
    beside := fun i => V.beside i n, pos := fun A ⟨w, hw⟩ => ?_, opens := ?_, acts := fun c x hx => ?_, hash := fun w x => ?_, stream := fun j l z x => ?_ }⟩⟩
  · by_cases c : ∃ j, Has j (V.S.short.keyOf (.inl (.seed rid U)))
    · obtain ⟨j, hj⟩ := c
      obtain ⟨b, e, -⟩ := res j
      rw [← ag j _ hj]
      simp only [value, Keying.keyOf, Use.key, e, Option.elim]
      rfl
    · exact dif_neg c
  · have one : 0 < V.O.real (above V.T X V.I f (A.at f)) := by
      refine pos _ ⟨w.2.2, ?_⟩
      rw [above_eq, ht₀]
      refine mem_aside (g := g) (fun z => by cases z <;> exact mem_unif _) _ ?_
      rw [lawWith_via]
      refine mem_lawWith_map.2 ⟨((True, w.2.1), w.2.2), ?_, rfl⟩
      rw [lawWith_serve, PMF.mem_support_map_iff]
      refine ⟨(True, w.2), mem_lawWith_map.2 ⟨((True, w.1), w.2), ?_, rfl⟩, rfl⟩
      rw [lawWith_serve, PMF.mem_support_map_iff]
      refine ⟨(True, w), ?_, rfl⟩
      rw [Caller.at, lawWith_via]
      exact hw
    exact div_pos (sum_pos' (fun _ _ => real_nonneg ..) ⟨f, mem_univ _, one⟩) (by exact_mod_cast Fintype.card_pos)
  · rw [opening, via_bind]
    refine mem_lawWith_seq.2 ⟨((), ⟨none, fun _ => none, fun _ => False⟩, .first t₀, u), ?_, ?_⟩
    · have := top_messages (X := X) (I := V.I) (h := h₁) V.T f (messages τ run V.O) ⟨none, fun _ => none, fun _ => False⟩ (.first t₀) u₀
      have low (q : Prog V.O.Post V.O.Ans Unit) (s) : lawWith host ((q.via fun c => call (R := Build.Post.Ans) (.setup (.inl c))).via
          fun z : V.Post => (call z.call : V.Game z.Ans)) s = lawWith W (q.via fun c => .ask (.inl (.inl c)) .ret) s := by
        induction q generalizing s with
        | ret b => rfl
        | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
        | ask c k ih => exact (congrArg (PMF.bind · _) (lawWith_call W _ s)).trans (congrArg _ (funext fun r => ih _ _))
      refine (low _ _).symm ▸ this.symm ▸ (PMF.mem_support_map_iff ..).2 ⟨((), u), ?_, rfl⟩
      rw [lawWith_via] at opens
      simpa only [h₁, answering, lawWith_call, lawWith_one] using opens
    · have all (l : List G.H) (s) : lawWith host ((l.forM fun j => call (R := Build.Post.Ans) (.admit j (run (V.T.same j)))).via
          fun z : V.Post => (call z.call : V.Game z.Ans)) s = lawWith W (admitEach (fun j => run (V.T.same j)) l) s := by
        induction l generalizing s with
        | nil => rfl
        | cons j l ih =>
          exact (congrArg (PMF.bind · _) (lawWith_call W _ s)).trans (congrArg _ (funext fun r => ih _))
      rw [all, adm]
      exact (PMF.mem_support_pure_iff ..).2 rfl
  · have lift {γ : Type} {q} {l : PMF (γ × G.Real)} (k : lawWith h₁ q u = l.map (·, u)) :
        (lawWith h₁ q u).map (fun r => (r.1.1, t, r.1.2, r.2)) = l.map fun r => (r.1, t, r.2, u) := by rw [k, PMF.map_comp]; rfl
    have st := lift (step_still (X := X) (I := V.I) val hash (under := fun j l => (t.runs j).elim (pure (Classical.arbitrary _))
      (fromRun V.T f (fun c => .ask (.inl (.inr c)) .ret) j · l)) (fun j _ w has => by rw [runs, ← ag j (.inl w) has]; exact read ..) c hx)
    have run' := top_down (X := X) (I := V.I) (h := h₁) V.T f (x := x) (u := u) (t := t) (c := .run c) (d := .run c t.runs) (f := id) rfl
    cases c
    case fix =>
      exact (up ..).trans (run'.trans ((PMF.pure_map ..).trans (PMF.pure_map (fun r : Unit × G.Real => (r.1, t, r.2, u)) ((), x)).symm))
    case draw i =>
      refine (up ..).trans ((top_down V.T f (f := id) (d := .draw i (V.beside i n)) ?_).trans (lift (salted_still hash ..)))
      exact (if_pos (by rw [runs]; rfl)).trans (by rw [tn]; rfl)
    all_goals exact (up ..).trans (run'.trans st)
  · refine (up ..).trans ((top_down V.T f (c := .hash w) (d := .hash w) (f := id) rfl).trans ?_)
    show (lawWith h₁ ((·, x) <$> Prog.ask (.inr w) .ret) u).map _ = _
    rw [lawWith_map, hash, PMF.pure_map, PMF.pure_map]; rfl
  · refine (up ..).trans ?_
    split_ifs with c
    · have : gate (RB := V.O.Ans) V.T (.inr (.stream j (.inr (.inl s(j, l))) z)) t = pure (none, t) := by
        simp only [gate, runs]
        exact if_neg fun k => k.2 (by simp [c])
      show Common.under _ _ _ _ = _
      rw [Common.under, this]
      exact PMF.pure_map ..
    · have has : Has (G := G) j (.inr (.inl s(j, l))) := ⟨Sym2.mem_mk_left .., fun k => c (Sym2.mk_isDiag_iff.1 k).symm⟩
      refine (top_down V.T f (f := some) (d := .stream j (run (V.T.same j)) (.inr (.inl s(j, l))) z) (by simp only [gate, runs]; exact if_pos has)).trans ?_
      show (lawWith h₁ ((·, x) <$> (fromRun V.T f _ j _ _ >>= fun b => (V.S.lengthen _ b).via _)) u).map _ = _
      rw [lawWith_map, lawWith_seq, read, PMF.pure_bind, lengthen_still hash, PMF.pure_map, PMF.pure_map, ag j (.inr (.inr (.inl s(j, l)), z)) has]

section Origins
variable {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} (T : Serves G S.short P) (f : P.Dg → S.short.Fn) {τ : P.Terms} {run : P.H → P.Id}
  (hon : G.corrupt = ∅) (fit : T.fits τ) (inj : Injective run)
include hon fit inj
theorem ground_dealer (D : Dealing P) : Ground T f τ run (.dealer D) := by
  let make : ℕ → P.Terms → Prog D.Hash (Dealing.Hash.Ans D) (P.Dg × (Dealt P → P.K)) := fun _ τ => do
    let s ← sample (unif D.Fresh)
    let n : P.Dg ← call (R := Dealing.Hash.Ans D) (.inl (τ, s))
    let k : P.K ← call (R := Dealing.Hash.Ans D) (.inr s)
    pure (n, fun y => D.derive k (n, y))
  let h := dealer D (Env.random (Dealing.Hash.law D)).answer make call
  obtain ⟨r, hr⟩ := (lawWith h ((dealOut D τ run).via fun c => .ask (.inl c) .ret) ((0, fun _ => .unused), fun _ => none)).support_nonempty
  obtain ⟨n, k, -, st⟩ := dealOut_stores D _ make call inj.injOn _ r hr
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have st' (j) := st _ (mem_sdiff.2 ⟨mem j, fun c => notMem_empty j (hon ▸ (T.corrupt j).1 c)⟩)
  have set (j U) (hj : Has j (Setup.Setting.setName U)) : T.same j ∈ P.members τ (T.set U) := by
    rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)
  have one (l j) (has : Has j (S.short.keyOf l)) : value T f (shows D r.2.1.2) j (run (T.same j)) l = dealtAnswers T f D n k l := by
    unfold value dealtAnswers
    generalize S.short.keyOf l = a at has
    rcases a with U | a | U
    · simp only [shows, st' j, Option.elim, if_pos (set j (.inl U) has), Option.getD_some]
    · obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 has.1
      have ne : l ≠ j := fun e => has.2 (by simp [e])
      dsimp only
      rw [Setup.Proof.Feed.peer_mk]
      simp only [shows, st' j, if_pos (mem_erase.2 ⟨T.same.injective.ne ne, mem l⟩), Option.map_some, Option.getD_some, Sym2.map_mk]
    · simp only [dif_pos has.2, shows, st' j, Option.elim, if_pos (set j (.inr ⟨U, has.2⟩) has), Option.getD_some]
  refine ⟨_, h, ((0, fun _ => .unused), fun _ => none), r.2, shows D r.2.1.2, fun A ⟨w, hw⟩ => ?_, ?_, fun c => PMF.pure_map .., ⟨n, fun j => ⟨_, by simp only [shows, st' j]; rfl, rfl, fit, rfl⟩⟩,
    fun l j j' a a' => (one l j a).trans (one l j' a').symm⟩
  · refine env_pos _ (w := w.2) ((PMF.mem_support_pure_iff ..).2 rfl) (mem_lawWith_map.2 ⟨((True, w.1), w.2), ?_, rfl⟩)
    erw [lawWith_serve]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hw, rfl⟩
  · rw [messages, via_map]
    exact mem_lawWith_map.2 ⟨r, hr, rfl⟩

open Setup.Setting (Wire Hedging Derive reorder hedged unhedged layer onBytes hedging) in
open Setup.Witness.Passing (sending shown look_still stored_agree sending_kept le_wired sending_calls) in
open Setup.Proof Setup.Proof.Stored Setup.Proof.Net in
theorem ground_kem {W : P.Wiring} (D : Hedging W) (ok : P.Ok) (small : Opened.Witness.loss (.kem W D) < 1) : Ground T f τ run (.kem W D) := by
  let c₀ := (D.enc (D.gen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1
  let B := Prog ((Wire W ⊕ Derive D) ⊕ P.Look) (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans)
  have fin : Finite P.Look := .of_surjective (Sum.elim Look.result fun y : P.Id × P.H × P.X => .read y.1 y.2.1 y.2.2) (by
    rintro (m | ⟨m, l, y⟩); exacts [⟨.inl m, rfl⟩, ⟨.inr (m, l, y), rfl⟩])
  have := Fintype.ofFinite P.Look
  let all : B ((c : P.Look) → c.Ans) := (fun v c => v (Fintype.equivFin _ c) |> cast (by rw [Equiv.symm_apply_apply])) <$>
    Keyed.every (Fintype.card P.Look) fun i => .ask (.inr ((Fintype.equivFin _).symm i)) .ret
  have read {σ : Type} {h : (c : (Wire W ⊕ Derive D) ⊕ P.Look) → σ → PMF (Two (Two Wire.Ans (Derive.Ans D)) Look.Ans c × σ)} {u : σ} {look : (c : P.Look) → c.Ans}
      (e : ∀ c, h (.inr c) u = .pure (look c, u)) : lawWith h all u = .pure (look, u) := by
    have ev : ∀ (n : ℕ) (c : Fin n → P.Look), lawWith h (Keyed.every n fun i => (.ask (.inr (c i)) .ret : B (c i).Ans)) u = .pure (fun i => look (c i), u) := by
      intro n
      induction n with
      | zero => exact fun c => congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim ..)
      | succ n ih =>
        intro c
        rw [Keyed.every, lawWith_seq, lawWith_one, e, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]
        exact congrArg (fun x => PMF.pure (x, u)) (Fin.cons_self_tail fun i => look (c i))
    rw [lawWith_map, ev, PMF.pure_map]
    refine congrArg (fun x => PMF.pure (x, u)) (funext fun c => ?_)
    have k {a b : P.Look} (e : a = b) (p) : cast p (look a) = look b := by subst e; rfl
    exact k (Equiv.symm_apply_apply ..) _
  let pre : B Unit := (messages τ run (.kem W D)).via fun c => .ask (.inl c) .ret
  let A : B Prop := Agree T f run <$> (pre >>= fun _ => all)
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  have often : 0 < hedged D (A.via (reorder D)) := by
    refine lt_of_lt_of_le ?_ ((sub_le_sub_right (le_wired (δ := 0) le_rfl fun s hash right => ?_) _).trans
      (Setup.Witness.Served.le_hedged D _ (Freshly.reorder_calls D (o := Sum.isRight) ?_ (fun _ => rfl) (fun _ => rfl) fun _ => rfl)))
    · simp only [Opened.Witness.loss] at small; linarith
    · let H := Common.under (ev s hash) (layer (onBytes fun k => (s.keys k).1))
      let H' := fun c u => lawWith (Common.under H (keeps (Derive.law D))) (reorder D c) u
      have low (c : Wire W) (Tb u) : H' (.inl (.inl c)) (Tb, u) = (H (.inl c) u).map fun r => (r.1, Tb, r.2) :=
        (lawWith_one ..).trans (under_keeps_inl ..)
      have look (Tb u) (c : P.Look) : H' (.inr c) (Tb, u) = .pure (shown W u.2 c, Tb, u) :=
        (lawWith_one ..).trans ((under_keeps_inl ..).trans ((congrArg _ (look_still s hash _ u c)).trans (PMF.pure_map ..)))
      rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via, mean_lawWith_map, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mean_ind_eq_zero]
      intro r hr
      obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
      have e : lawWith H' pre (fun _ => none, fun _ => none, Setup.Proof.blank P P.K) = (lawWith H ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
          (fun _ => none, Setup.Proof.blank P P.K)).map fun r => (r.1, fun _ => none, r.2) := by
        simp only [pre, messages, via_map, lawWith_map]
        rw [via_via, lawWith_via, lawWith_via]
        exact congrArg _ (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
          rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm |>.trans (PMF.map_comp ..)
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ h₁)
      obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok hon' inj.injOn right r' hr'
      obtain rfl := (PMF.mem_support_pure_iff ..).1 (read (h := H') (look _ r'.2) ▸ hr)
      exact not_not.2 ⟨⟨P.hashName (naming τ y), fun j => ⟨_, by simp only [Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩⟩,
        fun l j j' a a' => stored_agree hash T f ok fit st l _ _ a a'⟩
    · refine .map (.bind (a := 0) (b := 0) ?_ fun _ => .map ?_)
      · simp only [pre, messages, via_map]
        rw [via_via]
        exact .map (via_none (fun c => by exact ⟨le_rfl, fun _ => trivial⟩) _)
      · have ev : ∀ (n : ℕ) (c : Fin n → P.Look), (Keyed.every n fun i => (.ask (.inr (c i)) .ret : B (c i).Ans)).Calls (Sum.elim Sum.isRight fun _ => false) 0 := by
          intro n
          induction n with
          | zero => exact fun _ => trivial
          | succ n ih => exact fun c => .bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => .bind (a := 0) (b := 0) (ih _) fun _ => trivial
        exact ev ..
  let E := Env.random (R := Two (fun _ : P.Pairing GyreHelped.Links.Key => P.K) (Derive.Ans D)) fun | .inl _ => unif P.K | .inr z => Derive.law D z
  let h (d : P.H → D.Seed) := fun c u => lawWith (Common.under E.answer (hedging D d)) (reorder D c) u
  have law (d) (A : B Prop) (u) (Tb : E.σ) : lawWith E.answer (Prod.fst <$> (A.via (reorder D)).serve (hedging D d) u) Tb =
      (lawWith (h d) A (u, Tb)).map fun r => (r.1, r.2.2) := by
    rw [lawWith_map, lawWith_serve, lawWith_via, PMF.map_comp]; rfl
  have still (d u) (c : P.Look) : h d (.inr c) u = .pure (shown W u.1.2.2 c, u) := by
    refine (lawWith_one ..).trans ?_
    obtain ⟨⟨a, b, s⟩, Tb⟩ := u
    rcases c with m | ⟨m, l, y⟩
    · have : hedging D d (.inl (.inr (.result m))) (a, b, s) = pure (shown W s (.result m), a, b, s) := by
        simp only [Setup.Witness.Passing.shown]
        cases e : s m <;> (show Prog.ret _ = Prog.ret _; simp only [e])
      exact (congrArg (fun q => (lawWith E.answer q Tb).map _) this).trans (PMF.pure_map ..)
    · have : hedging D d (.inl (.inr (.read m l y))) (a, b, s) = pure (shown W s (.read m l y), a, b, s) := by
        simp only [hedging, layer, onBytes, Setup.Setting.underBytes, Setup.Setting.honest, Setup.Setting.looks, Setup.Witness.Passing.shown,
          serve_map, Setup.Proof.Marking.via_ask]
        cases e : s m <;> simp only [Prog.serve, Setup.Setting.underBytes, Setup.Setting.honest, Setup.Setting.looks, e] <;> try rfl
        split_ifs <;> rfl
      exact (congrArg (fun q => (lawWith E.answer q Tb).map _) this).trans (PMF.pure_map ..)
  obtain ⟨s, hs, hx⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff _ True).2 fun z => by
    rw [Setup.Setting.hedged, Env.Pr] at often; exact often.ne' (congrArg ENNReal.toReal z))
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hs
  obtain ⟨x, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 hx
  erw [lawWith_sample_seq] at hx
  obtain ⟨d, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((law d A _ _).symm ▸ hx :)
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (read (still d r.2) ▸ hz)
  refine ⟨_, h d, ((fun _ => none, fun _ => none, fun _ => .unused), fun _ => none), r.2, _, fun A ⟨w, hw⟩ => ?_, hr, still d r.2, of_eq_true ex⟩
  refine env_pos E (w := w.2) ((PMF.mem_support_pure_iff ..).2 rfl) ?_
  erw [lawWith_sample_seq]
  exact (PMF.mem_support_bind_iff ..).2 ⟨d, mem_unif _, (law d A _ _).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hw, rfl⟩⟩
end Origins

theorem staged : Staged := fun G _ V X τ run g a hon some' ok fit inj small => stage_of V X g a some' fun f => by
  obtain ⟨Y, S, P, T, I, z, ⟨W, D⟩ | D⟩ := V
  exacts [ground_kem T f hon fit inj D ok small, ground_dealer T f hon fit inj D]

end MoulinTables.Top
