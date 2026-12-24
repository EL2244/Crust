import MoulinCores.Witness.Engine.Signs.World
import MoulinCores.Witness.Engine.Honest.Claims

/-! # A host for the calls of a game, after an honest set-up -/
noncomputable section
namespace MoulinCores.Run.Signs
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness
open Setup.Setting (Serves Gate Look fromRun)
open Setup.Proof.Feed (value fromRun_still)
open Setup.Proof.Stored (lawWith_one Still)
open SeedEngine.Keyed (answering)
open Run.Honest (mem_aside answered mem_unif)
open Frame.Supply (Port Post)
section Ground
variable {G : Setting} [G.Chosen]

/-- All holders have stored under one name on terms that fit, and all holders of a key read the same answers. -/
def Agree {K : G.Keying} {P : Setup.Setting} (T : Serves G K P) (f : P.Dg → K.Fn) (run : P.H → P.Id) (look : (c : P.Look) → c.Ans) : Prop :=
  (∃ n, ∀ j, ∃ a, look (.result (run (T.same j))) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n) ∧
  ∀ l j j', Has j (K.keyOf l) → Has j' (K.keyOf l) → value T f look j (run (T.same j)) l = value T f look j' (run (T.same j')) l
/-- A host for the set-up, with a point at which it has stored. -/
def Ground {K : G.Keying} {P : Setup.Setting} (T : Serves G K P) (f : P.Dg → K.Fn) (run : P.H → P.Id) {B : Type} {RB : B → Type}
    (real : Prog (B ⊕ P.Look) (Two RB Look.Ans) Prop → ℝ) (pre : Prog B RB Unit) : Prop :=
  ∃ (σ : Type) (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (u₀ u : σ) (look : (c : P.Look) → c.Ans),
    (∀ A, (∃ w, (True, w) ∈ (lawWith h A u₀).support) → 0 < real A) ∧
    ((), u) ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support ∧ (∀ c, h (.inr c) u = .pure (look c, u)) ∧ Agree T f run look

theorem env_pos {Q : Type} {R : Q → Type} (W : Env Q R) {A : Prog Q R Prop} {s w} (hs : s ∈ W.start.support) (h : (True, w) ∈ (lawWith W.answer A s).support) :
    0 < W.Pr A :=
  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩⟩)) (PMF.apply_ne_top _ _)

section Origins
variable {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} (T : Serves G S.short P) (f : P.Dg → S.short.Fn) {τ : P.Terms} {run : P.H → P.Id}
  (hon : G.corrupt = ∅) (fit : T.fits τ) (inj : Injective run)
include hon fit inj
theorem ground_dealer (D : Dealing P) : Ground T f run (dealtFresh D) ((fun _ => ()) <$> dealOut D τ run) := by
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
  · rw [via_map]
    exact mem_lawWith_map.2 ⟨r, hr, rfl⟩

open Setup.Setting (Wire Hedging Derive reorder hedged unhedged layer onBytes hedging) in
open Setup.Witness.Passing (sending shown look_still stored_agree sending_kept le_wired sending_calls) in
open Setup.Proof Setup.Proof.Stored Setup.Proof.Net in
theorem ground_kem {W : P.Wiring} (D : Hedging W) (ok : P.Ok) 
    (small : Fintype.card P.Slot * W.κ.failure + Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh < (1 : ℝ)) :
    Ground T f run (fun A => hedged D (A.via (reorder D))) ((sending τ run (D.enc (D.gen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1).via
      fun c => (.ask (.inl c) .ret : Prog (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) _)) := by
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
  let pre : B Unit := ((sending τ run c₀).via fun c => (.ask (.inl c) .ret : Prog (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) _)).via
    fun c => .ask (.inl c) .ret
  let A : B Prop := Agree T f run <$> (pre >>= fun _ => all)
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  have often : 0 < hedged D (A.via (reorder D)) := by
    refine lt_of_lt_of_le ?_ ((sub_le_sub_right (le_wired (δ := 0) le_rfl fun s hash right => ?_) _).trans
      (Setup.Witness.Served.le_hedged D _ (Freshly.reorder_calls D (o := Sum.isRight) ?_ (fun _ => rfl) (fun _ => rfl) fun _ => rfl)))
    · linarith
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
        simp only [pre]
        rw [via_via, lawWith_via, lawWith_via]
        exact (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
          rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ h₁)
      obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok hon' inj.injOn right r' hr'
      obtain rfl := (PMF.mem_support_pure_iff ..).1 (read (h := H') (look _ r'.2) ▸ hr)
      exact not_not.2 ⟨⟨P.hashName (naming τ y), fun j => ⟨_, by simp only [Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩⟩,
        fun l j j' a a' => stored_agree hash T f ok fit st l _ _ a a'⟩
    · refine .map (.bind (a := 0) (b := 0) ?_ fun _ => .map ?_)
      · simp only [pre]
        rw [via_via]
        exact via_none (fun c => by exact ⟨le_rfl, fun _ => trivial⟩) _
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
end Ground

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (K : F.Supply ∅ C') (X : F.Rules ∅ C') {B : Type} {RB : B → Type}
theorem grounded {real : Prog (B ⊕ K.setup.Look) (Two RB Look.Ans) Prop → ℝ} {pre : Prog B RB Unit} {run} (some' : Nonempty p.Party)
    (ground : Ground K.serves K.form.fn run real pre) :
    Grounded K X (fun G => real (above K.serves X.profile K.intake K.form.fn (K.joint G))) pre run := by
  obtain ⟨σ, h, u₀, u, look, pos, opens, still, ⟨n, res⟩, agree⟩ := ground
  let f := K.form.fn
  let key (j : p.Party) (U : Sets p.Party p.f) : K.streams.Key :=
    K.serves.key ((((look (.result (run (K.serves.same j)))).bind fun a => a.keys (K.serves.set (.inl U)))).getD 0)
  let κ (U : Sets p.Party p.f) : K.streams.Key := if c : ∃ j, j ∉ U.1 then key c.choose U else Classical.arbitrary _
  let val : K.streams.short.Streams := fun l => if c : ∃ j, Has j (K.streams.short.keyOf l) then
    value K.serves f look c.choose (run (K.serves.same c.choose)) l else f n (Classical.arbitrary _) l
  have ag (j l) (has : Has j (K.streams.short.keyOf l)) : value K.serves f look j (run (K.serves.same j)) l = val l := by
    have c : ∃ j, Has j (K.streams.short.keyOf l) := ⟨j, has⟩
    simp only [val, dif_pos c]
    exact agree l _ _ has c.choose_spec
  refine ⟨val, ⟨n, κ, fun U l e => ?_⟩, fun g => ?_⟩
  · by_cases c : ∃ j, j ∉ U.1
    · obtain ⟨b, e', -, -, e''⟩ := res c.choose
      rw [← ag c.choose l (by rw [e]; exact c.choose_spec)]
      rw [show κ U = key c.choose U from dif_pos c]
      simp only [value, e, e', key, Option.elim, Option.bind_some, e'']
      rfl
    · rw [show κ U = Classical.arbitrary _ from dif_neg c]
      exact dif_neg (by rw [e]; exact c)
  let h₁ (c : (B ⊕ K.setup.Look) ⊕ K.hash.Raw) (u : σ) := lawWith h (answering g c) u
  let W := top K.serves X.profile K.intake f h₁
  let host := Common.under W K.salting
  have still₁ (c) : h₁ (.inl (.inr c)) u = .pure (look c, u) := (lawWith_call ..).trans (still c)
  generalize ht₀ : Classical.arbitrary (F.setting ∅ C').Table = t₀
  obtain ⟨t, tn, tr, adm⟩ := admit_all (X := X.profile) (I := K.intake) (run := fun j => run (K.serves.same j)) K.serves f still₁
    (univ : Finset p.Party).toList (fun j _ => res j) ⟨none, fun _ => none, fun _ => False⟩ (.first t₀)
    (.inr ⟨some'.elim fun j => List.ne_nil_of_mem (a := j) (by simp), rfl, id⟩)
  have runs (j) : t.runs j = some (run (K.serves.same j)) := (tr j).trans (if_pos (by simp))
  have hash (w : K.hash.Raw) : lawWith h₁ (.ask (.inr w) .ret) u = .pure (g w, u) := lawWith_one ..
  have up (c z s) : host (.top c) (z, s) = (W c s).map fun r => (r.1, z, r.2) := by
    show (lawWith W ((·, z) <$> call c) s).map _ = _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  have read (j m l) : lawWith h₁ (fromRun K.serves f (fun c => .ask (.inl (.inr c)) .ret) j m l) u = .pure (value K.serves f look j m l, u) :=
    fromRun_still K.serves f (h := h₁) (look := fun c => .ask (.inl (.inr c)) .ret) (fun c => (lawWith_one h₁ _ _).trans (still₁ c)) ..
  refine ⟨{
    σ := _, host := host, first := (K.beside, ⟨none, fun _ => none, fun _ => False⟩, .first t₀, u₀), at' := fun x => (K.beside, t, x, u), idle := t₀
    beside := fun i => K.beside i n, pos := fun A ⟨w, hw⟩ => ?_, opens := ?_, acts := fun c x hx => ?_, hash := fun w x => ?_, stream := fun j a z x => ?_ }⟩
  · refine pos _ ⟨w.2.2.2, ?_⟩
    rw [above_eq, ht₀]
    refine mem_aside (g := g) (fun z => by cases z <;> exact mem_unif _) _ ?_
    rw [lawWith_via]
    refine mem_lawWith_map.2 ⟨((True, w.2.2.1), w.2.2.2), ?_, rfl⟩
    rw [lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨(True, w.2.2), mem_lawWith_map.2 ⟨((True, w.2.1), w.2.2), ?_, rfl⟩, rfl⟩
    rw [lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨(True, w.2), mem_lawWith_map.2 ⟨((True, w.1), w.2), ?_, rfl⟩, rfl⟩
    rw [lawWith_serve, PMF.mem_support_map_iff]
    exact ⟨(True, w), hw, rfl⟩
  · have lift {α : Type} {Q : Type} {R : Q → Type} (k : Q → (B ⊕ K.setup.Look) ⊕ Top K.streams K.setup) (e : ∀ c, Two (Two RB Look.Ans) Top.Ans (k c) → R c)
        (q : Prog Q R α) (z s) : lawWith host (q.via fun c => .ask (.top (k c)) fun a => .ret (e c a)) (z, s) =
        (lawWith W (q.via fun c => .ask (k c) fun a => .ret (e c a)) s).map fun r => (r.1, z, r.2) := by
      induction q generalizing s with
      | ret b => exact (PMF.pure_map (fun r : α × _ => (r.1, z, r.2)) (b, s)).symm
      | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
      | ask c k' ih =>
        show (host (.top (k c)) (z, s)).bind _ = ((W (k c) s).bind _).map _
        rw [up, PMF.bind_map, PMF.map_bind]
        exact congrArg _ (funext fun r => ih _ _)
    rw [opening, via_bind]
    refine mem_lawWith_seq.2 ⟨((), K.beside, ⟨none, fun _ => none, fun _ => False⟩, .first t₀, u), ?_, ?_⟩
    · have := top_messages (X := X.profile) (I := K.intake) (h := h₁) K.serves f pre ⟨none, fun _ => none, fun _ => False⟩ (.first t₀) u₀
      erw [via_via]
      refine (lift (fun c : B => .inl (.inl c)) (fun _ a => a) pre _ _).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨((), _, .first t₀, u), ?_, rfl⟩
      refine this.symm ▸ (PMF.mem_support_map_iff ..).2 ⟨((), u), ?_, rfl⟩
      rw [lawWith_via] at opens
      simpa only [h₁, answering, lawWith_call, lawWith_one] using opens
    · have all (l : List p.Party) (z s) : lawWith host ((l.forM fun j => call (R := fun z : K.Post B => z.port.Ans RB) (.admit j (run (K.serves.same j)))).via
          fun z : K.Post B => call (R := Port.Ans RB) z.port) (z, s) =
          (lawWith W (admitEach (fun j => run (K.serves.same j)) l) s).map fun r => (r.1, z, r.2) := by
        induction l generalizing s with
        | nil => exact (PMF.pure_map (fun r : Unit × _ => (r.1, z, r.2)) ((), s)).symm
        | cons j l ih =>
          refine (congrArg (PMF.bind · _) (up (.inr (.admit j _)) z s)).trans ((PMF.bind_map ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm))
          exact congrArg _ (funext fun r => ih _)
      rw [all, adm, PMF.pure_map]
      exact (PMF.mem_support_pure_iff ..).2 rfl
  · have lift {γ : Type} {q} {l : PMF (γ × (F.setting ∅ C').Real)} (k : lawWith h₁ q u = l.map (·, u)) :
        (lawWith h₁ q u).map (fun r => (r.1.1, t, r.1.2, r.2)) = l.map fun r => (r.1, t, r.2, u) := by rw [k, PMF.map_comp]; rfl
    have st := lift (step_still (X := X.profile) (I := K.intake) val hash (under := fun j l => (t.runs j).elim (pure (@Classical.arbitrary _ (Keying.some _ l)))
      (fromRun K.serves f (fun c => .ask (.inl (.inr c)) .ret) j · l)) (fun j _ w has => by rw [runs, ← ag j (.inl w) has]; exact read ..) c hx)
    have run' := top_down (X := X.profile) (I := K.intake) (h := h₁) K.serves f (x := x) (u := u) (t := t) (c := .run c) (d := .run c t.runs) (f := id) rfl
    have fin {γ : Type} {a : PMF (γ × Gate (F.setting ∅ C') K.setup × (F.setting ∅ C').Real × σ)} {l : PMF (γ × (F.setting ∅ C').Real)}
        (k : a = l.map fun r => (r.1, t, r.2, u)) : (a.map fun r => (r.1, K.beside, r.2)) = l.map fun r => (r.1, K.beside, t, r.2, u) := by
      rw [k, PMF.map_comp]; rfl
    cases c
    case fix =>
      exact (lawWith_call ..).trans ((up ..).trans (fin (run'.trans ((PMF.pure_map ..).trans
        (PMF.pure_map (fun r : Unit × (F.setting ∅ C').Real => (r.1, t, r.2, u)) ((), x)).symm))))
    case draw i =>
      refine (lawWith_call ..).trans ((up (.inr (.draw i (K.beside i))) _ _).trans
        (fin ((top_down K.serves f (f := id) (d := .draw i (K.beside i n)) ?_).trans (lift (salted_still hash ..)))))
      exact (if_pos (by rw [runs]; rfl)).trans (by rw [tn]; rfl)
    all_goals exact (lawWith_call ..).trans ((up ..).trans (fin (run'.trans st)))
  · refine (up ..).trans ((congrArg _ (top_down K.serves f (c := .hash w) (d := .hash w) (f := id) rfl)).trans ?_)
    show ((lawWith h₁ ((·, x) <$> Prog.ask (.inr w) .ret) u).map _).map _ = _
    rw [lawWith_map, hash, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · refine (lawWith_call ..).trans ((up ..).trans ?_)
    split_ifs with has
    · refine (congrArg _ (top_down K.serves f (f := some) (d := .stream j (run (K.serves.same j)) a z) (by simp only [gate, runs]; exact if_pos has))).trans ?_
      show ((lawWith h₁ ((·, x) <$> (fromRun K.serves f _ j _ _ >>= fun b => (K.streams.lengthen _ b).via _)) u).map _).map _ = _
      rw [lawWith_map, lawWith_seq, read, PMF.pure_bind, lengthen_still hash, PMF.pure_map, PMF.pure_map, PMF.pure_map, ag j (.inr (a, z)) has]
    · have : gate (RB := RB) K.serves (.inr (.stream j a z)) t = pure (none, t) := by
        simp only [gate, runs]
        exact if_neg has
      show (Common.under _ _ _ _ : PMF _).map _ = _
      rw [Common.under, this]
      exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)

theorem staged : Staged := fun _ _ _ K X _ _ some' ok fit inj =>
  ⟨fun D => grounded K X some' (ground_dealer K.serves K.form.fn rfl fit inj D),
    fun _ D small => grounded K X some' (ground_kem K.serves K.form.fn rfl fit inj D ok small)⟩

end MoulinCores.Run.Signs
