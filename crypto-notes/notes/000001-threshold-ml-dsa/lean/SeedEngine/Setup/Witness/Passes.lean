import SeedEngine.Setup.Witness.Gate
import SeedEngine.Setup.Proof.MarksTools
/-! # A batch that passes in the real world, from the KEM on

All holders are honest. An honest coordinator runs a set-up on a KEM, the holders admit their runs, and a first batch runs on the
keys that they have stored. -/
noncomputable section
namespace SeedEngine.Setup.Witness.Passing
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting _root_.SeedEngine.Setup.Proof Setup.Proof.Feed Setup.Proof.Stored
  Setup.Proof.Net Serving Gating
open SeedEngine.Setting (Has asks give engine Real.first)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds seeds)
open Keyed.Proof
open scoped ENNReal

variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile}

/-! ## With no corrupt holder a plan reads no known stream but MACs of refused starts -/
section Plans
variable (hon : E.corrupt = ∅) (p : E.Plan) (k : E.Table)

/-- The plan with other known streams. -/
abbrev renamed : E.Plan := { p with known := k }

include hon
theorem sends_eq (ν v f y y') : (renamed p k).sends X ν v f y = p.sends X ν v f y' := by
  refine congrArg SeedEngine.Setting.inTurn (funext fun j => ?_)
  by_cases c : j ∈ p.prog.targets
  · have : p.Honest j := ⟨c, hon ▸ notMem_empty j⟩
    exact (if_pos this).trans (if_pos this).symm
  · have : ¬ p.Honest j := fun h => c h.1
    exact (if_neg this).trans ((if_neg c).trans ((if_neg this).trans (if_neg c)).symm)

theorem rounds_eq (ν n v o a) : (renamed p k).rounds X ν n v o a = p.rounds X ν n v o a := by
  induction n generalizing v o a with
  | zero => rfl
  | succ n ih =>
    refine bind_congr fun r => ?_
    cases r with
    | none => rfl
    | some v' => exact congrArg₂ bind (sends_eq hon p k ..) (funext fun _ => ih ..)

theorem run_eq (e : k.join = p.known.join) : ∃ f, p.run X = .ask (.fix fun _ => p.known) f ∧
    (renamed p k).run X = .ask (.fix fun _ => k) f := by
  refine ⟨_, rfl, congrArg (Prog.ask (R := SeedEngine.Setting.Call.Ans E) (.fix fun _ => k)) (funext fun _ => ?_)⟩
  refine bind_congr fun _ => bind_congr fun d => bind_congr fun rid => bind_congr fun b => ?_
  refine congrArg₂ bind ?_ (funext fun o => congrArg₂ bind (rounds_eq hon p k ..) rfl)
  rw [show (renamed p k).known.join = p.known.join from e]
  exact sends_eq hon p k ..

/-- The plan passes if all reads are answered from one table. -/
theorem passes_on (ok : E.Ok) (hX : X.Shaped) (N : E.Matching) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (t : E.Answers) (s₀ : E.Table) :
    mean (lawWith (Common.under (ro (hashLaw E)) fun c s => (asks X c s).via (give fun _ => t)) (p.run X)
      ({ Real.first s₀ with known := some fun _ => s₀ }, fun _ => none))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.1.2.2 j).isSome)) ≤ p.prog.nodeChance := by
  let k : E.Table := { t.table with join := p.known.join }
  obtain ⟨f, e, e'⟩ := run_eq (X := X) hon p k rfl
  have quiet (a : Sym2 E.H) : SeedEngine.Setting.Quiet a := fun j _ => hon ▸ notMem_empty j
  have one (c : E.Call) (s : E.Real) (i : Inv X s ∧ s.known.isSome) :
      (fun r => (r.1, dressed r.2 t.table (some fun _ => k))) <$> (asks X c s).via (give fun _ => t) =
        engine X c (dressed s t.table (some fun _ => k)) := by
    by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc
      simp only [asks, hashOnly_give, engine, map_pure]; rfl
    · refine Keyed.Proof.step hX i.1 hc _ _ _ i.2.symm fun _ P _ u _ _ _ => ?_
      rw [Option.getD_some, entries_mix]
      split_ifs with v
      · exact congrFun (entries_table t) u
      · cases u
        case join => exact absurd (quiet _) v
        all_goals rfl
  have keep (c : E.Call) (s : E.Real) (i : Inv X s ∧ s.known.isSome) :
      Common.Leaves (fun r => Inv X r.2 ∧ r.2.known.isSome) ((asks X c s).via (give fun _ => t)) :=
    Ends.via (Ends.and (inv_asks i.1 c) (Ends.mono (stepped_asks c s) fun _ ⟨_, e⟩ => e.known i.2)) _
  have a := serve_abs_inv (fun s => dressed s t.table (some fun _ => k)) (h' := engine X) one keep (p.run X) (s := { Real.first s₀ with known := some fun _ => s₀ })
    ⟨(Inv.first s₀).dressed s₀ fun _ => rfl, rfl⟩
  have b : (p.run X).serve (engine X) (dressed { Real.first s₀ with known := some fun _ => s₀ } t.table (some fun _ => k)) =
      ((renamed p k).run X).serve (engine X) (Real.first t.table) := by rw [e, e']; rfl
  let φ (r : E.Dg × E.Replies × (E.H → Option E.Result)) := ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)
  refine (mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1).symm.trans_le ?_
  refine Eq.trans_le (b := mean (lawWith (ro (hashLaw E)) (((renamed p k).run X).serve (engine X) (Real.first t.table)) fun _ => none)
    fun r => φ r.1.1) (by rw [← b, ← a, mean_lawWith_map]) ?_
  rw [mean_lawWith_serve]
  refine le_trans ?_ (SeedEngine.Proof.Honest.passes E ok X N (renamed p k) good
    ⟨fits.parse, fits.fresh, fits.allowed, fits.needs, fits.shared, fits.read, fits.back⟩ t.table)
  refine mean_ind_mono _ fun r _ h k => h fun j hj => ?_
  obtain ⟨-, -, g, y, -, out⟩ := k.resolve_right (no _ _)
  rw [out j hj]
  rfl
end Plans

/-! ## Admission and batch, over any host whose runs have stored -/
section Above
variable {K : E.Keying} {P : Setting} (T : Serves E K P) (F : P.Dg → K.Fn) {B σ : Type} {RB : B → Type} (run : E.H → P.Id)

/-- The holders of a list admit their runs in turn. -/
def admitEach : List E.H → Joint K P B RB Unit
  | [] => pure ()
  | j :: l => .ask (.inr (.admit j (run j))) fun _ => admitEach l

variable (X) in
/-- Party `i` is asked for a salt, all holders admit their runs, and the batch of the plan runs. The event is that the first request is
refused and that all targets get a result. -/
def admitting (i : E.H) (p : E.Plan) : Joint K P B RB Prop := do
  let a : Option E.Dg ← .ask (.inr (.run (.draw i))) .ret
  admitEach run univ.toList
  (fun r => a = none ∧ ∀ j ∈ p.prog.targets, (r.2.2 j).isSome) <$> (p.run X).via fun c => .ask (.inr (.run c)) .ret

variable {h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)} {u : σ} {val : (c : P.Look) → c.Ans}
  (e : ∀ c, h (.inr c) u = .pure (val c, u))
include e

theorem base_run {c : E.Call} (hc : ¬ IsFix c) (runs s H) : base T X F h (.inr (.run c runs)) (s, H, u) =
    (lawWith (beside (hashLaw E) (readL (value T F val) runs)) (asks X c s) H).map fun r => (r.1.1, r.1.2, r.2, u) := by
  have e' : onRuns T X F (B := B) (RB := RB) (.inr (.run c runs)) s = (asks X c s).via fun
      | .inl z => .ask (.inr z) .ret
      | .inr (j, p, w) => K.read p w <$> (runs j).elim (pure (Classical.arbitrary _)) fun m =>
          fromRun T F (fun c => .ask (.inl (.inr c)) .ret) j m (.inl w) := by
    cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
  have look (H) (c : P.Look) : Still (Common.under h (keeps (V := Two RB Look.Ans) (hashLaw E))) (H, u) (.ask (.inl (.inr c)) .ret) (val c) :=
    Still.ask ((under_keeps_inl _ h _ H u).trans (by rw [e, PMF.pure_map])) id
  rw [base, Common.under, e']
  refine (congrArg (PMF.map _) (via_beside (ν := hashLaw E) (a := readL (value T F val) runs) (·, u)
    (fun z H => (lawWith_one ..).trans (under_keeps_inr ..)) (fun y H => still_map ?_ _) _ H)).trans (PMF.map_comp ..)
  cases runs y.1
  exacts [Still.pure _, fromRun_still T F (look H) ..]

theorem batch_above (hon : E.corrupt = ∅) (ok : E.Ok) (hX : X.Shaped) (N : E.Matching) (p : E.Plan) (good : p.prog.Good N X)
    (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a) (Q : E.Program) (hQ : K.Alike X Q) {n : P.Dg}
    (res : ∀ j, ∃ a, val (.result (run j)) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n)
    (agree : ∀ l j j', Has j (K.keyOf l) → Has j' (K.keyOf l) → value T F val j (run j) l = value T F val j' (run j') l)
    (i : E.H) (s₀ : E.Table) :
    mean (lawWith (host T X F h) (admitting X run i p) (⟨none, fun _ => none, fun _ => False⟩, Real.first s₀, fun _ => none, u))
      (fun r => ind (¬ r.1)) ≤ p.prog.nodeChance := by
  let t₀ : Gate E P := ⟨none, fun _ => none, fun _ => False⟩
  let x₁ : E.Real := { Real.first s₀ with known := some fun _ => s₀ }
  have admit (t : Gate E P) (x : E.Real) (j) (c : t.name = some n ∨ t.name = none ∧ ¬ t.shown n) :
      host T X F h (.inr (.admit j (run j))) (t, x, fun _ => none, u) =
        .pure ((), admitted t j (run j) n, { x with known := some fun _ => x.hid }, fun _ => none, u) := by
    refine (gate_admit T t (val := val) (fun c => by rw [base_low, e, PMF.pure_map]) _ _).trans ?_
    obtain ⟨a, k, a₁, a₂, rfl⟩ := res j
    rw [k, Option.elim, if_pos ⟨a₁, a₂, c⟩]
    exact (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  have more (q : List E.H) (t : Gate E P) (ht : t.name = some n) {β : Type} (f : Joint K P B RB β) :
      ∃ t' : Gate E P, (∀ j, t.runs j = some (run j) ∨ j ∈ q → t'.runs j = some (run j)) ∧
        lawWith (host T X F h) (do admitEach run q; f) (t, x₁, fun _ => none, u) =
          lawWith (host T X F h) f (t', x₁, fun _ => none, u) := by
    induction q generalizing t with
    | nil => exact ⟨t, fun j h => h.elim id nofun, rfl⟩
    | cons j q ih =>
      obtain ⟨t', a, b⟩ := ih (admitted t j (run j) n) rfl
      refine ⟨t', fun i h => a i ?_, (ask_pure (admit t _ j (.inl ht)) _).trans b⟩
      by_cases c : i = j
      · exact .inl (by simp [admitted, c])
      · exact h.imp (by simp [admitted, c]) fun h => (List.mem_cons.1 h).resolve_left c
  obtain ⟨j₀, hs, el⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (mem_toList.2 (mem_univ i)))
  obtain ⟨t, a, b⟩ := more hs (admitted t₀ j₀ (run j₀) n) rfl ((fun r => (none : Option E.Dg) = none ∧
    ∀ j ∈ p.prog.targets, (r.2.2 j).isSome) <$> (p.run X).via fun c => .ask (.inr (.run c)) .ret)
  have all (j) : t.runs j = some (run j) :=
    a j ((List.mem_cons.1 (el ▸ mem_toList.2 (mem_univ j))).imp_left fun c => by simp [admitted, c])
  rw [admitting, el]
  refine (congrArg (mean · _) ((ask_pure (gate_shut T t₀ i nofun) _).trans
    ((ask_pure (admit t₀ _ j₀ (.inr ⟨rfl, id⟩)) _).trans b))).trans_le ?_
  let g : K.Streams := fun l => if c : ∃ j, Has j (K.keyOf l) then value T F val c.choose (run c.choose) l else Classical.arbitrary _
  let w : E.Answers := fun u => K.read Q u (g (.inl u))
  let low := Common.under (ro (hashLaw E)) fun c s => (asks X c s).via (give fun _ => w)
  rw [mean_lawWith_map, lawWith_via]
  simp only [lawWith_one]
  refine (run_along (h := low) (I := fun y => Inv X y.1 ∧ y.1.known.isSome) (fun y => (t, y.1, y.2, u)) (fun c y k => ?_)
    (fun c y k r hr => ?_) (p.run X) (fun r => ind (¬ (True ∧ ∀ j ∈ p.prog.targets, (r.2.2 j).isSome)))
    (s := (x₁, fun _ => none)) ⟨(Inv.first s₀).dressed s₀ fun _ => rfl, rfl⟩).symm.trans_le
    (le_trans ?_ (passes_on hon p ok hX N good fits no w s₀))
  · refine (gate_run T t c fun i _ => by rw [all]; rfl).trans ?_
    obtain ⟨s, H⟩ := y
    by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc
      obtain ⟨k₀, hk⟩ := Option.isSome_iff_exists.1 k.2
      refine (congrArg _ (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans ?_)
      simp only [low, Common.under, asks, hashOnly_give, engine, lawWith_pure, PMF.pure_map, show s.known = _ from hk,
        Option.getD_some]
      rw [← show s.known = _ from hk]
    · have v := via_beside (h := ro (hashLaw E)) (ν := hashLaw E) (a := fun y : E.H × E.Program × E.Use => w y.2.2) id
        (k := give fun _ => w) (fun z H => (lawWith_call ..).trans (PMF.map_id _).symm) (fun y H => Still.pure _) (asks X c s) H
      rw [base_run T F e hc, beside_congr (a' := fun y : E.H × E.Program × E.Use => w y.2.2) (fun y hy => ?_) (asks_own k.1 c)]
      · dsimp only [id] at v
        simp only [low, Common.under, v, PMF.map_comp]; rfl
      · simp only [decide_eq_false_iff_not, not_or, not_not] at hy
        obtain ⟨-, has, x, r, hr, er⟩ := hy
        have c : ∃ j, Has j (K.keyOf (.inl y.2.2)) := ⟨_, has⟩
        simp only [readL, all, Option.elim, w, g, dif_pos c, ← er, hQ x r hr]
        exact congrArg _ (agree _ _ _ has c.choose_spec)
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact mem_leaves (Ends.via (Ends.and (inv_asks k.1 c) (Ends.mono (stepped_asks c y.1) fun _ ⟨_, e⟩ => e.known k.2)) _) z hz
  · exact mean_ind_mono _ fun r _ c d => c ⟨trivial, fun j hj => d j ⟨hj, hon ▸ notMem_empty j⟩⟩
end Above

/-! ## The set-up on a KEM -/
section Wired
variable {P : Setting} {W : P.Wiring} (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT)

/-- The messages of the honest coordinator. It reads no result, since a set-up whose keys were read cannot be admitted. -/
def sending : Prog (Wire W) Wire.Ans Unit := do
  let salts ← atHolders τ fun j => .ask (.start (run j) j τ) .ret
  let cts ← atHolders τ fun j => .ask (.name (run j) fun l => (salts l).getD (Classical.arbitrary _)) .ret
  let sent ← atHolders τ fun j => .ask (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀) .ret
  let macs ← atHolders τ fun j => .ask (.echo (run j) fun U => (sent (P.maker τ U)).getD 0 j U) .ret
  let _ ← atHolders τ fun j => some <$> .ask (.finish (run j) fun l => (macs l).getD 0 j) .ret
  pure ()

/-- With the reads of all results they are the coordinator of the claim that honest runs store. -/
theorem relay_eq : wiredRelay τ run c₀ = (do
    (sending τ run c₀).via fun c => .ask (.inl c) .ret
    atHolders τ fun j => .ask (.inr (.result (run j))) .ret) := by
  simp only [wiredRelay, relayEnd, sending, atHolders, via_bind, via_pure, via_map, Stored.via_eachOf, via_ite, Marking.via_ask,
    LawfulMonad.bind_assoc, pure_bind]

variable (W) in
/-- The answers to looks. -/
def shown (s : P.State P.K) : (c : P.Look) → c.Ans
  | .result m => match s m with | .stored r => some r.result | _ => none
  | .read m l y => match s m with
    | .stored r => if l ∈ r.peers then some (W.F (r.links l) (P.hashName r.named, s(r.party, l), .inr y)) else none
    | _ => none

variable (z : Seeds W.κ P.H P.Slot) (hash : P.Pairing Key → P.K) (ek : P.H → W.κ.EK)

theorem look_still (u) (c : P.Look) :
    Common.under (ev z hash) (layer (onBytes ek)) (.inr c) u = .pure (shown W u.2 c, u) := by
  have : ev z hash (.inl (.inr c)) u.2 = .pure (shown W u.2 c, u.2) := by
    rw [ev, underBytes, Net.fixed_via (g' := bytes W) fun _ => rfl]
    rcases c with m | ⟨m, l, y⟩
    · simp only [honest, looks, shown]
      cases u.2 m <;> rfl
    · simp only [honest, looks, shown]
      cases u.2 m <;> try rfl
      dsimp only
      split_ifs <;> rfl
  show PMF.map _ (lawWith _ ((·, u.1) <$> Prog.ask _ .ret) _) = _
  rw [lawWith_map, lawWith_one, this, PMF.pure_map, PMF.pure_map]

variable {K : E.Keying} (T : Serves E K P) (F : P.Dg → K.Fn)

variable (X) in
/-- The whole run: a set-up, the admissions and the batch. -/
def honestRun (i : E.H) (p : E.Plan) : Joint K P (Wire W) Wire.Ans Prop := do
  (sending τ run c₀).via fun c => .ask (.inl (.inl c)) .ret
  admitting X (fun j => run (T.same j)) i p

theorem host_messages {B σ : Type} {RB : B → Type} (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (pre : Prog B RB Unit)
    (t s H u) : lawWith (host T X F h) (pre.via fun c => .ask (.inl (.inl c)) .ret) (t, s, H, u) =
      (lawWith h (pre.via fun c => .ask (.inl c) .ret) u).map fun r => (r.1, t, s, H, r.2) := by
  rw [lawWith_via, lawWith_via]
  simp only [lawWith_one]
  exact (lawWith_abs (fun u => (t, s, H, u)) (fun c u => (host_low T X F h c (t, s, H, u)).symm) pre u).symm

variable {τ run z}
theorem stored_agree (ok : P.Ok) (fit : T.fits τ) {y} {s : P.State P.K} (st : ∀ j ∈ P.holders τ, s (run j) =
      .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) j)) (l : K.Label) (j j' : E.H)
    (a : Has j (K.keyOf l)) (a' : Has j' (K.keyOf l)) :
    value T F (shown W s) j (run (T.same j)) l = value T F (shown W s) j' (run (T.same j')) l := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  let R (j : E.H) := takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) (T.same j)
  have key (U : E.Sets ⊕ E.family) (a : Has j (setName U)) (a' : Has j' (setName U)) :
      (R j).result.keys (T.set U) = (R j').result.keys (T.set U) := by
    have m (j) (hj : Has j (setName U)) : T.same j ∈ P.members τ (T.set U) := by
      rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)
    have tw := keyOf_twin (hash := hash) z τ run (P.hashName (naming τ y)) (naming τ y).2
    exact (if_pos (m j a)).trans ((congrArg some ((taken_keys (x := naming τ y) ok tw (m j a)).trans
      (taken_keys (x := naming τ y) ok tw (m j' a')).symm)).trans (if_pos (m j' a')).symm)
  unfold value
  generalize K.keyOf l = b at a a'
  rcases b with U | b | U
  · simp only [shown, st _ (mem _), Option.elim]
    exact congrArg (fun k => F _ (T.key (Option.getD k 0)) l) (key (.inl U) a a')
  · by_cases c : j = j'
    · rw [c]
    obtain rfl : b = s(j, j') := (Sym2.mem_and_mem_iff c).1 ⟨a.1, a'.1⟩
    have ne : T.same j ≠ T.same j' := T.same.injective.ne c
    have o : peer j' s(j, j') = j := by rw [Sym2.eq_swap, peer_mk]
    dsimp only
    rw [peer_mk, o]
    simp only [shown, st _ (mem _)]
    rw [if_pos (show T.same j' ∈ Live.peers _ from mem_erase.2 ⟨ne.symm, mem j'⟩),
      if_pos (show T.same j ∈ Live.peers _ from mem_erase.2 ⟨ne, mem j⟩)]
    have v (o o' : P.K) (a a' : Sym2 P.H) (e : o = o') (e' : a = a') (n) :
      @Eq (P.Out (T.label l)) (W.F o (n, a, .inr (T.label l))) (W.F o' (n, a', .inr (T.label l))) := by subst e e'; rfl
    exact congrArg (fun v : P.Out (T.label l) => ((some v).map (T.answer l)).getD (Classical.arbitrary _))
      (v _ _ s(T.same j, T.same j') s(T.same j', T.same j) (keyOf_symm (hash := hash) z τ run _ (mem j) (mem j') ne) Sym2.eq_swap
        (P.hashName (naming τ y)))
  · simp only [dif_pos a.2, shown, st _ (mem _), Option.elim]
    exact congrArg (fun k => F _ (T.key (Option.getD k 0)) l) (key (.inr ⟨U, a.2⟩) a a')

theorem sending_kept (ok : P.Ok) (hon : ∀ j ∈ P.holders τ, j ∉ P.corrupt) (inj : Set.InjOn run (P.holders τ))
    (right : ∀ x : P.Slot, W.κ.decaps (z.keys x.host).2 (z.links x).1 = (z.links x).2) :
    Sure (Common.under (ev z hash) (layer (onBytes ek))) ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
      (fun _ => none, blank P P.K) fun _ u => ∃ y, ∀ j ∈ P.holders τ, u.2 (run j) =
        .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) j) := fun r hr => by
  have still : Still (Common.under (ev z hash) (layer (onBytes ek))) r.2 (atHolders τ fun j => .ask (.inr (.result (run j))) .ret)
      fun j => if j ∈ P.holders τ then shown W r.2.2 (.result (run j)) else none :=
    Still.eachOf fun j => by split_ifs; exacts [Still.ask (look_still z hash _ r.2 _) id, Still.pure _]
  have k := wiredRelay_kept (hash := hash) ok hon inj right ek c₀
  rw [relay_eq] at k
  exact (k (_, r.2) (mem_lawWith_seq.2 ⟨r, hr, by rw [still]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩)).2

/-- An event that fails with chance at most `δ` on all keys and links that decapsulate and all answers of the hash. -/
theorem le_wired {A : Network W Prop} {δ : ℝ} (pos : 0 ≤ δ) (h : ∀ (z : Seeds W.κ P.H P.Slot) hash,
    (∀ x : P.Slot, W.κ.decaps (z.keys x.host).2 (z.links x).1 = (z.links x).2) →
    mean (lawWith (Common.under (ev z hash) (layer (onBytes fun k => (z.keys k).1))) A (fun _ => none, blank P P.K))
      (fun r => ind (¬ r.1)) ≤ .ofReal δ) : 1 - Fintype.card P.Slot * W.κ.failure - δ ≤ wired A := by
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  rw [ahead, sub_sub, sub_le_iff_le_add, GyreHelped.Links.Kem.chance, Env.Pr, GyreHelped.Links.Kem.law_sample, ← ENNReal.toReal_one]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => PMF.coe_le_one _ _) (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) pos, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, add_comm _ (ENNReal.ofReal δ),
    ← add_assoc, ← mean_const (seeds W.κ (Slot.host (G := P))) 1, ← mean_const (seeds W.κ (Slot.host (G := P))) (ENNReal.ofReal δ), ← mean_add]
  refine (mean_le_add_bad _ (B := fun z => ∃ x ∈ univ, W.κ.decaps (z.keys (Slot.host x)).2 (z.links x).1 ≠ (z.links x).2)
    (fun _ => le_rfl) fun z _ right => ?_).trans (add_le_add le_rfl ((mean_ind_exists_le ..).trans_eq ?_))
  swap
  · simp only [GyreHelped.Links.Kem.fails, sum_const, card_univ, nsmul_eq_mul]
  push Not at right
  have split (l : PMF Prop) (k : mean l (fun a => ind (¬ a)) ≤ .ofReal δ) : 1 ≤ l True + .ofReal δ := by
    rw [← mean_ind_true, ← mean_const l 1]
    refine le_trans (mean_mono _ fun a _ => ?_) ((mean_add ..).trans_le (add_le_add le_rfl k))
    by_cases c : a <;> simp [ind, c]
  refine split _ ?_
  rw [Env.closed, Env.law_fixed, Net.fixed_via (g' := kemAns z) fun q => by cases q <;> rfl, client, aside, Net.fixed_map, mean_map,
    fixed_keeps]
  refine (ro_tables _ fun r : Prop => ind (¬ r)).trans_le (mean_le _ fun hash _ => ?_)
  rw [Net.fixed_via (g' := (Sum.rec (kemAns z) hash : (c : Outer W) → Outer.Ans c)) fun | .inl _ => rfl | .inr _ => rfl,
    Net.fixed_map, mean_map, Net.fixed_serve]
  exact (mean_lawWith_serve (ev z hash) _ _ _ _ fun r => ind (¬ r.1.1)).trans_le (h z hash fun x => right x (mem_univ _))

/-- **An honest batch passes in the real world, from the KEM on.** Let all holders be honest, and take any KEM, hashes and keyed functions.
An honest coordinator runs a set-up on terms that fit. Then a party refuses to draw a salt, all holders admit their runs, and a first
batch runs on the stored keys. If all programs read alike and no replies of honest code are refused, all targets get a result, but for one
failure of decapsulation for each slot and the chance that the coin of a level meets a node. -/
theorem wired_passes (hon : E.corrupt = ∅) (ok : E.Ok) (ok' : P.Ok) (hX : X.Shaped) (N : E.Matching) (p : E.Plan)
    (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a) (Q : E.Program) (hQ : K.Alike X Q) (fit : T.fits τ)
    (inj : Set.InjOn run (P.holders τ)) (i : E.H) {δ : ℝ} (pos : 0 ≤ δ) (node : p.prog.nodeChance ≤ .ofReal δ) :
    1 - Fintype.card P.Slot * W.κ.failure - δ ≤ wired (above T X F (honestRun X τ run c₀ T i p)) := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  refine le_wired pos fun z hash right => le_trans ?_ node
  rw [above, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine (mean_lawWith_seq ..).trans_le ((congrArg (mean · _) (host_messages T F _ _ _ _ _ _)).trans_le ?_)
  refine (mean_map ..).trans_le (mean_le _ fun r hr => ?_)
  obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok' hon' inj right r hr
  exact batch_above T F _ (look_still z hash _ r.2) hon ok hX N p good fits no Q hQ (n := P.hashName (naming τ y))
    (fun j => ⟨_, by simp only [shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩) (stored_agree hash T F ok' fit st) i _
end Wired

end SeedEngine.Setup.Witness.Passing
