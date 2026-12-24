import Seed.Statement.LazySession
import Seed.Proof.LazyMember
import Seed.Proof.LazyCapsules
import Seed.Proof.SessionKemPlant
/-! # The session's reduction to IND-CCA security is lazy -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Session Seed.Session.Real
variable {D F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] {cells : Cells D}

/-- Each entry of the draws z d costs one read. -/
structure Entries1 (cells : Cells D) (z : D → Draws w Dg Y) : Prop where
  hash : ∀ a, Knows cells 1 fun d => (z d).hash a
  part : ∀ r i, Knows cells 1 fun d => (z d).part r i
  blind : ∀ r i, Knows cells 1 fun d => (z d).blind r i
  key : ∀ r v j h κ, Knows cells 1 fun d => (z d).key r v j h κ
  pad : ∀ r v j h κ, Knows cells 1 fun d => (z d).pad r v j h κ
  stream : ∀ r i j κ, Knows cells 1 fun d => (z d).stream r i j κ
  weigh : ∀ r i a, Knows cells 1 fun d => (z d).weigh r i a
  seed : ∀ r u y, Knows cells 1 fun d => (z d).seed r u y
  freshSeed : ∀ r u, Knows cells 1 fun d => (z d).freshSeed r u
  freshTail : ∀ r v, Knows cells 1 fun d => (z d).freshTail r v
theorem entries1 : Entries1 (drawCells w Dg Y) fun z => z where
  hash a := ((knows_one Dg).row a).fst.of _
  part r i := (((knows_one p.Coin).row i).row r).fst.snd.of _
  blind r i := (((knows_one (Blind (F := F) w.τ)).row i).row r).fst.snd.snd.of _
  key r v j h κ := ((((((knows_one K).row κ).row h).row j).row v).row r).fst.snd.snd.snd.of _
  pad r v j h κ := ((Knows.at (cs := fun v => .table F (.table F (.table K (.one (p.Pair v))))) v
    ((((knows_one (p.Pair v)).row κ).row h).row j)).row r).fst.snd.snd.snd.snd.of _
  stream r i j κ := (((((knows_one (Point p w.τ)).row κ).row j).row i).row r).fst.snd.snd.snd.snd.snd.of _
  weigh r i a := ((((knows_one G).row a).row i).row r).fst.snd.snd.snd.snd.snd.snd.of _
  seed r u y := ((((knows_one Y).row y).row u).row r).fst.snd.snd.snd.snd.snd.snd.snd.of _
  freshSeed r u := (((knows_one Y).row u).row r).fst.snd.snd.snd.snd.snd.snd.snd.snd.of _
  freshTail r v := ((Knows.at (cs := fun v => .one (p.Tail v)) v (knows_one (p.Tail v))).row
    r).snd.snd.snd.snd.snd.snd.snd.snd.snd.of _

abbrev Coins (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) := w.τ.Run → F → F → Bool → Cn
/-- What process π reads under the join list J. -/
def source (z : Draws w Dg Y) (co : Coins w) (π : Pr) (J : Joins (F := F) w.τ) : Sources p (Real.τ w Dg) :=
  ⟨(plan z).run, (plan z).part, (plan z).id, (plan z).counted, (plan z).fileId, (plan z).echoed, (plan z).slice,
    (plan z).root, fun _ => (co (w.attempt π, J) (w.point π) · false),
    fun _ => (co (w.attempt π, J) (w.point π) · true), (env z π J).part, (env z π J).blind, z.key, z.pad, z.stream,
    (env z π J).weigh⟩

variable {z : D → Draws w Dg Y} (hz : Entries1 cells z) {co : D → Coins w} (hc : ∀ r i j b, Knows cells 1 (co · r i j b))
include hz hc
theorem fed (π J) : Fed cells fun d => source (z d) (co d) π J :=
  ⟨fun _ _ => hz.hash _, fun _ => hz.hash _, fun _ _ _ => hz.hash _, fun _ _ => hz.hash _, fun _ _ _ => hz.hash _,
    fun a b => (hz.hash (.echoed a b)).map fun n => @ite _ (b = fun _ => none) (propDecidable _) a n,
    fun _ => hz.hash _,
    fun _ => hz.hash _, fun _ _ => hc _ _ _ _, fun _ _ => hc _ _ _ _,
    fun _ => hz.part _ _, fun _ => hz.blind _ _, hz.key, hz.pad, hz.stream, fun _ _ _ => hz.weigh _ _ _⟩
omit hc in
theorem k_inbox (σ : State w Dg) (π x) : Knows cells (6 * wide F V + (1 + 1)) fun d => inbox (z d) σ π x := by
  let z₀ : Draws w Dg Y := Classical.arbitrary _
  have h : Knows cells _ fun d => context (plan (z d)) (env (z d) π (σ.mem π).joins) (σ.mem π) :=
    k_context (fed hz (co := fun _ => w.coins) (fun _ _ _ _ => knows_const _) π (σ.mem π).joins) (plan z₀)
      (env z₀ π (σ.mem π).joins) (σ.mem π)
  refine (h.pair ((hz.hash (.part none)).pair (hz.hash (.slice none)))).of_fixes fun d d' e => funext fun j => ?_
  simp only [Prod.mk.injEq] at e
  have : ∀ b, Parses (z d) (w.attempt π) b = Parses (z d') (w.attempt π) b := fun b => by
    rcases b with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ <;> simp only [Parses, e.2.1, e.2.2]
  simp only [inbox, Counts, e.1, this]

variable (sd : Pr ⊕ P → Sd) (la : P → K) (κ : Kem Sd Cn EK Sd Ct K) (σ σ' : State w Dg)
theorem k_out (π x) : Knows cells (57 * square F V) fun d => kout ((sd, la, co d), κ) (z d) σ π x := by
  have := sizes (F := F) (V := V)
  let z₀ : Draws w Dg Y := Classical.arbitrary _
  let J (y : Inbox p (Real.τ w Dg)) : Joins (F := F) w.τ :=
    if (σ.mem π).last = some .join then listIn (τ := Real.τ w Dg) (w.attempt π) y else (σ.mem π).joins
  simp only [kout_eq]
  refine Knows.mono ((k_inbox hz σ π x).bind (f := fun y d => if Allowed σ π then Session.round
    (kplan ((sd, la, co d), κ) (z d)) (kenv ((sd, la, co d), κ) (z d) π (J y)) (σ.mem π) y else none) fun y =>
      knows_ite _ (k_round (fed hz hc π (J y)) (kplan ((sd, la, w.coins), κ) z₀)
        (kenv ((sd, la, w.coins), κ) z₀ π (J y)) (σ.mem π) y) (knows_const _)) ?_
  omega
omit hc in
theorem k_name (r) : Knows cells 1 fun d => name (z d) σ r :=
  (hz.hash (.run r)).map fun n δ => if σ.named δ = none ∧ n = δ then some r else σ.named δ
theorem k_step (x : KCall w Dg) : Knows cells (cost (· matches .game (.round ..)) (58 * square F V) 1 x)
    fun d => kstep ((sd, la, co d), κ) (z d) σ x := by
  have := sizes (F := F) (V := V)
  have h (d d') : ∀ a, (World.fr (w := w) ((sd, la, co d), κ)).ek a = (World.fr (w := w) ((sd, la, co d'), κ)).ek a :=
    fun _ => rfl
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x =>
      show Knows cells (58 * square F V) _
      simp only [kstep_round]
      refine Knows.mono ((k_out hz hc sd la κ σ π x).bind (b := 1) (f := fun (o : Out p (Real.τ w Dg)) d => match o with
        | some (m, y) => ({ σ with
            mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
            named := if Member.last m = some Step.join then σ.named else name (z d) σ (w.attempt π, m.joins)
            record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
              some (m.counted, m.files) else σ.record r } : State w Dg)
        | none => σ) fun o => ?_) (by omega)
      rcases o with _ | ⟨m, y⟩
      · exact knows_const _
      · exact (k_name hz σ (w.attempt π, m.joins)).of_fixes fun _ _ e => by simp only [e]
    | hash a =>
      cases a with
      | run r => exact (k_name hz σ r).map fun n => ({ σ with named := n } : State w Dg)
      | _ => exact knows_const σ
    | fix t =>
      refine (hz.hash (.root t)).of_fixes fun d d' e => ?_
      simp only [kstep, Call.to, step, apply_ite (State.to · w), Draws.to, In.to, e]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    | corrupt c =>
      exact (knows_const ()).of_fixes fun d d' _ => congrArg (fun β => { σ with book := β }) (book_congr (h d d')
        (β := σ.book) (x := .corrupt c) (x' := .corrupt c) (γ := σ.book.move (.corrupt c)) rfl rfl)
    | erase π c =>
      exact (knows_const ()).of_fixes fun d d' _ => congrArg (fun β => { σ with book := β }) (book_congr (h d d')
        (β := σ.book) (x := .erase π c) (x' := .erase π c) (γ := σ.book.move (.erase π c)) rfl rfl)
    | vote r v j i c =>
      exact (k_name hz σ r).of_fixes fun d d' e => congrArg₂ (fun β n => { σ with book := β, named := n })
        (book_congr (h d d') (β := σ.book) (x := .vote r v j i c) (x' := .vote r v j i c)
          (γ := σ.book.move (.vote r v j i c)) rfl rfl) e
    | testSeed r u =>
      exact (k_name hz σ r).of_fixes fun d d' e => congrArg₂ (fun β n => { σ with book := β, named := n })
        (book_congr (h d d') (β := σ.book) (x := .testSeed r u) (x' := .testSeed r u)
          (γ := σ.book.move (.testSeed r u)) rfl rfl) e
    | tail r v =>
      refine (knows_const ()).of_fixes fun d d' _ => congrArg (fun β => { σ with book := β }) (book_congr (h d d')
        (β := σ.book) (x := .tail r v) (x' := .tail r v) (γ := σ.book.move (.tail r v)) ?_ ?_) <;>
        simp only [Frame.Book.move, apply_ite (bookTo _)] <;> rfl
    | testTail r v =>
      refine (knows_const ()).of_fixes fun d d' _ => congrArg (fun β => { σ with book := β }) (book_congr (h d d')
        (β := σ.book) (x := .testTail r v) (x' := .testTail r v) (γ := σ.book.move (.testTail r v)) ?_ ?_) <;>
        simp only [Frame.Book.move, apply_ite (bookTo _)] <;> rfl
    | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
  all_goals exact knows_const σ

omit hz hc in
/-- The answer to a call from the states before and after it. -/
def answerBy (W : World w) (real : Bool) (z : Draws w Dg Y) (σ σ' : State w Dg) : (x : KCall w Dg) → x.Reply Y
  | .game (.hashKey r v j h κ) => some (z.key r v j h κ)
  | .game (.hashStream r i j κ) => some (z.stream r i j κ)
  | .game x => x.back W.fr (reply (z.to W.fr) (σ.to W.fr) real (σ'.to W.fr) (x.to W.fr))
  | .publicKey a => W.fr.ek a
  | .keySeed a => if Read W.fr (σ.to W.fr).book a then some (W.fr.seed a) else none
  | .lasting a => if a ∈ (σ.to W.fr).book.corrupt then some (W.fr.lasting a) else none
  | .kemCoins r i j b => if i ∈ W.fr.exposedIn (σ.to W.fr).book.exposed r then some (W.fr.coins r i j b) else none
omit hz hc in
theorem answerAt_eq (W : World w) (real : Bool) (z : Draws w Dg Y) (σ : State w Dg) (x : KCall w Dg) :
    answerAt W.fr real z (σ.to W.fr) x = answerBy W real z σ (kstep W z σ x) x := by
  rcases x with x | _ | _ | _ | _
  · have f : step (z.to W.fr) (σ.to W.fr) Frame.Safe (x.to W.fr) = (kstep W z σ (.game x)).to W.fr := rfl
    cases x <;> simp only [answerAt, answerBy, f]
  all_goals rfl
theorem k_answerBy (real : Bool) (x : KCall w Dg) : Knows cells (cost (· matches .game (.round ..))
    (57 * square F V) 3 x) fun d => answerBy ((sd, la, co d), κ) real (z d) σ σ' x := by
  rcases x with x | a | a | a | ⟨r, i, j, b⟩
  · cases x with
    | hash a => exact ((hz.hash a).of_fixes fun _ _ e => by cases a <;> exact e).mono (by simp [cost])
    | hashKey r v j h u => exact ((hz.key r v j h u).map some).mono (by simp [cost])
    | hashPad r v j h u => exact (hz.pad r v j h u).mono (by simp [cost])
    | hashStream r i j u => exact ((hz.stream r i j u).map some).mono (by simp [cost])
    | hashWeigh r i a => exact (hz.weigh r i a).mono (by simp [cost])
    | hashSeed r u y => exact (hz.seed r u y).mono (by simp [cost])
    | round π x => exact (k_out hz hc sd la κ σ π x).map (Option.map (·.2))
    | coins r i =>
      exact (((hz.part r i).pair (hz.blind r i)).map fun y =>
        if i ∈ (World.fr (w := w) ((sd, la, w.coins), κ)).exposedIn σ.book.exposed r then some y else none).mono (by simp [cost])
    | vote r v j i c =>
      let u := if i = 0 then la (p.party r.1 j) else κ.decaps (κ.keygen (sd (.inr (p.party r.1 j)))).2 c
      exact (((hz.hash (.run r)).bind (f := fun δ d => (z d).key δ v j i u) fun δ => hz.key δ v j i u).map fun y =>
        if (r, v, j) ∈ σ'.book.votes then some y else none).mono (by simp [cost])
    | testSeed r u =>
      rcases hd : σ.record r with _ | E
      · exact (knows_const ()).of_fixes fun _ _ _ => by
          simp only [answerBy, Call.to, Call.back, reply, State.to, hd]; rfl
      · refine ((((hz.hash (.run r)).bind (f := fun δ d => (z d).seed δ u (value σ r E (p.row u) 0).1) fun δ =>
          hz.seed δ u _).pair (hz.freshSeed r u)).of_fixes fun d d' e => ?_).mono (by simp [cost])
        simp only [Prod.mk.injEq] at e
        simp only [answerBy, Call.to, Call.back, reply, State.to, hd, Option.bind_some]
        exact ite_congr rfl (fun _ => congrArg some (ite_congr rfl (fun _ => e.1) fun _ => e.2)) fun _ => rfl
    | testTail r v =>
      refine ((hz.freshTail r v).of_fixes fun d d' e => ?_).mono (by simp [cost])
      simp only [answerBy, Call.to, Call.back, reply, Draws.to, e]
      rfl
    | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · exact (knows_const ()).of_fixes fun _ _ _ => by cases a <;> rfl
  · exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · exact ((hc r i j b).map fun t =>
      if i ∈ (World.fr (w := w) ((sd, la, w.coins), κ)).exposedIn σ.book.exposed r then some t else none).mono (by simp [cost])
/-- The answer and the next state. -/
theorem k_both (real : Bool) (x : KCall w Dg) : Knows cells (cost (· matches .game (.round ..))
    (115 * square F V) 4 x) fun d => (answerAt (World.fr ((sd, la, co d), κ)) real (z d) (σ.to _) x,
      kstep ((sd, la, co d), κ) (z d) σ x) := by
  simp only [answerAt_eq]
  refine ((k_step hz hc sd la κ σ x).bind (f := fun σ' d => (answerBy ((sd, la, co d), κ) real (z d) σ σ' x, σ'))
    fun σ' => (k_answerBy hz hc sd la κ σ σ' real x).map (·, σ')).mono ?_
  unfold cost
  split_ifs <;> omega
omit hz hc

theorem brief_mapM {Q ι β : Type} {R : Q → Type} {f : ι → Prog Q R β} (l : List ι) (h : ∀ i, Brief 1 (f i)) :
    Brief l.length (l.mapM f) := by
  induction l with
  | nil => exact brief_pure _
  | cons i l ih =>
    simp only [List.mapM_cons]
    exact Brief.mono (brief_bind (h i) fun b => brief_bind (b := 0) ih fun bs => brief_pure (b :: bs))
      (by simp [Nat.add_comm])
theorem ciphertexts_le {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (x : KCall w Dg) (A : Ct → Bool) :
    (x.ciphertexts.filter A).length ≤ N * (x matches .game (.round ..) : Bool).toNat +
      1 * (x matches .game (.vote ..) : Bool).toNat := by
  refine (List.length_filter_le _ _).trans ?_
  rcases x with x | _ | _ | _ | _
  · cases x with
    | round π x =>
      have := hN (w.attempt π)
      refine (List.length_filterMap_le _ _).trans ?_
      simpa
    | _ => simp [KCall.ciphertexts]
  all_goals simp [KCall.ciphertexts]

theorem secret_coins (r i j b) : Knows (secretCells w) 1 fun x => x.2.2 r i j b :=
  (((((knows_one Cn).row b).row j).row i).row r).snd.snd
theorem secret_seeds : Knows (secretCells w) (Fintype.card (Pr ⊕ P) + Fintype.card P) fun x => (x.1, x.2.1) := by
  have h1 : ∀ a, Knows (secretCells w) 1 fun x => x.1 a := fun a => ((knows_one Sd).row a).fst
  have h2 : ∀ a, Knows (secretCells w) 1 fun x => x.2.1 a := fun a => ((knows_one K).row a).fst.snd
  simpa only [mul_one] using (knows_all h1).pair (knows_all h2)
theorem Entries1.both {D' D'' : Type} {c' : Cells D'} {c'' : Cells D''} {z : D → Draws w Dg Y} (h : Entries1 cells z) :
    Entries1 ((c'.prod cells).prod c'') fun d => z d.1.2 :=
  ⟨fun a => (h.hash a).snd.fst, fun r i => (h.part r i).snd.fst, fun r i => (h.blind r i).snd.fst,
    fun r v j i u => (h.key r v j i u).snd.fst, fun r v j i u => (h.pad r v j i u).snd.fst,
    fun r i j u => (h.stream r i j u).snd.fst, fun r i a => (h.weigh r i a).snd.fst,
    fun r u a => (h.seed r u a).snd.fst, fun r u => (h.freshSeed r u).snd.fst, fun r v => (h.freshTail r v).snd.fst⟩

variable (kem : Kem Sd Cn EK DK Ct K) (real : Bool) (c : Link Pr F) (ek : EK) (y : Ct × K)
theorem reads_kemHost (sd la m) (x : KCall w Dg) (st : State w Dg × Bool) :
    Reads (kemCells w Dg Y) (cost (· matches .game (.round ..)) (roundReads V F) 5 x)
      fun d => kemHost real kem c ek y (((sd, la, d.1.1.2.2), d.1.2), m) x st := by
  have asks : Brief (cost (· matches .game (.round ..)) (Fintype.card F) 1 x)
      ((x.ciphertexts.filter (· ≠ y.1)).mapM fun t => (fun κ => (t, κ)) <$> (call t : Prog Ct (fun _ => K) K)) := by
    refine Brief.mono (brief_mapM _ fun _ => brief_ask _ _) ((ciphertexts_le (fun _ => card_le_univ _) x _).trans ?_)
    rcases x with x | _ | _ | _ | _
    · cases x <;> simp [cost]
    all_goals simp [cost]
  refine Reads.mono (Reads.mapKnows (b := cost (· matches .game (.round ..)) (115 * square F V) 4 x)
    (reads_const asks) fun ks => ?_) ?_
  · generalize (fun t => ((ks.find? (·.1 = t)).map (·.2)).getD y.2) = dec
    let κ := (PW (w := w) kem c (sd, la, w.coins) m ek y dec).2
    let co (d : (Secrets w × Draws w Dg Y) × Cn) := (PW (w := w) kem c (sd, la, d.1.1.2.2) m ek y dec).1.2.2
    have hc : ∀ r i j b, Knows (kemCells w Dg Y) 1 (co · r i j b) := fun r i j b =>
      (secret_coins r i j b).fst.fst.map fun t => if c.Is (withSecrets w (sd, la, w.coins) κ) r i j b then m else t
    refine ((k_both entries1.both hc sd la κ st.1 real x).map fun a =>
      (a.1, a.2, st.2 || decide (¬ Opened c st.1 ∧ x.key = some y.2))).of_fixes fun d d' e => ?_
    have pw : ∀ d : (Secrets w × Draws w Dg Y) × Cn,
        PW kem c (sd, la, d.1.1.2.2) m ek y dec = ((sd, la, co d), κ) := fun _ => rfl
    simp only [planted_eq, stepAt_to, open_to]
    rw [pw d, pw d']
    exact e
  · have := sizes (F := F) (V := V)
    have : Fintype.card F ≤ wide F V := by unfold wide; omega
    unfold cost roundReads
    rw [← square]
    split_ifs <;> omega

/-- The host that keeps the seeds, the secrets and the planted coins. -/
def keptHost (d : (Secrets w × Draws w Dg Y) × Cn) (x : KCall w Dg)
    (u : (((Pr ⊕ P → Sd) × (P → K)) × Cn) × State w Dg × Bool) :=
  (fun r => (r.1, u.1, r.2)) <$> kemHost real kem c ek y (((u.1.1.1, u.1.1.2, d.1.1.2.2), d.1.2), u.1.2) x u.2
theorem toCca_eq (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) : toCca real kem c 𝒜 ek y = whole _ >>= fun d =>
    pure (((d.1.1.1, d.1.1.2.1), d.2), {}, false) >>= fun s => 𝒜.serve (keptHost kem real c ek y d) s >>=
      fun o => pure o.2.2.2 := by
  unfold toCca
  refine congrArg (sample _ >>= ·) (funext fun d => ?_)
  rw [pure_bind]
  exact serve_kept (fun u : ((Pr ⊕ P → Sd) × (P → K)) × Cn =>
    kemHost real kem c ek y (((u.1.1, u.1.2, d.1.1.2.2), d.1.2), u.2)) ((d.1.1.1, d.1.1.2.1), d.2) 𝒜 ({}, false)
    fun o => pure o.2.2
theorem session : SessionLazy w Dg Y kem := fun α real c ek y => by
  have first : Knows (kemCells w Dg Y) (Fintype.card (Pr ⊕ P) + Fintype.card P + 1)
      fun d => ((d.1.1.1, d.1.1.2.1), d.2) := (secret_seeds (w := w)).fst.fst.pair (knows_one Cn).snd
  refine ⟨reads_kemHost kem real c ek y, local_of ⟨_, _, _, _, fun _ => True, toCca_eq kem real c ek y,
    ⟨(Classical.arbitrary _, {}, false), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _,
    first.map (·, ({} : State w Dg), false) _ _, fun x u _ => ?_, fun _ => reads_pure _⟩,
    fun 𝒜 N n v hN hn hv => Prog.Calls.sample_bind fun d => Prog.Calls.bind_le (calls_serve₂ (b := 1)
      (fun x st => ((brief_mapM _ fun _ => brief_ask _ _).2.mono (ciphertexts_le hN x _)).map) hn hv _)
      (fun _ => Prog.Calls.pure _ 0) (by omega)⟩
  exact Reads.map (reads_kemHost kem real c ek y u.1.1.1 u.1.1.2 u.1.2 x u.2) _
end Seed.Lz
