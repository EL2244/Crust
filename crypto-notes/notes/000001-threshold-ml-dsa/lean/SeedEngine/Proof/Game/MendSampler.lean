import SeedEngine.Proof.Game.Top
import SeedEngine.Proof.Game.MendSamplerLaw
/-! The theorem with another draw after a spoil. Off clashes the draw may test the record at matched places only. -/
noncomputable section
namespace SeedEngine.Proof.Sampler
open Common Finset Function Classical Setting Proof.Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable (G) in
/-- A test on hidden streams, with the arguments of a draw. -/
abbrev Test := G.Program → G.Rest → G.Hand → (G.H → G.Priv) → G.Replies → G.Entries → G.Stream → Prop

section Worlds
variable (X M) (K : Test G)

def spoils₁ (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : Plays G G.Track :=
  if T.doomed ∧ ¬ P.Sealed ∧ T.spoil = none then do
    match ← adv (.spoil rid) with
    | none => pure T
    | some (rest, car, priv) =>
      if k : ∃ j x, priv j = some x then
        let x (j : G.H) := (priv j).getD k.choose_spec.choose
        let h : G.Hand := ⟨t.src rid, fun s c => (P.reads s c).map fun _ => car s c, car, 0⟩
        (fun a => { T with spoil := some (h.hiding a, x) }) <$>
          help (.world rid (K P rest h x (P.replies T.main.seen) fun p => T.record (.prog p)))
      else pure T
  else pure T

def reply₁ (i : G.H) (n : ℕ) (e : G.Str) (s : G.Sim) : Plays G (G.Sent × G.Sim) :=
  match s.runs i n with
  | .live L =>
    match s.tracks L.view.rid with
    | some T =>
      if L.view.len < L.req.prog.last then do
        match ← advance (fun c => adv (.hash c)) X L.req.prog i L.view L.sent e with
        | none => (.stop, ·) <$> plain (fails s i n)
        | some v =>
          let T ← if i ∈ L.req.prog.preparers then follows₀ L.req.prog v T >>= spoils₁ K L.req.prog (s.table L.req.prog) v.rid
            else pure T
          sends₀ X (M L.req.prog) s i n { L with view := v } T
      else (.stop, ·) <$> plain (fails s i n)
    | none => pure (.stop, s)
  | _ => pure (.stop, s)

def front₁ : (c : G.Call) → G.Sim → Plays G (Call.Ans G c × G.Sim)
  | .reply i n e entry, s => do
    let _ ← usr (.give i n fun _ => entry)
    reply₁ X M K i n e s
  | c, s => front₀ X M c s

def mid₁ (mode : Bool) : (c : G.Call) → Mid G → PMF (Call.Ans G c × Mid G) := under (Game.inner X M mode) (front₁ X M K)

def runMid₁ (mode : Bool) {α : Type} (A : Prog G.Call (Call.Ans G) α) : PMF (α × Mid G) :=
  (unif (Omega G)).bind fun ω => lawWith (mid₁ X M K mode) A (Sim₀, Vault.first ω, Tape.first)

/-- On a true rest the test asks for this rest and for a true record at matched places, loose ones aside. -/
def Narrow : Prop := ∀ y z, X.parse y = some z → ¬ z.prog.Sealed → ∀ t h x e record a, K z.prog ((M z.prog).rest t) h x e record a ↔
  (M z.prog).rest (h.hiding a).t = (M z.prog).rest t ∧
    ∀ p b, z.prog.Matched p → record p = some b → ¬ z.prog.Loose p → z.prog.truth (h.hiding a) x e p = b
end Worlds

variable {K : Test G} {D : G.Draw} {α : Type}

theorem mean_runMid₁ (mode : Bool) (A : Prog G.Call (Call.Ans G) α) (φ : α × Vault G × Tape G → ℝ≥0∞) :
    mean (runMid₁ X M K mode A) (fun r => φ (r.1, r.2.2)) =
      mean (runInner X M mode (Prod.fst <$> A.serve (front₁ X M K) Sim₀)) φ := by
  simp only [runMid₁, runInner, mean_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]; rfl

/-! ## The mode false -/
section False
open ToIdeal

theorem parsed_reply₁ {s : G.Sim} (hs : Parsed X s) (i n e) : Common.Leaves (fun r => Parsed X r.2) (reply₁ X M K i n e s) := by
  have stop : Common.Leaves (fun r : G.Sent × G.Sim => Parsed X r.2) ((Sent.stop, ·) <$> plain (fails s i n)) :=
    Ends.map' (Ends.via (parsed_fails hs i n) _) fun _ h => h
  rw [reply₁]
  split
  · next L hL =>
    split
    · split
      · refine Ends.seq _ fun o => ?_
        cases o with
        | none => exact stop
        | some v =>
          dsimp only
          split <;> exact Ends.seq _ fun _ => parsed_sends₀ (L := { L with view := v }) hs _ _ _ (hs _ _ L (.inr hL)) _
      · exact stop
    · exact hs
  · exact hs

theorem parsed_front₁ (c : G.Call) {s : G.Sim} (hs : Parsed X s) : Common.Leaves (fun r => Parsed X r.2) (front₁ X M K c s) := by
  have := parsed_front₀ (M := M) c hs
  cases c with
  | reply i n y e => exact Ends.seq _ fun _ => parsed_reply₁ hs ..
  | _ => exact this

theorem twin_spoils₁ {P : G.Program}
    (hD : ¬ P.Sealed → ∀ rest h x e record, D P rest h x e record = given (unif _) (K P rest h x e record))
    (t : G.Table) (rid : G.Dg) (T : G.Track) : Twin X M (spoils₁ K P t rid T) (spoilsBy D P t rid T) := by
  unfold spoils₁ spoilsBy
  refine .ite (fun c => (Twin.adv _).bind fun a => ?_) fun _ => .pure _
  rcases a with _ | ⟨rest, car, priv⟩
  · exact .pure _
  · dsimp only
    split
    · rw [hD c.2.1]; exact (Twin.world _ _).map _
    · exact .pure _

variable (hX : X.Ok M)
  (hD : ∀ y z, X.parse y = some z → ¬ z.prog.Sealed → ∀ rest h x e record,
    D z.prog rest h x e record = given (unif _) (K z.prog rest h x e record))
include hX hD

theorem twin_reply₁ {s : G.Sim} (hs : Parsed X s) (i n y) :
    Twin X M (reply₁ X M K i n y s) (simulatorBy X M D (.reply i n y) s) := by
  simp only [reply₁, simulatorBy]
  rcases e : s.runs i n with _ | L | L | _ <;> try exact .pure _
  obtain ⟨x, hx⟩ := hs i n L (.inr e)
  dsimp only
  rcases s.tracks L.view.rid with _ | T
  · exact .pure _
  · refine .ite (fun _ => (twin_advance _ _ _ _ _).bind fun o => ?_) fun _ => (Twin.plain _).map _
    rcases o with _ | v
    · exact (Twin.plain _).map _
    · have t (T : G.Track) := twin_sends (X := X) (M := M) (M L.req.prog) s i n { L with view := v } T fun hi =>
        ((hX.good x _ hx).1.shape.dealers i hi).2.2.1
      exact .ite (fun _ => ((twin_follows _ _ _).bind fun _ => twin_spoils₁ (hD x _ hx) _ _ _).bind t) fun _ => (Twin.pure _).bind t

theorem front₁_drop (c : G.Call) {s : G.Sim} (hs : Parsed X s) (u : G.Func × Tb G) :
    lawWith (fh X M) ((front₁ X M K c s).via drop) u = lawWith (fh X M) (frontBy X M D c s) u := by
  have := front_drop hX c hs u
  cases c with
  | reply i n y entry =>
    simp only [front₁, frontBy, via_bind, usr, via_call, drop, lawWith_seq, Twin.law (twin_reply₁ hX hD hs i n y)]
  | _ => exact this

theorem toIdeal₁ (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) :
    mean (runMid₁ X M K false A) (fun r => g r.1) = mean ((idealBy X M D).law A) g := by
  have d (s : Mid G) : (lawWith (mid₁ X M K false) A s).map (fun r => (r.1, (r.2.1, r.2.2.1.F, r.2.2.2.tab))) =
      lawWith (under (fh X M) fun c S => (front₁ X M K c S).via drop) A (s.1, s.2.1.F, s.2.2.tab) := by
    refine lawWith_abs (fun s : Mid G => (s.1, s.2.1.F, s.2.2.tab)) (fun c s => ?_) A s
    rw [mid₁, under, under, ← plays_drop]
    simp only [PMF.map_comp]; rfl
  have e (ω : Omega G) : mean (lawWith (mid₁ X M K false) A (Sim₀, Vault.first ω, Tape.first)) (fun r => g r.1) =
      mean (lawWith (under (fh X M) (frontBy X M D)) A (Sim₀, (Vault.first ω).F, fun _ => none)) fun r => g r.1 := by
    rw [← lawWith_congr (h := under (fh X M) fun c S => (front₁ X M K c S).via drop) (Inv := fun s => Parsed X s.1)
      (fun c s hs => by rw [under, under, front₁_drop hX hD c hs]) (fun c s hs r hr => ?_) A parsed_first]
    · exact ((congrArg (mean · fun r => g r.1) (d (Sim₀, Vault.first ω, Tape.first))).symm.trans (mean_map ..)).symm
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact leaves_via (parsed_front₁ c hs) _ _ _ w hw
  rw [runMid₁, mean_bind, Env.mean_law]
  simp only [e]
  simp only [idealBy, Env.served, func, oracle, Env.random, mean_map, mean_bind, mean_pure, mean_unif_prod, Vault.first,
    mean_const]
  rfl
end False

/-! ## The mode true -/
section True
variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {v : G.View}

theorem follow_same (ok : G.Ok) (hX : X.Ok M) (hK : Narrow X M K) (c : Taking X M m Γ i n h B T v) (y : G.Entry) :
    lawWith (Game.inner X M true) (follows₀ B.req.prog v T >>= spoils₁ K B.req.prog (m.1.table B.req.prog) h.rid) m.2 =
      lawWith (Game.inner X M true)
        (follows₀ B.req.prog v T >>= spoils₀ (M B.req.prog) B.req.prog (m.1.table B.req.prog) h.rid) m.2 := by
  obtain ⟨mv, d, rc, lg, f, law⟩ := c.follows_law (y := y) ok hX
  rw [lawWith_seq, lawWith_seq, law, PMF.pure_bind, PMF.pure_bind]
  have w := c.name
  unfold spoils₁ spoils₀
  by_cases q : d ∧ ¬ B.req.prog.Sealed ∧ T.spoil = none
  · obtain ⟨hd, hS, ns⟩ := q
    rw [if_pos ⟨hd, hS, ns⟩, if_pos ⟨hd, hS, ns⟩, seq_spoil, seq_spoil,
      spoilF_eq (B := renamed B (nameE B.req.prog T v) (nameK B.req.prog T v) B.spoiled) shift_records hS c.joined c.not_first]
    dsimp only
    rw [dif_pos w.one, dif_pos w.one]
    have good := c.hs.good hX c.hB
    refine congrArg (fun t => lawWith (Game.inner X M true) (_ <$> help (.world h.rid t)) _) (funext fun a => propext ?_)
    refine (hK _ _ w.carries.parse hS ..).trans (and_congr_right fun hr => ⟨fun k p b hb nl => ?_, fun k p b _ => k p b⟩)
    have las : ∀ p, ¬ B.req.prog.Loose p → ∀ e', B.req.prog.truth
        ⟨pick a ((m.1.table B.req.prog).src h.rid), fun s c => (B.req.prog.reads s c).map fun _ => B.car s c, B.car, 0⟩
        (fun j => (B.priv j).getD w.one.choose_spec.choose) e' p =
        B.req.prog.truth (handAt m.2.1 h.rid B a) (privs B w.one) e' p := fun p nl e' => by
      rw [c.pick_table]
      exact truth_las good.shape hS (handAt m.2.1 h.rid B a) (privs B w.one) e' nl 0
    refine (las p nl _).trans (c.meets_record hX f ns hS _ ?_ (fun p b mt hb nl => (las p nl _).symm.trans (k p b mt hb nl))
      _ p b rfl hb nl)
    rw [← c.pick_table]
    exact hr
  · rw [if_neg q, if_neg q]

theorem step_same (ok : G.Ok) (hX : X.Ok M) (hK : Narrow X M K) (hs : Inv X M m Γ none) (c : G.Call)
    (ψ : Call.Ans G c × Mid G → ℝ≥0∞) (hψ : ∀ r, r.2.2.2.bad → ψ r = 0) :
    mean (mid₁ X M K true c m) ψ = mean (mid X M true c m) ψ := by
  cases c with
  | reply i n e y =>
    have e₁ : mid₁ X M K true (.reply i n e y) m = onInner X M (reply₁ X M K i n e m.1) (Reply.given m i n y m.2.2).2 :=
      onInner_congr (seq_give hs.pinned i n _ _)
    rw [e₁, mid_reply hs.pinned]
    by_cases hl : ∃ c, m.1.runs i n = .live c
    · obtain ⟨c, hc⟩ := hl
      obtain ⟨h, B, T, hh, hB, hT, hc, sent⟩ := Reply.live hs hc
      have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
      simp only [reply₁, simulator₀, hc, hT']
      by_cases lt : h.v.len < h.P.last
      · rw [if_pos (by exact lt), if_pos (by exact lt), onInner_bind, onInner_bind, advance_via, inner_hash, PMF.bind_map,
          PMF.bind_map, mean_bind, mean_bind]
        refine mean_congr _ fun ⟨o, Tp⟩ hr => ?_
        by_cases hb : Tp.bad
        · exact ((mean_congr _ fun r k => hψ r (clash_onInner hb _ r k)).trans (mean_const ..)).trans
            ((mean_congr _ fun r k => hψ r (clash_onInner hb _ r k)).trans (mean_const ..)).symm
        rcases o with _ | v
        · rfl
        refine congrArg (mean · ψ) ?_
        by_cases hp : i ∈ h.P.preparers
        · obtain ⟨B', T', hB', hT'', k⟩ := hs.run i n h hh
          obtain ⟨a1, a2, a3, a4, -⟩ := mem_advance k.leads lt hr
          have eP : h.P = B.req.prog := by
            obtain rfl := Option.some.inj (hB'.symm.trans hB)
            unfold Past.P; rw [k.record.2.1]
          have t : Taking X M (Reply.given m i n y Tp) Γ i n h B T v :=
            ⟨(hs.give _).hashes _ _ hr hb, hh, hc, hB, hT, hp, lt, ⟨a2, a3, a4⟩, a1⟩
          have := follow_same ok hX hK t y
          rw [← eP, ← show v.rid = h.rid from a2] at this
          simp only [Function.comp]
          rw [if_pos (by exact hp), if_pos (by exact hp), onInner_bind, onInner_bind]
          exact congrArg (PMF.bind · _) this
        · simp only [Function.comp]
          rw [if_neg (by exact hp), if_neg (by exact hp)]
      · rw [if_neg (by exact lt), if_neg (by exact lt)]
    · rcases q : m.1.runs i n with _ | L | L | _
      case live => exact absurd ⟨L, q⟩ hl
      all_goals simp only [reply₁, simulator₀, q]
  | _ => rfl

theorem run_same (ok : G.Ok) (hX : X.Ok M) (hK : Narrow X M K) (A : Prog G.Call (Call.Ans G) α) (ψ : α × Mid G → ℝ≥0∞)
    (hψ : ∀ r, r.2.2.2.bad → ψ r = 0) (m : Mid G) (hm : ¬ m.2.2.bad → ∃ Γ, Inv X M m Γ none) :
    mean (lawWith (mid₁ X M K true) A m) ψ = mean (lawWith (mid X M true) A m) ψ := by
  have zero : ∀ (p : Prog G.Call (Call.Ans G) α) (s : Mid G), s.2.2.bad → mean (lawWith (mid₁ X M K true) p s) ψ = 0 :=
    fun p s hb => (mean_congr _ fun r hr => hψ r (lawWith_inv (Inv := fun s : Mid G => s.2.2.bad) (fun c s hs r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact clash_inner hs _ y hy) p hb r hr)).trans (mean_const ..)
  have zero' : ∀ (p : Prog G.Call (Call.Ans G) α) (s : Mid G), s.2.2.bad → mean (lawWith (mid X M true) p s) ψ = 0 :=
    fun p s hb => (mean_congr _ fun r hr => hψ r (lawWith_inv (Inv := fun s : Mid G => s.2.2.bad)
      (fun c s hs => clash_mid hs c) p hb r hr)).trans (mean_const ..)
  induction A generalizing m with
  | ret a => rfl
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b m hm).trans (mean_bind ..).symm)
  | ask c k ih =>
    by_cases hb : m.2.2.bad
    · rw [zero _ _ hb, zero' _ _ hb]
    obtain ⟨Γ, hs⟩ := hm hb
    refine (mean_bind ..).trans (((step_same ok hX hK hs c _ fun r b => zero _ _ b).trans
      (mean_congr _ fun r hr => ih r.1 r.2 (keeps ok hX hs c r hr))).trans (mean_bind ..).symm)
end True

theorem fair₁ (ok : G.Ok) (hX : X.Ok M) (hK : Narrow X M K)
    (hD : ∀ y z, X.parse y = some z → ¬ z.prog.Sealed → ∀ rest h x e record,
      D z.prog rest h x e record = given (unif _) (K z.prog rest h x e record))
    (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runMid X M true A) (fun r => ind (¬ r.2.2.2.bad) * g r.1) ≤ mean ((idealBy X M D).law A) g := by
  have same : mean (runMid X M true A) (fun r => ind (¬ r.2.2.2.bad) * (ind (¬ r.2.2.1.foul) * g r.1)) =
      mean (runMid₁ X M K true A) fun r => ind (¬ r.2.2.2.bad) * (ind (¬ r.2.2.1.foul) * g r.1) := by
    rw [runMid, runMid₁, mean_bind, mean_bind]
    exact mean_congr _ fun ω _ => (run_same ok hX hK A _ (fun r b => by rw [ind_neg (not_not.2 b), zero_mul]) _
      fun _ => ⟨_, Inv.first ω⟩).symm
  calc _ = _ := mean_congr _ fun r hr => by
        by_cases b : r.2.2.2.bad
        · rw [ind_neg (not_not.2 b), zero_mul, zero_mul]
        · rw [ind_pos (noFoul ok hX A r hr b), one_mul]
    _ = _ := same
    _ ≤ mean (runMid₁ X M K true A) fun r => ind (¬ r.2.2.1.foul) * g r.1 :=
      mean_mono _ fun r _ => mul_le_of_le_one_left' (ind_le_one _)
    _ ≤ _ := by
      rw [mean_runMid₁ true A fun r => ind (¬ r.2.1.foul) * g r.1, ← toIdeal₁ hX hD, mean_runMid₁ false A fun r => g r.1]
      exact swap ok hX _ hg

theorem realizesSampled : RealizesSampled := by
  intro G _ ok X M hX J hJ k link hk hk' hl α A N hN
  let K : Test G := fun P rest h x e record a => (M P).rest (h.hiding a).t = (M P).rest (h.hiding ((J P).base rest)).t ∧
    ∀ p b, P.Matched p → record p = some b → ¬ P.Loose p → P.truth (h.hiding a) x e p = b
  have hK : Narrow X M K := fun y z hy ns t h x e record a => by
    obtain ⟨L, gap, -, fit, eq⟩ := hJ y z hy ns
    refine and_congr_left fun _ => ?_
    have : (M z.prog).rest (h.hiding ((J z.prog).base ((M z.prog).rest t))).t = (M z.prog).rest t := by
      rw [eq, Plain.rest_eq, hiding_plus]
      exact base_akin fit t
    rw [this]
  have hD : ∀ y z, X.parse y = some z → ¬ z.prog.Sealed → ∀ rest h x e record,
      sampler J z.prog rest h x e record = given (unif _) (K z.prog rest h x e record) := fun y z hy ns rest h x e record => by
    obtain ⟨L, gap, plain, fit, eq⟩ := hJ y z hy ns
    rw [sampler_eq (hX.good y z hy).1.shape plain fit]
    refine congrArg _ (funext fun a => propext (and_congr_left fun _ => ?_))
    rw [eq, rest_iff]
  refine (statDist_le_iff (bound_nonneg N k link)).2 (excess_le_of_means fun g hg => ?_)
  rw [ofReal_bound N hk]
  have bad := mid_le ok hX A hl hN (g := fun _ => 0) fun _ => zero_le_one
  rw [mean_const, zero_add] at bad
  refine (toMid ok hX hk hk' A hN.2.2.2.1 hg).trans ((add_le_add (le_trans ?_ (add_le_add (fair₁ ok hX hK hD A hg) bad))
    le_rfl).trans (le_of_eq ?_))
  · rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    split_ifs with b
    · exact le_add_self
    · rw [ind_pos fun c => b (.inl c), one_mul, add_zero]
  · ring

end SeedEngine.Proof.Sampler
