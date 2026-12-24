import MoulinHelped.Strong.Proof.Link
/-! # The steps to ideal pads and tags, for a payoff that reads the runs of batches -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Classical Finset Function Shared.Games Shared.Gauss MoulinHelped.Gap
open MoulinHelped.Brief (Caller Box boxL boxR)
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles} {s s' : State G}

/-- The runs of s' are those of s, and in batches they differ in MAC keys, pads and deposits alone. -/
def Like (s s' : State G) : Prop := ∃ φ : OnlineRun G → OutputShares, s'.runs = s.runs.map (fun b => { b with own := (b.own.1, φ b) }) ∧
  ∀ a ∈ s.runs, a.transcript.task matches .batch .. → ∀ b ∈ s.runs, b.own.1 = a.own.1 → ∀ x, x ≠ .macKeys → x ≠ .pad → x ≠ .part → φ b x = b.own.2 x
theorem Released.move {d x} (r : Released s d x) (m : s'.fast.marks.map (·.1) = s.fast.marks.map (·.1))
    (h : ∀ b ∈ s.runs, ∃ φ, { b with own := (b.own.1, φ) } ∈ s'.runs ∧ ∀ a ∈ s.runs, a.transcript.task matches .batch .. → b.own.1 = a.own.1 →
      ∀ x, x ≠ .macKeys → x ≠ .pad → x ≠ .part → φ x = b.own.2 x) : Released s' d x := by
  obtain ⟨hb, o, ho, r⟩ := r
  have sent {d P} : SentIn s d x.1 P → SentIn s' d x.1 P := fun ⟨a, ha, q⟩ => let ⟨_, m, _⟩ := h a ha; ⟨_, m, q⟩
  have : Nonempty (OnlineRun G) := by
    dsimp only at r; split_ifs at r
    · obtain ⟨_, _, _, -, _, ⟨a, -⟩, -⟩ := r; exact ⟨a⟩
    · obtain ⟨_, ⟨a, -⟩, -⟩ := r; exact ⟨a⟩
  choose! b hb1 hb2 hb3 using ho
  choose! φ h1 h2 using h
  have tot {u P} (p : SentIn s ⟨d.task, u⟩ x.1 P) (y) (y1 : y ≠ .macKeys) (y2 : y ≠ .pad) (y3 : y ≠ .part) :
      secretOf d.task.parties d.task.f (fun j => φ (b j)) y = secretOf d.task.parties d.task.f o y := by
    obtain ⟨a, ha, n, t, -⟩ := p
    exact total_congr fun j hj => by rw [h2 _ (hb1 j hj) a ha (t ▸ hb) (by rw [hb3 j hj, n]) y y1 y2 y3, hb3 j hj]
  refine ⟨hb, fun j => φ (b j), fun j hj => ⟨_, h1 _ (hb1 j hj), hb2 j hj, by rw [hb3 j hj]⟩, ?_⟩
  dsimp only at r ⊢
  split_ifs at r ⊢
  · obtain ⟨r₁, r₂, r₃, dn, c, p, p', acc⟩ := r
    refine ⟨r₁, r₂, r₃, m ▸ dn, c, sent p, ?_⟩
    rw [value_congr fun y _ => tot p y, Accepted, tot p (.noise x.2) nofun nofun nofun]
    exact ⟨sent p', acc⟩
  · obtain ⟨v, p, acc⟩ := r
    exact ⟨v, sent p, by rw [Accepted, tot p (.noise x.2) nofun nofun nofun]; exact acc⟩
theorem released_like (m : s'.fast.marks.map (·.1) = s.fast.marks.map (·.1)) (h : Like s s') (d x) : Released s' d x ↔ Released s d x := by
  obtain ⟨φ, e, h⟩ := h
  refine ⟨fun r => r.move m.symm fun b hb => ?_, fun r => r.move m fun b hb => ⟨φ b, e ▸ List.mem_map_of_mem hb, fun a ha t n => h a ha t b hb n⟩⟩
  rw [e] at hb
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
  refine ⟨b.own.2, hb', fun a ha t n y y1 y2 y3 => ?_⟩
  rw [e] at ha
  obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
  exact (h a ha' t b hb' n y y1 y2 y3).symm
theorem wins_like (e : s'.seen = s.seen) (h : Like s s') (b o) : wins b o s' = wins b o s := by
  simp only [State.seen, Prod.mk.injEq] at e
  obtain ⟨h1, h2, -, h4, h5, -⟩ := e
  have sg : s'.Signed = s.Signed := funext fun d => by simp only [State.Signed, h1, h5]
  have := congrArg (·[o.1]?) h2
  simp only [List.getElem?_map] at this
  have r : releases b s' = releases b s := by funext k m mu; simp only [releases, sg, h4, released_like h5 h]
  simp only [wins, r]
  rcases e : s'.stored[o.1]? with _ | x <;> rcases e' : s.stored[o.1]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq] at this ⊢
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  simp only [Option.elim]; rw [this.2.1]
structure Even (pay : α → State G × Bool → ℝ≥0∞) : Prop where
  most : ∀ a s, pay a s ≤ 1
  void : ∀ a s, s.2 ∨ s.1.Torn → pay a s = 0
  like : ∀ a (s s' : State G), s'.seen = s.seen → Like s s' → pay a (s', false) = pay a (s, false)
theorem like_blank (s : State G) : Like s (blank s) := ⟨(·.own.2), (List.map_id _).symm, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
theorem batch_of {w : World G} {ds a} (W : Well w g s ds) (ha : a ∈ s.runs) (hb : a.transcript.task matches .batch ..) :
    ∃ C S key K, (w.crowds ds)[a.own.1]? = some C ∧ C.no = a.own.1 ∧ C.t = .batch S key K := by
  obtain ⟨C, hC, F⟩ := W.tidy.runs a ha
  rw [F.under.1.t] at hb
  rcases ht : C.t with _ | _ | _ <;> rw [ht] at hb
  exacts [absurd hb Bool.false_ne_true, ⟨C, _, _, _, hC, W.tidy.no_eq hC, ht⟩, absurd hb Bool.false_ne_true]
theorem like_less {w : World G} {ds p γ b b'} (W : Well w g s ds) (J : Tied g w s ds p γ b b') : Like s (less s γ) := by
  refine ⟨fun b => b.own.2 - γ b.own.1 b.party, rfl, fun a ha hb b _ n x h1 h2 h3 => ?_⟩
  obtain ⟨C, S, key, K, hC, e, ht⟩ := batch_of W ha hb
  beta_reduce
  rw [Pi.sub_apply, n, ← e, (J.batch C (List.mem_of_getElem? hC) S key K ht).1.guard _ x h2 h3, Pi.smul_apply, Pi.single_eq_of_ne h1, smul_zero, sub_zero]
open Tags in
theorem like_member {Γ w ds} (good : Good s Γ g w ds) (n) : Like (ideal s Γ w ds n).2.1 (member s Γ w ds n).2.1 := by
  refine ⟨fun b => b.own.2 + (realGap s Γ (crowds s w ds) n).post b.own.1 b.party, rfl, fun a ha hb b _ e x _ _ _ => ?_⟩
  obtain ⟨a₀, h₀, rfl⟩ := List.mem_map.1 ha
  obtain ⟨C, S, key, K, hC, -, ht⟩ := batch_of good.well h₀ hb
  have : (crowds s w ds)[b.own.1]? = some C := e ▸ hC
  simp only [realGap, this, Option.elim, if_neg (show ¬ Tests C from not_not.2 (by rw [ht])), add_zero]

variable {pay : α → State G × Bool → ℝ≥0∞} (fair : Even pay) (A : Prog (Move G) Move.Reply α)
include fair
theorem factor {z pad h aim} (acts : Acts g z pad h) (opens : Opens h) :
    playOn g (hooksOf (fun _ => drawWideMask) false pad) aim pay A = Brief.worth h (payAt pay) (caller g z aim A) := by
  rw [worth_caller, hooksOf_plain]
  let η : Hooks G Box.X := plainHooks (fun _ => drawWideMask) pad
  refine val_eq_live (h := stepAt g η aim)
    (fun (y : St G) (y' : St G × Brief.Box G) => y.2.2 = false ∧ ∃ u, y' = ((y.1, blank y.2.1, false), boxOf y.2.1 u))
    (·.2.2 = true) (·.1.2.2 = true) (val_dead _ (fun a y d => fair.void a _ (.inl d)) (stepAt_lost parts η aim))
    (val_dead _ (fun a y d => fair.void a _ (.inl d)) (kernel_stays parts aim)) ?_ ?_ A _ _ ⟨rfl, 0, rfl⟩
  · rintro a ⟨w, s, _⟩ _ ⟨rfl, u, rfl⟩
    exact (fair.like a _ _ (seen_blank s) (like_blank s)).symm
  rintro x ⟨w, s, _⟩ _ F F' ⟨rfl, u, rfl⟩ dead dead' rel
  have enter {a κ I} (f : Response G → x.Reply) (w₁ : World G) (u) : avg (entersAt g η a κ I f (w₁, s, false)) F =
      avg (entersAt g mute a κ I f (w₁, blank s, false)) fun r => F' (r.1, r.2, boxOf s u) := by
    have t := still_enter (g := g) pad (w₁.entryAt I a κ) s
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map, t.1, Up.mean_map]
    exact Up.mean_congr _ fun r hr => rel _ (w₁, r.2, false) _ ⟨rfl, u, by rw [boxOf_eq (t.2 r hr)]⟩
  rw [stepAt_eq parts, kernel_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [restOn, Up.mean_map]
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel r (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
  | late y f =>
    simp only [rest, restAt, Bool.false_eq_true, if_false]
    rw [lawWith_map, late_eq acts, Up.mean_map, Up.mean_map, Up.mean_map]
    exact congrArg _ (funext fun r => rel _ (w, r.2, false) _ ⟨rfl, u, rfl⟩)
  | pass w' a κ f =>
    simp only [rest, restAt, firstLaw_eq, enters_eq]
    rcases a.transcript.sid with _ | I
    · exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', s, false) _ ⟨rfl, u, rfl⟩).symm))
    simp only [Option.elim, Bool.false_eq_true, false_or]
    by_cases c : (w'.committed.lookup I).isSome
    · rw [if_pos c, if_pos c, lawWith_sample, Up.mean_map, PMF.pure_bind]
      exact enter f w' u
    rw [if_neg c, if_neg c]
    by_cases sd : w'.Sound Task.plan a.transcript
    · rw [if_neg (not_not.2 sd)]
      refine Eq.symm ((Up.mean_bind ..).trans ((Up.mean_congr _ fun e he => ?_).trans (Up.mean_const ..)))
      obtain ⟨u', rfl⟩ := opens _ _ e he
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, Up.mean_bind, firstAt, firstAt, if_pos sd, if_pos sd, Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun v => (enter f _ u').symm)
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact ((Up.mean_congr _ fun r hr => dead r.1 r.2 (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).trans
        ((Up.mean_congr _ fun r hr => dead' _ _ (passes_lost (.inr sd) r hr)).trans (Up.mean_const ..)).symm
theorem moves (hG : G.Ok) :
    Brief.worth boxL (payAt pay) (caller g false World.ideal A) ≤ Brief.worth boxR (payAt pay) (caller g true (Aim.unguarded World.ideal) A) := by
  have kept := kept_holds; have fronts := fronts_holds; have firsts := firsts_holds
  have calm := calm_of truth; have entering := entering_of enters_holds
  rw [worth_caller, worth_caller]
  refine val_le_alive (Linked g) Dead (val_dead _ (fun a y d => fair.void a _ d) (dead_stays parts _)) ?_ ?_ A _ _
    ⟨[], [], 0, rfl, (kept G g hG).1, ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl⟩
  · rintro a ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ ⟨ds, p, γ, rfl, W, J, rfl⟩
    exact (fair.like a _ _ (seen_less W J) (like_less W J)).ge
  rintro x ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ F F' ⟨ds, p, γ, rfl, W, J, rfl⟩ live dead rel
  dsimp only at W J
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds p γ e e' a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Tied g w₁ s ds p γ e e') :
      avg (entersAt g mute a κ I f (w₁, s, false)) (fun r => F (r.1, r.2, e)) ≤
        avg (entersAt g mute a κ I f ({ w₁ with committed := p }, less s γ, false)) fun r => F' (r.1, r.2, e') := by
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map]
    exact entering G g w₁ s ds p γ e e' a κ I _ _ hG R J fun r s' γ' m J' =>
      rel _ _ _ ⟨ds, p, γ', rfl, ((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ _ R _ m, J', rfl⟩
  rw [kernel_eq, kernel_eq, show (less s γ).takes = s.takes from rfl, (parts G).2 w _ x p, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun y hy => ?_
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  rw [restOn, restOn, Up.mean_map, Up.mean_map]
  cases y with
  | said r w₁ =>
    refine (ret_mean ..).trans_le (ge_of_eq_of_ge (ret_mean ..) ?_)
    exact rel r _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.passed fr.2.1.passed, rfl⟩
  | late y f =>
    simp only [MoveOutcome.put, rest, Bool.false_eq_true, if_false]
    rw [lawWith_map, lawWith_map, Up.mean_map, Up.mean_map]
    have rel' (r : y.Reply) (s' γ' e e') (W' : Well w g s' ds) (J' : Tied g w s' ds p γ' e e') :
      F (f r, (w, s', false), e) ≤ F' (f r, ({ w with committed := p }, less s' γ', false), e') := rel _ _ _ ⟨ds, p, γ', rfl, W', J', rfl⟩
    have c := calm G g w s ds p γ b b' y hG W J
    have well (ρ) := k4 y (fun _ => drawWideMask) _ (fits_fixedPad g ρ)
    have send := fun F => sending G g w s ds p γ b b' y F hG W J
    have quiet (e : flightOf g s y = none) : avg ((fixed g (State.answer mute y s)).map (·, b)) (fun r => F (f r.1.1, (w, r.1.2, false), r.2)) ≤
        avg ((fixed g (State.answer mute y (less s γ))).map (·, b')) fun r => F' (f r.1.1, ({ w with committed := p }, r.1.2, false), r.2) := by
      obtain ⟨-, r, s', γ', e1, e2, J'⟩ := c e
      rw [e1, e2, Up.mean_map, Up.mean_map, Up.mean_pure, Up.mean_pure]
      exact rel' _ _ _ _ _ (well none _ (e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl)) J'
    cases y with
    | fastSign n ts msg v =>
      exact lands_le (fun ρ => brief_lands g _ _ s .. ▸ well ρ) (by rw [← brief_lands, ← brief_lands]; exact c) send rel'
    | fastNext n r v =>
      exact lands_le (fun ρ => onward_lands g _ _ s .. ▸ well ρ) (by rw [← onward_lands, ← onward_lands]; exact c) send rel'
    | _ => exact quiet rfl
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have sane := ps.sane
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_rids I J.rids
    have len : p.length = w₁.committed.length := by simpa [ps.grows.passed] using congrArg List.length J.rids
    simp only [MoveOutcome.put, rest, ps.run.2.2, Option.elim, look, ps.grows.passed, firstLaw_eq, enters_eq, Bool.false_eq_true, false_or,
      show World.Sound Task.plan { w₁ with committed := p } a.transcript = w₁.Sound Task.plan a.transcript from rfl]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at R
      rw [if_pos c, if_pos c, lawWith_sample, lawWith_sample, Up.mean_map, Up.mean_map]
      exact enter f R (J.passed ps.grows.passed)
    rw [if_neg c] at R sane
    rw [if_neg c, if_neg c]
    by_cases sd : w₁.Sound Task.plan a.transcript
    swap
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact le_of_eq_of_le ((Up.mean_congr _ fun r hr => dead _ _ (.inl (passes_lost (.inr sd) r hr))).trans (Up.mean_const ..)) zero_le
    have owes : w₁.Owes ds := by rw [World.Owes, ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts G w₁ ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    have ready (aim π) : Ready (w₁.with I (w₁.added a κ aim π)) g s (ds ++ [w₁.due a κ s]) a κ I := by
      have := R sd aim π 0
      rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
        add_zero] at this
    have side (h : Brief.Host G) (aim : Aim G) (w₂ : World G) (n) (s₂ : State G) (b₂) (Φ : (x.Reply × St G) × Brief.Box G → ℝ≥0∞)
        (sd : w₂.Sound Task.plan a.transcript) (ix : ∃ n ∈ w₂.index a.transcript, n < G.maxRuns) :
        avg (lawWith h (.ask (.inl n) fun _ => sample ((firstAt aim w₂ a κ I (s₂, false)).bind (entersAt g mute a κ I f)) : Brief.Caller G _) b₂) Φ =
          avg (h (.inl n) b₂) fun e => avg (aim w₂ a κ) fun o => avg (unif (Table G)) fun π =>
            avg (entersAt g mute a κ I f (w₂.with I (w₂.added a κ o π), s₂, false)) fun r => Φ (r, e.2) := by
      refine (Up.mean_bind ..).trans (congrArg _ (funext fun e => ?_))
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, firstAt, if_pos sd, Up.mean_map, adds_eq _ ix]
    rw [if_neg (not_not.2 sd), if_neg (not_not.2 sd), ← ps.grows.passed, len, side _ _ _ _ _ _ _ sd index, side _ _ { w₁ with committed := p } _ _ _ _ sd index]
    refine firstly G g w w₁ s ds p γ b b' a κ I hG W J (fun t => live (.inr t)) ps (Option.not_isSome_iff_eq_none.1 c) sd ready
      (fun v e => avg (entersAt g mute a κ I f (w₁.with I v, s, false)) fun r => F (r.1, r.2, e))
      (fun v e => avg (entersAt g mute a κ I f (World.with { w₁ with committed := p } I v, less s γ, false)) fun r => F' (r.1, r.2, e))
      fun aim π v' e e' γ' J' same => ?_
    rw [← same]
    exact enter f (ready aim π) J'
theorem briefs (hG : G.Ok) :
    playOn g leftHooks World.ideal pay A ≤ playOn g briefHooks (Aim.unguarded World.ideal) pay A + G.maxRuns / 2 ^ 169 := by
  have rules := rules_of fronts_holds firsts_holds kept_holds
  rw [factor fair A (acts_padded g) opens_eager, factor fair A (acts_ideal g) (opens_lazy _), Brief.pads G _ _ _ (rules G α g false _ A hG nofun)]
  exact (moves fair A hG).trans (Brief.veils G _ _ _ (fun r => fair.most _ _)
    (ruled_mono (fun _ _ => And.left) _ _ (rules G α g true _ A hG fun _ => bare_unguarded _)))
theorem tags (hG : G.Ok) : playOn g briefHooks (Aim.unguarded World.ideal) pay A ≤
    playOn g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) pay A + G.maxRuns / 2 ^ 337 :=
  Tags.retags parts fronts_holds firsts_holds enters_holds truth kept_holds G α g _ _ pay pay A hG (Tags.locals G g).2 Tags.aims_unguarded fair.most
    (fun a s => fair.void a _ (.inl rfl)) fun a s Γ w ds n good _ =>
      (fair.like a _ _ (Tags.lasts_of enters_holds G g s Γ w ds n hG good).1 (like_member good n)).le
end MoulinHelped.Strong
