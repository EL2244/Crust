import Graupel.Proof.Resharing.KeepTop
import Graupel.Proof.Resharing.KeySends
import Graupel.Reshare.Gate.Proof.Step
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Reshare.Out
/-! # Graupel across resharing: with hidden keys, no honest new party goes ahead of an honest dealer -/
noncomputable section
namespace Graupel.Reshare.Gate
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Real
open Graupel.Reshare.Out Graupel.Reshare.Runs
open Graupel.Reshare.Keep (Begun paths_support)
open Common (Layer Game Gains Sends onBelow)
open Graupel.Proof.Whole (costs_call costs_ite)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
attribute [local irreducible] rings

theorem asking_inj {pk pk' : PK} {q q' : Request L} (h : asking (kem := kem) pk q = asking pk' q') : q = q' := by
  obtain ⟨a, b, c⟩ := Command.reshare.inj h
  obtain ⟨d, e⟩ := Prod.mk.inj (Sum.inr.inj c)
  have f : q.old = q'.old := Fin.ext (congrArg (·.com.label) a)
  have g : q.new = q'.new := Fin.ext (congrArg (·.label) b)
  cases q; cases q'; cases d; cases e; cases f; cases g; rfl
variable {w : Log (scheme F)} {e : Event (scheme F)} {P : Past L} {core : Seat L → Core E L} {l : Trace E L} {v : Vault L kem.CT}
theorem Sent.add {s r y} (h : Sent w s r y) : Sent (w.add e) s r y := let ⟨x, n, m⟩ := h; ⟨x, n, .tail _ m⟩
theorem Joined.add {s r q u} (h : Joined w s r q u) : Joined (w.add e) s r q u :=
  let ⟨a, c, t, n, m⟩ := h; ⟨started_add a, c, t, n, .tail _ m⟩
variable (C w P) in
/-- Each honest old signer has dealt in the run that r of s joined. -/
def Waited (s : Seat L) (r : ℕ) : Prop := ∃ o d, P.joined s r = some (o, d) ∧ ∀ j ∈ o.q.signers, (o.q.old, j) ∉ C →
  ∃ r' o' p t, P.joined (o.q.old, j) r' = some (o', d) ∧ Sent w (o.q.old, j) r' (.points p t)
variable (C w P core l v) in
/-- The log and the book of runs agree, each tag on a dealing was sent with points, and each new party waited. -/
structure Ties : Prop where
  asked : ∀ s r o tid n, (core s).runs r = .greeted o tid n → w.Started s r (asking w.pub.1.pk o.q)
  past : ∀ s r o d, P.joined s r = some (o, d) → ∃ u, Joined w s r o.q u ∧ Ran F l o.q d u
  logged : ∀ s r u caps t n, .step s r (.inr (.inr (.greetings u caps))) (.inr (.tags t)) n ∈ w.events →
    ∃ o d, P.joined s r = some (o, d) ∧ Ran F l o.q d u
  tags : ∀ e ∈ v.sent, e.2.name = .dealt → ∃ s r o p t, P.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender ∧ Sent w s r (.points p t)
  (added : ∀ s r z, Sent w s r z → Goes z → Waited C w P s r) (late : ∀ s r, Late ((core s).runs r) → Waited C w P s r)
theorem Ties.never (h : Ties C w P core l v) (ap : Apart F l) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C)
    (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') : ¬ Ahead w := by
  rintro ⟨s, r, q, u, b, ⟨st, caps, t, n, m⟩, sent, goes, j, mem, good, no⟩
  obtain ⟨o, d, jn, all⟩ := h.added s r b sent goes
  obtain ⟨_, ⟨st', -⟩, -⟩ := h.past s r o d jn
  obtain rfl := asking_inj (once _ _ _ _ st st')
  obtain ⟨_, _, jn', ran⟩ := h.logged _ _ _ _ _ _ m
  cases jn.symm.trans jn'
  obtain ⟨r', o', p, t', j', sent'⟩ := all j mem (mt (corrupt _).2 good)
  obtain ⟨u', joined, ran'⟩ := h.past _ _ _ _ j'
  obtain ⟨e, rfl⟩ := ran.inj ap ran'
  exact no ⟨r', p, t', e ▸ joined, sent'⟩
variable (F C) in
structure Inv (w : Players F × Out.Lasting L kem) : Prop where
  (tidy : Tidy C w.1) (hid : Hid C w.2.2)
  book : Both F w.1.trace → ¬ Once w.1.log ∧ ∃ P, Book F C P w.1.core w.1.trace w.2.2 w.1.log.pub.1 (Begun w.1.log) ∧
    Ties C w.1.log P w.1.core w.1.trace w.2.2
theorem Inv.step {w : Players F × Out.Lasting L kem} (h : Inv F C w) {i r x} (ok : Allowed F w.1.log i r x) (G) {y}
    (m : y ∈ (fixed G (stepping F cell (keeping F C 2) w i r x)).support) : Inv F C (next F w i r x y) := by
  have hi : i ∉ C := fun u => ok.1 ((h.tidy.corrupt i).2 u)
  have kept := Graupel.Out.leaves_fixed _ (Text.leaves_serve (step_kept (w.1.core i) r x) _ _) y m
  obtain ⟨⟨grown, did⟩, hid⟩ := paths_support hi _ _ _ _ h.hid ((Keep.paths_all _).and (did_step _ x)) y m
  have tidy := h.tidy.after ok kept y.2.1
  refine ⟨tidy, hid, fun b => ?_⟩
  obtain ⟨never, P, B, T⟩ := h.book (grown.both b)
  have fresh (a n z) (e : x = .inl (.reshare a n z)) : ¬ Begun w.1.log i r :=
    fun v => v.elim fun _ v => v.elim fun _ v => v.elim fun _ => ok.2.2 (e ▸ rfl) _
  have now (a n z) (e : x = .inl (.reshare a n z)) : Begun (next F w i r x y).1.log i r := by
    subst e; exact ⟨a, n, z, _, _, .head _⟩
  obtain ⟨P', B', after, near, ⟨-, same⟩, -⟩ := (paths_support hi _ _ _ _ h.hid (Book.step (a := ⟨_, _, []⟩) B
    (Begun' := Begun (next F w i r x y).1.log) (fun _ _ => Keep.Begun.add) hi x fun a n z e => ⟨fresh a n z e, now a n z e⟩) y m).1.2 b
  obtain ⟨-, form⟩ := (paths_support hi _ _ _ _ h.hid (Book.form (a := ⟨_, _, []⟩) B hi x fresh) y m).1
  have sub : w.1.trace.runs ⊆ y.2.1.runs := grown.2.subset
  have later {s r z} (j : P.joined s r = some z) : P'.joined s r = some z := (after.later.joined _ _ _ j).1
  have stage := B'.stage i r
  rw [update_self] at stage
  have top {z} (e : y.1.1 = z) : Event.step i r x z (notes w.1.log.pub.1.pk z) ∈ (next F w i r x y).1.log.events := by
    subst e; exact .head _
  have here {z} (e : y.1.1 = .inr z) : Sent (next F w i r x y).1.log i r z := ⟨x, _, top e⟩
  have ran {o tid d u} (j : P'.joined i r = some (o, d)) (z : Listed F y.2.1 (.run tid u) d) : Ran F y.2.1 o.q d u := by
    obtain ⟨-, ⟨u', ⟨tid', a, c, k⟩, -⟩, -⟩ := B'.joined _ _ _ _ j
    cases c.inj b.1 z
    exact ⟨_, a, c, k⟩
  have keep {s r'} : Waited C w.1.log P s r' → Waited C (next F w i r x y).1.log P' s r' := fun ⟨o, d, j, all⟩ =>
    ⟨o, d, later j, fun k mem good => let ⟨r₁, o₁, p, t, j₁, sent⟩ := all k mem good; ⟨r₁, o₁, p, t, later j₁, sent.add⟩⟩
  have waited (u : Late (y.1.2.runs r) ∨ ∃ z, y.1.1 = .inr z ∧ Goes z) : Waited C (next F w i r x y).1.log P' i r := by
    rcases Graupel.Out.leaves_fixed _ (Text.leaves_serve (step_late (w.1.core i) x) _ _) y m u with z | ⟨z, e₂⟩
    · exact keep (T.late _ _ z)
    obtain ⟨o, d, run, new, got⟩ := did.bytes z e₂
    have tie := B.stage i r
    rw [run] at tie
    refine keep ⟨o, d, tie.1, fun j mem good => ?_⟩
    have old : o.q.Old (oldNo j) := ⟨old_lt j, by rwa [party_old]⟩
    have ne : oldNo j ≠ o.me := fun z => by have := old_lt j; rw [z] at this; omega
    have seat : o.q.seat (oldNo j) = (o.q.old, j) := by rw [seat_old _ (old_lt j), party_old]
    obtain ⟨n', key⟩ := Sum.isRight_iff.1 (((B.joined _ _ _ _ tie.1).2.2 _ ⟨ne, .inr ⟨old, new⟩⟩).2 (seat ▸ good))
    obtain ⟨s₁, r₁, o₁, p, t, j₁, me, sent⟩ := T.tags _ (got _ old ne n' (by rw [Role.ref, if_pos ⟨ne, .inr ⟨old, new⟩⟩]; exact key)) rfl
    dsimp only [Role.tagIn] at j₁ me
    obtain rfl : s₁ = (o.q.old, j) := by
      rw [(B.joined _ _ _ _ j₁).1.2.2.1, me, ← B.request (grown.both b).1 tie.1 j₁, seat]
    exact ⟨r₁, o₁, p, t, j₁, sent⟩
  have off {s r'} (c : ¬ (s = i ∧ r' = r)) : (update w.1.core i y.1.2 s).runs r' = (w.1.core s).runs r' := by
    by_cases c' : s = i
    · subst c'; rw [update_self, kept.runs _ fun z => c ⟨rfl, z⟩]
    · rw [update_of_ne c']
  have T' : Ties C (next F w i r x y).1.log P' (update w.1.core i y.1.2) y.2.1 y.2.2.2 := by
    refine ⟨fun s r' o tid n e => ?_, fun s r' o d j => ?_, fun s r' u caps t n e => ?_, fun e z name => ?_,
      fun s r' z ⟨x', n, e⟩ goes => ?_, fun s r' e => ?_⟩
    · by_cases c : s = i ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := c
        rw [update_self] at e
        rcases did.role _ _ _ e with z | z
        · exact started_add (T.asked _ _ _ _ _ z)
        · rw [h.tidy.table] at z
          subst z
          exact ⟨_, _, .head _⟩
      · exact started_add (T.asked s r' o tid n (off c ▸ e))
    · have old (j : P.joined s r' = some (o, d)) : ∃ u, Joined (next F w i r x y).1.log s r' o.q u ∧ Ran F y.2.1 o.q d u :=
        let ⟨u, a, c⟩ := T.past _ _ _ _ j; ⟨u, a.add, c.mono sub⟩
      by_cases c : s = i ∧ r' = r
      swap; · exact old ((near _ _ c).2.1 ▸ j)
      obtain ⟨rfl, rfl⟩ := c
      cases was : P.joined s r' with
      | some z => exact old (was.trans ((later was).symm.trans j))
      | none =>
        have no (z : y.1.2.runs r' = (w.1.core s).runs r' ∨ y.1.2.runs r' = .idle) : False := by
          rw [same z, was] at j; cases j
        rcases form with ⟨-, -, z | z | z⟩ | ⟨o', tid, u, caps, z, -⟩ | ⟨o', tid, u, u', caps, d', t, run, rfl, z, listed⟩ |
          ⟨_, _, _, _, _, _, _, -, -, z, -⟩
        · exact (no (.inl z)).elim
        · exact (no (.inr z)).elim
        · rw [was] at z; cases z.1
        · rw [z, Keep.run_put] at stage
          cases stage.2.2.2.2.1.symm.trans j
        · rw [z, Keep.run_put] at stage
          cases stage.1.symm.trans j
          exact ⟨u', ⟨started_add (T.asked _ _ _ _ _ run), caps, t, _, top (congrArg Prod.fst z)⟩, ran j listed⟩
        · exact (no (.inr (by rw [z]; exact update_self ..))).elim
    · rcases List.mem_cons.1 e with e | e
      · obtain ⟨rfl, rfl, e₁, e₂, -⟩ := Event.step.inj e
        obtain ⟨o, tid, d, run, listed⟩ := did.join _ _ _ e₁.symm e₂.symm
        rw [run] at stage
        exact ⟨o, d, stage.1, ran stage.1 listed⟩
      · obtain ⟨o, d, j, c⟩ := T.logged _ _ _ _ _ _ e
        exact ⟨o, d, later j, c.mono sub⟩
    · rcases did.tags e z with z | z | ⟨o, p, t, run, me, out⟩
      · obtain ⟨s, r', o, p, t, j, me, sent⟩ := T.tags e z name
        exact ⟨s, r', o, p, t, later j, me, sent.add⟩
      · exact (z name).elim
      · have tie := B.stage i r
        rw [run] at tie
        exact ⟨i, r, o, p, t, later tie.1, me, here out⟩
    · rcases List.mem_cons.1 e with e | e
      · obtain ⟨rfl, rfl, -, e₂, -⟩ := Event.step.inj e
        exact waited (.inr ⟨z, e₂.symm, goes⟩)
      · exact keep (T.added s r' z ⟨x', n, e⟩ goes)
    · by_cases c : s = i ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := c
        rw [update_self] at e
        exact waited (.inl e)
      · exact keep (T.late s r' (off c ▸ e))
  refine ⟨?_, P', B', T'⟩
  rintro ⟨l, suffix, ahead⟩
  rcases List.suffix_cons_iff.1 suffix with rfl | z
  · exact T'.never b.1 tidy.corrupt tidy.once ahead
  · exact never ⟨l, z, ahead⟩
theorem inv_start (k : Issued L kem × Out.Lasting L kem) (hk : ∃ g, k.2.2 = .start C 6 g) (d) : Inv F C ((begun F C k.1 d).2, k.2) := by
  obtain ⟨g, e⟩ := hk
  have none {i r x o n} : Event.step (S := scheme F) i r x o n ∉ (begun F C k.1 d).2.log.events := by simp [begun]
  refine ⟨tidy_begun .., e ▸ hid_start (by decide) g, fun _ => ⟨?_, ⟨fun _ _ => .none, fun _ _ => .none, fun _ _ => .none⟩, ?_,
    nofun, nofun, fun _ _ _ _ _ _ m => (none m).elim, by rw [e]; nofun, fun _ _ _ ⟨_, _, m⟩ => (none m).elim, fun _ _ => False.elim⟩⟩
  · rintro ⟨l, suffix, _, _, _, _, _, -, ⟨_, _, m⟩, -⟩
    exact none (suffix.subset m)
  · rw [show Begun (F := F) (begun F C k.1 d).2.log = fun _ _ => False from
      funext₂ fun _ _ => eq_false fun ⟨_, _, _, _, _, m⟩ => none m, e]
    exact book_start ..
theorem serve_keeps {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (G : (z : Z) → V z) {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {I : σ → Prop} (step : ∀ x s, I s → ∀ y ∈ (fixed G (h x s)).support, I y.2) (p : Prog Q R α) :
    ∀ s, I s → ∀ y ∈ (fixed G (p.serve h s)).support, I y.2 := by
  induction p with
  | ret a => intro s i y m; cases (PMF.mem_support_pure_iff ..).1 m; exact i
  | draw q f ih =>
    intro s i y m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b s i y m
  | ask x f ih =>
    intro s i y m
    obtain ⟨u, mu, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind G _ _) ▸ m)
    exact ih _ _ (step x s i u mu) y m
theorem stage_inv (G) (A : Adversary F) :
    ∀ y ∈ (fixed G (stage F C cell (keeping F C 2) (starting C 6) A)).support, Inv F C y.2 := fun y m => by
  obtain ⟨z, mz, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind G _ _) ▸ m)
  refine serve_keeps G (fun x w i y m => ?_) _ _ ?_ y m
  · rcases x with x | ⟨s, r, x⟩ | s | ⟨_, x⟩
    · cases (PMF.mem_support_pure_iff ..).1 m; exact i
    · by_cases ok : Allowed F w.1.log s r x
      · rw [Out.hosting, if_pos ok] at m
        obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map G _ _) ▸ m)
        exact i.step ok G my
      · rw [Out.hosting, if_neg ok] at m
        cases (PMF.mem_support_pure_iff ..).1 m; exact i
    · cases (PMF.mem_support_pure_iff ..).1 m; exact i
    · exact x.elim
  · refine Graupel.Out.leaves_fixed _ (P := fun y : Given F × Players F × Out.Lasting L kem => Inv F C y.2) ?_ z mz
    exact leaves_bind (P := fun k => ∃ g, k.2.2 = .start C 6 g) (leaves_map _ fun _ => ⟨_, rfl⟩) fun k hk =>
      leaves_map _ fun d => inv_start k hk d
theorem shut (A : Adversary F) : Game.chance ((players F C (seen F (Both F))).comp (named F C 2 sound)) A ≤ 0 := by
  have : ∀ z, Countable (Cells L kem.CT z) := by
    rintro ((z | z) | z)
    exacts [inferInstanceAs (Countable z.Ans), inferInstanceAs (Countable (Fin 40 → Vec 180 (Fin 256))),
      inferInstanceAs (Countable z.2.Ans)]
  rw [named_chance]
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ (p' := pure false) fun G => ?_)).trans (by simp [lazy_pure])
  rw [fixed_bind, bind_true]
  refine (avg_le_avg (F' := fun _ => 0) fun y m => ?_).trans (by simp [avg])
  have no : ¬ (Once y.2.1.log ∧ Both F y.2.1.trace) := fun u => ((stage_inv G A y m).book u.2).1 u.1
  show PMF.pure (sound (decide _) _) true ≤ 0
  rw [decide_eq_false no]
  simp [sound]
set_option exponentiation.threshold 600 in
theorem waits : Waits := fun E L kem F C A M sends => by
  have a := layered_of F C A (fin := seen F) (p := ahead F C A) (fun _ _ u => by simp only [seen, u]; congr!)
    (real_le F C (fun G f c w h => by exact pure_true fun u => ⟨h.1 ▸ u, trivial⟩) A)
  generalize hB : (players F C (seen F (Apart F))).run A = B at a
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C B
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C B
  obtain ⟨c, c', c''⟩ := Keys.derived E L kem F C B
  have d := Keys.tagged E L kem F C B _ (hB ▸ tests_of F C A _ M sends)
  have d' : Game.chance (named F C 1 sound) B = Game.chance ((players F C (seen F (Apart F))).comp (named F C 1 sound)) A :=
    hB ▸ (chance_comp ..).symm
  have f := coins_of F C (seen F (Apart F)) A
  have f' := novel_of (C := C) (fin := seen F (Apart F)) (fin' := seen F (Both F))
    (fun _ g h => by unfold seen; rw [show Both F g.trace = Apart F g.trace from propext (and_iff_left h)]) A
  have w := shut (C := C) A
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B))
  have k2 (level : ℕ) : (prfs F true).chance ((toPrf F C level).run B) - (prfs F false).chance ((toPrf F C level).run B) ≤
      advantage (prfs F) ((toPrf F C level).run B ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  have e₁ : capsules F C A = (toKem F C).run B := hB ▸ composes ..
  have e₂ (level) : ((parties F C).comp (toPrf F C level)).run A = (toPrf F C level).run B := hB ▸ composes ..
  simp only [terms, e₁, e₂]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  push_cast at d
  linarith
theorem costs : Costs := fun E L kem F C M => by
  have kem' {d p} := (pays_players F C (fin := seen F (Apart F)) (d := d) fun _ _ => by exact trivial).comp
    (pays_toKem F C (p := p))
  have prf' {d p s} (level) (l : p ≤ s) (l' : d ≤ s) := (pays_players F C (fin := seen F (Apart F)) (d := d)
    fun _ _ => by exact trivial).comp (L' := toPrf F C level) (pays_stores F C (w := fun _ => p) fun _ _ _ =>
      costs_ite (fun _ => costs_call _ l) (costs_call _ l'))
  have one (A : Adversary F) (sends : Sends Move.isOracle A M) (x) :
      Asks (((players F C (seen F (Apart F))).comp (toKem F C)).run A x) (2 ^ 9 * (M + 2)) :=
    Pass.sends_layer (profile_players F C _) ((kem' (d := 0) (p := 1)).own (k := 2 ^ 9) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) x
  have two (A : Adversary F) (sends : Sends Move.isOracle A M) (level) :
      Asks (((players F C (seen F (Apart F))).comp (toPrf F C level)).run A ()) (2 ^ 14 * (M + 2)) :=
    Pass.sends_layer (profile_players F C _) ((prf' (d := 0) level le_rfl zero_le_one).own (k := 2 ^ 14) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
  refine ⟨fun A sends => ⟨one A sends, two A sends⟩, fun B q d h caps sends =>
    ⟨(Solver.lifted E L kem F C .opened B q d h M caps sends).1, fun a => ⟨?_, fun level => ?_⟩⟩⟩
  · exact Graupel.Solver.Counted.row ⟨⟨_, profile_players F C _, rfl⟩, (kem' (d := 1) (p := 0)).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩ caps le_rfl (one _ sends) a
  · exact Graupel.Solver.Counted.row ⟨⟨_, profile_players F C _, rfl⟩, (prf' (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15)
      sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩ caps le_rfl (fun _ => two _ sends level) a
open Graupel.Reshare.Keys
variable (F C)
theorem sends_to (A : Adversary F) (d : Option (Seat L)) (w : StoreCall L kem.CT → Bool)
    (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) (x) :
    Law.Calls w ((parties F C).run A x) (perRequest d * 2 ^ 32) := by
  unfold parties Layer.run
  refine calls_aside _ (Law.calls_bind.2 ?_)
  refine Law.spends_map.2 ?_
  refine Law.spends_of_calls (k := 0) (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
    fun y m hm => ?_
  refine Law.calls_bind.2 ((calls_budget (c := onBelow w) (fun g : Players F => perRequest d * (2 ^ 32 - requests g.log))
    (fun g => requests g.log ≤ 2 ^ 32) (host_spends F C .opened d w hw) _ _ _ (by rw [Keys.requests_start]; omega)
      (by rw [Keys.requests_start]; simpa using hm)).imp fun r m _ => ?_)
  exact Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
attribute [local irreducible] Law.Calls
theorem counts (A : Adversary F) (x) : Law.Calls (· matches .enc _) (capsules F C A x) (2 ^ 40) ∧
    Law.Calls (· matches .dec ..) (capsules F C A x) (2 ^ 40) ∧ ∀ s, Law.Calls (KemCall.toward s) (capsules F C A x) (most C s) := by
  rw [capsules, composes]
  refine ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (toKem_sends F C none _ (sends_to F C A none _ (sendTo_le C none)) x) (by norm_num [perRequest])),
    (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (toKem_decs F C _ (sends_to F C A none _ (fun i a => by cases a <;> simp [sendFrom, isSendTo] <;> exact Bool.toNat_le _)) x)
      (by norm_num [perRequest])), fun s => ?_⟩
  refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (toKem_sends F C (some s) _ (fun y => ?_) x)
  · cases y
    · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
    · rfl
  by_cases c : s ∈ C
  · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
    rintro ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [sendTo]
    rintro rfl _; exact c
  · refine Law.calls_mono (sends_to F C A (some s) _ (sendTo_le C (some s)) y) ?_
    by_cases m : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, c]
theorem waitsFromCca : WaitsFromCca := fun E L kem F C A M ρ sends =>
  (waits E L kem F C A M sends).trans (add_le_add_left (add_le_add_left (add_le_add_right (max_le (rungs_nonneg ..)
    (ladder L kem _ _ _ _ (most C) _ _ ρ.mean ρ.worst ρ.spread (counts F C A))) _) _) _)
end Graupel.Reshare.Gate
