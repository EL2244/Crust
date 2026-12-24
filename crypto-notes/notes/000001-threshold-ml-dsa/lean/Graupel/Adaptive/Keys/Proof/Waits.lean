import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.WaitAll
/-! # After influenced keys: values wait for the opening -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Falls.Wide.Wait Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)
namespace Wait

section
variable {Q Q₀ Z σ α : Type} {R : Q → Type} {R₀ : Q₀ → Type} {V : Z → Type} (M : Up.Fix Unit R Bool) (T : Tab V) (g : (z : Z) → V z)
theorem rest_ahead (host : (x : Q₀) → σ → Prog (Q ⊕ Z) (Two R V) (R₀ x × σ)) (last : α → σ → Prog (Q ⊕ Z) (Two R V) Bool) (p s t) :
    rest (Up.beside g M.host) M.fin (fun x s => (host x s).via (ahead T)) (fun a s => (last a s).via (ahead T)) p s t =
      rest (Up.beside (cover T g) M.host) M.fin host last p s t := by
  simp only [rest, Hop.val, lawWith_ahead]
/-- A code that reads a written part of the tables first runs on the table that this part covers. -/
theorem val_ahead {ν up s₀ ok} (code : Setting E → Dealt → Wide.Code (Two R V) E σ) (h : ∀ z, (up z).via (ahead T) = up z) {g₁}
    (c : cover T g = g₁) (p s t) :
    let L := M.under (Wide.vault F n N rel ν up (fun P κ => (code P κ).via (ahead T)) s₀ ok) g
    let L' := M.under (Wide.vault F n N rel ν up code s₀ ok) g₁
    val L.host L.fin p (s, t) = val L'.host L'.fin p (s, t) := by
  subst c
  let L := Wide.vault F n N rel ν up (fun P κ => (code P κ).via (ahead T)) s₀ ok; let L' := Wide.vault F n N rel ν up code s₀ ok
  have e (x) (s : Dealt × Memory E × σ) : L.host x s = (L'.host x s).via (ahead T) :=
    (congrArg (Functor.map _) (Code.serve_via ..).symm).trans (Common.via_map ..).symm
  have e' (o) (s : Dealt × Memory E × σ) : L.last o s = (L'.last o s).via (ahead T) :=
    Eq.symm ((Common.via_map ..).trans (congrArg (Functor.map _) ((via_forges ..).trans (congrArg (Up.forges _ · _ _) (funext h)))))
  exact (rest_under M L g p s t).symm.trans ((congrArg₂ (rest (Up.beside g M.host) M.fin · · p s t) (funext₂ e) (funext₂ e')).trans
    ((rest_ahead M T g L'.host L'.last p s t).trans (rest_under M L' (cover T g) p s t)))
end
variable (g g' : (z : Table') → z.Ans)
/-- The simulation of Adaptive/Whole/Proof/WaitAll, from any related states. -/
theorem from_state {κ m a t b r} (k : Rel g ⟨F, n, N, .above κ.1.table⟩ κ m a t b r) (p) :
    let L := (boxL g).under (Wide.committed F n N rel) (gLeft g g'); let L' := (boxR g).under (Wide.tossing F n N rel) (gRight g g')
    val L.host L.fin p ((κ, m, a), t) ≤ val L'.host L'.fin p ((κ, m, b), r) := by
  intro L L'
  have finL (o κ m a t) : L.fin o ((κ, m, a), t) = avg (fixed g (Up.forges κ.1.table Wide.Wait.tp o (if rel then m.freed else m.mus))) fun b =>
      PMF.pure ((b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ True)) && !t.1.clash) true := by
    refine (val_map' (d_forges (givesL g g') _ _ _) _ (boxL g).fin t).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  have finR (o κ m b r) : L'.fin o ((κ, m, b), r) = avg (fixed g (Up.forges κ.1.table Wide.Wait.tp o (if rel then m.freed else m.mus))) fun c =>
      PMF.pure ((c && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ b.seals.clash ∧ ¬ b.pads.bad)) && decide (r.bad → r.hit)) true := by
    refine (val_map' (d_forges (givesR g g') _ _ _) _ (boxR g).fin r).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  refine le_of_eq_of_le (Eq.symm (avg_pure ((), (κ, m, a), t) fun y : Unit × L.σ => val L.host L.fin p y.2))
    ((worth_le ⟨L.σ, .pure ((), (κ, m, a), t), L.host, L.fin⟩ ⟨L'.σ, .pure ((), (κ, m, b), r), L'.host, L'.fin⟩
    (fun s s' => s.1.1 = s'.1.1 ∧ s.1.2.1 = s'.1.2.1 ∧ Rel g ⟨F, n, N, .above s.1.1.1.table⟩ s.1.1 s.1.2.1 s.1.2.2 s.2 s'.1.2.2 s'.2)
    (fun s => Dead s.1.2.1 s.2) ?_ ?_ (.pure (.inr ⟨rfl, rfl, rfl, k⟩)) ?_ ?_ fun _ => p).trans_eq (avg_pure ..))
  · rintro x ⟨⟨κ, m, a⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have st := lawWith_leaves (leaves_bind (serve_step _ (sealing _ κ) x m a) (f := fun r => pure (r.1, κ, r.2))
      (P' := fun r => Wide.Step _ m r.2.2.1) fun _ => id) t u h'
    exact d.imp st.flags.1 (.imp st.flags.2 fun c => clash_stays g g' c u h')
  · rintro o ⟨⟨κ, m, a⟩, t⟩ d
    refine (finL ..).trans (le_antisymm ((avg_le_avg fun b _ => pure_le (b' := false) ?_).trans ((avg_const ..).trans_le (by simp))) zero_le)
    rcases d with d | d | d <;> simp_all
  · rintro x ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ d
    refine Sim.congr (q := _) (q' := _) ?_ (congrArg (PMF.map _) (lawWith_map ..)) (congrArg (PMF.map _) (lawWith_map ..))
    exact .map (.map ((serve_sim k d x).mono fun _ _ h => h.imp id fun h => ⟨h.1, rfl, h.2⟩))
  · rintro o ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ d
    refine (finL ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => pure_le fun h => ?_) (finR ..).symm)
    have := k.tossed.bad; have e := k.seals; have e' := k.pads
    dsimp only at e e'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp [h.2], h.1.2.2.1⟩, this⟩
/-- Before the change nothing is committed, the pads know the corrupted parties, and no coin was due. -/
def Early (C : Finset Party) (a : Falls.Gate.State) (b : Wide.Wait.Right E) (w : Late × Rec) : Prop :=
  a = .start ∧ b = .start (fresh (E := E) C).book () ∧ w.1 = (.start _, fun _ => none) ∧ w.2.due = [] ∧ w.2.draws = 0 ∧ w.2.bad = false
theorem gives {α : Type} {T : Late × Rec → Prop} {p q} {a : α} (h : Gives (HL g g') p a) (h' : Gives (HR g g') q a) :
    (simJudge (HL g g') (HR g g')).Still (fun _ => T) 0 p q :=
  still_pure a (fun t => (h t).trans (PMF.pure_map ..)) fun t => (h' t).trans (PMF.pure_map ..)
theorem before (P : Setting E) (κ) : Before (sealing P κ) (simJudge (HL g g') (HR g g')) (codeR P κ) (fun _ => Early) 0 0 := by
  refine ⟨fun _ _ _ _ _ _ _ => id, fun _ _ _ z => gives g g' (givesL g g' (.top z)) (givesR g g' (.top z)), ?_, ?_, ?_,
    fun _ _ _ k x => gives g g' (givesL g g' (.prf k x)) (givesR g g' (.prf k x)), ?_⟩
  · rintro C _ _ st o _ ⟨_, r⟩ ⟨rfl, rfl, rfl, u⟩
    have a := owned g g' (noDraw_read (Commit.State.start _) st o) r
    rw [Commit.read_via] at a
    exact sim_of (.pure _) (·, _) (·, r) ((box_read ..).trans (Eq.symm (PMF.pure_map ..))) a fun _ => ⟨rfl, rfl, rfl, rfl, u⟩
  · rintro C tid L pieces _ _ _ ⟨t, r⟩ ⟨rfl, rfl, e, u, v, w⟩
    refine sim_of (.pure (g (.coin (tid, L, pieces)))) (fun c => ((c, .start), t)) (fun c => ((c, .start (fresh C).book ()), r.ask (tid, L, pieces) false))
      ((givesL g g' (.coin _)).map _ t |>.trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..)))) ?_ fun _ => ⟨rfl, rfl, rfl, e, u, v, ?_⟩
    · exact (lawWith_map ..).trans ((congrArg _ ((lawWith_map ..).trans ((congrArg _ (toss_ask g g' r _ false)).trans (PMF.pure_map ..)))).trans
        ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))
    · dsimp only at u w; simp [Toss.Record.ask, u, w]
  · rintro C _ _ d i k a _ w ⟨rfl, rfl, u⟩
    exact (Judge.Still.late (j := simJudge (HL g g') (HR g g')) (T := fun _ => Early C .start (.start (fresh (E := E) C).book ()))
      (fun _ _ _ _ => id) (fun z => gives g g' (givesL g g' (.gate z)) (givesR g g' (.gate z))) _ _).map _ 0 w ⟨rfl, rfl, u⟩
  · rintro C i _ _ _ w - ⟨rfl, rfl, u⟩
    exact Judge.ret _ ⟨rfl, rfl, rfl, u⟩
variable (S : Source)
theorem worth (hn : 1 ≤ n) (B) : ((boxL g).under (committed S F n N rel) (gLeft g g')).worth B ≤
    ((boxR g).under (tossing S F n N rel) (gRight g g')).worth B := by
  refine vault_le S F n N rel (boxL g) (boxR g) _ _ rfl rfl hn (fun _ => PMF.pure_apply_of_ne false true nofun) Early
    (fun z => gives g g' (givesL g g' (.top z)) (givesR g g' (.top z))) (before g g') ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ B
  rintro C d _ _ ⟨_, r⟩ few ⟨rfl, rfl, rfl, u, v, w⟩
  let W := padsOf g (picked d C); let y := valuesOf g (picked d C); let g₁ := cover (written W) g
  refine sim_of (.pure ()) (fun _ => ((W, { Falls.Gate.State.start with value := y }), .start _, fun _ => none))
    (fun _ => ((W, { (Waiting.start (fresh C).book () : Wide.Wait.Right E) with gate := { Falls.Gate.State.start with value := y } }), r)) ?_ ?_ fun _ h κ p => ?_
  iterate 2
    rw [lawWith_seq, law_padsAt, PMF.pure_bind, lawWith_seq, law_valuesAt, PMF.pure_bind, PMF.pure_map]
    rfl
  have e : cover (written W) (gLeft g g') = gLeft g₁ g' := funext fun z => by cases z <;> rfl
  have e' : cover (written W) (gRight g g') = gRight g₁ g' := funext fun z => by cases z <;> rfl
  refine (val_ahead _ n N rel (boxL g) (written W) _ sealing (fun _ => rfl) e ..).trans_le
    (le_of_le_of_eq ?_ (val_ahead _ n N rel (boxR g) (written W) _ codeR (fun _ => rfl) e' ..).symm)
  refine from_state (named F h) n N rel g₁ g' ?_ p
  refine ⟨rfl, rfl, rfl, (good_fresh _ few d).2,
    ⟨(sealing_start (P := ⟨F, n, N, .above κ.1.table⟩) (gs := gs g)).apart, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun,
      fun e => (Option.some_ne_none _ e.symm).elim, fun _ _ => rfl⟩,
    ⟨fun c => ?_, fun e => (Option.some_ne_none _ e.symm).elim, fun _ c => ?_, fun _ _ => .inr nofun, v.trans_le zero_le⟩, nofun, fun _ _ => rfl⟩
  · exact nomatch w.symm.trans c
  · exact nomatch u ▸ c
def leftPart : Up.Part ((committed S F n N rel).comp (Commit.last _)) law := { Wide.Wait.leftPart F n N rel with }
def rightPart : Up.Part ((tossing S F n N rel).comp (Toss.real Wide.coins)) law := { Wide.Wait.rightPart F n N rel with }
end Wait
theorem waits_le : Waits := fun S E F n N rel B hn _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart F n N rel S) (Wait.rightPart F n N rel S) B B fun G => ?_
  convert Wait.worth F n N rel (fun z => G (.inl z)) (fun z => G (.inr z)) S hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Adaptive.After
