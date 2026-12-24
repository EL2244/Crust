import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.WrapCore
/-! # From the wrapper's wins to the book and to MSIS, and the wrapper's counts -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.OneKey (fixed_play lazy_le_cover avg_le_maps Upper fixed_second' claim)
open MoulinMajority.OnBytes (Cells coreHost laid cellLaw)
open Shared.Gauss.Core (support_fixed avg_map avg_bind')
open Common.Hop (leaves_map leaves_bind second play calls_add calls_one calls_via spends_of leaves_true)
attribute [local irreducible] pickOffset least Moulin.Proof.moved first
variable (C : Caps) (G : (z : Ora ⊕ Bytes) → Cells z)

/-- A game below the layer with no key, as a mean over the first values. -/
theorem below_eq {α β τ : Type} (last : α → β) (f : PMF (Mat × τ)) (hc : (x : Reduction.Ask) → τ → P (x.Reply × τ)) (l : β → τ → P Bool)
    (B : Unit → Prog Call Call.Reply α) : ∃ p, (Game.on (fun _ : Bytes => unif Out) (sample f) hc l).chance
      (({ Reduction.keyFree C with last := fun o _ => pure (last o) } : Layer _ _ α _ _ β).run B) = (lazy cellLaw p (fun _ => none) true).toReal ∧
    ∀ G, fixed G p true = avg f fun y => avg (unif Omega) fun ω => val (atop C G hc)
      (fun o t => fixed (fun y => G (.inr y)) (l (last o) t.2) true) (B ()) ((y.1, ω, none), y.2) := by
  refine ⟨_, (comp_on ..).trans (chance_on ..), fun G => (fixed_play ..).trans ?_⟩
  refine (avg_bind' ..).trans (congrArg _ (funext fun y => (avg_bind' ..).trans (congrArg _ (funext fun ω => (avg_pure ..).trans ?_))))
  exact congrArg (val _ · _ _) (funext fun o => funext fun t => congrArg (· true) (fixed_second' G (l (last o) t.2)))
def opening : PMF (Mat × Pair × Chain.State) := (unif Mat).bind fun A => keyLaw.map fun s => (A, s, .start A (Common.image A s))
theorem on_first {I Q α σ : Type} {R : Q → Type} {f f' : P (I × σ)} (e : ∀ g, fixed g f = fixed g f') (h : (x : Q) → σ → P (R x × σ)) (l)
    (A : I → Prog Q R α) : (Game.on (fun _ : Bytes => unif Out) f h l).chance A = (Game.on (fun _ : Bytes => unif Out) f' h l).chance A := by
  rw [chance_on, chance_on]
  exact congrArg _ (le_antisymm (lazy_le_cover _ fun g => by simp only [play, fixed_bind, e, le_refl])
    (lazy_le_cover _ fun g => by simp only [play, fixed_bind, e, le_refl]))
def coreOf (m : Chain.Mode) (x : Reduction.Ask) (σ : Pair × Chain.State) : P (x.Reply × Pair × Chain.State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2
theorem beside_core (m) : Along (fun σ => code C m σ.1) (coreOf C m) (·.2) (fun σ _ y => (σ.1, y.2)) fun σ s => (σ.1, s) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
theorem lifted_core (t : Pair × Chain.State) (x r s) : lifted (fun σ _ y => (σ.1, y.2)) (fun σ s => (σ.1, s)) t x r s = (t.1, s) := by
  rcases x with _ | _ | ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
/-- The wrapper wins below the layer only if its test held. -/
theorem core_wrap (m good E) (B : Caller) : ∃ p, (core C m good).chance ((Reduction.keyFree C).run (wrap C E B)) =
      (lazy cellLaw p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true ≤ avg opening fun y => avg (unif Omega) fun ω =>
    val (noted (atop C G (coreOf C m)) (fun t => rd (fun y => G (.inr y)) t.2.2.set) fun t rho => laid G t.1.2.1 t.1.1 (.a rho))
      (fun o s => ind (Tests C E (rd (fun y => G (.inr y)) s.2.2.2.set) o s.1 ∧ ∃ n ∈ s.2.2.2.named, good → Chain.Good n.1 s.2.2.2.A))
      (B ()) (start, (y.1, ω, none), y.2) := by
  obtain ⟨p, e, hp⟩ := below_eq C claim opening (coreOf C m) (fun o σ => (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧
    (good → Chain.Good n.1 σ.2.A))) <$> Chain.ending o σ.2) (wrap C E B)
  refine ⟨p, (on_first (fun g => ?_) ..).trans e, fun G => (hp G).trans_le (avg_le_avg fun y _ => avg_le_avg fun ω _ => ?_)⟩
  · simp only [fixed_bind, OneKey.fixed_sample', fixed_pure, opening]; rfl
  rw [val_wrap C E (fits_beside C G (beside_core C m))]
  refine avg_le_avg fun ⟨o, w, u, s, st⟩ _ => ?_
  dsimp only
  rcases hn : st.named with _ | n
  · simp only [Chain.ending, hn, Option.elim, map_pure]; exact pure_le nofun
  by_cases t : Tests C E (rd (fun y => G (.inr y)) st.set) o w
  · simp only [Chain.ending, hn, Option.elim, guess, claim, Option.bind_none, pure_bind, map_pure, fixed_pure]
    refine pure_le fun e => (ind_pos ⟨t, n, rfl, ?_⟩).ge
    exact (of_decide_eq_true (Bool.and_eq_true_iff.1 e).2 n rfl).2
  · simp only [Chain.ending, hn, Option.elim, guess, claim, Option.bind_none, pure_bind, map_pure, fixed_pure, t, decide_false]
    exact pure_le fun e => by simp at e

/-! ## A point that was not released -/
def bookHost (x : Reduction.Ask) (σ : Chain.State × Book) : P (x.Reply × Chain.State × Book) :=
  (fun y => (y.1, y.2, σ.2.note y.2 x y.1)) <$> reply (simulate C) x σ.1
theorem beside_book : Along (fun _ => simulate C) (bookHost C) (·.1) (fun σ x y => (y.2, σ.2.note y.2 x y.1)) fun σ s => (s, σ.2) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
theorem note_agrees (x : Call) {w u s} (h : Tracks w u s) (a : Chain.Apart s.A) (B : Book) :
    ∀ r ∈ (atop C G (reply (simulate C)) x (u, s)).support, (r.2.2, noteAt (rd (fun y => G (.inr y)) s.set)
      (rd (fun y => G (.inr y)) r.2.2.set) (w, B) x r.1) =
      lifted (fun σ x y => (y.2, σ.2.note y.2 x y.1)) (fun σ s => (s, σ.2)) (s, B) x r.1 r.2.2 := by
  intro r hr
  rcases x with _ | _ | ⟨_ | j, _ | _ | _ | _ | (_ | ⟨no, i, m, W⟩ | _ | _)⟩
  case under.zero.use.commit =>
    rw [over_use, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨k, cl⟩ := h.key
    simp only [reply] at hy
    split at hy
    swap; · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
    rename_i cls rho hn
    rw [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨_ | z, hz, rfl⟩ := hy
    · rfl
    simp only [simulate] at hz
    split at hz
    swap; · cases (PMF.mem_support_pure_iff ..).1 hz
    rename_i hg
    split_ifs at hz
    swap; · cases (PMF.mem_support_pure_iff ..).1 hz
    simp only [fixed_bind, Chain.Dither.fixed_digest, Chain.Dither.fixed_balls, PMF.pure_bind, fixed_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hz
    obtain ⟨o, -, Z, -, v, -, ⟨⟩⟩ := hz
    rw [hn] at k
    simp only [noteAt, lifted, Book.note, k, cl _ hn, Option.map_some, Option.elim, Option.getD_some, get_put hg (no, i), if_true, Book.put]
    rw [show pickOf (rd _ _) _ _ (fun _ => none) _ _ = pickOf _ _ _ (Cover.put _ _ o) _ _ from rfl]
    erw [Chain.Dither.pick_put a]
    simp only [pickAt]
    cases first fun j => sampleInBall (rd (fun y => G (.inr y)) s.set (take 48 (o j))) <;> rfl
  case under.zero.use.release => obtain ⟨_ | _ | _, _⟩ := r <;> rfl
  case under.succ.use.commit => obtain ⟨A, ω, _ | k⟩ := u <;> cases (PMF.mem_support_pure_iff ..).1 hr <;> rfl
  case under.succ.use.release => obtain ⟨A, ω, _ | k⟩ := u <;> cases (PMF.mem_support_pure_iff ..).1 hr <;> rfl
  all_goals rfl
theorem leaves_fresh (B : Caller) : (core C .first true).chance ((Reduction.keyFree C).run (wrap C (fun B => Off B.released) B)) ≤
    (booked C).chance ((keyFree C).run B) := by
  obtain ⟨p, e, hp⟩ := core_wrap C .first true (fun B => Off B.released) B
  obtain ⟨p', e', hp'⟩ := below_eq C (fun o : ℕ × Many => if o.1 = 0 then o.2 else ([], [])) (opening.map fun y => (y.1, y.2.2, Book.empty))
    (bookHost C) (fun o σ => (· && decide (∀ n ∈ σ.1.named, Chain.Good n.1 σ.1.A)) <$> someAt C (· ∉ σ.2.released) o σ.1) B
  refine e.trans_le (le_of_le_of_eq ?_ ((on_first (fun g => ?_) ..).trans e').symm)
  swap
  · simp only [KeyOnly.start, fixed_map, fixed_bind, OneKey.fixed_sample', fixed_pure, opening, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      PMF.pure_map, comp_def]; rfl
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover cellLaw fun g => (hp _).trans (le_of_le_of_eq ?_ (hp' _).symm))
  generalize cover (fun _ => none) g = G
  rw [avg_map]
  refine avg_le_avg fun y hy => avg_le_avg fun ω _ => val_le_rel (fun (s : Notes × Upper × Pair × Chain.State) (t : Upper × Chain.State × Book) =>
    s.2.1 = t.1 ∧ s.2.2.2 = t.2.1 ∧ Tracks s.1.1 t.1 t.2.1 ∧ (Chain.Apart t.2.1.A → s.1.2 = t.2.2)) ?_ ?_ _ _ _ ?_
  · rintro o ⟨⟨w, B⟩, u, s, st⟩ ⟨u', st', B'⟩ ⟨(rfl : u = u'), (rfl : st = st'), h, hB⟩
    refine ind_le_of fun ⟨⟨z, k, hk, c⟩, n, hn, good⟩ => ?_
    obtain rfl : B = B' := hB (good rfl).2
    rw [h.key.1, show st.named = some n from hn] at hk
    cases hk
    rw [fixed_map, fixed_someAt, PMF.pure_map, if_pos z, decide_eq_true ⟨n, hn, c⟩,
      decide_eq_true fun n' hn' => Option.some.inj (hn.symm.trans hn') ▸ good rfl]
    exact (PMF.pure_apply_self _).ge
  · rintro x ⟨⟨w, B⟩, u, s, st⟩ ⟨u', st', B'⟩ F F' ⟨(rfl : u = u'), (rfl : st = st'), h, hB⟩ le
    rw [noted, over_beside C G (beside_core C .first), over_beside C G (beside_book C), PMF.map_comp]
    refine avg_le_maps _ _ le fun r hr => ⟨rfl, rfl, ?_⟩
    have a := tracks C G _ x h r hr
    have e : (lifted (fun σ x y => (y.2, σ.2.note y.2 x y.1)) (fun σ s => (s, σ.2)) (st, B') x r.1 r.2.2).1 = r.2.2 := by
      rcases x with _ | _ | ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
    simp only [comp, lifted_core, e]
    refine ⟨trivial, a.1, fun ap => ?_⟩
    replace ap : Chain.Apart st.A := by rw [← show r.2.2.A = st.A from a.2]; exact ap
    obtain rfl : B = B' := hB ap
    exact congrArg Prod.snd (note_agrees C G x h ap B r hr)
  · obtain ⟨A, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨rfl, rfl, ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩, fun _ => rfl⟩

/-! ## Two responses at one point -/
def gap (A : Mat) (l : List (Sig × Bytes)) : Vec 5 Fq × Vec 6 Fq :=
  let x := ((l ×ˢ l).find? fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z).elim 0 fun e => e.1.1.z - e.2.1.z; (x, -A.app x)
def Solves (A : Mat) (y : Vec 5 Fq × Vec 6 Fq) : Prop :=
  (y.1, y.2) ≠ 0 ∧ A.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554
def gapOf (o : Many) (s : Chain.State) : P (Vec 5 Fq × Vec 6 Fq) := gap s.A <$> s.named.elim (pure []) fun n => marked C s.set (s.pk n.2) o
theorem solves_gap {H pk o} (h : Checks C H Twins pk o) : Solves pk.A (gap pk.A (marksAt C H pk o)) := by
  obtain ⟨ok, x, hx, y, hy, e⟩ := h
  unfold gap
  rcases f : (marksAt C H pk o ×ˢ marksAt C H pk o).find? fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z with _ | ⟨a, b⟩
  · exact (List.find?_eq_none.1 f (x, y) (List.pair_mem_product.2 ⟨hx, hy⟩) (decide_eq_true e)).elim
  obtain ⟨ha, hb⟩ := List.pair_mem_product.1 (List.mem_of_find?_eq_some f)
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ha
  obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hb
  have := List.find?_some f
  rw [decide_eq_true_eq] at this
  rw [f]
  exact two_signatures (high_eq (ok σ hσ) (ok σ' hσ') this.1).2 (ok σ hσ).1.1 (ok σ' hσ').1.1 this.2
theorem twin_run (B : Inner) (a : Common.Rho × Mat) : (twinSolver C).run B a =
    play ((fun s => (a.2, s, .start a.2 (Common.image a.2 s))) <$> sample keyLaw) (coreOf C .real) (fun o σ => gapOf C o σ.2) B := by
  have e {β : Type} (p : P β) : aside (twinSolver C).ν (Chain.upper p) = p := by
    rw [show (twinSolver C).ν = fun _ => pure () from funext fun e => e.elim]; exact Shared.Gauss.Core.aside_upper p
  rw [← e (play ..)]
  refine congrArg (aside (twinSolver C).ν) ?_
  simp only [play, Chain.upper, Hop.via_bind, Hop.via_serve]; rfl
def twinned (B : Inner) : P Bool := sample (unif (Common.Rho × Mat)) >>= fun a => play ((fun s => (a.2, s, .start a.2 (Common.image a.2 s))) <$>
  sample keyLaw) (coreOf C .real) (fun o σ => (fun y => decide (Solves a.2 y)) <$> gapOf C o σ.2) B
theorem msis_eq (B : Inner) : World.rom.msis65 ((twinSolver C).run B) =
    (lazy (fun _ => unif Out) (twinned C B) (fun _ => none) true).toReal := by
  refine (Ladder.Main.olderForms.1 (do let a ← sample (unif (Common.Rho × Mat)); let x ← (twinSolver C).run B a; pure (Solves a.2 x))).symm.trans
    ((KeyOnly.Pr_eq _).trans (congrArg (fun p => (KeyOnly.odds' p).toReal) ?_))
  simp only [twinned, twin_run, play, _root_.map_bind, bind_pure_comp, Functor.map_map]
theorem leaves_twice (B : Caller) : (core C .real false).chance ((Reduction.keyFree C).run (wrap C (fun _ => Twins) B)) ≤
    World.rom.msis65 (twin C B) := by
  obtain ⟨p, e, hp⟩ := core_wrap C .real false (fun _ => Twins) B
  obtain ⟨p', e', hp'⟩ := below_eq C (fun o : ℕ × Many => if o.1 = 0 then o.2 else ([], [])) (opening.map fun y => (y.1, y.1, y.2))
    (fun x (σ : Mat × Pair × Chain.State) => (fun y => (y.1, σ.1, y.2)) <$> coreOf C .real x σ.2)
    (fun o σ => (fun y => decide (Solves σ.1 y)) <$> gapOf C o σ.2.2) B
  have b : Along (fun σ : Mat × Pair × Chain.State => code C .real σ.2.1) (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> coreOf C .real x σ.2) (·.2.2)
      (fun σ _ y => (σ.1, σ.2.1, y.2)) fun σ s => (σ.1, σ.2.1, s) :=
    ⟨fun _ _ => Functor.map_map .., fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  refine e.trans_le (le_trans (le_of_le_of_eq ?_ e'.symm) (le_of_eq ?_))
  · refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover cellLaw fun g => (hp _).trans (le_of_le_of_eq ?_ (hp' _).symm))
    generalize cover (fun _ => none) g = G
    rw [avg_map]
    refine avg_le_avg fun y hy => avg_le_avg fun ω _ => val_le_rel (fun (s : Notes × Upper × Pair × Chain.State)
      (t : Upper × Mat × Pair × Chain.State) => s.2.1 = t.1 ∧ s.2.2 = t.2.2 ∧ Tracks s.1.1 t.1 t.2.2.2 ∧ t.2.1 = t.2.2.2.A) ?_ ?_ _ _ _ ?_
    · rintro o ⟨⟨w, B⟩, u, s, st⟩ ⟨u', A, σ⟩ ⟨(rfl : u = u'), (rfl : (s, st) = σ), h, (rfl : A = st.A)⟩
      refine ind_le_of fun ⟨⟨z, k, hk, c⟩, n, hn, _⟩ => ?_
      rw [h.key.1, show st.named = some n from hn] at hk
      cases hk
      simp only [gapOf, show st.named = some n from hn, Option.elim, fixed_map, fixed_marked, PMF.pure_map, if_pos z]
      exact pure_true (solves_gap C c)
    · rintro x ⟨⟨w, B⟩, u, s, st⟩ ⟨u', A, σ⟩ F F' ⟨(rfl : u = u'), (rfl : (s, st) = σ), h, (rfl : A = st.A)⟩ le
      rw [noted, over_beside C G (beside_core C .real), over_beside C G b, PMF.map_comp]
      refine avg_le_maps _ _ le fun r hr => ⟨rfl, rfl, ?_⟩
      have a := tracks C G _ x h r hr
      have e : lifted (fun (σ : Mat × Pair × Chain.State) _ y => (σ.1, σ.2.1, y.2)) (fun σ s => (σ.1, σ.2.1, s)) (st.A, s, st) x r.1 r.2.2 =
          (st.A, s, r.2.2) := by rcases x with _ | _ | ⟨_ | _, _ | _ | _ | _ | _⟩ <;> rfl
      simp only [comp, lifted_core, e]
      exact ⟨trivial, a.1, a.2.symm⟩
    · obtain ⟨A, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨rfl, rfl, ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  · rw [twin, msis_eq, chance_on]
    change (lazy _ (play _ _ _ ((keyFree C).run B)) _ true).toReal = _
    generalize (keyFree C).run B = B
    have (g : Bytes → Out) : fixed g (play (sample (opening.map fun y => (y.1, y.1, y.2)))
        (fun x (σ : Mat × Pair × Chain.State) => (fun y => (y.1, σ.1, y.2)) <$> coreOf C .real x σ.2)
        (fun o σ => (fun y => decide (Solves σ.1 y)) <$> gapOf C o σ.2.2) B) true = fixed g (twinned C B) true := by
      have run {σ : Type} (f : P (Mat × σ)) (h l) : fixed g (play f h l B) true = avg (fixed g f) fun y =>
          val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (B y.1) y.2 := by
        rw [play, fixed_bind, Hop.bind_true]; exact congrArg _ (funext fun y => Hop.fixed_run ..)
      rw [twinned, fixed_bind, Hop.bind_true]
      simp only [run, fixed_map (p := sample keyLaw), OneKey.fixed_sample', avg_map, avg_bind', opening]
      have snd (F : Mat → ℝ≥0∞) : avg (unif Mat) F = avg (unif (Common.Rho × Mat)) fun a => F a.2 := by
        rw [Up.mean_unif_prod]; exact (Shared.Gauss.Core.avg_const ..).symm
      refine Eq.trans ?_ (snd fun A => avg keyLaw fun s => val (fun x s => fixed g (coreOf C .real x s))
        (fun o σ => fixed g ((fun y => decide (Solves A y)) <$> gapOf C o σ.2) true) (B A) (s, .start A (Common.image A s)))
      exact congrArg _ (funext fun A => congrArg _ (funext fun s =>
        val_embed _ _ _ _ (fun σ => (A, σ)) (fun x σ => fixed_map ..) (fun _ _ => rfl) _ _))
    exact congrArg _ (le_antisymm (lazy_le_cover _ fun g => (this _).le) (lazy_le_cover _ fun g => (this _).ge))

/-! ## Counts -/
def up {β : Type} (p : Boxed β) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) β := p.via fun x => call (Sum.inl x)
variable (E : Book → List (Sig × Bytes) → Prop)
def wrapper : Layer Unit Call.Reply (ℕ × Many) Unit Call.Reply Box.Output where
  σ := Notes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), start)
  host x w := up (wrapHost x w)
  last o w := up (wrapLast C E o w)
theorem aside_up {β : Type} (ν : (z : Empty) → PMF (Nothing z)) (p : Boxed β) : aside ν (up p) = p := by
  have e (T) : (up p).serve (Common.keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact LawfulFunctor.id_map p
theorem wrapper_run (B : Caller) : (wrapper C E).run B = wrap C E B := by
  funext i
  rw [← aside_up (wrapper C E).ν (wrap C E B i)]
  refine congrArg (aside _) ?_
  simp only [wrap, up, Hop.via_bind, Hop.via_serve]; rfl
theorem calls_up {β : Type} {c : Call → Bool} {p : Boxed β} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onBelow c) (up p) n :=
  Law.calls_mono (calls_via (k := 1) (c' := onBelow (Z := Empty) c) (r := fun x => (call (Sum.inl x) : Prog _ (Two Call.Reply Nothing) _)) h
    fun x => ⟨by simp, fun _ => trivial⟩) (one_mul n).le
theorem calls_mapM {Q α β : Type} {R : Q → Type} {c : Q → Bool} {f : α → Prog Q R β} {k : ℕ} (h : ∀ a, Law.Calls c (f a) k) (l : List α) :
    Law.Calls c (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Law.calls_mono (calls_add (h a) fun _ => calls_add (m := 0) ih fun _ => trivial) (by rw [List.length_cons]; nlinarith)
section
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_accepts (pk m σ) : Law.Calls c (KeyOnly.accepts H 55 pk m σ) 4 :=
  calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute h ..) fun _ => calls_add (m := 0) (h _) fun _ => trivial)
    fun _ => trivial
end
theorem calls_read (c) (set : Cover) (y) : Law.Calls c (Chain.read set y) 1 := by
  unfold Chain.read; cases set y; exacts [calls_one _, trivial]
theorem calls_marked (c set pk o) : Law.Calls c (marked C set pk o) ((C.opens + 1) * 3) :=
  Law.calls_mono (calls_mapM (fun _ => Law.calls_map.2 (Shared.Gauss.Core.calls_recompute (calls_read c set) ..)) _)
    (Nat.mul_le_mul_right _ (List.length_take_le ..))
theorem calls_test (c o w) : Law.Calls c (test C E o w) ((C.opens + 1) * 7) := by
  unfold test; split_ifs
  swap; · trivial
  cases w.1.key
  · trivial
  exact Law.calls_mono (calls_add (Law.calls_mono (calls_mapM (calls_accepts (calls_read c _) _ _) _)
    (Nat.mul_le_mul_right _ (List.length_take_le ..))) fun _ => calls_add (m := 0) (calls_marked ..) fun _ => trivial) (by omega)
theorem calls_before (w x) : Law.Calls (fun _ => true) (before w x) 2 := by
  rcases x with _ | _ | ⟨_, _ | _ | _ | _ | (_ | _ | _ | _)⟩ <;> try trivial
  simp only [before]; cases w.key; exacts [trivial, Chain.calls_digest calls_one ..]
theorem calls_learn (w x r) : Law.Calls (fun _ => true) (learn w x r) 1 := by
  rcases x with _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> (try trivial) <;> cases r <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem calls_after (w mu B x r) : Law.Calls (fun _ => true) (after w mu B x r) 32 := by
  rcases x with _ | _ | ⟨_, _ | _ | _ | _ | (_ | _ | _ | _)⟩ <;> try trivial
  · cases r
    · trivial
    · simp only [after]; cases w.key; exacts [trivial, Law.calls_map.2 (Chain.calls_steer calls_one ..)]
  · rcases r with _ | _ | _ <;> trivial
theorem wrap_keeps (B : Caller) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOra B) (hs : Common.Sends Call.isOra B M) :
    (v.under id (8 * (C.opens + 8) * (M + 2))).Bounds Call.isOra (wrap C E B) ∧ Common.Sends Call.isOra (wrap C E B) (M + 2) := by
  have pr : (wrapper C E).Profile Call.isOra Call.isOra id := by
    rintro (z | _ | _) s h <;> cases h
    exact ⟨up (call (Call.ora z)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have p := Common.Hop.tools.passes _ _ _ _ _ _ _ _ (wrapper C E) _ _ id pr
  have own (c : Call → Bool) (k j w : ℕ) (a : ∀ z, (c (.ora z)).toNat ≤ k) (b : ∀ x : Call, ¬ x.isOra → (c x).toNat ≤ j)
      (l : k * 35 + j ≤ w) (l' : k * ((C.opens + 1) * 7) ≤ w) : (wrapper C E).Own Call.isOra (onBelow c) B (w * (M + 2)) := by
    refine (Common.Hop.tools.owns _ _ _ _ _ _ _ _ (wrapper C E) _ _ B M hs).1 (fun _ => True) w ⟨fun _ => trivial, fun x s o _ =>
      spends_of (calls_up (Law.calls_mono (calls_add (n := k * 2) (m := j + (k * 1 + k * 32)) (calls_via (calls_before ..) fun _ => ?_) fun _ =>
        calls_add (Hop.calls_call x (b x o)) fun _ => calls_add (calls_via (calls_learn ..) fun _ => ?_) fun _ =>
          calls_add (m := 0) (calls_via (calls_after ..) fun _ => ?_) fun _ => trivial)
        (by omega))) (leaves_true _), fun o s _ => calls_up (Law.calls_map.2 (Law.calls_mono
          (calls_via (k := k) (calls_test C E (fun _ => true) ..) fun _ => ?_) l'))⟩
    all_goals exact Hop.calls_call _ (by simpa using a _)
  rw [← wrapper_run]
  exact ⟨p.1 ⟨start⟩ B v _ (own _ 1 0 _ (fun _ => le_rfl) (fun x h => by simp [Bool.eq_false_iff.2 h]) (by omega) (by omega)) hv,
    by simpa using p.2.1 B _ (own _ 0 1 1 (fun _ => le_rfl) (fun x _ => Bool.toNat_le _) le_rfl (by omega))⟩
theorem wraps : Wraps := ⟨fun C => wrap C fun B => Off B.released, fun C => wrap C fun _ => Twins, fun C B =>
  ⟨enters (one C) rfl B, leaves_fresh C B, leaves_twice C B, wrap_keeps C _ B⟩⟩
end MoulinMajority.Strong
