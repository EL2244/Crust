import Seed.Witness.EpochRealControl
/-! # The game with the view named late can be played, and it needs true leaves and a closed row

The adversary runs an honest session, the phase and a batch to a final root of keys, and only then names a view. The
world that is shown to meet the premises has one keyed view, where the factor of the late name is 1. -/
noncomputable section
namespace Seed.Witness.EpochLate
open Classical Finset Seed.Keys Seed.Witness.Session Seed.Witness.EpochReal Seed.EpochReal Seed.EpochReal.World
open Seed.KeysSim
open Common hiding keeps
open Seed.Epoch.Frame (Only Runs.of_ask Runs.of_ret)
open Seed.Session.Frame (Safe Book)
section General
variable {Q Q' α β St St' T : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Prop}
/-- The program makes calls in o alone, and then hands a value on or gives false. -/
inductive First (o : Q → Prop) : ((β → Prog Q R Bool) → Prog Q R Bool) → Prop
  | hand (b : β) : First o fun k => k b
  | stop : First o fun _ => .ret false
  | ask (x : Q) (P : R x → (β → Prog Q R Bool) → Prog Q R Bool) : o x → (∀ r, First o (P r)) →
      First o fun k => .ask x fun r => P r k
/-- It runs alike under two hosts that agree on o, and keeps what these calls keep. -/
theorem First.move {h : (x : Q) → St → R x × St} {h' : (x : Q) → St' → R x × St'} (φ : St → St') (f : St → T)
    (a : ∀ x s, o x → h' x (φ s) = ((h x s).1, φ (h x s).2) ∧ f (h x s).2 = f s)
    {P : (β → Prog Q R Bool) → Prog Q R Bool} (hP : First o P) {s b t}
    (run : ∀ k r, Runs h (k b) t r → Runs h (P k) s r) :
    f t = f s ∧ ∀ k r, Runs h' (k b) (φ t) r → Runs h' (P k) (φ s) r := by
  induction hP generalizing s with
  | hand c =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Runs.of_ret (run (fun x => .ret (decide (x = b))) _ (Runs.ret ..)))
    obtain rfl : c = b := by simpa using e.symm
    exact ⟨rfl, fun _ _ => id⟩
  | stop => cases Runs.of_ret (run (fun _ => .ret true) _ (Runs.ret ..))
  | ask x P hx _ ih =>
    obtain ⟨e1, e2⟩ := ih (h x s).1 fun k r c => Runs.of_ask (run k r c)
    exact ⟨e1.trans (a x s hx).2, fun k r c => Runs.ask (by rw [(a x s hx).1]; exact e2 k r c)⟩
theorem runs_via {H : (y : Q') → St → R' y × St} {g : (x : Q) → Prog Q' R' (R x)} {o' : Q' → Prop}
    (a : ∀ x, Only o' (g x)) {p : Prog Q R α} {s r} (b : Runs (fun x => ends H (g x)) p s r) :
    Runs H (p.via g) s r := by
  have e : ∀ s, lawWith (fun y t => .pure (H y t)) (p.via g) s =
      lawWith (fun x t => .pure (ends H (g x) t)) p s := by
    clear b
    induction p with
    | ret => exact fun _ => rfl
    | draw q k ih => intro s; simp only [Prog.via, lawWith, ih]
    | ask x k ih =>
      intro s
      refine (Tree.lawWith_bind _ (g x) _ s).trans ?_
      rw [show lawWith _ (g x) s = _ from runs_ends (a x) s, PMF.pure_bind, ih, lawWith, PMF.pure_bind]
  exact (e s).trans b
theorem only_mono {o' : Q → Prop} {p : Prog Q R α} (a : Only o p) (b : ∀ x, o x → o' x) : Only o' p := by
  induction p with
  | ret => trivial
  | draw => exact a
  | ask x k ih => exact ⟨b x a.1, fun r => ih r (a.2 r)⟩
end General

variable {w : Seed.EpochReal.World} {leaf : w.Root → w.R → Option Timelock.Ek} {u v : w.R} {ψ : w.Pr → w.Ss}
  {d : w.SeedDraws} {e : w.KeysDraws} {σ : w.State} {β : Type} {r : w.Run} {n : Bool}
variable (u) in
/-- Calls are passed on to the late game, and the view u is named just before the challenge. -/
def named : (x : w.Call) → Prog w.Late Late.Reply x.Reply
  | .seal (.challenge l M₀ M₁) => .ask (.name u) fun _ => call (Late.play (.seal (.challenge l M₀ M₁)))
  | x => call (Late.play x)
variable (leaf u ψ d e) in
/-- The late game as one host for these calls. -/
abbrev late (x : w.Call) := ends (EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront) (named u x)
def unnamed (s : (Option w.Run × Bool) × w.State) : ((Option w.Run × Bool) × Option (Option w.R)) × w.State :=
  ((s.1, none), s.2)
variable (leaf) in
/-- The chance of an event on the output, the name, the draws and the last state of the late game. -/
def latePlay (𝒜 : w.LateAdversary) (E : Bool → Option (Option w.R) → w.KeysDraws → w.State → Prop) : ℝ :=
  chance (lateHost leaf) ([], {}) (𝒜.serve lateFront ((none, false), none)) fun o y σ => E o.1 o.2.2 y.2 σ
theorem late_sure {𝒜 : w.Adversary} {E} (h : ∀ ψ d e, ∃ o,
    Runs (late leaf u ψ d e) 𝒜 (unnamed ((none, false), [], {})) o ∧ E o.1 o.2.1.2 e o.2.2) :
    latePlay leaf (𝒜.via (named u)) E = 1 := by
  have f := fun x s => only_front (w := w) (o := fun _ => True) (fun _ _ => trivial) x (fun _ _ => trivial) s
  have a : ∀ (x : w.Late) s, Only (fun _ => True) (lateFront x s) := fun x s => by
    unfold lateFront
    split
    all_goals
      repeat' first
        | exact f _ _ | exact only_follow (fun _ _ => trivial) _ | exact only_call trivial | exact only_pure _
        | refine only_gather fun _ => ?_ | refine only_map _ ?_ | refine only_bind ?_ fun _ => ?_ | split
  have b : ∀ x : w.Call, Only (fun _ => True) (named u x) := fun x => by
    unfold named
    split
    exacts [⟨trivial, fun _ => only_call trivial⟩, only_call trivial]
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  obtain ⟨o, c, g⟩ := h y.1.1 y.1.2 y.2
  exact ⟨_, runs_serve a (runs_via b c), iff_true_intro g⟩

/-! ## Calls on which the two games agree -/
def Inside : w.Inner → Prop | .begin .. | .seal _ => False | _ => True
theorem same_host {p : w.Back β} (hp : Only Inside p) (σ) :
    ends (lateHost leaf ((ψ, d), e)) p σ = ends (inside true (phaseKeys ψ) ψ d e) p σ := by
  induction p generalizing σ with
  | ret => rfl
  | draw => exact hp.elim
  | ask x k ih =>
    have : lateHost leaf ((ψ, d), e) x σ = inside true (phaseKeys ψ) ψ d e x σ := by
      cases x <;> first | rfl | exact hp.1.elim
    simp only [ends, this]
    exact ih _ (hp.2 _) _
theorem inside_standing : Only Inside (standing r) := only_gather fun _ => only_map _ (only_call trivial)
theorem inside_follow : Only Inside (follow r) :=
  only_bind inside_standing fun _ => only_forM fun _ => only_map _ (only_call trivial)
theorem agrees {x : w.Call} {s} (h1 : named u x = call (Late.play x))
    (h2 : lateFront (.play x) (s.1, none) = (fun a => (a.1, a.2, none)) <$> front x s.1)
    (h3 : Only Inside (front x s.1)) : late leaf u ψ d e x (unnamed s) =
      ((whole true (phaseKeys ψ) ψ d e x s).1, unnamed (whole true (phaseKeys ψ) ψ d e x s).2) := by
  simp only [late, h1, ends_call, EpochReal.joined, unnamed, h2, ends_map, same_host h3]
theorem seed_agrees {x : w.SeedCall} (hx : ¬ Apart x) (s) : late leaf u ψ d e (.seed x) (unnamed s) =
    ((whole true (phaseKeys ψ) ψ d e (.seed x) s).1, unnamed (whole true (phaseKeys ψ) ψ d e (.seed x) s).2) := by
  refine agrees rfl (if_neg hx) ?_
  simp only [front]
  split
  · trivial
  refine only_bind (only_call trivial) fun _ => only_bind ?_ fun _ => trivial
  cases s.1.1
  exacts [trivial, inside_follow]
/-- The calls that rounds and roots make. They leave the session's state alone. -/
def Quiet : w.Inner → Prop
  | .seed (.signed (.verifyKey _)) | .seed (.signed (.sign ..)) | .seed (.signed (.vouch ..)) | .keys _
  | .sign .. => True
  | _ => False
theorem quiet_keeps {p : w.Back β} (hp : Only Quiet p) (σ) :
    st (phaseKeys ψ) d (ends (inside true (phaseKeys ψ) ψ d e) p σ).2 = st (phaseKeys ψ) d σ := by
  induction p generalizing σ with
  | ret => rfl
  | draw => exact hp.elim
  | ask x k ih =>
    refine (ih _ (hp.2 _) _).trans ?_
    have := hp.1
    unfold Quiet at this
    split at this <;> try first | rfl | exact this.elim
    rename_i y
    cases y <;> try rfl
    simp only [inside, World.host]
    split <;> rfl
theorem quiet_front {x : w.Call} (hx : x matches .round .. | .fix ..) (s) : Only Quiet (front x s) := by
  obtain ⟨_ | r, n⟩ := s <;> cases x <;> cases hx <;> simp only [front, listed] <;> try trivial
  · refine only_bind (only_gather fun _ => ?_) fun _ => only_bind (only_call trivial) fun o =>
      only_bind ?_ fun _ => trivial
    · split <;> first | trivial | exact only_map _ (only_call trivial)
    rcases Option.join (Option.join o) with _ | y
    · trivial
    simp only [Option.map_some, Option.getD_some, signPost]
    split <;> first | exact only_call trivial | exact only_map _ (only_call trivial) | trivial
  · refine only_bind (only_gather fun _ => only_call trivial) fun _ =>
      only_bind (only_gather fun _ => only_call trivial) fun _ => ?_
    split
    exacts [only_bind (only_map _ (only_call trivial)) fun _ => trivial, trivial]
theorem phase_agrees (x : w.Call) (s) (hx : x matches .round .. | .fix ..) : late leaf u ψ d e x (unnamed s) =
    ((whole true (phaseKeys ψ) ψ d e x s).1, unnamed (whole true (phaseKeys ψ) ψ d e x s).2) ∧
      st (phaseKeys ψ) d (whole true (phaseKeys ψ) ψ d e x s).2.2 = st (phaseKeys ψ) d s.2 := by
  refine ⟨agrees ?_ ?_ (only_mono (quiet_front hx _) fun y hy => ?_), quiet_keeps (quiet_front hx _) _⟩
  · cases x <;> first | rfl | cases hx
  · cases x <;> first | rfl | cases hx
  · cases y <;> trivial

/-! ## The start with no name, the name and the challenge -/
theorem late_start (h0 : σ.2 = {}) (h1 : parties r = w.keys.keys.base.committee) (h2 : w.p.f r.1 = w.f)
    (hm : w.mine r.1) (h3 : w.f < #{j ∈ parties r | (keeps (phaseKeys ψ) d σ r j).isSome})
    (h : Lists d (st (phaseKeys ψ) d σ).book r ∅ ∅ ∅) : ∃ (σ' : w.State) (θ : Left w.R),
      late leaf u ψ d e (.start r v) (unnamed ((none, n), σ)) = (true, unnamed ((some r, n), σ')) ∧
      st (phaseKeys ψ) d σ' = st (phaseKeys ψ) d σ ∧ σ'.2 = ⟨some (θ, v), .start θ.1, none⟩ ∧
      θ.1 = parties r \ Seed.Session.dom (p := w.p) r.1 r.2 ∧
      ∀ j ∈ parties r, ∀ y ∈ keeps (phaseKeys ψ) d σ r j, j ∈ θ.2.2 ∧ θ.2.1 j = tails y := by
  obtain ⟨a, b, c⟩ := standing_ends (seeds := true) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e) (r := r) σ
  generalize e1 : ends (inside true (phaseKeys ψ) ψ d e) (standing r) σ = o₁ at a b c
  let θ := left r (phaseKeys ψ) d o₁.2.1
  let σ₂ : w.State := (o₁.2.1, ⟨some (θ, v), .start θ.1, none⟩)
  have b2 : st (phaseKeys ψ) d σ₂ = st (phaseKeys ψ) d σ := b
  obtain ⟨b5, c5⟩ := follow_ends (seeds := true) (ψ := ψ) (e := e) (σ := σ₂) rfl (b2 ▸ h)
  refine ⟨(ends (inside true (phaseKeys ψ) ψ d e) (follow r) σ₂).2, θ, ?_, b5.trans b2, by simpa [acts] using c5, rfl,
    fun j hj y hy => ?_⟩
  · have n3 : ¬ #{j ∈ parties r | (o₁.1 j).2.2.2} ≤ w.f := by
      rw [filter_congr fun j hj => by rw [a j hj]]
      exact not_le.2 h3
    have e4 : ∀ a, ends (lateHost leaf ((ψ, d), e)) (ask (.begin r v a)) o₁.2 = ((), σ₂) := fun a => by
      simp only [ask, ends_call, lateHost, leafHost, World.host, KeysOpen.serve, c, h0, if_true]
      rfl
    simp only [late, named, ends_call, EpochReal.joined, unnamed, lateFront]
    rw [if_neg (by simp [h1, h2, hm]), ends_bind, same_host inside_standing, e1, if_neg n3, ends_bind, e4, ends_bind,
      same_host inside_follow]
    rfl
  · have : Seed.Session.Real.kept (dr d) (st (phaseKeys ψ) d o₁.2) r j = some y := by
      rw [← Option.mem_def.1 hy, keeps, b]
    exact ⟨mem_filter.2 ⟨hj, Option.isSome_iff_exists.2 ⟨y, this⟩⟩,
      congrArg (fun x : Option _ => (x.map tails).getD _) this⟩
variable {θ : Left w.R} {t : w.Root} {a : Phase.KeyV w.R → Zp} {l : w.Lb} {M₀ M₁ : Timelock.Word}
theorem name_taken (fin : Final v θ t a σ) (h4 : (st (phaseKeys ψ) d σ).record r ≠ none)
    (h5 : (r, w.row u) ∈ ((st (phaseKeys ψ) d σ).book.step Safe (.testTail r (w.row u))).tailTests) :
    let o := sealTo e.2 (some (Phase.valsOf a u)) (leaf t u) none (.challenge l M₀ M₁)
    ∃ xs, late leaf u ψ d e (.seal (.challenge l M₀ M₁)) (unnamed ((some r, n), σ)) =
      (o.1, ((some r, n), some (some u)), xs, ⟨some (θ, u), σ.2.keys, o.2⟩) := by
  obtain ⟨a2, -, -⟩ := game_call (seeds := true) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    (x := .testTail r (w.row u)) id σ
  have n4 : ¬ Option.join (ends (lateHost leaf ((ψ, d), e)) (ask (.seed (onGame (.testTail r (w.row u))))) σ).1 =
      none := by
    rw [same_host (p := ask (.seed _)) (only_call trivial), a2]
    exact fun x => test_none.1 x ⟨h4, h5⟩
  have nm : EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.name u) (((some r, n), none), σ) =
      (true, ((some r, n), some (some u)), onGame (.testTail r (w.row u)) :: σ.1, ⟨some (θ, u), σ.2.keys, none⟩) := by
    simp only [EpochReal.joined, lateFront]
    rw [ends_bind, if_neg n4, ends_bind]
    simp only [ask, ends_call, ends_pure, lateHost, leafHost, World.host, fin.1, fin.2.1]
  change ∃ xs, EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.play (.seal (.challenge l M₀ M₁)))
    (EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.name u) (((some r, n), none), σ)).2 = _
  rw [nm]
  simp [EpochReal.joined, lateFront, ask, ends_call, ends_map, lateHost, leafHost, fin.2.2.1, fin.2.2.2]
theorem name_refused (h5 : (r, w.row u) ∉ ((st (phaseKeys ψ) d σ).book.step Safe (.testTail r (w.row u))).tailTests) :
    let o := late leaf u ψ d e (.seal (.challenge l M₀ M₁)) (unnamed ((some r, n), σ))
    o.1 = none ∧ o.2.1.2 = some none := by
  obtain ⟨a2, -, -⟩ := game_call (seeds := true) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    (x := .testTail r (w.row u)) id σ
  have n4 : Option.join (ends (lateHost leaf ((ψ, d), e)) (ask (.seed (onGame (.testTail r (w.row u))))) σ).1 =
      none := by
    rw [same_host (p := ask (.seed _)) (only_call trivial), a2]
    exact test_none.2 fun x => h5 x.2
  have nm : EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.name u) (((some r, n), none), σ) =
      (false, ((some r, n), some none), onGame (.testTail r (w.row u)) :: σ.1, σ.2) := by
    simp only [EpochReal.joined, lateFront]
    rw [ends_bind, if_pos n4]
    rfl
  intro o
  have : o = EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.play (.seal (.challenge l M₀ M₁)))
    (EpochReal.joined (lateHost leaf ((ψ, d), e)) lateFront (.name u) (((some r, n), none), σ)).2 := rfl
  rw [this, nm]
  exact ⟨rfl, rfl⟩

/-! ## Whole plays -/
variable {proc : Zp → w.Pr} {s : w.S} {N B : ℕ} {ε η : ℝ} {j : Zp} {s₀ : w.Sg} {c₀ : w.Rn}
theorem first_opening : First (· matches .seed (.signed (.round ..))) (opening proc s s₀ c₀) := by
  have a : ∀ x L b (k : _ → Prog (Session.Real.KCall w.seed w.Dg) (Session.Real.KCall.Reply w.Y) w.Run),
      (∀ y, Only (· matches .game (.round ..)) (k y)) →
        Only (· matches .game (.round ..)) (Dig.sweep roundK proc x L b k) := fun x L => by
    induction L with
    | nil => exact fun b k h => h b
    | cons j L ih => exact fun b k h => ⟨rfl, fun _ => ih _ k h⟩
  have b : Only (· matches .game (.round ..)) (kemSession proc s) := by
    unfold kemSession Dig.session Dig.closing Dig.stage
    repeat' first | trivial | refine a _ _ _ _ fun _ => ?_ | split_ifs
  have c : Only (fun x : Session.Real.SCall w.seed w.Dg _ w.Rn w.Sg => x matches .round ..) ((kemSession proc s).serve
      (Session.relay w.Y w.Ss (w.S × Zp × w.Root ⊕ w.O) proc s₀ c₀) []) :=
    only_serve (fun x t hx => by
      rcases x with x | _ | _ | _ | _ <;> try cases hx
      cases x <;> cases hx
      exact ⟨rfl, fun _ => trivial⟩) b _
  unfold EpochReal.opening
  generalize (kemSession proc s).serve (Session.relay w.Y w.Ss _ proc s₀ c₀) [] = q at c
  induction q with
  | ret o => exact .hand o.1
  | draw => exact c.elim
  | ask x k ih =>
    refine .ask (.seed (.signed x)) (fun r c => Option.elim r (.ret false) fun r => viaSeed (k r) fun o => c o.1) ?_
      fun r => ?_
    · cases x <;> first | rfl | cases c.1
    cases r
    exacts [.stop, ih _ (c.2 _)]
theorem first_rooted (A : Finset Zp) :
    First (· matches .round .. | .fix ..) fun k : Unit → w.Adversary => rooted j s₀ c₀ A (k ()) := by
  have a : ∀ x g L Bd Sn (P : _ → _ → (Unit → w.Adversary) → w.Adversary),
      (∀ B S, First (· matches .round .. | .fix ..) (P B S)) →
        First (· matches .round .. | .fix ..) fun k => stage s₀ c₀ x g L Bd Sn fun B S => P B S k := fun x g L => by
    induction L with
    | nil => exact fun _ _ _ h => h ..
    | cons i L ih => exact fun _ _ P h => .ask _ _ rfl fun _ => ih _ _ P h
  have b : ∀ ts Bd Sn (P : _ → _ → (Unit → w.Adversary) → w.Adversary),
      (∀ B S, First (· matches .round .. | .fix ..) (P B S)) →
        First (· matches .round .. | .fix ..) fun k => chain s₀ c₀ A ts Bd Sn fun B S => P B S k := fun ts => by
    induction ts with
    | nil => exact fun _ _ _ h => h ..
    | cons t ts ih => exact fun _ _ P h => a _ _ _ _ _ _ fun _ _ => ih _ _ P h
  refine b _ _ _ _ fun B S => ?_
  split
  exacts [.ask _ (fun _ k => k ()) rfl fun _ => .hand (), .stop]
variable (proc s j s₀ c₀ v) in
/-- The session, the start with the view v, which names nothing, a batch, its root, and then k. -/
def upToRoot (k : w.Run → w.Adversary) : w.Adversary :=
  opening proc s s₀ c₀ fun r => .ask (.start r v) fun _ => rooted j s₀ c₀ (w.p.committee s) (k r)
variable (h : Able proc s N B ε η) (hm : Phase.Moves w.kem (w.keys.game (∅, 0, w.p.committee s)))
  (hj : j ∈ w.p.committee s)
  (ok : ∀ a m c, w.core.verify (w.core.keygen a).1 m (w.core.sign (w.core.keygen a).2 m c))
include h hm hj ok
theorem late_reaches : ∃ σ θ n t a, Final v θ t a σ ∧ (st (phaseKeys ψ) d σ).book = {} ∧
    (st (phaseKeys ψ) d σ).record (runAt d proc s) ≠ none ∧ ∀ k o,
      Runs (late leaf u ψ d e) (k (runAt d proc s)) (unnamed ((some (runAt d proc s), n), σ)) o →
        Runs (late leaf u ψ d e) (upToRoot v proc s j s₀ c₀ k) (unnamed ((none, false), [], {})) o := by
  obtain ⟨σ, tl, h0, hb, rc, lo, kp, run⟩ := opening_runs (seeds := true) (pk := phaseKeys ψ) (ψ := ψ) (d := d)
    (e := e) s₀ c₀ h
  have x : (fr d).exposedIn ∅ (runAt d proc s) = ∅ := exposed_at h (empty_subset _) fun _ _ => by simp
  obtain ⟨σ₁, θ, a1, a2, a3, a4, a5⟩ := late_start (leaf := leaf) (u := u) (v := v) (ψ := ψ) (e := e) (n := false)
    (r := runAt d proc s) h0 h.same.1 h.same.2 h.mine (by
      rw [filter_true_of_mem fun j hj => by obtain ⟨y, a, -⟩ := kp j hj; rw [Option.mem_def.1 a]; rfl]
      have := (h.seed.quorum s).1
      have := h.team.many
      have := h.same.2
      change _ < #(w.p.committee s)
      omega) (by rw [hb]; exact ⟨x, by simp, by simp⟩)
  rw [all_listed h] at a4
  obtain ⟨σ₂, n, t, a, fin, go⟩ := reaches (seeds := true) (ψ := ψ) (e := e) (s₀ := s₀) (c₀ := c₀) h hm hj ok
    (a4 ▸ a3) a4 lo fun j hj => by obtain ⟨y, b1, b2⟩ := kp j hj; exact b2 ▸ a5 j hj y b1
  obtain ⟨b1, b2⟩ := (first_rooted _).move (h' := late leaf u ψ d e) unnamed (fun s => st (phaseKeys ψ) d s.2)
    phase_agrees (b := ()) fun k => go (k ())
  obtain ⟨-, b3⟩ := first_opening.move (h' := late leaf u ψ d e) unnamed (fun _ => ()) (fun x s hx => by
    rcases x with (x | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> try cases hx
    cases x <;> cases hx
    exact ⟨seed_agrees id s, rfl⟩) run
  have b4 : st (phaseKeys ψ) d σ₂ = st (phaseKeys ψ) d σ := b1.trans a2
  exact ⟨σ₂, θ, n, t, a, fin, b4 ▸ hb, b4 ▸ rc, fun k o c => b3 _ _ (Runs.ask (by rw [a1]; exact b2 (fun _ => _) _ c))⟩
omit hm hj ok in
theorem closed (hb : (st (phaseKeys ψ) d σ).book = {}) : (runAt d proc s, w.row u) ∈
    ((st (phaseKeys ψ) d σ).book.step Safe (.testTail (runAt d proc s) (w.row u))).tailTests := by
  have x : (fr d).exposedIn ∅ (runAt d proc s) = ∅ := exposed_at h (empty_subset _) fun _ _ => by simp
  rw [hb, Book.step, if_pos]
  · simp [Book.move]
  · simp [Book.move]
    exact ⟨by simp [x], by have := (h.seed.quorum s).1; simp [x]; omega⟩
/-- In any world whose signatures verify and whose KEM never fails, a root of keys becomes final with no view named, the
name u is then taken, and the challenge is answered exactly if the root has a leaf for u or the values give a key. -/
theorem late_run (l : w.Lb) : latePlay leaf ((upToRoot v proc s j s₀ c₀ fun _ =>
    .ask (.seal (.challenge l 0 0)) fun y => .ret y.isSome).via (named u))
      (fun b x _ σ => x = some (some u) ∧ ∃ t a, σ.2.keys.fixed = [(t, true)] ∧ σ.2.keys.secret = some (some a) ∧
        (b = true ↔ (leaf t u).isSome ∨ (secret (Phase.valsOf a u).1).isSome)) = 1 := late_sure fun ψ d e => by
  obtain ⟨σ, θ, n, t, a, fin, hb, rc, go⟩ := late_reaches (leaf := leaf) (u := u) (v := v) (ψ := ψ) (d := d) (e := e)
    (s₀ := s₀) (c₀ := c₀) h hm hj ok
  obtain ⟨xs, c⟩ := name_taken (leaf := leaf) (e := e) (n := n) (l := l) (M₀ := 0) (M₁ := 0) fin rc (closed h hb)
  refine ⟨_, go _ _ (Runs.ask (by rw [c]; exact Runs.ret ..)), rfl, t, a, fin.2.2.1, fin.2.2.2, ?_⟩
  cases leaf t u <;> simp [sealTo, sealAt, Timelock.answer]
/-- Control: if each leaf of u is a key whose ciphertexts show their shared key to D, the adversary guesses the bit. -/
theorem needs_true_leaf {ek D} (hl : ∀ t, leaf t u = some ek)
    (hD : ∀ x, D (w.keys.kem.encaps ek x).2 = (w.keys.kem.encaps ek x).1) (l : w.Lb) :
    lateWin leaf ((upToRoot v proc s j s₀ c₀ fun _ => unmask D l).via (named u)) = 1 := by
  refine late_sure (E := fun b _ e _ => b = e.2.2.1) fun ψ d e => ?_
  obtain ⟨σ, θ, n, t, a, fin, hb, rc, go⟩ := late_reaches (leaf := leaf) (u := u) (v := v) (ψ := ψ) (d := d) (e := e)
    (s₀ := s₀) (c₀ := c₀) h hm hj ok
  obtain ⟨xs, c⟩ := name_taken (leaf := leaf) (e := e) (n := n) (l := l) (M₀ := 0) (M₁ := 1) fin rc (closed h hb)
  rw [hl] at c
  simp only [sealTo, if_true] at c
  refine ⟨_, go _ _ (Runs.ask (by rw [c]; exact Runs.ask (Runs.ret ..))), ?_⟩
  simp only [late, named, ends_call, EpochReal.joined, lateFront, front, ends_map, ask, lateHost, leafHost, sealTo,
    sealAt, Timelock.answer, Timelock.sealMsg]
  cases e.2.2.1 <;> simp [hD]
/-- If the tail of u's row is shown after the root is final, the name and the challenge are refused. -/
theorem shown_refused (l : w.Lb) : latePlay leaf ((upToRoot v proc s j s₀ c₀ fun r =>
    .ask (.seed (onGame (.tail r (w.row u)))) fun _ => .ask (.seal (.challenge l 0 0)) fun y => .ret y.isSome).via
      (named u)) (fun b x _ _ => b = false ∧ x = some none) = 1 := late_sure fun ψ d e => by
  obtain ⟨σ, θ, n, t, a, fin, hb, -, go⟩ := late_reaches (leaf := leaf) (u := u) (v := v) (ψ := ψ) (d := d) (e := e)
    (s₀ := s₀) (c₀ := c₀) h hm hj ok
  have x : (fr d).exposedIn ∅ (runAt d proc s) = ∅ := exposed_at h (empty_subset _) fun _ _ => by simp
  obtain ⟨-, b2, b3⟩ := game_call (seeds := true) (pk := phaseKeys ψ) (ψ := ψ) (d := d) (e := e)
    (x := .tail (runAt d proc s) (w.row u)) id σ
  generalize e1 : ends (inside true (phaseKeys ψ) ψ d e) (ask (.seed (onGame (.tail (runAt d proc s) (w.row u))))) σ =
    o₁ at b2 b3
  obtain ⟨b4, -⟩ := follow_ends (seeds := true) (ψ := ψ) (e := e) (σ := o₁.2) (b2 ▸ fin.1) (b3 ▸
    Lists.alike (X := ∅) (Y := ∅) (Z := ∅) (alike_step _ _).1 (by rw [hb]; exact ⟨x, by simp, by simp⟩))
  have c : (whole true (phaseKeys ψ) ψ d e (.seed (onGame (.tail (runAt d proc s) (w.row u))))
      ((some (runAt d proc s), n), σ)).2 = ((some (runAt d proc s), n),
        (ends (inside true (phaseKeys ψ) ψ d e) (follow (runAt d proc s)) o₁.2).2) := by
    simp only [whole, EpochReal.joined, front]
    rw [if_neg (show ¬ Barred (onGame (.tail _ _)) from id), ends_bind, e1, ends_bind]
    rfl
  obtain ⟨g1, g2⟩ := name_refused (leaf := leaf) (u := u) (e := e) (n := n) (l := l) (M₀ := 0) (M₁ := 0)
    (r := runAt d proc s) (σ := (ends (inside true (phaseKeys ψ) ψ d e) (follow (runAt d proc s)) o₁.2).2) (by
      rw [b4, b3]
      simp [Seed.Session.Real.step, Seed.Session.Real.Call.to, hb, Book.step, Book.move])
  exact ⟨_, go _ _ (Runs.ask (by rw [seed_agrees id, c]; exact Runs.ask (Runs.ret ..))),
    congrArg Option.isSome g1, g2⟩

omit h hm hj ok
variable {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb] (G G')
attribute [local irreducible] latePlay upToRoot
/-- The world of four parties whose root is the list of leaves meets the premises of the late claims, with one keyed
view, and the late game is played in it. Anyone can sign in this world. -/
theorem leafy_late (l : Lb) : ((leafy m Lb G G').Ok 4 4 5 1 (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36)
    (1 / Fintype.card Key) ∧ Leaves (w := leafy m Lb G G') fun t u => t u) ∧
    latePlay (w := leafy m Lb G G') (fun t u => t u) ((upToRoot () procOf () 1 none () fun _ =>
      .ask (.seal (.challenge l 0 0)) fun y => .ret y.isSome).via (named ()))
      (fun b x _ σ => x = some (some ()) ∧ ∃ t a, σ.2.keys.fixed = [(t, true)] ∧ σ.2.keys.secret = some (some a) ∧
        (b = true ↔ (t ()).isSome ∨ (secret (Phase.valsOf a ()).1).isSome)) = 1 :=
  have a := small_able m Lb (fun _ => choice inferInstance) (fun _ => choice inferInstance) True
  have b := small_moves m
  ⟨⟨(leafy_fits m Lb G G').1, (leafy_fits m Lb G G').2.2⟩, late_run (w := leafy m Lb G G')
    ⟨a.seed, a.finds, a.team, a.one, a.code, a.kem, fun _ _ _ _ _ => rfl, a.same, trivial⟩
    ⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7⟩ one_in (fun _ _ _ _ => rfl) l⟩
end Seed.Witness.EpochLate
