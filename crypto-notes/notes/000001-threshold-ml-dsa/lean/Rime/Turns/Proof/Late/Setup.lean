import Rime.Turns.Proof.Late.Moves
/-! # Rime in turns: the moves that end key generation -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {L : Place ρ → Link ρ W T} {a a' : Above ρ W T} {d d' : DS ρ W}
  {C' : PieceSet (setting ρ W)} {form : Form} {q : Bool}
theorem law_quiet {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} (t : (z : Z) → V z)
    (r : (z : Z) → Prog Q R (V z)) {p : Prog Z V α} (c : Law.Calls (fun _ => true) p 0) : lawWith h (p.via r) s = (fixed t p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => exact (bind_congr_support _ fun b hb => ih b (c b hb)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact absurd c.1 (by simp)
def DS.up (d : DS ρ W) (form : Form) (q : Bool) (L : Place ρ → Link ρ W T) (log : Log ρ W) : Dealt.State (Tq ρ W T form q) :=
  ⟨d.rho, d.A, d.ks, d.star, d.img, d.shares, d.lost, d.group, L, log⟩
/-- The moves that end key generation. -/
inductive Setup (ρ : Row) (W : World ρ.n)
  | tries | deal (img : PieceSet (setting ρ W) → Vec 6 Fq) | load (i : Fin ρ.n) (E : PieceSet (setting ρ W) → Pair) (k : Fin ρ.n → Key)
  | name (gid : Dig) (vs : Fin ρ.n → Option W.identity.VK)
abbrev Setup.call (Tn : Signer (setting ρ W)) : Setup ρ W → Dealt.Call Tn
  | tries => .tries | deal img => .deal img | load i E k => .load i E k | name gid vs => .name gid vs
abbrev Setup.Reply : Setup ρ W → Type | tries => Option (Fin 64) | deal _ => Option (Vec 6 Fq) | load .. => Bool | name .. => Unit
def Setup.cast {Tn : Signer (setting ρ W)} : (y : Setup ρ W) → y.Reply → (y.call Tn).Reply
  | tries, r | deal _, r | load .., r | name .., r => r
def Setup.back {Tn : Signer (setting ρ W)} : (y : Setup ρ W) → (y.call Tn).Reply → y.Reply
  | tries, r | deal _, r | load .., r | name .., r => r
def Setup.law (C' : PieceSet (setting ρ W)) (t : Lo ρ W) (y : Setup ρ W) (d : DS ρ W) : PMF (y.Reply × DS ρ W) :=
  (fixed t (Dealt.answer C' (y.call _) d)).map fun r => (y.back r.1, r.2)
def Setup.next (C' : PieceSet (setting ρ W)) : (y : Setup ρ W) → y.Reply → Above ρ W T → Above ρ W T
  | tries, _, s => s
  | deal img, r, s => r.elim s fun t => { s with img := some (update img C' t) }
  | load i _ k, r, s => if r then { s with keys := update s.keys i (some k) } else s
  | name gid vs, _, s => match s.img with
    | some img => if s.group = none ∧ ∀ i ∉ W.C, (s.keys i).isSome then { s with group := some ⟨gid, s.rho, s.A, img, vs⟩ } else s
    | none => s
theorem Setup.quiet (y : Setup ρ W) {Tn : Signer (setting ρ W)} (s : Dealt.State Tn) :
    Law.Calls (fun _ => true) (Dealt.answer C' (y.call Tn) s) 0 := by
  cases y with
  | tries => exact calls_ite (Law.calls_map.2 (calls_sample _)) (calls_pure _)
  | _ => trivial
def dealOut (A : Mat) (star : Option (Option (Fin 64 × Pair))) (img : Option (PieceSet (setting ρ W) → Vec 6 Fq)) : Option (Vec 6 Fq) :=
  match star, img with | some (some x), none => some (Common.image A x.2) | _, _ => none
theorem answer_deal {Tn : Signer (setting ρ W)} (s : Dealt.State Tn) (img) : Dealt.answer C' (.deal img) s =
    pure (dealOut s.A s.star s.img, (dealOut s.A s.star s.img).elim s fun y => { s with img := some (update img C' y) }) := by
  obtain ⟨_, _, _, star, im, _⟩ := s
  rcases star with _ | _ | _ <;> cases im <;> rfl
theorem answer_load (i E k) (A star img) (sh : Fin ρ.n → Option ((PieceSet (setting ρ W) → Pair) × (Fin ρ.n → Key))) :
    ∃ o : Option (Option (PieceSet (setting ρ W) → Pair)), (o.isSome → i ∉ W.C ∧ sh i = none) ∧ ∀ (Tn : Signer (setting ρ W)) rho ks lost gr links log,
      Dealt.answer C' (.load i E k) (⟨rho, A, ks, star, img, sh, lost, gr, links, log⟩ : Dealt.State Tn) = pure (match o with
        | some (some E') => (true, ⟨rho, A, ks, star, img, update sh i (some (E', k)), lost, gr, links, log⟩)
        | some none => (false, ⟨rho, A, ks, star, img, sh, true, gr, links, log⟩)
        | none => (false, ⟨rho, A, ks, star, img, sh, lost, gr, links, log⟩)) := by
  rcases star with _ | _ | x <;> rcases img with _ | img <;> try exact ⟨none, by simp, fun _ _ _ _ _ _ _ => rfl⟩
  by_cases c : Honest (G := setting ρ W) i ∧ sh i = none
  · by_cases c' : (∀ C ∈ held i, Common.image A ((if i ∈ C'.1 then E else update E C' x.2) C) = img C) ∧ ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
        (setting ρ W).check i S.1 (shareOf (if i ∈ C'.1 then E else update E C' x.2) i S)
    · exact ⟨some (some _), fun _ => c, fun _ _ _ _ _ _ _ => congrArg pure ((if_pos c).trans (if_pos c'))⟩
    · exact ⟨some none, fun _ => c, fun _ _ _ _ _ _ _ => congrArg pure ((if_pos c).trans (if_neg c'))⟩
  · exact ⟨none, by simp, fun _ _ _ _ _ _ _ => congrArg pure (if_neg c)⟩
def nameOk (gr : Option (Group (setting ρ W))) (sh : Fin ρ.n → Option ((PieceSet (setting ρ W) → Pair) × (Fin ρ.n → Key))) : Prop :=
  gr = none ∧ ∀ i ∉ W.C, (sh i).isSome
theorem answer_name {Tn : Signer (setting ρ W)} (s : Dealt.State Tn) (gid vs) : Dealt.answer C' (.name gid vs) s = pure ((),
    s.img.elim s fun img => if nameOk s.group s.shares then { s with group := some ⟨gid, s.rho, s.A, img, vs⟩ } else s) := by
  obtain ⟨_, _, _, _, im, _⟩ := s
  cases im
  · rfl
  · rename_i sh _ gr _ _ _
    refine congrArg (fun s => pure ((), s)) ?_
    by_cases c : nameOk gr sh
    · exact (if_pos (by exact c)).trans (Eq.trans (by simp) (if_pos c).symm)
    · exact (if_neg (by exact c)).trans (if_neg c).symm
theorem Setup.left (y : Setup ρ W) (tl) (log) : fixed tl (Dealt.answer C' (y.call (Tq ρ W T form q)) (d.up form q L log)) =
    (y.law C' t d).map fun r => (y.cast r.1, r.2.up form q L log) := by
  unfold Setup.law; rw [PMF.map_comp]
  cases y with
  | tries =>
    simp only [Dealt.answer, show (d.up form q L log).star = d.star from rfl]
    split_ifs
    · rw [fixed_map, fixed_map, PMF.map_comp]; rfl
    · rw [fixed_pure, fixed_pure, PMF.pure_map]; rfl
  | deal img =>
    rw [answer_deal, answer_deal, fixed_pure, fixed_pure, PMF.pure_map]
    show PMF.pure (dealOut d.A d.star d.img, (dealOut d.A d.star d.img).elim _ _) = _
    cases dealOut d.A d.star d.img <;> rfl
  | load i E k =>
    obtain ⟨rho, A, ks, star, im, sh, lost, gr, links, lg⟩ := d
    obtain ⟨o, -, e⟩ := answer_load (C' := C') i E k A star im sh
    rw [DS.up, e, e, fixed_pure, fixed_pure, PMF.pure_map]
    rcases o with _ | _ | _ <;> rfl
  | name gid vs =>
    rw [answer_name, answer_name, fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨rho, A, ks, star, im, sh, lost, gr, links, lg⟩ := d
    cases im
    · rfl
    · by_cases c : nameOk gr sh <;> simp only [DS.up, Option.elim, comp, c, if_true, if_false]
theorem Setup.right (y : Setup ρ W) {gate step} (S : Sh ρ W T) : lawWith (semR C' t ts) (relay (quorum := q) form C' gate step (y.call _) a) (d, S) =
    (y.law C' t d).map fun r => ((y.cast r.1, y.next C' r.1 a), r.2, S) := by
  unfold Setup.law; rw [PMF.map_comp]
  cases y <;> exact (lawWith_map ..).trans ((congrArg _ (run_below _)).trans (PMF.map_comp ..))
structure Kept (d d' : DS ρ W) : Prop where
  links : d'.links = d.links
  log : d'.log = d.log
  ks : d'.ks = d.ks
  seat : ∀ g i k, Seat d g i k → Seat d' g i k
  shares : ∀ i y, d.shares i = some y → d'.shares i = some y
  group : ∀ g, d.group = some g → d'.group = some g
  lost : d.lost → d'.lost
  safe : (∀ i ∉ W.C, (d.shares i).isSome) → d'.lost = d.lost
theorem Kept.refl (d : DS ρ W) : Kept d d := ⟨rfl, rfl, rfl, fun _ _ _ => id, fun _ _ => id, fun _ => id, id, fun _ => rfl⟩
theorem Setup.cases (y : Setup ρ W) {P : (y : Setup ρ W) → y.Reply → DS ρ W → Prop} (tries : ∀ r o, P .tries r { d with star := o })
    (deal : ∀ img o, P (.deal img) o (o.elim d fun y => { d with img := some (update img C' y) }))
    (load : ∀ i E k E', i ∉ W.C → d.shares i = none → P (.load i E k) true { d with shares := update d.shares i (some (E', k)) })
    (lose : ∀ i E k, i ∉ W.C → d.shares i = none → P (.load i E k) false { d with lost := true }) (skip : ∀ i E k, P (.load i E k) false d)
    (name : ∀ gid vs, P (.name gid vs) () (d.img.elim d fun img => if nameOk d.group d.shares then
      { d with group := some ⟨gid, d.rho, d.A, img, vs⟩ } else d)) : ∀ r ∈ (y.law C' t d).support, P y r.1 r.2 := by
  intro r₀ h₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀
  clear h₀
  cases y with
  | tries =>
    refine leaves_support t (P := fun r : Option (Fin 64) × DS ρ W => P .tries r.1 r.2) ?_ r hr
    exact Share.leaves_ite (fun _ => leaves_map _ fun o => tries _ (some o)) fun _ => tries none d.star
  | deal img => rw [answer_deal] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact deal _ _
  | load i E k =>
    obtain ⟨rho, A, ks, star, im, sh, lost, gr, links, lg⟩ := d
    obtain ⟨o, c, e⟩ := answer_load (C' := C') i E k A star im sh
    rw [e] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr
    rcases o with _ | _ | _
    exacts [skip .., lose _ _ _ (c rfl).1 (c rfl).2, load _ _ _ _ (c rfl).1 (c rfl).2]
  | name gid vs => rw [answer_name] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact name _ _
theorem Setup.kept (y : Setup ρ W) : ∀ r ∈ (y.law C' t d).support, Kept d r.2 := by
  refine y.cases (P := fun _ _ d' => Kept d d') (fun _ _ => { Kept.refl d with }) (fun _ o => ?_) (fun i _ k E' _ n => ?_)
    (fun i _ _ c n => ?_) (fun _ _ _ => .refl d) fun gid vs => ?_
  · cases o; exacts [.refl d, { Kept.refl d with }]
  · have e (j y) (m : d.shares j = some y) (v) : update d.shares i v j = some y := by
      rw [update_of_ne fun c => by rw [c, n] at m; cases m]; exact m
    exact ⟨rfl, rfl, rfl, fun g j k ⟨a, E, b⟩ => ⟨a, E, e j _ b _⟩, fun j y m => e j y m _, fun _ => id, id, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, fun _ _ _ => id, fun _ _ => id, fun _ => id, fun _ => rfl, fun s => by have := s i c; simp [n] at this⟩
  · cases d.img with
    | none => exact .refl d
    | some img =>
      rw [Option.elim]
      split_ifs with h
      · exact ⟨rfl, rfl, rfl, fun g i k s => (by cases h.1.symm.trans s.1), fun _ _ => id, fun g s => (by cases h.1.symm.trans s), id, fun _ => rfl⟩
      · exact .refl d
theorem Setup.still (y : Setup ρ W) (r) : (y.next C' r a).log = a.log ∧ (y.next C' r a).slots = a.slots ∧ (y.next C' r a).sent = a.sent ∧
    (y.next C' r a).waiting = a.waiting ∧ (y.next C' r a).gates = a.gates ∧ (y.next C' r a).early = a.early := by
  cases y with
  | tries => simp [Setup.next]
  | deal img => cases r <;> simp [Setup.next]
  | load i E k => cases r <;> simp [Setup.next]
  | name gid vs => simp only [Setup.next]; split; (split_ifs <;> simp); simp
theorem Base.setup (h : Base t ts L a d) (y : Setup ρ W) : ∀ r ∈ (y.law C' t d).support, Base t ts L (y.next C' r.1 a) r.2 := by
  intro r hr
  have kp := y.kept r hr
  obtain ⟨e₁, e₂, -, e₄, -⟩ := y.still (C' := C') (a := a) r.1
  suffices f : (y.next C' r.1 a).rho = r.2.rho ∧ (y.next C' r.1 a).A = r.2.A ∧ (y.next C' r.1 a).img = r.2.img ∧
      (∀ i, (y.next C' r.1 a).keys i = (r.2.shares i).map (·.2)) ∧ (y.next C' r.1 a).group = r.2.group ∧
      (∀ i, (r.2.shares i).isSome → i ∉ W.C) ∧ (r.2.group.isSome → ∀ i ∉ W.C, (r.2.shares i).isSome) by
    obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := f
    refine ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, ?_, ?_, ?_, ?_, ?_, fun x => ?_, fun w hw => ?_, ?_⟩ <;> simp only [e₁, e₂, e₄, kp.links, kp.log]
    exacts [h.offers, h.commits, h.sub, h.low, h.few, (h.slot x).mono (fun _ _ => kp.seat _ _ _) (fun _ => id) Iff.rfl,
      (h.wait w (e₄ ▸ hw)).mono (fun _ _ => kp.seat _ _ _) fun _ => id, h.once]
  have same := And.intro h.rho (And.intro h.A (And.intro h.img (And.intro h.keys (And.intro h.group (And.intro h.honest h.named)))))
  refine y.cases (P := fun y r d' => (y.next C' r a).rho = d'.rho ∧ (y.next C' r a).A = d'.A ∧ (y.next C' r a).img = d'.img ∧
      (∀ i, (y.next C' r a).keys i = (d'.shares i).map (·.2)) ∧ (y.next C' r a).group = d'.group ∧
      (∀ i, (d'.shares i).isSome → i ∉ W.C) ∧ (d'.group.isSome → ∀ i ∉ W.C, (d'.shares i).isSome))
    (fun _ _ => same) (fun _ o => ?_) (fun i _ k E' c n => ?_) (fun _ _ _ _ _ => same) (fun _ _ _ => same) (fun gid vs => ?_) r hr
  · cases o; exacts [same, ⟨h.rho, h.A, rfl, same.2.2.2⟩]
  · refine ⟨h.rho, h.A, h.img, fun j => ?_, h.group, fun j => ?_, fun n j hj => ?_⟩ <;> by_cases e : j = i
    · subst e; simp [Setup.next]
    · simp [Setup.next, e, h.keys]
    · subst e; exact fun _ => c
    · simp only [update_of_ne e]; exact h.honest j
    · subst e; simp
    · simp only [update_of_ne e]; exact h.named n j hj
  · have c : (a.group = none ∧ ∀ i ∉ W.C, (a.keys i).isSome) ↔ nameOk d.group d.shares := by
      simp only [h.group, h.keys, Option.isSome_map]; rfl
    have e' := h.img
    cases e : d.img with
    | none => rw [e] at e'; simp only [Setup.next, e', Option.elim]; exact ⟨h.rho, h.A, e.symm, same.2.2.2⟩
    | some img =>
      rw [e] at e'; simp only [Setup.next, e', c, Option.elim]
      split_ifs with z
      · exact ⟨h.rho, h.A, rfl, h.keys, by simp [h.rho, h.A], h.honest, fun _ => z.2⟩
      · exact ⟨h.rho, h.A, h.img, same.2.2.2⟩
end Rime.Turns
