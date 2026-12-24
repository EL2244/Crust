import Moulin.IdealSigner.Strong.Witness.Statement
import Moulin.IdealSigner.Released.Witness.Proof
import Moulin.IdealSigner.Proof.Strong.Digests
import Moulin.Proof.Rates
/-! # One run: what holds at its end, and a path through it -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Witness
open Common Classical Function
open Moulin.Witness (key challenge)
open IdealSigner.Witness (asking lazy_mem get_set key_mem still still_nonce noise noise_E form_small accepts_at)
open Released.Witness (hush hush_E rejects_at)
open Common.Hop (chance_on fixed_bind fixed_pure)
open Shared.Gauss
open Shared.Gauss.Four (ends_bind ends_then ends_pure ends_map)
open Released (picked fixed_mu' fixed_pick)
attribute [local irreducible] ranked offsetBy

abbrev Tab := (z : Oracle) → z.Answer
abbrev Tab.hash (g : Tab) (x : Bytes) : Out := g (.hash x)
theorem at_H (g : Tab) (x) : fixed g (H x) = .pure (g.hash x) := rfl
theorem ends_at {α : Type} {g : Tab} {p : Reads α} {a} (h : fixed g p = .pure a) : Four.Ends g p (· = a) := fun b hb => by
  rwa [h, PMF.mem_support_pure_iff] at hb
attribute [local irreducible] pick digest picked in
theorem at_commit (g : Tab) (s) {σ : State} {pk t no j x E r a e z p} (hk : σ.key = some (pk, t))
    (ha : σ.attempt no j = some ⟨x, E, r, a, e, z, .made⟩) (hl : σ.log = []) (hp : picked g.hash pk.A (rounded (pk.A.app z.1 + z.2) 0 0)
      (fun j => g.hash (hashPoint pk.A (muAt g.hash pk []) (rounded (pk.A.app z.1 + z.2) 0 0) j)) = p) :
    fixed g (answer caps s (.commit no j [] 0 0) σ) = .pure (some (pk.A.app z.1 + z.2),
      { σ.setAttempt no j ⟨x, E, r, a, e, z, .opened p⟩ with log := [([], muAt g.hash pk [])] }) := by
  simp only [answer, hk, ha, hl, if_pos (show ([] : List (Bytes × Bytes)).length < caps.attempts by norm_num [caps]), fixed_bind,
    fixed_mu' (at_H g), fixed_pick (at_H g), PMF.pure_bind, fixed_pure, hp]
def Loud : Call → Bool | .commit .. => true | .release .. => true | _ => false
section
variable {β α : Type} (note : β → State → (x : Call) → x.Reply → β)
def hostBy (x : Call) (σ : Pair × State × β) : Reads (x.Reply × Pair × State × β) :=
  (fun y => (y.1, σ.1, y.2, note σ.2.2 y.2 x y.1)) <$> answer caps σ.1 x σ.2.1
def Quiet : Prop := ∀ b σ x r, Loud x = false → note b σ x r = b
variable {note} (hq : Quiet note) {g : Tab}
theorem serve_ask (x k) (σ : Pair × State × β) : (Prog.ask x k : Prog Call Call.Reply α).serve (hostBy note) σ =
    answer caps σ.1 x σ.2.1 >>= fun y => (k y.1).serve (hostBy note) (σ.1, y.2, note σ.2.2 y.2 x y.1) := by
  change hostBy note x σ >>= (fun y => (k y.1).serve (hostBy note) y.2) = _
  rw [hostBy, bind_map_left]
include hq in
theorem serve_quiet {x} (h : Loud x = false) (k) (σ : Pair × State × β) : (Prog.ask x k : Prog Call Call.Reply α).serve (hostBy note) σ =
    answer caps σ.1 x σ.2.1 >>= fun y => (k y.1).serve (hostBy note) (σ.1, y.2, σ.2.2) := by
  simp only [serve_ask, hq _ _ _ _ h]
include hq in
theorem serve_asking {γ : Type} (p : Reads γ) (f : γ → Prog Call Call.Reply α) (σ) :
    (asking p >>= f).serve (hostBy note) σ = p >>= fun a => (f a).serve (hostBy note) σ := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact (serve_quiet hq (x := .oracle z) rfl ..).trans (congrArg (Prog.ask z) (funext ih))

/-- What holds once the release is answered. -/
structure Done (g : Tab) (k : Size) (s : Pair) (v : View) (σ : State) (r : Option (Vec 5 Fq)) (p : Pick) (τ : Attempt) : Prop where
  pk : v.pk = .of (v.pk.rho, v.pk.A) v.t
  t : size s.1 ≤ 4 ∧ size s.2 ≤ 4 → v.t = image v.pk.A s
  key : σ.key = some (v.pk, v.t)
  mu : v.mu = muAt g.hash v.pk []
  w : v.w = rounded (v.pk.A.app τ.y.1 + τ.y.2) 0 0
  pick : v.pick = some p
  picked : picked g.hash v.pk.A v.w (fun j => g.hash (hashPoint v.pk.A v.mu v.w j)) = some p
  attempt : σ.attempt (0, k) 0 = some τ
  z : ∀ z ∈ r, z = τ.y.1 + scale p.c (modq s.1)
theorem next {x k} {σ : Pair × State × β} {E P} (h : Four.Ends g (answer caps σ.1 x σ.2.1) E)
    (n : ∀ y, E y → Four.Ends g ((k y.1).serve (hostBy note) (σ.1, y.2, note σ.2.2 y.2 x y.1)) P) :
    Four.Ends g ((Prog.ask x k : Prog Call Call.Reply α).serve (hostBy note) σ) P := by
  rw [serve_ask]; exact ends_bind h n
include hq
theorem quiet {x k} {σ : Pair × State × β} {E P} (hx : Loud x = false) (h : Four.Ends g (answer caps σ.1 x σ.2.1) E)
    (n : ∀ y, E y → Four.Ends g ((k y.1).serve (hostBy note) (σ.1, y.2, σ.2.2)) P) :
    Four.Ends g ((Prog.ask x k : Prog Call Call.Reply α).serve (hostBy note) σ) P := by
  rw [serve_quiet hq hx]; exact ends_bind h n
theorem reading {γ : Type} {p : Reads γ} {f : γ → Prog Call Call.Reply α} {σ a P} (h : fixed g p = .pure a)
    (n : Four.Ends g ((f a).serve (hostBy note) σ) P) : Four.Ends g ((asking p >>= f).serve (hostBy note) σ) P := by
  rw [serve_asking hq]
  exact ends_bind (ends_at h) fun _ e => e ▸ n
attribute [local irreducible] asking pick digest picked in
theorem run_ends (k s b) : Four.Ends g ((run k).serve (hostBy note) (s, .empty, b)) fun y => y.2.1 = s ∧ ∀ r, y.1.reply = some r →
    ∃ p τ σ w, Done g k s y.1 y.2.2.1 r p τ ∧ σ.log.head? = some ([], y.1.mu) ∧
      entry σ (.commit (0, k) 0 [] 0 0) = some ⟨[], y.1.mu, p.ct⟩ ∧
      y.2.2.2 = note (note b σ (.commit (0, k) 0 [] 0 0) (some w)) y.2.2.1 (.release (0, k) 0) (some r) := by
  refine quiet hq (σ := (s, .empty, b)) (E := fun y => y.2 = ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩) rfl
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact ends_then fun _ => ends_pure rfl) ?_
  rintro ⟨_, _⟩ ⟨⟩
  refine quiet hq (E := fun y => ∃ sd, y = (some sd, ⟨[(0, ⟨0, some sd, false⟩)], false, none, [], []⟩)) rfl
    (ends_then fun sd => ends_pure ⟨sd, rfl⟩) ?_
  rintro _ ⟨sd, rfl⟩
  let A := g (.expandA sd.rho)
  refine quiet hq (E := fun y => ∃ κ, y = (some (testBits s, maskedImage A s κ),
    ⟨[(0, ⟨0, some sd, false⟩)], true, if Moulin.Kept (testBits s) (maskedImage A s κ) then
      some (.of (sd.rho, A) (reduceQ (maskedImage A s κ)), reduceQ (maskedImage A s κ)) else none, [], []⟩)) rfl
    (ends_bind (P := (· = A)) (ends_pure (g := g) rfl) fun _ e => e ▸ ends_then fun κ => ends_pure ⟨κ, rfl⟩) ?_
  rintro _ ⟨κ, rfl⟩
  by_cases kept : Moulin.Kept (testBits s) (maskedImage A s κ)
  swap
  · rw [if_neg kept]
    let σ : State := ⟨[(0, ⟨0, some sd, false⟩)], true, none, [], []⟩
    refine quiet hq (E := (· = (none, σ))) rfl (by rw [answer, if_neg fun h => nomatch h.1]; exact ends_pure rfl) ?_
    rintro _ rfl
    refine next (E := (· = (none, σ))) (ends_pure rfl) ?_
    rintro _ rfl
    refine quiet hq (E := (· = (A, σ))) rfl (ends_pure (g := g) rfl) ?_
    rintro _ rfl
    refine reading hq (fixed_mu' (at_H g) ..) (reading hq (fixed_pick (at_H g) ..) ?_)
    refine quiet hq (E := (· = (none, σ))) rfl (ends_pure rfl) ?_
    rintro _ rfl
    refine next (E := (· = (none, σ))) (ends_pure rfl) ?_
    rintro _ rfl
    exact ends_pure ⟨rfl, nofun⟩
  rw [if_pos kept]
  let t := reduceQ (maskedImage A s κ)
  let pk := PK.of (sd.rho, A) t
  let σ (τ : Fin 4 → Attempt) : State := ⟨[(0, ⟨0, some sd, false⟩)], true, some (pk, t), [((0, k), τ)], []⟩
  refine quiet hq (E := fun y => ∃ τ x E r a e z, τ 0 = ⟨x, E, r, a, e, z, .made⟩ ∧ y.2 = σ τ) rfl (by
    rw [answer, if_pos ⟨rfl, rfl, by norm_num [caps]⟩]
    exact ends_then fun _ => ends_then fun _ => ends_pure ⟨_, _, _, _, _, _, _, rfl, rfl⟩) ?_
  rintro ⟨_, _⟩ ⟨τ, x, E, r, a, e, z, hτ, ⟨⟩⟩
  have g0 : (σ τ).attempt (0, k) 0 = some ⟨x, E, r, a, e, z, .made⟩ := by simp [σ, State.attempt, hτ]
  let w := A.app z.1 + z.2
  let mu := muAt g.hash pk []
  obtain ⟨p, hp⟩ : ∃ p, picked g.hash A (rounded w 0 0) (fun j => g.hash (hashPoint A mu (rounded w 0 0) j)) = p := ⟨_, rfl⟩
  let σ₁ : State := { (σ τ).setAttempt (0, k) 0 ⟨x, E, r, a, e, z, .opened p⟩ with log := [([], mu)] }
  have g1 : σ₁.attempt (0, k) 0 = some ⟨x, E, r, a, e, z, .opened p⟩ := get_set g0 _
  refine next (ends_at (at_commit g s (σ := σ τ) rfl g0 rfl hp)) ?_
  rintro _ rfl
  refine quiet hq (E := (· = (A, σ₁))) rfl (ends_pure (g := g) rfl) ?_
  rintro _ rfl
  refine reading hq (fixed_mu' (at_H g) ..) (reading hq ((fixed_pick (at_H g) ..).trans (congrArg _ hp)) ?_)
  let c := p.elim 0 Pick.c
  let v : Fp := linearForm c (cross k.row x s) (gram k.row s) + E + r
  let σ₂ := σ₁.setAttempt (0, k) 0 ⟨x, E, r, a, e, z, .tested p c v⟩
  have g2 : σ₂.attempt (0, k) 0 = some ⟨x, E, r, a, e, z, .tested p c v⟩ := get_set g1 _
  refine quiet hq (E := (· = (some v, σ₂))) rfl (by change Four.Ends g (answer caps s _ σ₁) _; rw [answer, g1]; exact ends_pure rfl) ?_
  rintro _ rfl
  rcases p with _ | p
  · refine next (E := (· = (none, σ₂))) (by change Four.Ends g (answer caps s _ σ₂) _; rw [answer, g2]; exact ends_pure rfl) ?_
    rintro _ rfl
    exact ends_pure ⟨rfl, nofun⟩
  refine next (E := (· = (some (if Accepts k.row v r then some (z.1 + scale p.c (modq s.1)) else none),
    σ₂.setAttempt (0, k) 0 ⟨x, E, r, a, e, z, .spent⟩)))
    (by change Four.Ends g (answer caps s _ σ₂) _; rw [answer, g2]; exact ends_pure (if_pos rfl)) ?_
  rintro _ rfl
  refine ends_pure ⟨rfl, ?_⟩
  rintro _ ⟨⟩
  refine ⟨p, ⟨x, E, r, a, e, z, .spent⟩, σ₁, w, ⟨rfl, fun hs => Released.Wrap.reduce_masked hs kept.2, rfl, rfl, rfl, rfl, hp,
    get_set g2 _, fun y hy => ?_⟩, rfl, Wrap.entry_opened g0 .., rfl⟩
  exact (Option.some.inj (Option.ite_none_right_eq_some.1 hy).2).symm
end

/-! ## The two books -/
abbrev strong (B : Book) (σ : State) (x : Call) (r : x.Reply) : Book := B.note (entry σ x) x r
theorem strong_quiet : Quiet strong := fun _ _ x _ h => by cases x <;> first | rfl | cases h
abbrev late (B : Released.Book) (σ : State) (x : Call) (r : x.Reply) : Released.Book := B.note σ.log.head? x r
theorem late_quiet : Quiet late := fun _ _ x _ h => by cases x <;> first | rfl | cases h
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem zero_by {β α : Type} {note : β → State → (x : Call) → x.Reply → β} {b : β} {last : α → Pair × State × β → Reads Bool}
    {A : Unit → Prog Call Call.Reply α} (h : ∀ g, ∀ s ∈ Stock.key.support,
      Four.Ends g ((A ()).serve (hostBy note) (s, .empty, b) >>= fun r => last r.1 r.2) (· = false)) :
    (Game.on Oracle.law ((fun s => ((), s, State.empty, b)) <$> sample Stock.key) (hostBy note) last).chance A = 0 := by
  rw [chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  intro c
  obtain ⟨s, hs, c⟩ := (PMF.mem_support_bind_iff ..).1 c
  exact Bool.noConfusion (h g s hs true c)
/-- A caller never wins if it does not win by handing in nothing, nor by what it computes after the verdict `b`. -/
theorem never {last k b f} (idle : ∀ g sig σ, Four.Ends g (last (⟨none, []⟩, sig) σ) (· = false))
    (h : ∀ g v (σ : Final) r p τ, σ.1 ∈ Stock.key.support → Done g k σ.1 v σ.2.1 r p τ → v.reply = some r →
      σ.2.2.opened ((0, k), 0) = some ⟨[], v.mu, p.ct⟩ → σ.2.2.released = (if b then [⟨[], v.mu, p.ct⟩] else []) → r.isSome = b →
      ∀ o ∈ (fixed g (f v)).support, Four.Ends g (last (⟨some (o.1, o.2.1), []⟩, o.2.2) σ) (· = false)) :
    (judged last).chance (caller k b f) = 0 := by
  refine zero_by (note := strong) fun g s hs => ?_
  rw [caller, Proof.Up.serve_bind, LawfulMonad.bind_assoc]
  refine ends_bind (run_ends strong_quiet k s _) ?_
  rintro ⟨v, s, σ, B⟩ ⟨rfl, d⟩
  dsimp only at d
  rw [serve_asking strong_quiet, LawfulMonad.bind_assoc]
  refine ends_bind (P := (· ∈ (fixed g (f v)).support)) (fun _ h => h) fun o ho => ?_
  change Four.Ends g (last (⟨if v.reply.map Option.isSome = some b then some (o.1, o.2.1) else none, []⟩, o.2.2) (s, σ, B)) _
  split_ifs with c
  swap; · exact idle _ _ _
  obtain ⟨r, hr, c⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨p, τ, σ₁, w, D, -, e, eB⟩ := d r hr
  refine h g v (s, σ, B) r p τ hs D hr ?_ ?_ c o ho <;> subst eB c <;> cases r <;>
    simp [strong, Book.note, Book.empty, e]
/-- A caller that hands in a signature on the released message wins no game with late approval. -/
theorem never_late {k f} (new) (h : ∀ g v, ∀ o ∈ (fixed g (f v)).support, o.1 = []) :
    (Released.game caps new).chance (fun i => Prod.fst <$> caller k true f i) = 0 := by
  refine zero_by (note := late) fun g s _ => ?_
  rw [caller, _root_.map_bind, Proof.Up.serve_bind, LawfulMonad.bind_assoc]
  refine ends_bind (run_ends late_quiet k s _) ?_
  rintro ⟨v, s, σ, B⟩ ⟨rfl, d⟩
  dsimp only at d
  rw [_root_.map_bind, serve_asking late_quiet, LawfulMonad.bind_assoc]
  refine ends_bind (P := (· ∈ (fixed g (f v)).support)) (fun _ h => h) fun o ho => ?_
  change Four.Ends g (IdealSigner.wins H new ⟨if v.reply.map Option.isSome = some true then some (o.1, o.2.1) else none, []⟩
    { σ with log := B.released }) _
  refine fun b hb => ends_at (fixed_wins (at_H g) ..) b hb ▸ decide_eq_false ?_
  rintro ⟨x, hx, ⟨y, hy, -, fresh⟩ | ⟨_, e, -⟩⟩
  swap; · cases e
  obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 hy |>.imp_right Option.some.inj
  obtain ⟨r, hr, c⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨p, τ, σ₁, w, D, e, -, eB⟩ := d r hr
  obtain rfl : (v.pk, v.t) = x := Option.some.inj (D.key.symm.trans hx)
  have : ([], v.mu) ∈ B.released := by
    subst eB; cases r
    · cases c
    · simp [late, Released.Book.note, Released.Book.empty, e]
  rw [h g v o ho, ← D.mu] at fresh
  cases new <;> exact fresh (List.mem_map_of_mem this)

/-! ## A path on which the nonce and the dither are 0 -/
section
variable {g : Tab} {β γ : Type}
theorem bind_at {p : Reads β} {f : β → Reads γ} (a : β) {b}
    (h : a ∈ (fixed g p).support) (h' : b ∈ (fixed g (f a)).support) : b ∈ (fixed g (p >>= f)).support := by
  rw [fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem draw_at {q : PMF β} {f : β → Reads γ} (a : β) {b}
    (h : a ∈ q.support) (h' : b ∈ (fixed g (f a)).support) : b ∈ (fixed g (sample q >>= f)).support := (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem pure_at (a : β) : a ∈ (fixed g (pure a : Reads β)).support := (PMF.mem_support_pure_iff ..).2 rfl
theorem sure_at {p : Reads β} {a} (h : fixed g p = .pure a) : a ∈ (fixed g p).support := h ▸ (PMF.mem_support_pure_iff ..).2 rfl
end
theorem pos_of (g : Tab) {last A} (h : true ∈ (fixed g ((A ()).serve (hostBy strong) (key, .empty, .empty) >>= fun r => last r.1 r.2)).support) :
    0 < (judged last).chance A := by
  rw [judged, chance_on]
  exact ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (lazy_mem _ g (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _
    (fun _ _ h => by cases h) (draw_at key key_mem h))) (PMF.apply_ne_top _ _)
theorem rounded_alone (w : Vec 6 Fq) : rounded w 0 0 = phase w := by
  simpa [rounded] using Correct.unpacks Unit (fun _ => phase w) (by simp)
theorem phase_zero : phase 0 = 0 := funext fun _ => by simp [phase, q]
theorem make_zero (k E r) : (Attempt.make k 0 E r 0 0).y = 0 := by
  have (Λ : ℕ) : lift Λ 0 0 = 0 := by rw [lift, mul_zero, ZMod.val_zero]; norm_num [roundDiv]
  exact Prod.ext (funext fun _ => by simp [Attempt.make, liftVec, modP, this]) (funext fun _ => by simp [Attempt.make, liftVec, modP, this])
variable (g : Tab)
def mask : QuotientMask := fun _ => 2561
abbrev Tab.A : Mat := g (.expandA (LateSeed.rho 0))
abbrev Tab.t : Vec 6 Fq := reduceQ (maskedImage g.A key mask)
abbrev Tab.pk : PK := .of (LateSeed.rho 0, g.A) g.t
abbrev Tab.mu : Bytes := muAt g.hash g.pk []
abbrev Tab.view (b : Bool) (p : Pick) : View := ⟨g.pk, g.t, g.mu, 0, some p, some (if b then some (scale p.c (modq key.1)) else none)⟩
attribute [local irreducible] asking pick digest picked challenge in
theorem run_reaches (k b p) (hp : picked g.hash g.A 0 (fun j => g.hash (hashPoint g.A g.mu 0 j)) = some p) (hc : p.c = challenge.1) :
    ∃ σ B τ, (g.view b p, key, σ, B) ∈ (fixed g ((run k).serve (hostBy strong) (key, .empty, .empty))).support ∧
      σ.attempt (0, k) 0 = some τ ∧ τ.y = 0 := by
  have kept : Moulin.Kept (testBits key) (maskedImage g.A key mask) :=
    Rates.kept_of key_mem Moulin.Witness.key_passes fun _ => by simp only [mask]; decide
  obtain ⟨lo, hi⟩ := form_small k
  obtain ⟨m, hm⟩ := (wide (5 * 256)).support_nonempty
  let u := if b then noise else hush
  let τ (j : Fin 4) := Attempt.make k (still.nonce j) u.E 0 0 0
  have hτ : τ 0 = ⟨0, u.E, 0, 0, (τ 0).e, 0, .made⟩ := by
    rw [← make_zero k u.E 0]; simp only [τ, still_nonce]; rfl
  let σ : State := ⟨[(0, ⟨0, some 0, false⟩)], true, some (g.pk, g.t), [((0, k), τ)], []⟩
  have g0 : σ.attempt (0, k) 0 = some ⟨0, u.E, 0, 0, (τ 0).e, 0, .made⟩ := by rw [← hτ]; simp [σ, State.attempt]
  let w := g.pk.A.app (0 : Vec 5 Fq × Vec 6 Fq).1 + (0 : Vec 5 Fq × Vec 6 Fq).2
  have w0 : rounded w 0 0 = 0 := by simp only [w, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, rounded_alone, phase_zero]
  have hp' : picked g.hash g.pk.A (rounded w 0 0) (fun j => g.hash (hashPoint g.pk.A g.mu (rounded w 0 0) j)) = some p := by
    rw [w0]; exact hp
  let σ₁ : State := { σ.setAttempt (0, k) 0 ⟨0, u.E, 0, 0, (τ 0).e, 0, .opened (some p)⟩ with log := [([], g.mu)] }
  have g1 : σ₁.attempt (0, k) 0 = some ⟨0, u.E, 0, 0, (τ 0).e, 0, .opened (some p)⟩ := get_set g0 _
  let v : Fp := linearForm p.c (cross k.row 0 key) (gram k.row key) + u.E + (0 : Fp)
  have hv : Accepts k.row v 0 ↔ b := by
    simp only [v, u, hc]
    generalize linearForm challenge.1 (cross k.row 0 key) (gram k.row key) = L at lo hi
    cases b
    · simpa [hush_E] using rejects_at k lo hi
    · obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = L + (2 ^ 41 + 2 ^ 39 : ℕ) := ⟨(L + (2 ^ 41 + 2 ^ 39 : ℕ)).toNat, by omega⟩
      have := accepts_at k (y := y) (by omega) (by omega)
      rw [← Int.cast_natCast y, hy, Int.cast_add, Int.cast_natCast] at this
      simpa only [if_true, noise_E, add_zero, iff_true] using this
  let σ₂ := σ₁.setAttempt (0, k) 0 ⟨0, u.E, 0, 0, (τ 0).e, 0, .tested (some p) p.c v⟩
  have g2 : σ₂.attempt (0, k) 0 = some ⟨0, u.E, 0, 0, (τ 0).e, 0, .tested (some p) p.c v⟩ := get_set g1 _
  let σ₃ := σ₂.setAttempt (0, k) 0 ⟨0, u.E, 0, 0, (τ 0).e, 0, .spent⟩
  refine ⟨σ₃, strong (strong .empty σ₁ (.commit (0, k) 0 [] 0 0) (some w)) σ₃ (.release (0, k) 0) (g.view b p).reply,
    _, ?_, get_set g2 _, rfl⟩
  have step {x} {f : x.Reply → Prog Call Call.Reply View} {σ B y} (r : x.Reply × State) (h : r ∈ (fixed g (answer caps key x σ)).support)
      (h' : y ∈ (fixed g ((f r.1).serve (hostBy strong) (key, r.2, strong B r.2 x r.1))).support) :
      y ∈ (fixed g ((Prog.ask x f).serve (hostBy strong) (key, σ, B))).support := by rw [serve_ask]; exact bind_at r h h'
  refine step (_, ⟨[(0, ⟨0, none, false⟩)], false, none, [], []⟩)
    (by rw [answer, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩]; exact draw_at m hm (pure_at _)) ?_
  refine step (_, ⟨[(0, ⟨0, some 0, false⟩)], false, none, [], []⟩) (draw_at 0 (PMF.mem_support_uniformOfFintype _) (pure_at _)) ?_
  refine step (some (testBits key, maskedImage g.A key mask), { σ with blocks := [] })
    (draw_at mask (PMF.mem_support_uniformOfFintype _) (by simp only [if_pos kept]; exact pure_at _)) ?_
  refine step (_, σ) (by
    rw [answer, if_pos ⟨rfl, rfl, by norm_num [caps]⟩]
    exact draw_at (still, fun _ => (u, 0)) (PMF.mem_support_uniformOfFintype _)
      (draw_at 0 (Proof.Chain.mem_each fun _ => dither_eq k ▸ Proof.Chain.zero_dither _) (pure_at _))) ?_
  refine step (some w, σ₁) (sure_at (at_commit g key (σ := σ) (pk := g.pk) (t := g.t) rfl g0 rfl hp')) ?_
  refine step (g.A, σ₁) (pure_at (g := g) _) ?_
  change _ ∈ (fixed g ((asking (digest H g.pk []) >>= _).serve _ _)).support
  rw [serve_asking strong_quiet]
  refine bind_at g.mu (sure_at (fixed_mu' (at_H g) ..)) ?_
  rw [serve_asking strong_quiet]
  refine bind_at (some p) (sure_at ((fixed_pick (at_H g) ..).trans (congrArg _ hp'))) ?_
  refine step (some v, σ₂) (by rw [answer, g1]; exact pure_at _) ?_
  refine step (some (if b then some (scale p.c (modq key.1)) else none), σ₃) (by
    rw [answer, g2]; dsimp only; rw [if_pos rfl, Prod.fst_zero, zero_add, if_congr hv rfl rfl]
    exact pure_at _) ?_
  exact (PMF.mem_support_pure_iff ..).2 (Prod.ext (congrArg (View.mk g.pk g.t g.mu · _ _) w0.symm) rfl)
/-- A caller can win if what it computes on this path can win. -/
theorem reaches {last : Output × Sig → Final → Reads Bool} {k b f} (p) (hp : picked g.hash g.A 0 (fun j => g.hash (hashPoint g.A g.mu 0 j)) = some p)
    (hc : p.c = challenge.1) (h : ∀ σ B τ, Done g k key (g.view b p) σ (g.view b p).reply.join p τ → τ.y = 0 →
      B.released = (if b then [⟨[], g.mu, p.ct⟩] else []) →
      ∃ o ∈ (fixed g (f (g.view b p))).support, true ∈ (fixed g (last (⟨some (o.1, o.2.1), []⟩, o.2.2) (key, σ, B))).support) :
    true ∈ (fixed g ((caller k b f ()).serve (hostBy strong) (key, .empty, .empty) >>= fun r => last r.1 r.2)).support := by
  obtain ⟨σ, B, τ, mem, ha, hy⟩ := run_reaches g k b p hp hc
  obtain ⟨p', τ', σ₁, w, D, -, e, eB⟩ := (run_ends strong_quiet k key _ _ mem).2 _ rfl
  obtain rfl : p = p' := Option.some.inj D.pick
  obtain rfl : τ = τ' := Option.some.inj (ha.symm.trans D.attempt)
  obtain ⟨o, ho, win⟩ := h σ B τ D hy (by
    dsimp only at e eB
    subst eB; cases b <;> simp [strong, Book.note, Book.empty, e])
  rw [caller, Proof.Up.serve_bind, LawfulMonad.bind_assoc]
  refine bind_at _ mem ?_
  rw [serve_asking strong_quiet, LawfulMonad.bind_assoc]
  refine bind_at o ho ?_
  change true ∈ (fixed g (last (⟨if (g.view b p).reply.map Option.isSome = some b then some (o.1, o.2.1) else none, []⟩, o.2.2) _)).support
  rwa [if_pos (by cases b <;> rfl)]
end Moulin.IdealSigner.Strong.Witness
