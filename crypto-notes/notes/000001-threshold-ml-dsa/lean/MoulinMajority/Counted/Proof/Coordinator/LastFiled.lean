import MoulinMajority.Counted.Proof.Coordinator.LastBase
import MoulinMajority.Counted.Proof.Programs.BoxHash
open Cost Shared.Gauss MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}
variable {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}

def key4 (y : Party G × KeyInfo × Vals) : Party G × ℕ × Key × Vec 6 Fq := (y.1, y.2.1.keyNo, y.2.1.rho, y.2.1.t)
def key3 (y : Party G × KeyInfo × Vals) : Party G × Key × Vec 6 Fq := (y.1, y.2.1.rho, y.2.1.t)
def truth : _root_.Cost.Rep (Approvals.Hosts G × State G) := fun x => _root_.Cost.both asSet (_root_.Cost.both asSet asSet) (x.1.disk, x.1.committees, x.2.stored.map key4)
theorem true_iff (d : Approvals.Hosts G) (s : State G) (j of r) : OnDisk d s j of r ↔
    (j, r) ∈ d.disk ∧ (G.committee j, r.committee) ∈ d.committees ∧ (j, of, r.rho, r.t) ∈ s.stored.map key4 := by
  simp only [OnDisk, key4, List.mem_map, Prod.mk.injEq]
theorem rosters_made (G : Setup) : Made 256 fun g => ∀ E β n (d : Approvals.Hosts G) w, n < 2 ^ 300 → logs β n d w →
    Ev E w d.committees asSet g (n * (2 ^ 12 + 2 * β) + 2 ^ 7) :=
  ⟨_, fun E β n d w e h => by
    have : Has (logs β n) d w := ⟨h⟩
    have g := mapOf (E := E) (v := w) (f := id) (s := sized (β + 521)) (d := 2 ^ 10) (ev d.committees) (fun z => (ev_snd z.ok).encoded) e (by omega)
    rw [List.map_id] at g
    exact (membersOf (d := 2 ^ 11 + 2 * β) g e (by omega)).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem truth_made (G : Setup) : Made (2 ^ 11) fun g => ∀ E β n (d : Approvals.Hosts G) (s : State G) u w, n < 2 ^ 300 → logs β n d u →
    state β n s w → Ev E (pair u w) (d, s) truth g (n * (2 ^ 19 + 2 * β) + 2 ^ 10) :=
  ⟨_, fun E β n d s u w e h h' => by
    have : Has (logs β n) d u := ⟨h⟩
    have g₁ := mapOf (E := E) (v := pair u w) (f := id) (s := sized (301 + 2 ^ 16 + 1)) (d := 2 ^ 10) (ev d.disk)
      (fun z => codePair (h := ev z.a.1) (h' := (ev z.a.2 (r := filed)).as fun _ g => g.1)) e (by omega)
    rw [List.map_id] at g₁
    have g₃ := mapOf (f := key4) (s := sized (301 + (301 + (258 + 2 ^ 16 + 1) + 1) + 1)) (d := 2 ^ 10)
      ((ev_snd (E := E) (v := u) h').comp fun _ => (recs_made G).spec E β n s _ e)
      (fun z => codePair (h := ev z.a.1) (h' := codePair (h := ev z.a.2.1.keyNo) (h' := codePair (h := ev z.a.2.1.rho) (h' := ev z.a.2.1.t)))) e
      (by omega)
    have g := ev_pair (membersOf (d := 2 ^ 17 + 2 ^ 11) g₁ e (by omega)) (ev_pair ((ev d).comp fun _ => (rosters_made G).spec E β n d _ e)
      (membersOf (d := 2 ^ 17 + 2 ^ 12) g₃ e (by omega)))
    exact (g.as (e' := (d, s)) (r' := truth) fun _ => id).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem trueAt_made (k : Kit G) : Made (2 ^ 9) fun g => ∀ E β π [Lends E G k β π] b (x : Approvals.Hosts G × State G) (y : Party G × ℕ × Report) u w,
    truth x u → _root_.Cost.both cnt (_root_.Cost.both cnt (sized b)) y w → Ev E (pair u w) (OnDisk x.1 x.2 y.1 y.2.1 y.2.2) (sized 2) g (2 ^ 18 + 4 * b + π) :=
  ⟨_, fun E β π _ b x y u w h h' => by
    have : Has _ y w := ⟨h'⟩
    have f : Ev E (pair u w) (x.1.disk, x.1.committees, x.2.stored.map key4) (_root_.Cost.both asSet (_root_.Cost.both asSet asSet)) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    generalize e : (x.1.disk, x.1.committees, x.2.stored.map key4) = t at f
    have f₁ := ev t.1 (h := inferInstance) (E := E) (v := pair u w)
    have f₂ := ev t.2.1 (h := inferInstance) (E := E) (v := pair u w)
    have f₃ := ev t.2.2 (h := inferInstance) (E := E) (v := pair u w)
    subst e
    have g₁ := evMem (h := f₁) (h' := codePair (h := ev y.1) (h' := ev y.2.2))
    have g₂ := evMem (h := f₂) (h' := codePair (h := ev (G.committee y.1)) (h' := ev y.2.2.committee))
    have g₃ := evMem (h := f₃) (h' := codePair (h := ev y.1) (h' := codePair (h := ev y.2.1)
      (h' := codePair (h := ev y.2.2.rho) (h' := ev y.2.2.t))))
    exact ((g₁.andThen fun _ => g₂.andThen fun _ => g₃).test (true_iff ..).symm).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem evTrue [Lends E G k β π] {x : Approvals.Hosts G × State G} {j : Party G} {of : ℕ} {r : Report} (h : Ev E v x truth c m)
    (h' : Ev E v (j, of, r) (_root_.Cost.both cnt (_root_.Cost.both cnt (sized b))) c' m') : Ev E v (OnDisk x.1 x.2 j of r) (sized 2)
      (.comp (trueAt_made k).code (.pair c c')) (m + m' + (2 ^ 18 + 4 * b + π) + 2) :=
  use2 h h' ((trueAt_made k).spec E β π b x (j, of, r))

theorem unfiled_iff (d : Approvals.Hosts G) (s : State G) : SharesMisfiled d s ↔ ¬ ((s.stored.map (·.1)).Nodup ∧ d.disk.map (·.1) = s.stored.map (·.1) ∧
    ∀ e ∈ d.disk, (G.committee e.1, e.2.committee) ∈ d.committees ∧ (e.1, e.2.rho, e.2.t) ∈ s.stored.map key3) := by
  refine not_congr (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun e m => ?_)
  simp only [OnDisk, key3, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, p, y, q, q₁, _, q₂⟩ => ⟨p, y, q, q₁, q₂⟩, fun ⟨p, y, q, q₁, q₂⟩ => ⟨_, m, p, y, q, q₁, rfl, q₂⟩⟩
theorem unfiled_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) u w, n < 2 ^ 300 →
    logs β n d u → state β n s w → Ev E (pair u w) (SharesMisfiled d s) (sized 2) g (n * (2 ^ 20 + 4 * π) + 2 ^ 11) :=
  ⟨_, fun E β π L n d s u w e h h' => by
    have : Has (logs β n) d u := ⟨h⟩
    have := L.large
    have R := (ev_snd (E := E) (v := u) h').comp fun _ => (recs_made G).spec E β n s _ e
    have g₀ := mapOf (f := (·.1)) (s := cnt) (d := 2 ^ 10) R (fun z => ev z.a.1) e (by omega)
    have g₁ := mapOf (E := E) (v := pair u w) (f := (·.1)) (s := cnt) (d := 2 ^ 10) (ev d.disk) (fun z => ev z.a.1) e (by omega)
    have g₂ : Ev E (pair u w) (d.disk.map (·.1) = s.stored.map (·.1)) (sized 2) _ _ := have := g₀.coded; have := g₁.coded; inferInstance
    have g₃ := membersOf (d := 2 ^ 17 + 2 ^ 11) (mapOf (f := key3) (s := sized (301 + (258 + 2 ^ 16 + 1) + 1)) (d := 2 ^ 10) R
      (fun z => codePair (h := ev z.a.1) (h' := codePair (h := ev z.a.2.1.rho) (h' := ev z.a.2.1.t))) e (by omega)) e (by omega)
    have g₄ := (ev_pair (ev_pair ((ev d).comp fun _ => (rosters_made G).spec E β n d _ e) g₃) (ev d.disk)).once
      (f := fun t => ∀ e ∈ t.2, (G.committee e.1, e.2.committee) ∈ t.1.1 ∧ (e.1, e.2.rho, e.2.t) ∈ t.1.2) fun t =>
        allOf (d := 2 ^ 19 + π) (ev t.a.2) (fun z =>
          (evMem (h := ev t.a.1.1) (h' := codePair (h := ev (G.committee z.a.1)) (h' := ev z.a.2.committee))).andThen fun _ =>
            evMem (h := ev t.a.1.2) (h' := codePair (h := ev z.a.1) (h' := codePair (h := ev z.a.2.rho) (h' := ev z.a.2.t)))) e (by omega)
    have g := (nodupOf (d := 2 ^ 11) g₀ e (by omega)).andThen fun _ => g₂.andThen fun _ => g₄
    have := Nat.mul_le_mul_left n L.large.2.1
    exact (Ev.test inferInstance (unfiled_iff d s).symm).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩

def Uncertified (d : Approvals.Hosts G) (s : State G) (r : Report) (key : KeyInfo) : Prop :=
  key.rho = r.rho ∧ high key.t = high r.t ∧ ∀ e ∈ d.vouched, ¬ (e.2 = r ∧ OnDisk d s e.1 key.keyNo r)
def Untrusted (d : Approvals.Hosts G) (s : State G) (r r' : Report) (j : Party G) (key : KeyInfo) : Prop :=
  OnDisk d s j key.keyNo r ∧ ∀ j, ¬ OnDisk d s j key.keyNo r'
theorem highCode_made : Made (2 ^ 11) fun g => ∀ E b (T : Vec 6 Fq) w, sized b T w → Ev E w (high T) (sized (2 ^ 15)) g (2 ^ 25) :=
  ⟨_, fun E b T w h => by
    have := Box.loadVec (E := E) (ev_id h)
    have : Ev E w T (vec 6) _ _ := this.as fun _ p => Sub.out _ _ p
    exact ((ev (high T) (r := table _)).written.as fun _ => sized_le (by decide +kernel)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem uncertified_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) r key u w a t,
    n < 2 ^ 300 → logs β n d u → state β n s w → sized β r a → record key t →
    Ev E (pair (pair (pair u w) a) t) (Uncertified d s r key) (sized 2) g (n * (2 ^ 21 + 8 * π) + 2 ^ 27) :=
  ⟨_, fun E β π L n d s r key u w a t e h h' p q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized β) r a := ⟨p⟩; have : Has record key t := ⟨q⟩
    have := L.large
    have g₀ : Ev E (pair (pair (pair u w) a) t) (key.rho = r.rho) (sized 2) _ _ := inferInstance
    have g₁ : Ev E (pair (pair (pair u w) a) t) (high key.t = high r.t) (sized 2) _ _ :=
      have := (ev key.t).comp (highCode_made.spec E _ _) (v := pair (pair (pair u w) a) t)
      have := (ev r.t).comp (highCode_made.spec E _ _) (v := pair (pair (pair u w) a) t); inferInstance
    have g₂ := (use2 (ev d) (ev s) fun x y => (truth_made G).spec E β n d s x y e).keep (v := pair (pair (pair u w) a) t) fun x hx =>
      have : Has truth (d, s) x := ⟨hx⟩
      allOf (p := fun e => ¬ (e.2 = r ∧ OnDisk d s e.1 key.keyNo r)) (d := 2 ^ 19 + 6 * π) (ev d.vouched) (fun z =>
        evNot ((ev (z.a.2 = r)).andThen fun _ => evTrue (b := β) (x := (d, s)) (ev (d, s) (h := Var.out E))
          (ev_pair (ev z.a.1) (ev_pair (ev key.keyNo) (ev r))))) e (by omega)
    have := Nat.mul_le_mul_left n L.large.2.1
    exact (g₀.andThen fun _ => g₁.andThen fun _ => g₂).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem untrusted_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) r r' (y : Party G × KeyInfo × Vals)
    u w a a' t, n < 2 ^ 300 → logs β n d u → state β n s w → sized β r a → sized β r' a' → stored y t →
    Ev E (pair (pair (pair (pair u w) a) a') t) (Untrusted d s r r' y.1 y.2.1) (sized 2) g (n * (2 ^ 21 + 8 * π) + 2 ^ 19 + 8 * π) :=
  ⟨_, fun E β π L n d s r r' y u w a a' t e h h' p p' q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized β) r a := ⟨p⟩
    have : Has (sized β) r' a' := ⟨p'⟩; have : Has stored y t := ⟨q⟩
    have := L.large
    have g := (use2 (ev d) (ev s) fun x y => (truth_made G).spec E β n d s x y e).keep (v := pair (pair (pair (pair u w) a) a') t) fun x hx =>
      have : Has truth (d, s) x := ⟨hx⟩
      (evTrue (b := β) (x := (d, s)) (ev (d, s) (h := Var.out E)) (ev_pair (ev y.1) (ev_pair (ev y.2.1.keyNo) (ev r)))).andThen fun _ =>
      allOf (p := fun e => ¬ OnDisk d s e.1 y.2.1.keyNo r') (d := 2 ^ 19 + 6 * π) (ev d.disk) (fun z =>
        evNot (evTrue (b := β) (x := (d, s)) (ev (d, s) (h := Var.out E)) (ev_pair (ev z.a.1) (ev_pair (ev y.2.1.keyNo) (ev r'))))) e (by omega)
    have := Nat.mul_le_mul_left n L.large.2.1
    exact (g.test (and_congr_right fun _ => ⟨fun z j m => z (j, r') m.1 m, fun z _ _ => z _⟩)).le (by ring_nf; omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters
