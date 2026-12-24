import Rime.Counted.Proof.Signing.Host
import Rime.Counted.Proof.Sums.Share
open Cost Rime.Masked
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {x : Caps} {θ : Ghost x} {φ : Fees}

abbrev Picked (x : Caps) := Stage x × Session x.ρ x.W × (Fin x.ρ.K → Option Pick)
abbrev picked (a : Val) (j : ℕ) : _root_.Cost.Rep (Picked x) := both (stage a j) (both Counted.content (table (maybe pick)))
def filed (l : List (Share.Entry x.ρ x.W)) (n : ℕ) (ct : Dig) (i : Fin x.ρ.n) (z : Fin x.ρ.K → Option (Vec 5 Fq × Vec 5 Fq)) : List (Share.Entry x.ρ x.W) :=
  l.set n ⟨(l.getD n (fresh ct)).ct, (l.getD n (fresh ct)).pads, fun k => update ((l.getD n (fresh ct)).sent k) i ((z k).getD 0)⟩
theorem filed_made (x : Caps) : Made 1500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E j (y : _ × _ × _ × _ × _) w,
    both (entries j) (both cnt (both (sized 514) (both (sized 4) (table (maybe (both five' five')))))) y w →
    Ev E w (filed (x := x) y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (entries j) c (140900 * x.ρ.K + 5000) := by
  apply Exists.intro; refine ⟨fun E j y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have : Ev E w (fun k => update ((y.1.getD y.2.1 (fresh y.2.2.1)).sent k) y.2.2.2.1 ((y.2.2.2.2 k).getD 0))
      (table (table (withDefault 0 (both five' five')))) _ _ := tableK fun _ => Ev.want
    exact (Ev.into (by unfold filed; infer_instance)).le (by norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
def sentOut (y : Picked x) (n : ℕ) (z : Fin x.ρ.K → Option (Vec 5 Fq × Vec 5 Fq)) : Done x (Fin x.ρ.K → Option (Vec 5 Fq)) :=
  ((some (out fun j => (z j).map (·.1)), ⟨y.1.2.2.2.2.2.offer, none⟩, [.answer y.2.1.ssid (Share.given y.2.2 fun j => (z j).map (·.1))]),
    (dropped (α := Unit) y.1 (filed y.1.2.2.2.1.entries n y.2.1.ssid y.1.2.1 z)).2)
theorem sentOut_made (x : Caps) : Made 3000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E a j [Fact (j < 2 ^ 290)] (y : Picked x × ℕ × _) w,
    both (picked a j) (both cnt (table (maybe (both five' five')))) y w →
    Ev E w (sentOut y.1 y.2.1 y.2.2) (done 1640000 a j) c (140900 * x.ρ.K + 270000) := by
  apply Exists.intro; refine ⟨fun E a j _ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have : Ev E w (fun j => (y.2.2 j).map (·.1)) (table (maybe five')) _ _ := evTable (s := fun _ => maybe five') (h := fun _ => Ev.want)
    have := Ev.comp (v := w) (e := (y.1.1.2.2.2.1.entries, y.2.1, y.1.2.1.ssid, y.1.1.2.1, y.2.2)) inferInstance ((filed_made x).spec E j _)
    exact (Ev.into (by simp only [sentOut, dropped]; infer_instance)).le (by norm_num [wd_eq, show Nat.size 244 = 8 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
def streams (x : Caps) (p : Fin x.ρ.K → Option Pick) : U x.ρ x.W (Fin x.ρ.K → Option Out) :=
  each x.ρ.K fun j => (p j).elim (pure none) fun y => some <$> Share.fips y.ctilde
theorem streams_made (x : Caps) : Made 200 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ θ φ p w, table (maybe pick) p w →
    _root_.Cost.Ex E δ (beneath θ φ) w (streams x p) (table (maybe (sized 2050))) c (x.ρ.K * (530 + φ.call + 386 * φ.bit) + 21) := by
  apply Exists.intro; refine ⟨fun E δ θ φ p w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    unfold streams
    apply within
    · apply eachK (n := 470 + φ.call + 386 * φ.bit); intro j
      apply within
      · apply orNone inferInstance (ret evNone); intro y
        apply next inferInstance; intro o; exact ret inferInstance
      · omega
    · ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
def sending (y : Picked x) (n : ℕ) : U x.ρ x.W (Done x (Fin x.ρ.K → Option (Vec 5 Fq))) :=
  Share.side (.s (.challenges y.2.1.ssid (Share.cts y.2.2))) >>= fun X => streams x y.2.2 >>= fun st => Share.box (.sign n y.1.2.1 (out st)) >>= fun r =>
    r.elim (pure (gone y.1)) fun r => each x.ρ.K (shareAt (y.1.2.1, y.1.2.2.1, y.2.1.S, X, y.1.2.2.2.1.entries.getD n (fresh y.2.1.ssid), r)) >>=
      fun z => pure (sentOut y n z)
abbrev sendSteps (x : Caps) (φ : Fees) : ℕ :=
  1200000 + φ.big + 525 * φ.bit + φ.req + x.ρ.K * (141430 + shareSteps' x φ + φ.call + 773 * φ.bit)
theorem sending_made (x : Caps) : Made 15000 fun c => ∀ E φ [Lends E x φ] δ θ a j [Fact (j < 2 ^ 290)] (y : Picked x × ℕ) w,
    both (picked a j) cnt y w → _root_.Cost.Ex E δ (beneath θ φ) w (sending y.1 y.2) (done 1640000 a j) c (sendSteps x φ) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ a j _ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    unfold sending
    apply within
    · apply next inferInstance; intro X
      apply next (Ex.from inferInstance ((streams_made x).spec E δ θ φ _)); intro st
      apply next inferInstance; intro r
      apply orNone (ev_snd r.ok) ((ret evGone).mono (done_le (by omega)) le_rfl); intro f
      apply next (Ex.from (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance (bothOf Ev.want
        ((ev_snd f.ok).load fun z => ev_id z.ok)))))) ((shares_made x).spec E φ δ θ (y.1.1.2.1, y.1.1.2.2.1, y.1.2.1.S, X.a,
          y.1.1.2.2.2.1.entries.getD y.2 (fresh y.1.2.1.ssid), f.a))); intro z
      exact ret (Ev.comp (e := (y.1, y.2, z.a)) inferInstance ((sentOut_made x).spec E a j (y.1, y.2, z.a)))
    · simp only [sendSteps, show Nat.size 244 = 8 by decide]; generalize shareSteps' x φ = s; ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
def opens (x : Caps) (y : Cells x × Dig × Session x.ρ x.W × (Fin x.ρ.n → Seed)) : U x.ρ x.W (Fin x.ρ.n → Dig × Masked.Wraps x.ρ) :=
  each x.ρ.n fun j => if j ∈ y.2.2.1.S.1 then reads Share.side true y.1 (.commit y.2.1 j (y.2.2.2 j)) else pure (y.2.2.1.commits j, 0)
theorem opens_made (x : Caps) : Made 1000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ θ φ y w,
    both cellTable (both (sized 514) (both Counted.content (table (sized 386)))) y w →
    _root_.Cost.Ex E δ (beneath θ φ) w (opens x y) (table (both (sized 514) wraps)) c (890000 + x.ρ.t * (2 * φ.big + 915 * φ.bit)) := by
  apply Exists.intro; refine ⟨fun E δ θ φ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have := (row_facts _ ‹Fact (x.ρ ∈ Rime.rows)›.out)
    unfold opens
    apply within
    · apply Signing.Ex.members (m' := 4100 + (2 * φ.big + 915 * φ.bit)) (r := both (sized 514) wraps) upParties fun j => inferInstance
      · intro j; exact within inferInstance (by omega)
      · intro j; exact ret Ev.want
    · rw [y.2.2.1.S.2, mul_add, show Nat.size 5 = 3 by decide]; change x.ρ.t * _ + x.ρ.t * _ + _ + _ ≤ _; omega
  · exact Sized.out.trans (by decide +kernel)
def signIn (y : Stage x) (z : Session x.ρ x.W) (sd : Fin x.ρ.n → Seed) : U x.ρ x.W (Done x (Fin x.ρ.K → Option (Vec 5 Fq))) :=
  opens x (y.2.2.2.1.cells, y.1.gid, z, sd) >>= fun o => if ∀ j, (o j).1 = z.commits j then
    Masked.picks y.1 Share.fips z (∑ j, (o j).2) >>= fun p => if ∃ j, (p j).isSome then sending (y, z, p) (y.2.2.2.1.find z.ssid) else pure (gone y)
  else pure (gone y)
def signing (y : Stage x) (u : Dig) (sd : Fin x.ρ.n → Seed) : U x.ρ x.W (Done x (Fin x.ρ.K → Option (Vec 5 Fq))) :=
  y.2.2.2.2.2.other.elim (pure (idle y)) fun o => o.2.elim (pure (idle y)) fun z => if o.1.1 = u then signIn y z sd else pure (idle y)
theorem asked_sign (y : Stage x) (u sd) : asked y (.sign u sd) = signing y u sd := by
  obtain ⟨g, i, k, s, r, o, _ | ⟨a, _ | c⟩⟩ := y <;> rfl
abbrev signSteps (x : Caps) (φ : Fees) : ℕ := 621000000 + x.ρ.t * (2 * φ.big + 915 * φ.bit) +
  picksSteps x.ρ.K (φ.call + 18) (φ.bit + 1) + sendSteps x φ
theorem signing_made (x : Caps) : Made 60000 fun c => ∀ E φ [Lends E x φ] δ θ a j [Fact (j < 2 ^ 290)] y (q : Dig × (Fin x.ρ.n → Seed)) t,
    stage a j y t → _root_.Cost.Ex E δ (beneath θ φ) (pair t (code q)) (signing (x := x) y q.1 q.2) (done 1640000 a j) c (signSteps x φ) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ a j _ y q t h => ?_, ?_⟩
  · have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    have : Has _ _ t := ⟨h⟩
    have : Has (both (sized 514) (listed (sized 386))) q (code q) := ⟨⟨rfl, Small.out q.1⟩, _, code_listed q.2, fun i => ⟨rfl, Small.out (q.2 i)⟩⟩
    have : Le 6658 (φ.β + 2 ^ 23) := ⟨by omega⟩
    unfold signing signIn
    apply within
    · apply orNone inferInstance ((ret evIdle).mono (done_le (by omega)) le_rfl); intro o
      apply orNone inferInstance ((ret evIdle).mono (done_le (by omega)) le_rfl); intro z
      apply branch
      · infer_instance
      · apply next (Ex.from (bothOf inferInstance (bothOf inferInstance (bothOf inferInstance ((Ev.want (r := listed (sized 386))).load
          fun z => ev_id z.ok)))) ((opens_made x).spec E δ θ φ (y.2.2.2.1.cells, y.1.gid, z.a, q.2))); intro r
        apply branch
        · infer_instance
        · apply next inferInstance; intro p
          apply branch
          · infer_instance
          · exact Ex.from (bothOf inferInstance (Ev.into inferInstance)) ((sending_made x).spec E φ δ θ a j ((y, z.a, p.a), y.2.2.2.1.find z.a.ssid))
          · exact (ret evGone).mono (done_le (by omega)) le_rfl
        · exact (ret evGone).mono (done_le (by omega)) le_rfl
      · exact (ret evIdle).mono (done_le (by omega)) le_rfl
    · simp only [signSteps, wd_eq, show Nat.size 5 = 3 by decide, show Nat.size 244 = 8 by decide]
      generalize picksSteps _ _ _ = s; generalize sendSteps _ _ = s'; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
