import Sylvanite.Spec.Claims.Hardening
import Sylvanite.Proof.Impl.Claims.PwCalls
import Sylvanite.Proof.Impl.Pw.PlaySim
import Sylvanite.Proof.Impl.Pw.Limit
/-! The premises of `Claim.correct` on code/pw and of `Carries` can be met: every listed call has arguments, harden.rs itself makes
the waiting sessions that its last steps assume, and the honest story starts from stores that are in use. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Witness.PremPw
open Sylvanite.Pw Impl Impl.Pw
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

def costs : stretch.Stretch := ⟨19456#u32, 2#u32, 1#u32⟩
def rate : quota.Rate := ⟨4#u64, 21600000#u64⟩
def rates : Array quota.Rate 2#usize := Array.make 2#usize [⟨10#u64, 360000#u64⟩, ⟨30#u64, 8640000#u64⟩]
def fill (n : ℕ) (b : Byte) : Buf := buf (List.replicate n b)

theorem fill_val (n b) (h : n < 2 ^ 20 := by decide) : bV (fill n b) = List.replicate n b := bV_buf (by simp; omega)
theorem fill_len (n b) (h : n < 2 ^ 20 := by decide) : (fill n b).val.length = n := (length_buf (by simp; omega)).trans (by simp)
theorem fill_small (n b) (h : n < 2 ^ 20 := by decide) : Pw.Small (fill n b).val := (fill_len n b h).trans_lt h
theorem deref_small (n b) (h : n < 2 ^ 20 := by decide) : Pw.Small (fill n b).deref.val := Pw.deref_val (fill n b) ▸ fill_small n b h

/-- A current key and an older one. -/
def web (k k' : K) : harden.Web K := ⟨fill 3 1, vecOf [⟨fill 5 2, k⟩, ⟨fill 5 3, k'⟩], costs, fill 32 4⟩
def webV (k k' : K) : Harden.Web K :=
  ⟨List.replicate 3 1, (List.replicate 5 2, k), [(List.replicate 5 3, k')], ⟨19456, 2, 1⟩, List.replicate 32 4⟩
theorem web_is (k k' : K) : WebIs (web k k') (webV k k') :=
  ⟨fill_val 3 1, by rw [web, vecOf_val (by simp)]; simp only [webV, keysV, namedV, List.map, fill_val 5 2, fill_val 5 3], rfl,
    fill_val 32 4, fill_small 32 4⟩

/-- Two open sessions, as at an enrolment in a plain suite. -/
def waiting (s s' : St) : harden.Waiting St := ⟨fill 8 5, fill 56 6, fill 44 7, ⟨fill 5 2, fill 32 8, costs, fill 120 0⟩,
  vecOf [some ⟨s, 1000#usize⟩, some ⟨s', 1000#usize⟩]⟩
theorem waiting_wf (s s' : St) : WaitingWf (waiting s s') :=
  ⟨fill_small 8 5, fill_small 56 6, fill_small 44 7, fill_small 5 2, fill_len 32 8,
    by rw [waiting, vecOf_val (by simp)]; simp [Pw.Fresh]⟩

def opened : harden.Opened := ⟨fill 32 9, fill 8 5, fill 32 8, some (fill 56 6)⟩
theorem opened_wf : OpenedWf opened := ⟨fill_len 32 9, fill_small 8 5, fill_len 32 8, by rintro _ ⟨⟩; exact fill_small 56 6⟩

/-- A cache that holds one answer. -/
def cache : Pw.Bytes → Option Pw.Bytes := fun x => if x = [1] then some [2, 3] else none
theorem cache_spec : CacheSpec mapCache cache cache := fun x => (WP.spec_ok _).2 <|
  Coins.map_buf fun y h => by
    simp only [cache, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at h
    rw [← h.2]; decide

/-- Under any host, each of the eight entry points is listed at these arguments. -/
theorem listed (k k' : K) (s s' : St) (keys : Slice (host.Named SK)) (now : U64) (t) (resp : Pw.Str) (stale) (record : Option Pw.Str) :
    let a := (fill 8 5).deref; let pw := (fill 12 10).deref
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.does (harden.serve I mapCache mapTable · keys cache rates a pw now t) v ok)) ∧
    (∀ keep ∈ [none, some (fill 32 9)], ∃ α p v ok,
      HardenCall (α := Except Err α) H p (.does (harden.enrol I · (web k k') a pw keep) v ok)) ∧
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.does (harden.rekey I · (web k k') opened) v ok)) ∧
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.does (harden.verify I · (web k k') a pw record) v ok)) ∧
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.does (harden.enrolled I · (waiting s s') (fill 32 9).deref resp) v ok)) ∧
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.does (harden.verified I · (waiting s s') stale resp) v ok)) ∧
    (∃ α p v ok, HardenCall (α := Except Err α) H p (.gives (stretch.Stretch.new 19456#u32 2#u32 1#u32) v ok)) ∧
    ∀ n c, ∃ α p v ok,
      HardenCall (α := α) H p ⟨_, fun h => do let o ← quota.spend mapTable t rates a now n c; .ok (o, h), v, ok⟩ := by
  refine ⟨⟨_, _, _, _, .serve mapTable_spec keys cache rates _ _ now t cache_spec ((deref_small 12 10).trans (by decide)) fun _ _ => trivial⟩,
    fun keep h => ⟨_, _, _, _, .enrol _ _ keep (web_is k k') (deref_small 8 5) (deref_small 12 10) ?_⟩,
    ⟨_, _, _, _, .rekey _ (web_is k k') opened_wf⟩, ⟨_, _, _, _, .verify _ _ record (web_is k k') (deref_small 8 5) (deref_small 12 10)⟩,
    ⟨_, _, _, _, .enrolled _ _ resp (waiting_wf s s') (deref_small 32 9)⟩, ⟨_, _, _, _, .verified _ stale resp (waiting_wf s s')⟩,
    ⟨_, _, _, _, .costs ..⟩, fun n c => ⟨_, _, _, _, .spend mapTable_spec t rates _ now n c (deref_small 8 5) trivial⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · nofun
  · rintro _ ⟨⟩; exact fill_len 32 9

/-! ### A host with fixed answers -/

def echo : host.Host Unit Unit Unit Unit where
  rand _ n := .ok (.Ok (fill n.val 1), ())
  hard _ _ _ _ := .ok (.Ok (fill 48 2), ())
  shape _ _ := .ok (some ⟨false, 1#usize, 1#usize, 1#usize⟩)
  blind _ _ _ _ := .ok (some (fill 1 3, ()), ())
  finalize _ _ _ := .ok (some (fill 48 4), ())
  evaluate _ _ _ _ := .ok (some (fill 1 5), ())

noncomputable def echoSpec : HostSpec (𝒪 := 𝒪) echo where
  ans q _ := (match q with
    | .block s => hashFn (domain ++ s)
    | .rand n => List.replicate n 1
    | .hard .. => List.replicate 48 2
    | .oprf (.blind ..) => some (List.replicate 1 3, ())
    | .oprf (.finalize ..) => some (List.replicate 48 4)
    | .oprf (.evaluate ..) => some (List.replicate 1 5)
    | .oprf .gen | .oprf (.validate ..) => none
    | .oprf (.corrupt _) => [], ())
  shape _ := some ⟨false, 1, 1, 1⟩
  block _ _ := rfl
  rand _ n h := (WP.spec_ok _).2 ⟨_, rfl, fill_len _ 1 (by omega), Prod.ext (fill_val _ 1 (by omega)) rfl⟩
  hard _ _ _ _ := (WP.spec_ok _).2 ⟨_, rfl, fill_small 48 2, Prod.ext (fill_val 48 2) rfl⟩
  shapes _ _ := (WP.spec_ok _).2 ⟨rfl, by rintro _ ⟨⟩; decide⟩
  blind _ _ _ _ := (WP.spec_ok _).2 ⟨Prod.ext (congrArg (fun x => some (x, ())) (fill_val 1 3)) rfl,
    by rintro _ ⟨⟩; exact fill_small 1 3⟩
  finalize _ _ _ := (WP.spec_ok _).2 ⟨Prod.ext (congrArg some (fill_val 48 4)) rfl, by rintro _ ⟨⟩; exact fill_small 48 4⟩
  evaluate _ _ _ _ := (WP.spec_ok _).2 (Prod.ext (congrArg some (fill_val 1 5)) rfl)

theorem ok_of {ρ α} {v : ρ → α} {r : Res ρ} {a} (h : resV v r = some (.ok a)) : ∃ x, r = .Ok x ∧ v x = a := by
  rcases r with x | e
  · exact ⟨x, rfl, by simpa [resV] using h⟩
  · simp [resV] at h

/-- A listed call whose party succeeds returns a value on the code. -/
theorem returns {ρ α} {p} {f : η → Result (Res ρ × η)} {v : ρ → α} {ok} (c : HardenCall H p (.does f v ok)) {h h' a}
    (e : exec H.ans p h = some (.ok a, h')) : ∃ x, f h = .ok (.Ok x, h') ∧ v x = a ∧ ok x := by
  obtain ⟨⟨r, h₁⟩, e₁, ⟨b, e₂, e₃⟩, e₄⟩ := WP.spec_imp_exists (c.runs H h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e₃))
  obtain ⟨x, rfl, e₅⟩ := ok_of e₂
  exact ⟨x, e₁, e₅, e₄ x rfl⟩

theorem echo_enrolled (a x t g c e) : ∃ y, exec (echoSpec (𝒪 := 𝒪)).ans (Harden.enrolled
    ⟨a, x, t, ⟨List.replicate 5 2, g, c, e⟩, [((), 1), ((), 1)]⟩ (List.replicate 32 1) (List.replicate 2 5)).run () = some (.ok y, ()) := by
  refine ⟨?y, ?h⟩
  case h => with_unfolding_all rfl

/-- On this host harden.rs enrols: its first step returns two sessions that meet the premise of the last step, which returns a record. -/
theorem enrols (a pw : Pw.Str) (ha : Pw.Small a.val) (hp : Pw.Small pw.val) :
    ∃ m p k, harden.enrol echo () (web () ()) a pw none = .ok (.Ok (m, p, k), ()) ∧ WaitingWf p ∧ (sessionsV p.states.val).length = 2 ∧
      ∃ r, harden.enrolled echo () p k.deref (fill 2 5).deref = .ok (.Ok r, ()) := by
  obtain ⟨⟨m, p, k⟩, e, v, w, l, -⟩ := returns (echoSpec (𝒪 := 𝒪)) (.enrol a pw none (web_is () ()) ha hp nofun) (h := ()) rfl
  obtain ⟨-, vp, vk⟩ : _ ∧ waitingV p = _ ∧ bV k = _ := by simpa only [Prod.map, Prod.mk.injEq] using v
  refine ⟨m, p, k, e, w, congrArg (·.states.length) vp, ?_⟩
  obtain ⟨r, e, -⟩ := returns (echoSpec (𝒪 := 𝒪)) (.enrolled p k.deref (fill 2 5).deref w (by simp [Pw.Small]; simp at l; omega))
    (h := ()) (h' := ()) (by rw [vp, deref_sV, deref_sV, vk, fill_val 2 5]; exact (echo_enrolled ..).choose_spec)
  exact ⟨r, e⟩

/-- The last steps behind the failure counts: a host, a ledger and a session that the code made. -/
theorem guarded (a pw : Pw.Str) (ha : Pw.Small a.val) (hp : Pw.Small pw.val) :
    ∃ (_ : HostSpec echo) (_ : LedgerSpec mapLedger) (m : Buf) (p : harden.Waiting Unit) (k : Buf),
      harden.enrol echo () (web () ()) a pw none = .ok (.Ok (m, p, k), ()) ∧ WaitingWf p ∧ Pw.Small k.deref.val := by
  obtain ⟨⟨m, p, k⟩, e, -, w, l, -⟩ := returns (echoSpec (𝒪 := 𝒪)) (.enrol a pw none (web_is () ()) ha hp nofun) (h := ()) rfl
  exact ⟨echoSpec, mapLedger_spec, m, p, k, e, w, by simp [Pw.Small]; simp at l; omega⟩

/-! ### The honest story -/

/-- Another account has a record, the ledger has lost a unit, and every name has spent one at the service. -/
def home : YardStory.Home :=
  ⟨21600000#u64, fun a => if a = [7] then some (fill 160 1) else none, fun _ => Array.make 2#usize [360000#u64, 8640000#u64]⟩

theorem home_wf : home.Wf := fun a x h => by
  simp only [home, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact h.2 ▸ fill_small 160 1

/-- All premises of `Carries`, with clocks that run and costs that change. -/
theorem carries : let t i := (400000 + 1000 * i, 5000 + 1000 * i)
    (⟨19456, 2, 1⟩ : Stretch).ok ∧ (⟨2 ^ 16, 3, 4⟩ : Stretch).ok ∧
    Start (rateV rate) (ratesV rates) t 6 (fun _ => home.view.ledger) home.view.quota 10 ∧ home.records [1] = none ∧ home.Wf ∧
    (home.records [7]).isSome ∧ home.view.ledger > (t 0).2 ∧ ∀ x, (home.view.quota x).2 > (t 0).1 := by
  refine ⟨rfl, rfl, ⟨fun _ _ h => ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_, ?_, fun _ => ?_⟩, ?_, home_wf, ?_, ?_, fun _ => ?_⟩
  · constructor <;> decide
  · constructor <;> decide
  · exact ⟨_, rfl⟩
  · exact ⟨(4000000, 95040000), by change charge _ (360000, 8640000) 10 400000 = _; decide⟩
  · simp [home]
  · simp [home]
  · decide
  · change 8640000 > _; decide

end Sylvanite.Witness.PremPw
