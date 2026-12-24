import GyreHelped.Links.Proof.Follow.KeygenEcho
import GyreHelped.Links.Proof.Follow.StepProc
/-! # The place of a helper's step in key generation -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t : State p L}
  {n : ℕ} {x : Proc p L 1} {j : Fin p.M}

/-- What a helper's dealing sends, on its own table. -/
def sentOf (sl : Key.Slots L) (j : Fin p.M) (x y : Proc p L 1) (cnt : Deal.Count) : List (List Fq) :=
  if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core)
  else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)
def marks (r : Run p) : Marks p 1 :=
  { echo := .keyEcho r, sealOf := some (.sealed r), coin := (fun V t => (.inr (r, V), t)), ownSend := fun _ v => v }
def sentI (X : Ctx p L κ) (j : Fin p.M) (y : Engine.Proc p 1) (k : ℕ) (nm : Role p → ℕ → Fq) (cnt : Deal.Count) : List (List Fq) :=
  let x' := { y with dealNamed := y.dealNamed ++ [nm] }
  if k = 0 then (List.finRange p.M).map (formsSent X.sl X.ω x')
  else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) cnt (Engine.Proc.streams X.ω x' (.inr ()) k) j)
def lastOf (X : Ctx p L κ) (y : Engine.Proc p 1) : Plan 1 Fq (KeyOut p L X.sl) → List (List Fq)
  | .echo (.pass o) => if p.settingA then [] else y.toHolders X.sl X.ω o | _ => []
def extraOf {α} (j : Fin p.M) (y : Engine.Proc p 1) : Plan 1 Fq α → Log p
  | .echo (.pass _) => if p.settingA then [] else (List.finRange p.N).map fun i => (j, .toHolder y.run y.view i)
  | _ => []
def place (X : Ctx p L κ) (I : Engine.State p L) (n : ℕ) (j : Fin p.M) (x : Proc p L 1) (echo : Text p) : Place p L 1 (KeyOut p L X.sl) where
  n := .inr n
  j := j
  node := .keyNext
  echo := echo
  sent := sentOf X.sl j x
  last := lastOf X x.face.core (x.face.core.keyAt X.E X.sl X.ω x.core.view)
  c := x.face.core.keyAt X.E X.sl X.ω x.core.view
  mk' := marks x.core.run
  cv k := (x.face.core.held X.ω (.inr ()) x.core.view k).2
  sentI := sentI X j x.face.core
  mean := .key x.core.run
  d := .inr ()
  ns := x.core.nonces
  put y l := { I with keys := I.keys.set n y, said := l }
  putS y l := { I with keys := I.keys.set n y, said := l, born := if x.core.run ∈ I.born then I.born else I.born ++ [x.core.run] }
  said := I.said
  extra := extraOf j x.face.core (x.face.core.keyAt X.E X.sl X.ω x.core.view)

section Ideal
variable {I : Engine.State p L} {y : Engine.Proc p 1}
theorem proc_step (hy : I.keys[n]? = some y) (hp : y.party = .inl j) (mv) (h1 : ∀ m, mv ≠ .echo m)
    (born : ∀ m, mv = .send m → ∀ v c, y.keyAt X.E X.sl X.ω y.view = .sealed v c → y.run ∈ I.born) :
    X.proc mv (.inr n) I =
    let r := X.planned (marks y.run) j (fun k => (y.held X.ω (.inr ()) y.view k).2) (sentI X j y) (y.keyAt X.E X.sl X.ω y.view) mv y I.said
    (r.1, { I with keys := I.keys.set n r.2.1, said := r.2.2 }) := by
  obtain ⟨party, run, task, nonces, pk, dn, cn, tn, got, view, halted⟩ := y
  cases hp
  simp only [Ctx.proc, Engine.procStep, hy, via_map, eval_map]
  generalize Engine.Proc.keyAt X.E X.sl X.ω _ view = c at born
  cases mv
  case echo => exact (h1 _ rfl).elim
  case send =>
    cases c
    case sealed => simp only [born _ rfl _ _ rfl, or_true, if_true]; rfl
    all_goals rfl
  all_goals rfl
theorem proc_echo (hy : I.keys[n]? = some y) (hp : y.party = .inl j) {c} (hc : y.keyAt X.E X.sl X.ω y.view = .echo c)
    (hh : y.halted = false) : X.proc (.echo (.inr n)) (.inr n) I = (lastOf X y (.echo c),
      { I with keys := I.keys.set n y, said := (j, .keyEcho y.run y.view) :: (extraOf j y (.echo c) ++ I.said) }) := by
  obtain ⟨party, run, task, nonces, pk, dn, cn, tn, got, view, halted⟩ := y
  cases hp; cases hh
  simp only [Ctx.proc, Engine.procStep, hy, via_map, eval_map, hc]
  cases c
  case pass => simp only [lastOf, extraOf]; cases p.settingA <;> rfl
  all_goals rfl
theorem proc_send (hy : I.keys[n]? = some y) (hp : y.party = .inl j) {v c} (hc : y.keyAt X.E X.sl X.ω y.view = .sealed v c)
    (hh : y.halted = false) : X.proc (.send (.inr n)) (.inr n) I =
    let r := X.planned (marks y.run) j (fun k => (y.held X.ω (.inr ()) y.view k).2) (sentI X j y) (.sealed v c) (.send (.inr n)) y I.said
    (r.1, { I with keys := I.keys.set n r.2.1, said := r.2.2, born := if y.run ∈ I.born then I.born else I.born ++ [y.run] }) := by
  obtain ⟨party, run, task, nonces, pk, dn, cn, tn, got, view, halted⟩ := y
  cases hp; cases hh
  simp only [Ctx.proc, Engine.procStep, hy, via_map, eval_map, hc, Bool.false_eq_true, false_or]
  split <;> rfl
end Ideal

theorem set_same {α} {l : List α} {n a} (h : l[n]? = some a) : l.set n a = l := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp
theorem spot (F : Facts X) (h : Rel X w s t) (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) (wire : Wire X w')
    (le : w.c.Le w'.c) (ends : w'.b.ends = w.b.ends) (made : ∀ e ∈ w'.b.made, e ∈ w.b.made) (hI : w'.I = w.I) (k : Option Digest)
    (echo : Text p) (run : w'.c.runIn (.inr echo) = some x.core.run) (text : x.core.view.length ∈ x.made → echo = echoText x) :
    Spot X w' (place X w.I n j x echo) { x with kid := k } := by
  have tie := h.key x (List.mem_of_getElem? hx)
  have ok := keyOk F h hx
  have ix := ideal_at h hx
  have lt := (List.getElem?_eq_some_iff.1 ix).1
  have good : j ∉ p.Ch := by have := ok.honest; rw [show x.face.core.party = .inl j from hp] at this; exact this
  have hp' : x.face.core.party = .inl j := hp
  refine ⟨wire, hI ▸ h.reached, hI ▸ h.coins, hp, good, ?_, ⟨tie.streams.out, tie.streams.inn⟩, .inl ⟨tie.rid, rfl⟩, tie.made,
    fun c dg W i e => by simp only [place, Core.meaning] at e ⊢; rw [e]; rfl, fun c dg W t e => by
      simp only [place, Core.coin] at e ⊢; rw [e]; rfl, le.get _ _ tie.dg, run, fun y nm cnt e1 e2 e3 e4 => ?_, fun a => ?_,
    by rw [if_pos tie.rid]; exact ⟨_, rfl⟩, fun _ _ => rfl, fun a ⟨c, hc⟩ ht => pass_ok F h hx hp a hc fun b b1 b2 =>
      text a ▸ made _ (ht b b1 b2), fun f hf Ls _ ⟨v, c, hc⟩ b _ ht => ?_, ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun mv l h1 h2 => ?_, fun c hc hh => ?_, fun v c hc hh => ?_⟩
  · have := tie.linked; rw [hp, ← ends] at this; exact this
  · have e5 : y.face.core = { x.face.core with dealNamed := x.face.core.dealNamed ++ [mask nm] } := by
      simp only [Proc.face, e1, List.map_append, List.map_cons, List.map_nil]
    have p1 : y.core.party = .inl j := by rw [e1]; exact hp
    simp only [place, sentOf, sentI, List.length_eq_zero_iff, ← e5]
    split
    · next d =>
      rw [Drew, if_pos ⟨tie.rid, d⟩] at e4
      rw [F.formsSent y e3 (by rw [p1]; exact good) (.inl (by rw [p1]; rfl)) (by rw [e1]; simp) (by rw [e1]; exact e4.1)
        (by rw [e1]; exact e4.2)]
    · refine List.map_congr_left fun b _ => congrFun (F.sentLocal (Key.geo p.M p.h) _ _ _ _ fun b => ?_) b
      exact F.sent y (.inr ()) y.core.nonces _ j b e3 p1 good (by rw [e1]; simp)
  · exact congrArg Prod.snd (F.held x (.inr ()) x.core.nonces _ a tie.streams (by rw [hp]; rfl) ok.honest (counted_of ok.counted) le_rfl)
  · cases hf; exact sealed_ok F h hx hp hc (made _ ht)
  · rw [hI]; simp only [place]; rw [show Proc.ideal { x with kid := k } x.core.nonces = x.face.core from rfl, set_same ix]
  · have := proc_step (X := X) (I := { w.I with keys := w.I.keys.set n x.face.core, said := l }) (List.getElem?_set_self lt) hp' mv
      h1 fun m a v c e => (F.born _ h.reached).1 _ _ _ _ ((tie.said (h2 ⟨m, a⟩ v c e) j hp).2 v c e)
    simp only [List.set_set] at this
    exact this
  · rw [hI]; simp only [place] at hc ⊢; rw [hc]; exact proc_echo ix hp' hc hh
  · rw [hI]; simp only [place] at hc ⊢; rw [hc]; exact proc_send ix hp' hc hh
end GyreHelped.Links.Keygen
