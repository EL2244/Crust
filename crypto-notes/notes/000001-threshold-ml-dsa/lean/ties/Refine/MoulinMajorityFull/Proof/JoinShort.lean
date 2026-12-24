import Refine.MoulinMajorityFull.Proof.JoinShortRuns
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β D O E : Type} {X : Tables}

section
variable {run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line)}
  {kind : Aeneas.Std.core.result.Result O E → Halt → Prop} {P : Prg (β × Here G)}
  {R : Aeneas.Std.core.result.Result O E → Line → β × Here G → Prop} (hs : ShortWords P.run) (hn : NoSpent P.run)
  {c c' : Chain D} {h h' : Host} {stood : Stood O E}
include hs hn
theorem reply_fits {p : Paused G β} (hc : ChainAt X P c p) {r : Got}
    (hm : Meets X id kind (run c.duty (Line.start (c.tape ++ [.got r]) (some h))) P (Line.start (c.tape ++ [.got r]) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ [.got r]) (some h)), Risky z → ¬ Bad X z)
    (e : c.step run h (some r) = .ok (stood, c', h')) :
    (∀ m, stood = .waiting (some m) → m.length ≤ Aeneas.Std.Usize.max) ∧
      ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max := by
  obtain ⟨m, l₀, hw⟩ := hc
  refine step_fits hs hm hgood (fun l' => ?_) e
  rw [Option.map_some, Option.toList_some, replay X P.run c.tape [] (some h) m p.prog l₀ hw r]
  exact exec_goes (hn.waits hw r) h [] _ l'
theorem first_fits (ht : c.tape = [])
    (hm : Meets X id kind (run c.duty (Line.start [] (some h))) P (Line.start [] (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start [] (some h)), Risky z → ¬ Bad X z)
    (e : c.step run h none = .ok (stood, c', h')) :
    (∀ m, stood = .waiting (some m) → m.length ≤ Aeneas.Std.Usize.max) ∧
      ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max := by
  have e₀ : c.tape ++ ((none : Option Got).map Answer.got).toList = [] := by simp [ht]
  exact step_fits hs (e₀ ▸ hm) (e₀ ▸ hgood) (fun l' => e₀ ▸ exec_goes hn h [] none l') e
end

variable {K : Kem} (hG : G.Ok) (henc : ∀ key c, (K.enc key c).1.length = 1568) (d : Duty G) {t : MoulinMajority.Task G} (ht : t.Ok)
  (j : Party G) (parts : List Bytes)
include hG henc ht
theorem short_key : ShortWords (Run.prog (startRun K d (keyRest K d)) (Here.begin j t parts)) :=
  Short.start hG henc d ht j parts (Short.keyRest hG d)
theorem short_batch (key : KeyInfo) : ShortWords (Run.prog (startRun K d (batchRestK K d key)) (Here.begin j t parts)) :=
  Short.start hG henc d ht j parts (Short.batchRestK hG d key)
theorem short_reshare (key : KeyInfo) (ρ : ℕ) : ShortWords (Run.prog (startRun K d (reshareRest K d key ρ)) (Here.begin j t parts)) :=
  Short.start hG henc d ht j parts (Short.reshareRest hG d key ρ)
omit henc ht in
theorem short_online {H : Here G} (ht : H.l.task.Ok) (keep : OutputShares) (p : ReadyBatch) {opening : Bytes}
    (tries : ∀ rid ts msg, decodeParts opening = some [rid, ts, msg] → ts.tail ≠ [] ∧ ts.tail.length ≤ 32) :
    ShortWords (Run.prog (onlineRun K d keep p opening) H) :=
  Short.online hG d ht keep p tries
end Refine.MoulinMajorityFull
