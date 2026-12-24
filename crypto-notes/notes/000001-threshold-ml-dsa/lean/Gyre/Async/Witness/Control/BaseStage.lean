import Gyre.Async.Witness.Control.BaseOut
import Gyre.Async.Witness.Model.Stage

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def wiresOf (s : Sd) (k : ℕ) (ys : ℕ → Z) : Wire → Z
  | .a _ r g => ([1, 2, 3].map fun i : ℕ =>
      (i : Z) ^ g * one3.dealTot s i [] ((s.cyc i).take 1) (keysFor s (k + i - 1)) [] (.a r)).sum
  | .key c => ys c
  | .pk .. => 0

def outOf (s : Sd) (k : ℕ) (x : Wire → Z) (blind : Bool) : Out ℕ Z :=
  let acks : Acks Z := [1, 2, 3].map fun j =>
    (j, k + j - 1, one3.encryptShare (j - 1) s j (k + j - 1) (one3.newShare s ⟨2, true, 3⟩ [] x j))
  let rho := padded 1 (one3.omegaOn fun c => x (.key c))
  one3.mkOut Faults.none s acks (one3.comsVals Faults.none s ⟨2, true, 3⟩ [] acks x) rho
    (padded 1 (one3.teeOn (if blind then [] else rho) fun c => x (.key c)))

def g2 : Sd := keygen committee2 [some 0, some 1, some 2]

def blank2 : Out ℕ Z := outOf g2 0 (wiresOf g2 0 fun _ => 0) false

def reshare (num : ℕ) : Sd := ⟨⟨0, .reshare, committee1, 6, num, [some 3, some 4, some 5]⟩, blank2.chain⟩

def keyed (blind : Bool) : Out ℕ Z :=
  outOf (reshare 1) 3 (wiresOf (reshare 1) 3 (one3.newVal g2 ⟨2, true, 3⟩ [] (wiresOf g2 0 fun _ => 0))) blind

def NoMsg (σ : St) : Prop := ∀ key m, ¬ σ.Had (.ok (.msg key m))

def noMsgB (σ : St) : Bool :=
  allB σ fun y => match y with
    | .ok (.msg ..) => false
    | _ => true

theorem noMsgB_sound {σ : St} (h : noMsgB σ = true) : NoMsg σ := fun _ _ k => by simpa using allB_sound h k

theorem had_graft {σ τ : St} {y : Fact ℕ Z} : (graft σ τ).Had y → σ.Had y ∨ τ.Had y := fun ⟨x, hx, hy⟩ =>
  (List.mem_append.1 hx).imp (fun h => ⟨x, h, hy⟩) fun h => ⟨x, List.mem_of_mem_drop h, hy⟩

theorem par_preFree (bad : List ℕ) : PreFree (par bad) := fun s η k => by
  cases hk : s.hd.kind <;> simp only [par, small, hk]

def keygenRun (F : Faults) : Bool :=
  playK one3 F ([fun _ => starts [0, 1, 2] ++ joins g2 [0, 1, 2]] ++ toFix g2 [0, 1, 2] [1, 2, 3] ++
    opens g2 .coms [0, 1, 2] ++ [shows g2 [0, 1, 2]]) State.init fun σ =>
      noLuckIn one3 σ && (endsWith 3 (showsOf blank2 0) σ && noMsgB σ)

variable {F : Faults} {blind : Bool}

theorem keygenStage (h : keygenRun F = true) : ∃ σ, Stage one3 F 3 (showsOf blank2 0) NoMsg σ :=
  stage_first (par_preFree _) h fun _ => noMsgB_sound

def restart (k : ℕ) (o : Out ℕ Z) : List Ac :=
  starts [0, 1, 2] ++ [k, k + 1, k + 2].flatMap fun a =>
    [.approve a (.committee committee2), .loc a (.out (.holdOut o committee2 [1, 2]))]

noncomputable def reshareRun (F : Faults) (blind : Bool) : Bool :=
  playOn one3 F 3 (showsOf blank2 0) NoMsg ([fun _ => restart 3 blank2 ++ joins (reshare 1) [3, 4, 5]] ++
    toFix (reshare 1) [3, 4, 5] [1, 2, 3] ++ opens (reshare 1) .coms [3, 4, 5] ++ opens (reshare 1) .rho [3, 4, 5] ++
    opens (reshare 1) .pub [3, 4, 5] ++ [shows (reshare 1) [3, 4, 5]]) fun τ =>
      endsWith 6 (showsOf (keyed blind) 3) τ && noMsgB τ

theorem reshareStage (h : keygenRun F = true) (h' : reshareRun F blind = true) :
    ∃ σ, Stage one3 F 6 (showsOf (keyed blind) 3) NoMsg σ :=
  stage_next (par_preFree _) (keygenStage h) h' fun _ _ h1 h2 _ key m k =>
    (had_graft k).elim (h1 key m) (noMsgB_sound h2 key m)

def sign (blind : Bool) (l : Option ℕ) : Sd :=
  ⟨⟨0, .sign, Committee.empty, 7, 1, [some 6, some 7, some 8, l]⟩, (keyed blind).chain⟩

def s4 : Sd := sign false (some 99)

def keyOf (blind : Bool) : Z × Z := (keyed blind).body.key.getD (0, 0)

def signDealt (blind : Bool) (l : Option ℕ) (js : List ℕ) : List (St → List Ac) :=
  [fun _ => restart 6 (keyed blind) ++ joins (sign blind l) [6, 7, 8]] ++ stated (fun _ => sign blind l) [6, 7, 8] ++
    decides (sign blind l) (.deal 1) (fun σ => dealA σ (sign blind l) [6, 7, 8] js) [6, 7, 8]

noncomputable def signRun (F : Faults) (blind : Bool) (l : Option ℕ) (js : List ℕ) (ps : List (St → List Ac))
    (t : St → Bool) : Bool :=
  playOn one3 F 6 (showsOf (keyed blind) 3) NoMsg (signDealt blind l js ++ ps) t

theorem fails_of_sign {l : Option ℕ} {js : List ℕ} {ps : List (St → List Ac)} {t : St → Bool} {Q : St → Prop}
    (h1 : keygenRun F = true) (h2 : reshareRun F blind = true) (h3 : signRun F blind l js ps t = true)
    (hq : ∀ σ τ, NoMsg σ → t τ = true → Idle σ.procs.length τ → ¬ Q (graft σ τ)) : one3.Fails F Q :=
  fails_of_stage (par_good _) (par_preFree _) (reshareStage h1 h2) h3 hq

end ControlBase

end Gyre.Async
