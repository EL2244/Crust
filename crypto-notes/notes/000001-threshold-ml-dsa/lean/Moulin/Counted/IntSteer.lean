import Moulin.Counted.IntPad
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 200000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val Finset
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n t : ℕ}

def hinting (h : Vec 6 Bool) (x : Vec 6 Fq) : Vec 6 (ZMod 16) := fun i => useHint (h i) (x i)
abbrev nibbles : Rep (Vec 6 (ZMod 16)) := table (sized (wd 16))
theorem hinting_made : Made 1650 fun c => ∀ E h x u w, table (sized 2) h u → vec 6 x w → Ev E (pair u w) (hinting h x) nibbles c 12700000 :=
  ⟨_, fun E h x u w p p' => by
    have : Has _ h u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    exact Ev.le (by unfold hinting; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {h x r r'} [g : Ev E v h r c m] [s : Sub r (table (sized 2))] [g' : Ev E v x r' c' m'] [s' : Sub r' (vec 6)] :
    Ev E v (hinting h x) nibbles (.comp hinting_made.code (.pair c c')) (m + m' + 1 + 12700000 + 1) :=
  g.via g' fun u w p p' => hinting_made.spec E h x u w (s.out _ _ p) (s'.out _ _ p')

instance (priority := 320) {h x} [g : Ev E v (hinting h x) nibbles c m] : Ev E v (fun i => useHint (h i) (x i)) nibbles c m := g
def raised (t1 : Vec 6 (Fin 1024)) : Vec 6 Fq := fun i => ((t1 i).val * 2 ^ 13 : Fq)
theorem raised_made : Made 170 fun c => ∀ E x w, table (sized (wd 1024)) x w → Ev E w (raised x) (vec 6) c 3960000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le (by unfold raised; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 320) {x : Vec 6 (Fin 1024)} {r} [h : Ev E v x r c m] [s : Sub r (table (sized (wd 1024)))] :
    Ev E v (fun i => ((x i).val * 2 ^ 13 : Fq)) (vec 6) (.comp raised_made.code c) (m + 3960000 + 1) :=
  h.comp fun w p => raised_made.spec E x w (s.out _ _ p)
end Cost
