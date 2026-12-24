import MoulinUnaided.Proof.Whole.Committees.KeyCount
import MoulinUnaided.Proof.Whole.Kem.RowsCount
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Rows
open Classical Finset Function
open MoulinUnaided.Whole.Pairwise.KemCode (full wt_add wt_times wt_none wt_family)
variable {s : ℕ}

variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀}
  {K : Pairwise.Kem} {nb : ℕ} {f : Prf G T} {text : Bool} {pk : Host N → Bytes} {tab : Slot N → Bytes}
def opens : Ora N T → ℕ | .dec _ y => full y | _ => 0
def decs : Svc N T → ℕ | .pair _ _ y | .pairC _ _ _ _ y | .outside _ y _ => full y | _ => 0
def heavy : Low B N → ℕ | .svc y => decs y | _ => 0
theorem wt_opens (level tab) (y : Svc N T) (u : Vault N T) : Wt opens (vault f level tab y u) (decs y) := by
  have op (a c x) : Wt opens (opened f level tab a c x) (full c) := by
    unfold opened; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  have va (h x) : Wt opens (u.value f h x) 0 := by
    unfold Vault.value; cases u.key h; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  cases y
  case pair =>
    simp only [vault]; split
    exacts [.ite trivial (.ite trivial ⟨Nat.zero_le _, fun _ => (op ..).last⟩), trivial]
  case pairC =>
    simp only [vault]; split
    exacts [(op ..).last, trivial]
  case outside => exact (op ..).map _
  case eval => exact (va ..).map _
  case test => exact .ite trivial ((va ..).map _)
  all_goals trivial
theorem light_adds (x e y u r done) : Pads.Makes (fun y : Low B N => heavy y = 0) (adds K text tab x e y u r done) := by
  unfold adds
  repeat' first
    | with_reducible refine Pads.Makes.allM (fun _ => ?_) _ | with_reducible refine Pads.Makes.family fun _ => ?_
    | (show Pads.Makes _ (pairs ..); unfold pairs) | with_reducible refine Pads.Makes.map _ ?_
    | with_reducible refine Pads.Makes.bind ?_ fun _ => ?_ | with_reducible refine Pads.Makes.ite ?_ ?_ | exact True.intro
    | exact Pads.Makes.call rfl | split
theorem heavy_moves (x b e u) : Wt (heavy (B := B)) (moves K text pk tab x b e u) #{i | e.ct i ≠ []} := by
  have sum : ∑ i, full (e.ct i) = #{i | e.ct i ≠ []} := by
    rw [card_filter]; exact sum_congr rfl fun i _ => by unfold full; split_ifs with h <;> simp_all
  unfold moves
  dsimp only
  split
  case h_2 =>
    refine .ite (.pure _) (Wt.then (n := 0) (.call le_rfl) (fun _ => .ite (.pure _) (Wt.then (m := 0) (wt_family
      (a := fun i => full (e.ct i)) fun _ => ?_) (fun _ => wt_none (light_adds ..)) sum.le)) (zero_add _).le)
    split
    · exact .call le_rfl
    · split
      exacts [.call le_rfl, trivial]
    · trivial
  all_goals refine (wt_none ?_).mono (Nat.zero_le _)
  all_goals repeat' first
    | with_reducible exact light_adds ..
    | with_reducible refine Pads.Makes.allM (fun _ => ?_) _ | with_reducible refine Pads.Makes.family fun _ => ?_
    | (show Pads.Makes _ (pairs ..); unfold pairs) | with_reducible refine Pads.Makes.map _ ?_
    | with_reducible refine Pads.Makes.bind ?_ fun _ => ?_ | with_reducible refine Pads.Makes.ite ?_ ?_ | exact True.intro
    | exact Pads.Makes.call rfl
theorem heavy_layer (x : Up B N) (fit : Fits x) (u : Notes N T) : Wt heavy (layer K nb text pk tab x u) 255 := by
  cases x with
  | ora => exact .ite (.map _ (.call (Nat.zero_le _))) (.pure _)
  | key => exact .map _ (.call (Nat.zero_le _))
  | outside j y => exact .ite (.map _ (.call (show full y ≤ 255 by unfold full; split_ifs <;> omega))) (.pure _)
  | seat => exact .map _ (.call (Nat.zero_le _))
  | aside j i own label y =>
    exact .ite (Wt.then (n := 255) (m := 0) (.call (show full y ≤ 255 by unfold full; split_ifs <;> omega))
      (fun _ => .map _ (.call le_rfl)) le_rfl) (.pure _)
  | go x e =>
    refine Wt.then (n := 0) (m := 255) (.call le_rfl) (fun b => ?_) le_rfl
    rcases b with _ | b
    · exact .map _ (.call (Nat.zero_le _))
    · exact .ite (.pure _) ((heavy_moves ..).mono fit.2)
theorem wt_fits {a t : ℕ} {v : Q₀ → ℕ} (x : Up B N) (hx : ¬ x.isOra) (fit : Fits x) (u : Notes N T) :
    Wt (fun y : Low B N => heft a s y + t * heavy y + match y with | .ora x => v x | _ => 0) (layer K nb text pk tab x u)
      (2 * a + s * most text + t * 255) :=
  wt_quiet (wt_add (wt_layer x hx u) (wt_times (heavy_layer x fit u))) (quiet_layer x hx u)
theorem wt_store {t : ℕ} (level tab) (y : Svc N T) (u : Vault N T) :
    Wt (fun y => s + t * opens y) (vault f level tab y u) (s * cost y + t * decs y) :=
  wt_add (wt_scale (wt_vault ..)) (wt_times (wt_opens ..))
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode.Rows
