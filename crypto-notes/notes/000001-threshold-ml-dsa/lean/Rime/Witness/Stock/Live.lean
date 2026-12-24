import Rime.Proof.End.Faces.Small
import Rime.Witness.InnerControls.KeyTop
import Rime.Witness.InnerControls.SignMask
import Rime.Witness.Stock.Spec
open Rime.Bound
namespace Rime.Witness.Stock
open Finset Rime.Live Rime.Live.Sign
def last (n k : ℕ) : Finset (Fin n) := univ.filter (n - k ≤ ·.val)
def first (n k : ℕ) : Finset (Fin n) := univ.filter (·.val < k)
def members (n t l : ℕ) : List (Fin n) := (List.finRange n).filter fun i => i.val < t ∧ i.val < n - l
set_option synthInstance.maxSize 1024 in
theorem cases : ∀ ρ ∈ liveRows, ∀ l < ρ.t, Nonempty (Case ρ.n ρ.t l) := by
  intro ρ m l hl
  obtain ⟨h, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a⟩ := (anyK (by decide +kernel) fun _ _ h => h : ∀ ρ ∈ liveRows, ∀ l < ρ.t, ∃ h : Fin ρ.n,
    #(last ρ.n l) = l ∧ h ∉ last ρ.n l ∧ #(first ρ.n ρ.t) = ρ.t ∧ #(last ρ.n (ρ.t - 1)) = ρ.t - 1 ∧ last ρ.n l ⊆ last ρ.n (ρ.t - 1) ∧
    (members ρ.n ρ.t l).Nodup ∧ (members ρ.n ρ.t l).length ≤ 5 ∧ h ∈ members ρ.n ρ.t l ∧
    (∀ i, i ∈ members ρ.n ρ.t l ↔ i ∈ first ρ.n ρ.t ∧ i ∉ last ρ.n l) ∧
    ∀ i ∈ members ρ.n ρ.t l, ((List.finRange ρ.n).filter (· ∉ last ρ.n l))[i.val]? = some i) ρ m l hl
  exact ⟨⟨_, _, _, h, _, a₁, hl, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a⟩⟩
theorem each_of {P} (e : ∀ ρ, M.Rowed ρ → ∀ l (y : Case ρ.n ρ.t l), ∃ Qs, P ρ (M.Wd y.C y.h Qs)) : Each P := fun ρ m l hl =>
  let ⟨y⟩ := cases ρ m l hl
  let ⟨_, p⟩ := e ρ (M.rowed_live ρ m) l y
  ⟨_, y.fair _ _, p⟩
theorem whole : Whole := each_of fun _ h _ y => ⟨99, fun _ _ => rfl, M.whole_run h y⟩
theorem dealt : Dealt := each_of fun _ h _ y => ⟨99, _, y.sub, M.dealt_run h y⟩
theorem boxes : Boxes := each_of fun _ h _ y => ⟨99, _, y.sub, M.box_run h y⟩
theorem wins : Wins := each_of fun _ h _ y => ⟨99, _, y.sub, M.wins h y⟩
theorem recorded : Recorded := each_of fun _ h _ y =>
  let ⟨⟨A, a⟩, _⟩ := (M.wins h y).1 .weak; ⟨99, A, a.trans_le (Recorded.order.2.1 _ _ A).1⟩
set_option maxRecDepth 100000 in
attribute [local irreducible] keyCheck in
theorem met : Met := ⟨Bound.met.1, each_of fun ρ h _ y =>
  ⟨99, metBy (y := M.Y0 y) (h.fit ..) (Masked.signer ρ _) (masked_given ρ _) ⟨y.C', y.part⟩ y.honest y.sub⟩⟩
theorem switches : Switches :=
  ⟨each_of fun _ h _ y => ⟨_, M.ctl_offer h y⟩, each_of fun _ h _ y => ⟨_, M.ctl_listed h y⟩, each_of fun _ h _ y => ⟨_, M.ctl_once h y⟩,
    each_of fun _ h _ y => ⟨_, M.ctl_cap h y⟩, each_of fun _ h _ y => ⟨_, M.ctl_seeds h y⟩, each_of fun _ h _ y => ⟨_, M.ctl_spent h y⟩⟩
attribute [local irreducible] keyCheck gaussianSample in
theorem keys : Keys := by
  rintro ⟨_, _, d, K, V, hidden, L, nom, lam, off, nb⟩ m ⟨⟩ ⟨⟩
  let ρ : Row := ⟨2, 3, d, K, V, hidden, L, nom, lam, off, nb⟩
  let F := toyF ((d.v₁, 256), d.v₂, 256) (fun _ => dvWidth) 0
  have fair : Fair (toyWorld 3 {0} 1 F) 2 1 := ⟨rfl, by decide, (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))), toyScheme_binds⟩
  have h := rowToy_live ρ m {0} 1 F (Live.use_piece _ _ _) (Live.use_id _ _ _)
  let y := rowToy ρ {0} 1 F
  exact ⟨_, fair, fun r => Control.holds_all (z := ⟨_, true, y.weight, y.check, y.redraw, F⟩) h (Masked.signer ρ _) (masked_given _ _) r
      fun _ => rfl,
    Control.shows (z := ⟨_, true, y.weight, y.check, y.redraw, F⟩) (fun x => ((Masked.signer ρ _).law x).support_nonempty.some_mem) h⟩
open Rime.Bound Top Rime.Bound.Idle in
theorem idle : Idle := by
  intro ρ m l hl
  obtain ⟨y⟩ := cases ρ m l hl
  have f := (M.rowed_live ρ m).fit y.C y.h
  let W : World ρ.n := { toyWorld ρ.n y.C y.h (fun _ _ _ _ => 0) with qG := 1, qRun := 2 ^ 24, qOff := 2 ^ 92, qC := 2 ^ 68, qS := 2 ^ 64 }
  obtain ⟨ld, e⟩ := lead_some (G := Masked.setting ρ W) f.one f.le ⟨y.C', y.part⟩
  refine ⟨W, ⟨y.C', y.part⟩, ld, still (junk _ (0, [], [])), y.card,
    ⟨y.honest, y.sub, e, by show 2 ^ 24 ≤ _; norm_num, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, keeps _, ⟨passes.2 ρ m W, fun e => if_pos ?_⟩, hardMasked _ _ _, endMasked _ _ _⟩
  exact e.imp_right fun s x => by simp [Row.keeps, s]
end Rime.Witness.Stock
