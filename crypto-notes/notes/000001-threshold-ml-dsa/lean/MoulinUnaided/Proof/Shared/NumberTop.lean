import MoulinUnaided.Whole.Numbered
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {α : Type}

@[simp] theorem Task.back_old (t : Task G) : t.back.old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem Task.back_to (t : Task G) : t.back.to = t.to := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem Task.back_new (t : Task G) : t.back.new = t.new := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem Task.back_ok (t : Task G) : t.back.Ok ↔ t.Ok := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem Task.back_at (t : Task G) (n : ℕ) : (t.at n).back = t := by
  obtain ⟨_ | _ | _⟩ := t <;> simp [Task.at, Task.back]
theorem Layout.fits_back {L : Layout G} {t : Task G} : L.Fits t.back ↔ L.Fits t :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, t.back_to ▸ h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, t.back_to.symm ▸ h.6⟩⟩
theorem Rules.Ok.numbered {ρ : Rules G} (h : ρ.Ok) : ρ.numbered.Ok := fun t ht => Layout.fits_back.1 (h _ (t.back_ok.2 ht))

abbrev Account.back (a : Account G) : Account G := { a with t := a.t.back }
theorem Account.back_keeps (a : Account G) : a.back.Agrees = a.Agrees := by obtain ⟨⟨_ | _ | _⟩⟩ := a <;> rfl
theorem Account.back_points (a : Account G) : a.back.points = a.points := by obtain ⟨⟨_ | _ | _⟩⟩ := a <;> rfl
theorem Account.back_entry (a : Account G) (u : Secrets) (out : Results) :
    a.back.entry u out = { a.entry u out with t := a.t.back } := by obtain ⟨⟨_ | _ | _⟩⟩ := a <;> rfl
theorem Account.Ok.back {a : Account G} {out : Results} (h : a.Ok out) : a.back.Ok out :=
  ⟨h.1, a.t.back_ok.2 h.2.1, Layout.fits_back.2 h.2.2.1, a.t.back_old.symm ▸ h.2.2.2.1, a.t.back_old.symm ▸ h.2.2.2.2.1,
    h.2.2.2.2.2⟩

variable {box' : Option F.W → (x : IdealCall G) → Coin.Prog F.Q F.R (x.Reply F.T)}
  (hc : ∀ v ρ y, box' v (.toss ρ y) = F.box v (.toss ρ y))
  (hg : ∀ v a u out, box' v (.final a u out) = F.box v (.final { a with t := a.t.back } u out))
include hc hg
theorem IdealRules.back {H : Bytes → Out} {U : Upper F} {base coins takes lay} (h : IdealRules H U base coins takes lay) :
    IdealRules (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩) H
      ⟨U.σ, U.init, U.answer, fun v e => U.enter v { e with t := e.t.back }⟩ base coins (fun t => takes t.back)
      fun t => lay t.back where
  set w c := ⟨(h.set w c).1, (h.set w c).2.1, (h.set w c).2.2.1, fun _ => (h.set w c).2.2.2 _⟩
  init := h.init
  outer := h.outer
  enter v _ := h.enter v _
  fits v e := h.fits v { e with t := e.t.back }
  toss ρ v w := (congrArg (fun p => distM H (Coin.Prog.serve U.answer p w)) (hc none ρ v)).trans (h.toss ρ v w)
  gate v a u out w h1 h2 h3 h4 h5 h6 := by
    have := h.gate v a.back u out w h1 h2.back (a.t.back_old.symm ▸ h3) h4 (a.back_keeps.symm ▸ h5)
      (by rw [a.back_points]; exact a.t.back_to.symm ▸ h6)
    simp only [a.back_keeps, a.back_entry] at this
    exact (congrArg (fun p => distM H (Coin.Prog.serve U.answer p w)) (hg (some v) a u out)).trans this
  refuse v a u out w h1 := (congrArg (fun p => distM H (Coin.Prog.serve U.answer p w)) (hg (some v) a u out)).trans
    (h.refuse v a.back u out w h1)
  honest v w e e' h1 h2 h3 h4 := h.honest v w _ _ (congrArg Task.back h1) h2 (e.t.back_old.symm ▸ h3) (e.t.back_to.symm ▸ h4)
theorem lawful_back {K : After F α} {ρ : Rules G} (h : K.IdealRules ρ.lay) :
    After.IdealRules (F := ⟨F.Q, F.W, F.I, F.T, F.R, F.outer, box'⟩)
      ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩ ρ.numbered.lay :=
  let ⟨base, coins, takes, L, hl⟩ := h
  ⟨base, coins, fun t => takes t.back, L.back hc hg, hl⟩
omit hc hg
theorem numbers : Numbers :=
  ⟨fun _ t n => ⟨t.back_at n, by rw [← Task.back_old, t.back_at], by rw [← Task.back_to, t.back_at],
    by rw [← Task.back_ok, t.back_at]⟩, fun _ _ h => h.numbered,
    fun _ F _ _ _ h => lawful_back (F := F) (box' := F.numbered.box) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) h⟩
end Moulin.Engine
