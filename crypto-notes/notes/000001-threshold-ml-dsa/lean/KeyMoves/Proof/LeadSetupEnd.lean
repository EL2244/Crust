import KeyMoves.Proof.LeadSetupSteps

/-! # Accept and Admit at the good roles -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {K : Com T} {kind : Kind} {I L : Finset ℕ} {good : Role → Bool} {y : Talk T} {j : Role} {s s' : State T} {list : List ((ℕ × ℕ) × T.Name)}
  {out : List (Role × Option (List (Val T)))}

/-- The place of line `j` holds a set-up under this name. -/
def Holding (K : Com T) (kind : Kind) (L : Finset ℕ) (su : T.Name) (j : ℕ) (b : Bool) (s : State T) : Prop :=
  ∃ x ∈ (s.place (K.owner j)).setups su, (b = true → x.admitted = true) ∧ x.kind = kind ∧ x.L = L
theorem Holding.kept {su i b n} (h : Holding K kind L su i b s) (k : Kept (K.owner i) n s s') : Holding K kind L su i b s' :=
  let ⟨x, a, c, d⟩ := h; let ⟨_, e⟩ := k.setups su x a; ⟨_, e, fun f => by simp [c f], d⟩

variable (hH : Injective D.H) (c : Staged D K kind I L good y) (h : Reached D C z.2)
include hH c h
theorem Goes.accepts (e : Goes ok (KeyMoves.doAll D C A good y.cast fun j => .accept ((Invite.setup K kind I).owner j) (y.num j) list) z out z')
    (all : list.map Prod.fst = pairs L) {su} (name : su = suOf D K kind L (D.H (.heard (.setup K kind I) y.list)) list)
    (pre : ∀ j ∈ y.cast, good j = true → y.At D K kind I L j 4 (fun r => ∀ l ∈ L.erase j.index, r.entry D (D.forest K kind L) l ∈ list) z.2.1) :
    Reached D C z'.2 ∧ Calm (.setup K kind I) good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late z.1 w.1 = true ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true → A.late z.1 j = false →
      z'.2.1.Signed D K j.index (.claim K j.index .accept su) ∧ Holding K kind L su j.index false z'.2.1 := by
  obtain ⟨a, -, d, f, g⟩ := e.doAll hH h c.apart c.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun j => y.At D K kind I L j 4 fun r => ∀ l ∈ L.erase j.index, r.entry D (D.forest K kind L) l ∈ list)
    (Q := fun j _ s => s.Signed D K j.index (.claim K j.index .accept su) ∧ Holding K kind L su j.index false s) (fun j hj g _ => pre j hj g)
    (fun _ _ _ k h => h.kept k) (fun _ _ _ _ k h => ⟨k.signed h.1, h.2.kept k⟩) fun j hj _ k s tr t ⟨r, a, b, p, own⟩ => by
      have sets : r.sets.1 = L := congrArg Prod.fst p.sets
      refine ⟨sure_accept a b p.invite (sets ▸ all) (by rwa [sets, p.me]), fun o s' e => ?_⟩
      cases Can.did e.can with | accept live _ iv _ _ nm =>
      cases a.run.symm.trans live.run; cases p.invite.symm.trans iv
      have line := (t.fine (.head a.run)).line
      rw [p.invite, p.me] at line
      rw [p.rid] at nm
      cases nm.trans name.symm
      exact ⟨⟨_, line, .inr (List.mem_append_right _ (by rw [p.me]; exact .head _))⟩, r.written D K kind, by simp [Invite.owner, Invite.side], nofun, rfl, sets⟩
  exact ⟨a, d.none, f, fun j hj u late => on_time (g j hj u) late⟩
theorem Goes.admits {heard} (e : Goes ok (KeyMoves.doAll D C A good y.cast fun j => .admit ((Invite.setup K kind I).owner j) kind L heard list) z out z')
    (signed : ∀ l ∈ L, z.2.1.Signed D K l (.claim K l .accept (suOf D K kind L heard list)))
    (pre : ∀ j ∈ y.cast, good j = true → z.2.1.Sits D (K.owner j.index) K j.index ∧ Holding K kind L (suOf D K kind L heard list) j.index false z.2.1) :
    Reached D C z'.2 ∧ Calm (.setup K kind I) good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late z.1 w.1 = true ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true → A.late z.1 j = false →
      Holding K kind L (suOf D K kind L heard list) j.index true z'.2.1 := by
  obtain ⟨a, -, d, f, g⟩ := e.doAll hH h c.apart c.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, nofun⟩)
    (P := fun j s => (∀ l ∈ L, s.Signed D K l (.claim K l .accept (suOf D K kind L heard list))) ∧ s.Sits D (K.owner j.index) K j.index ∧
      Holding K kind L (suOf D K kind L heard list) j.index false s)
    (Q := fun j _ => Holding K kind L (suOf D K kind L heard list) j.index true) (fun j hj g _ => ⟨signed, pre j hj g⟩)
    (fun _ _ _ k h => ⟨fun l hl => k.signed (h.1 l hl), k.sits h.2.1, h.2.2.kept k⟩) (fun _ _ _ _ k h => h.kept k)
    fun j hj _ k s tr t ⟨sg, sits, x, hx, _, b⟩ => ⟨sure_admit sits hx sg, fun o s' e => by
      cases Can.did e.can with | admit sits' name setup =>
      cases (sits.unique sits').1; subst name; cases hx.symm.trans setup
      exact ⟨{ x with admitted := true }, by simp [Invite.owner, Invite.side], fun _ => rfl, b⟩⟩
  exact ⟨a, d.none, f, fun j hj u late => on_time (g j hj u) late⟩

end KeyMoves
