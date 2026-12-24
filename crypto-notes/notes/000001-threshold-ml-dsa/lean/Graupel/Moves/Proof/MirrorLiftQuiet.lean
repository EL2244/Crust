import Graupel.Adaptive.Whole.Proof.MirrorCellsQuiet
import Graupel.Moves.Proof.MirrorPlan
/-! # Across resharing: the answers below front and the hidden stores draw nothing -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (noDraw_ite noDraw_elim noDraw_digest noDraw_streams noDraw_steer noDraw_multipliers noDraw_gate)
variable {Z σ α : Type} {R : Z → Type} {E : Evaluator} {L : Line} {kem : Kem}
namespace Wide
/-- No part of the code draws. -/
structure Code.Quiet (c : Code R E L σ) : Prop where
  (up : ∀ z, NoDraw (c.up z)) (commit : ∀ st o s, NoDraw (c.commit st o s)) (coin : ∀ m t l p s, NoDraw (c.coin m t l p s))
  (gate : ∀ d i k a s, NoDraw (c.gate d i k a s)) (edge : ∀ r k x i j s, NoDraw (c.edge r k x i j s))
  (value : ∀ e s, NoDraw (c.value e s)) (look : ∀ z, NoDraw (c.look z)) (give : ∀ r z v s, NoDraw (c.give r z v s))
  (enter : ∀ e v s, NoDraw (c.enter e v s))
  (lot : ∀ h j t d s, NoDraw (c.lot h j t d s)) (fix : ∀ h u s, NoDraw (c.fix h u s)) (bare : ∀ h j t d s, NoDraw (c.bare h j t d s))
  («unseal» : ∀ h u s, NoDraw (c.unseal h u s)) (test : ∀ st d o s, NoDraw (c.test st d o s))
  (settle : ∀ m W a s, NoDraw (c.settle m W a s)) (free : ∀ d j a o s, NoDraw (c.free d j a o s))
  (emit : ∀ j t W s, NoDraw (c.emit j t W s)) (tell : ∀ m y s, NoDraw (c.tell m y s))
  (close : ∀ m y v l s, NoDraw (c.close m y v l s)) (mark : ∀ i s, NoDraw (c.mark i s)) (sync : ∀ m x i s, NoDraw (c.sync m x i s))
variable {c : Code R E L σ} (h : c.Quiet) (P : Setting E)
include h
theorem Code.Quiet.tests (stem l' o) : ∀ l s, NoDraw (c.tests stem l' o l s)
  | [], _ => trivial
  | _ :: l, _ => noDraw_bind (h.test ..) fun _ => noDraw_map _ (Code.Quiet.tests stem l' o l _)
theorem Code.Quiet.serve (x : Call E L) (s : Memory E L × σ) : NoDraw (c.serve P x s) := by
  obtain ⟨m, s⟩ := s
  cases x with
  | ora z => cases z <;> first | exact noDraw_map _ (h.up _) | exact noDraw_map _ (h.commit ..) | exact noDraw_map _ (h.coin ..) |
      exact noDraw_map _ (h.gate ..)
  | read r x =>
    rcases x with _ | _ | ⟨i, t, u, x⟩
    · exact noDraw_map _ (h.edge ..)
    · exact noDraw_map _ (h.value ..)
    · cases u <;> first | exact noDraw_map _ (h.look _) | exact noDraw_map _ (noDraw_elim (h.look _) fun _ => trivial)
  | give r x v =>
    rcases x with _ | _ | _
    exacts [noDraw_map _ (noDraw_map _ (h.give ..)), noDraw_map _ (noDraw_map _ (h.enter ..)), trivial]
  | coin j t k => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.lot ..)) trivial, trivial]
  | reveal j t l =>
    simp only [Code.serve]; split
    · split
      · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_bind (h.bare ..) fun _ => trivial) trivial
      · trivial
    · trivial
  | toss j t o =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (h.coin ..) fun _ =>
        noDraw_bind (noDraw_streams h.up ..) fun _ => trivial) trivial) trivial
    · trivial
  | bind j t => trivial
  | fix j B a => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.fix ..)) trivial, trivial]
  | ask j B x I msg => exact noDraw_ite (noDraw_map _ (noDraw_digest h.up ..)) trivial
  | settle W a => exact noDraw_ite (noDraw_map _ (h.settle ..)) trivial
  | bare j t => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.bare ..)) trivial, trivial]
  | «unseal» j B a =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial) fun _ =>
        noDraw_bind (noDraw_elim trivial fun _ => h.free ..) fun _ => trivial) trivial
    · trivial
  | emit j W => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.emit ..)) trivial, trivial]
  | steer j B a o =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial) fun _ =>
        noDraw_ite (noDraw_map _ (noDraw_steer h.up ..)) trivial) trivial) trivial
    · trivial
  | tell j B a => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.tell ..)) trivial, trivial]
  | close j B a v => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.close ..)) trivial, trivial]
  | mark i => exact noDraw_ite (noDraw_map _ (h.mark ..)) trivial
  | sync j B a k => simp only [Code.serve]; split; exacts [noDraw_ite (noDraw_map _ (h.sync ..)) trivial, trivial]
  | finish => trivial
omit h
section
variable {read : (z : Place L) → Prog Z R z.Ans} (hr : ∀ z, NoDraw (read z)) {up : (z : Top) → Prog Z R (z.Ans engine)}
  (hu : ∀ z, NoDraw (up z)) (v : RQ)
include hr
theorem noDraw_nonce (u : At E L) : NoDraw (u.nonce P read v) := noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => trivial
theorem noDraw_value (y : Live E L) : NoDraw (y.value P read v) := noDraw_map _ (hr _)
include hu
theorem noDraw_lock (y : Live E L) (v' l') : NoDraw (y.lock P read up v v' l') :=
  noDraw_bind (noDraw_multipliers hu ..) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => trivial
theorem noDraw_response (y : Live E L) (v' l') : NoDraw (y.response P read up v v' l') :=
  noDraw_bind (noDraw_nonce P hr v _) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hr _) fun _ => noDraw_bind (hu _) fun _ => trivial
end
/-- Only a corruption reads the part mark. -/
theorem serve_mark (c : Code R E L σ) (k) {x : Call E L} (n : ∀ i, x ≠ .mark i) (s) : Code.serve P { c with mark := k } x s = c.serve P x s := by
  have tests (stem l' o l) : ∀ s, Code.tests { c with mark := k } stem l' o l s = c.tests stem l' o l s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro s; simp only [Code.tests, ih]
  obtain ⟨m, s⟩ := s
  cases x
  case mark i => exact (n i rfl).elim
  case ora z => cases z <;> rfl
  case read r x => cases x <;> rfl
  case give r x v => cases x <;> rfl
  all_goals first | rfl | simp only [Code.serve, tests]
end Wide
attribute [local irreducible] each in
theorem noDraw_deal (T : Table) {cell : (z : Deal.Cell L) → Prog Z R z.Ans} (h : ∀ z, NoDraw (cell z)) (y ρ) :
    NoDraw (Deal.serve T cell none y ρ) := by
  have stream (s : Deal.Stock L) (rid j i k) : NoDraw (s.stream cell rid j i k) := noDraw_elim (noDraw_map _ (h _)) fun _ => trivial
  obtain ⟨r, s⟩ := ρ
  cases y <;> simp only [Deal.serve]
  all_goals
    repeat' split
    all_goals first
      | trivial
      | contradiction
      | exact noDraw_map _ (stream ..)
      | exact noDraw_map _ (noDraw_elim (h _) fun _ => trivial)
      | exact noDraw_map _ (noDraw_each fun _ => noDraw_ite (stream ..) trivial)
      | exact noDraw_bind (noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite (stream ..) trivial) fun _ => trivial
theorem noDraw_stores (F : Prims E L kem.CT) {read : (z : Spot L kem.CT) → Prog Z R z.Ans} (h : ∀ z, NoDraw (read z)) (x v) :
    NoDraw (stores F (tabled read) x v) := by
  have secret (v l k x) : NoDraw ((tabled read).secret v l k x) := by
    have base (c : L.Place) (y : PrfInput) : NoDraw (match y with
        | .pad i j k x => Wide.part k <$> read (.pad c ((k, x), i, j)) | .gate i j d l => read (.gate ((i, j), d, l))
        | .coins i s u x => read (.coins ⟨c, i, s, u, x⟩) : Prog Z R y.Ans) := by
      cases y; exacts [noDraw_map _ (h _), h _, h _]
    rcases x with x | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> cases l <;>
      first | exact h _ | exact noDraw_ite (h _) (h _) | exact noDraw_ite (base ..) (h _)
  have ask (v : Vault L kem) (k x) : NoDraw (v.ask (tabled read) k x) := noDraw_map _ (noDraw_elim (h _) fun _ => secret ..)
  cases x with
  | key s ek x =>
    refine noDraw_map _ (noDraw_serve ?_ (fun y v => ?_) _)
    · rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ <;> simp only [store]
      case send => split_ifs <;> exact fun _ _ => trivial
      case link => exact noDraw_elim trivial fun _ _ _ _ => trivial
      case keep => exact noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_call _)) fun _ _ => trivial
      case draw => split_ifs <;> exact fun _ => trivial
      all_goals exact fun _ => trivial
    · cases y
      · simp only [supply, Vault.read]; split
        exacts [noDraw_ite (noDraw_map _ (secret ..)) (noDraw_map _ (ask ..)), noDraw_map _ (ask ..)]
      · trivial
      · trivial
  | ask k x => exact ask ..
  | _ => trivial
namespace Mirror
theorem quiet_flat (P : Wide.Setting E) (κ) : (flat (L := L) P κ).Quiet := by
  have tab (z : Wide.Table' L) : NoDraw (Wide.table z : Low' L _) := noDraw_call _
  have rd (z : Wide.Place L) : NoDraw (look z) := tab _
  have u (z) : NoDraw (up (L := L) z) := tab _
  have read (W : Wide.Given L) (c z) : NoDraw (W.read c z : Low' L _) := noDraw_elim (tab _) fun _ => trivial
  have pad (W : Wide.Given L) (x : Wide.Input E L) (i) : NoDraw (W.pad P x i : Low' L _) :=
    noDraw_map _ (noDraw_each fun _ => noDraw_ite (read ..) trivial)
  have g (x) (b : Base L) : NoDraw (gate x b) := by
    refine noDraw_map _ (noDraw_gate (fun e => ?_) (fun _ => noDraw_call _) ..)
    cases b.values e; exacts [noDraw_call _, trivial]
  exact {
    up := u, commit := fun _ _ _ => tab _, coin := fun _ _ _ _ _ => noDraw_map _ (tab _), gate := fun _ _ _ _ _ => noDraw_call _
    edge := fun _ _ _ _ _ _ => noDraw_map _ (read ..), value := fun _ _ => g .., look := rd
    give := fun _ _ _ _ => trivial, enter := fun _ _ _ => trivial
    lot := fun _ _ _ _ _ => noDraw_bind (rd _) fun _ => noDraw_map _ (tab _)
    fix := fun _ _ _ => noDraw_bind (Wide.noDraw_nonce P rd _ _) fun _ => noDraw_bind (pad ..) fun _ => noDraw_bind (rd _) fun _ =>
      noDraw_bind (tab _) fun _ => trivial
    bare := fun _ _ _ _ _ => noDraw_map _ (rd _), «unseal» := fun _ _ _ => noDraw_map _ (rd _), test := fun _ _ _ _ => noDraw_map _ (tab _)
    settle := fun _ _ _ _ => trivial, free := fun _ _ _ _ _ => noDraw_map _ (g ..)
    emit := fun _ _ _ _ => noDraw_bind (noDraw_each fun _ => noDraw_ite (rd _) trivial) fun _ => g ..
    tell := fun _ _ _ => noDraw_bind (Wide.noDraw_value P rd _ _) fun _ => noDraw_map _ (pad ..)
    close := fun _ _ _ _ _ => noDraw_bind (Wide.noDraw_response P rd u _ _ _ _) fun _ => noDraw_bind (pad ..) fun _ =>
      noDraw_bind (Wide.noDraw_lock P rd u _ _ _ _) fun _ => noDraw_bind (pad ..) fun _ => trivial
    mark := fun _ _ => trivial, sync := fun _ _ _ _ => trivial }
end Mirror
end Graupel.Reshare.Moves
