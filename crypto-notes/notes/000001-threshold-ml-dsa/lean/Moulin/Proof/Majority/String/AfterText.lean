import Moulin.Proof.Majority.String.AfterTextKeep
import MoulinUnaided.Proof.Whole.Channels.AfterTop
import MoulinUnaided.Proof.Whole.Channels.ComPlant
open Common.Hop Moulin.Engine MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Bound sigma lemma4)
open MoulinUnaided.Whole.SeedLayer (pulled)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab val_bind val_map)
open Moulin.Proof.Box (Ora X)
open MoulinUnaided.Whole.CheckLayer (Reading reading Reply Log ran Notes padded sets map_congr ofReal_on val_draws)
variable {G : Box.Setup} {α ι Y : Type} (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (y : Y)

abbrev Named (G : Box.Setup) (ι : Type) := Rings G ι × CheckLayer.Log G × Notes G × PadLayer.State G
theorem maps_eq {γ δ δ' ε : Type} {p p' : X γ} {f : γ → δ} {g : δ → ε} {f' : γ → δ'} {g' : δ' → ε} (e : p = p')
    (h : ∀ a, g (f a) = g' (f' a)) : g <$> f <$> p = g' <$> f' <$> p' := by
  rw [e, Functor.map_map, Functor.map_map, funext h]
def Rings.shown (l : Rings G ι) : Rings G (ComKeys (eng G)) := l.map fun p => (p.1, only p.1 (ring y p.2).1)
theorem keys_shown (l : Rings G ι) : (l.shown ring y).keys id = l.keys (ring y · |>.1) := by
  funext r j
  simp only [Rings.keys, Rings.shown, List.getElem?_map]
  cases l[r]? with
  | none => rfl
  | some p => simp only [Option.map_some, Option.elim_some, only, id]; split_ifs <;> rfl
abbrev tested : (x : Join.Ask G × Option ι) → Named G ι → X (Reply x.1 × Named G ι) :=
  naming (fun l => host 0 (l.keys (ring y · |>.1)) true padded) fun _ i => i
abbrev reader : (x : Join.Ask G × Option ι) → Named G ι → X (Reply x.1 × Named G ι) :=
  naming (fun l => host (l.values ring y) (l.keys (ring y · |>.1)) false padded) fun _ i => i
def Kept (z : Named G ι) : Prop := z.1.map Prod.fst = sets z.2.2.2 ∧ Settled (z.1.values ring y) z.1.length z.2
def raised (z : Named G ι) : Named G ι := (z.1, lifted (z.1.values ring y) z.2)
theorem values_append (l : Rings G ι) (p) : ∀ r < l.length, Rings.values ring (l ++ [p]) y r = l.values ring y r := fun r h => by
  simp only [Rings.values, List.getElem?_append_left h]
variable {ring y} (hy : ∀ i, Bound (ring y i))
theorem Kept.length {z : Named G ι} (h : Kept ring y z) : z.1.length = z.2.2.2.w.1.runs.length := by
  simpa [sets] using congrArg List.length h.1
include hy
theorem Kept.binds {z : Named G ι} (h : Kept ring y z) : Binds (z.1.values ring y) (z.1.keys (ring y · |>.1)) z.2.2.2 := by
  intro r u hu i hi c x o e
  have m := mem_inter.1 hi
  have s := congrArg (·[r]?) h.1
  simp only [sets, List.getElem?_map, Option.mem_def.1 hu, Option.map_some] at s
  obtain ⟨p, hp, s⟩ := Option.map_eq_some_iff.1 s
  simp only [Rings.keys, hp, Option.elim_some, if_pos (s ▸ m.1 : i ∈ p.1)] at e
  have := hy p.2 i m.2 _ _ _ e
  simp only [Rings.values, hp, Option.elim_some, reading, if_pos m.2, ← this, leftInverse_invFun lemma4.2.2.2.2.2 _,
    LinearEquiv.symm_apply_apply]
theorem Kept.after {z : Named G ι} (h : Kept ring y z) (x : Join.Ask G) : Yields (fun o => sets o.2.2.2 = ran x o.1.1 (z.1.map Prod.fst) ∧
    Settled (z.1.values ring y) z.1.length o.2) (host 0 (z.1.keys (ring y · |>.1)) true padded x z.2) :=
  yields_and (h.1 ▸ host_sets x z.2) (h.length ▸ host_settled (h.binds hy) (h.length ▸ h.2) x)
theorem kept_tested (x : Join.Ask G × Option ι) (z : Named G ι) (h : Kept ring y z) :
    Yields (fun o => Kept ring y o.2) (tested ring y x z) := by
  have a := h.after hy x.1
  rcases x with ⟨x | ⟨ρ, v⟩ | ⟨rid, b, u, out⟩, i⟩
  · exact .map (a.mono fun o e => ⟨e.1.symm, e.2⟩)
  · exact .map (a.mono fun o e => ⟨e.1.symm, e.2⟩)
  cases i with
  | none => exact h
  | some i =>
    refine .map (a.mono fun ⟨⟨m, _⟩, w⟩ e => ?_)
    cases m with
    | none => exact ⟨e.1.symm, e.2⟩
    | some m =>
      have v := values_append ring y z.1 (b.t.old, i)
      refine ⟨List.map_append.trans e.1.symm, fun β' c => (e.2 β' fun r hr => ?_).trans (e.2 _ v).symm⟩
      exact (c r (hr.trans_le (List.length_append ▸ Nat.le_add_right ..))).trans (v r hr)
theorem reader_raised (x : Join.Ask G × Option ι) (z : Named G ι) (h : Kept ring y z) :
    reader ring y x (raised ring y z) = (fun o => (o.1, raised ring y o.2)) <$> tested ring y x z := by
  have a := h.after hy x.1
  have b := host_lift (log := z.2.1) (n := z.2.2.1) (h.binds hy) x.1
  rcases x with ⟨x | ⟨ρ, v⟩ | ⟨rid, c, u, out⟩, i⟩
  iterate 2 exact (congrArg (_ <$> ·) b).trans (maps_eq rfl fun _ => rfl)
  cases i with
  | none => rfl
  | some i =>
    refine (congrArg (_ <$> ·) b).trans ((Functor.map_map ..).trans (Eq.trans ?_ (Functor.map_map ..).symm))
    refine CheckLayer.map_congr a fun ⟨⟨m, _⟩, w⟩ e => ?_
    cases m with
    | none => rfl
    | some m => exact congrArg (fun v => (_, _, v)) (e.2 _ (values_append ring y z.1 (c.t.old, i))).symm
omit hy
theorem pulled_shown (last : α → State G → X Bool) (k : M Y) (x : Join.Ask G × Option ι) (z : Named G ι) :
    (pulled (bound false last) ring k).answer x (y, z.1.shown ring y, z.2) =
      (fun o => (o.1, y, o.2.1.shown ring y, o.2.2)) <$> tested ring y x z := by
  have e := keys_shown ring y z.1
  rcases x with ⟨x | ⟨ρ, v⟩ | ⟨rid, c, u, out⟩, _ | i⟩
  iterate 4 exact maps_eq (congrArg (host 0 · true padded _ z.2) e) fun _ => rfl
  · rfl
  refine maps_eq (congrArg (host 0 · true padded _ z.2) e) fun ⟨⟨m, _⟩, w⟩ => ?_
  cases m with
  | none => rfl
  | some m =>
    have s : Rings.shown ring y (z.1 ++ [(c.t.old, i)]) = _ := List.map_append
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext s.symm rfl))
theorem chance_owned (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y) (last : α → State G → X Bool) (B : Caller G ι Y α)
    (hb : ∀ y ∈ (distM 0 k).support, ∀ i, Bound (ring y i)) (hl : Unlisted last) :
    ENNReal.ofReal (chance ring k last B) = avg (distM 0 k) fun y => Hop.val (tab Ora.law)
      (fun r t => Hop.val (tab Ora.law) (fun b _ => indB b) (last r.1 r.2.2.2.2.w.1) t)
      ((B (y, ())).serve (naming (fun l => host (l.values ring y) (l.keys (ring y · |>.1)) false padded) (fun _ i => i))
        ([], start ⟨(.init, []), fun _ => none, 0⟩)) fun _ => none := by
  let z₀ : Named G ι := ([], start ⟨(.init, []), fun _ => none, 0⟩)
  have e := ((congrArg (Hop.val (tab Ora.law) (fun b _ => indB b) · fun _ => none) (LawfulMonad.bind_assoc (draws k) _ _)).trans
    ((val_bind ..).trans (val_draws ..)) : Hop.val _ _ (play (pulled (bound false last) ring k).init
      (pulled (bound false last) ring k).answer (pulled (bound false last) ring k).last B) _ = _)
  refine (ofReal_on ..).trans (e.trans ?_)
  have same (y) (hy : y ∈ (distM 0 k).support) : Hop.val (tab Ora.law) (fun b _ => indB b)
      ((B (y, ())).serve (pulled (bound false last) ring k).answer (y, z₀.1.shown ring y, z₀.2) >>= fun r => last r.1 r.2.2.2.2.2.w.1)
        (fun _ => none) = Hop.val (tab Ora.law) (fun r t => Hop.val (tab Ora.law) (fun b _ => indB b) (last r.1 r.2.2.2.2.w.1) t)
      ((B (y, ())).serve (reader ring y) (raised ring y z₀)) fun _ => none := by
    have a := serve_map (fun z : Named G ι => (y, z.1.shown ring y, z.2)) (I := fun _ => True)
      (fun x z _ => pulled_shown last k x z) (fun _ _ _ => yields_true _) (B (y, ())) z₀ trivial
    rw [serve_map (raised ring y) (reader_raised (hb y hy)) (kept_tested (hb y hy)) _ z₀ ⟨rfl, fun _ _ => rfl⟩, val_map]
    refine (congrArg (Hop.val _ _ · _) ((congrArg (· >>= _) a).trans (bind_map_left ..))).trans ((val_bind ..).trans ?_)
    exact congrArg (Hop.val _ · _ _) (funext fun r => funext fun t => congrArg (Hop.val _ _ · t) (hl _ _ _).symm)
  exact le_antisymm (avg_le_avg fun y hy => (same y hy).le) (avg_le_avg fun y hy => (same y hy).ge)
end MoulinUnaided.Whole.CheckKeys
