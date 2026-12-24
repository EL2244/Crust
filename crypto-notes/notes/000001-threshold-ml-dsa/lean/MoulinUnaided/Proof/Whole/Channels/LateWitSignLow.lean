import MoulinUnaided.Proof.Box.WaveRows
import MoulinUnaided.Proof.Box.WitBatch
import MoulinUnaided.Proof.Box.WitWave
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredLow
open Common MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset Function MoulinUnaided.Join
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits com sigma)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (mv step_entered only)
open MoulinUnaided.Whole.PadLayer (vec tried)
variable {G : Setup} {OK : (y : (W G).K.Z) → (W G).K.V y} {r : ℕ} {j : Party G} {x : Item G} {u : Run G} {m : Msg}
  {K : ComKeys (E G)} {log : Log G} {n : Notes G} {p : MoulinUnaided.Whole.PadLayer.State G} {s' : MoulinUnaided.Box.State G} {L : Seen G}

theorem walk_fixed {Z β : Type} {V : Z → Type} {O : (z : Z) → V z} {q : Prog Z V β} {a} (h : a ∈ (fixed O q).support) :
    Walk O q a := by
  induction q with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .ret _
  | draw _ _ ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw b hb (ih b h)
  | ask _ _ ih => exact .ask (ih _ h)
theorem walk_sure {Z β : Type} {V : Z → Type} {O : (z : Z) → V z} {q : Prog Z V β} {a} (h : fixed O q = PMF.pure a) :
    Walk O q a := walk_fixed (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem nets_entered {kr pool d dw a} {σ : Party G → F} (hj : j ∉ G.C) (hu : p.w.1.runs[r]? = some u)
    (e : p.w.1.place r j = ⟨L, .entered kr pool⟩) (hσ : σ j = kr.sigma d) :
    NetsAt OK r j (.sums d dw a) (K, log, n, p) (pledge K σ j) (K, (j, r, .sums d dw a :: L, pledge K σ j) :: log,
      (n.1, update n.2 r (update (n.2 r) j (σ j, 0))),
      onto p (mv p.w.1 r j ⟨.sums d dw a :: L, .coms 0 (σ j) (.serve d dw pool)⟩ [(j, r, .sums d dw a :: L, none)] [] [])) := by
  refine nets_of (m := .quiet) hj hu (congrArg _ e) ((served_go hu rfl (walk_of (step_entered e))).bind ?_)
  rw [if_pos rfl, ← hσ]
  refine Under.map (a := com (K j) (sigma (coords (σ j))) 0) _ (Under.call ((Walk.sample (b := 0)
    ((PMF.mem_support_pure_iff _ _).2 rfl)).bind ((Walk.unif 0).bind ?_)))
  simp only [MoulinUnaided.Whole.CheckLayer.padded, onto, State.echo, State.put, update_self, held, add_zero]
  exact .ret _
variable (OK) in
def Pads (y : MoulinUnaided.Whole.BaseView.Later (E G) (Item G)) (z : (W G).K.σ) (s' : MoulinUnaided.Box.State G) (v : Long) : Prop :=
  ∃ a q z', Walk OK ((W G).K.answer (MoulinUnaided.Whole.BaseLayer.call y) z) (a, z') ∧ MoulinUnaided.Whole.BaseLayer.shown y a = some ((.quiet, some q), []) ∧ inside z' = s' ∧
    z'.2.2.2.bare = fun _ => v
theorem stepped {y d v} (h : trip y (some m) s' = some (d, j, v)) (c) : ∃ q p', Walk OK (p.stepped y (some m, s', c))
    ((some .quiet, some q), p') ∧ p'.w.1 = s' ∧ p'.bare = fun _ => v := by
  refine ⟨v + pad ((p.pads d).getD 0) d.1 j, (State.sentOn ⟨(s', c), p.pads, fun _ => v⟩ d j ((p.pads d).getD 0)).2, ?_, rfl, rfl⟩
  rw [State.stepped, h]
  exact (Walk.unif 0).map _
theorem pads_wave {ts w d v} (hj : j ∉ G.C) (hu : p.w.1.runs[r]? = some u)
    (h : Walk OK (p.w.1.step r j u (.request ts w)) (some (m, s'))) (ht : trip (.net r j (.request ts w)) (some m) s' = some (d, j, v)) :
    Pads OK (.net r j (.request ts w)) (K, log, n, p) s' v := by
  obtain ⟨q, p', a, e⟩ := stepped (OK := OK) (p := p) ht p.w.2
  have b : Walk OK (MoulinUnaided.Box.answer (.net r j (.request ts w)) p.w.1) (some m, s') := by
    rw [MoulinUnaided.Box.answer, State.inRun, hu]
    exact h.map _
  refine ⟨((some .quiet, some q), []), q, (K, log, n, p'), Walk.map (fun y : MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.net r j (.request ts w)) × Log G ×
    Notes G × MoulinUnaided.Whole.PadLayer.State G => (y.1, K, y.2)) (Walk.map (fun y : (MoulinUnaided.Whole.CheckLayer.Reply (MoulinUnaided.Whole.CheckLayer.net r j (.request ts w)) × Log G) ×
      Notes G × MoulinUnaided.Whole.PadLayer.State G => (y.1.1, y.1.2, y.2)) (a := ((((some .quiet, some q), []), log), n, p')) ?_), rfl, e⟩
  have e : layer 0 K (MoulinUnaided.Whole.CheckLayer.net r j (.request ts w)) log = (Common.call (Low.pass look) >>=
      fun v : MoulinUnaided.Whole.PadLayer.Reply (look (G := G)) => Common.call (Low.seats r) >>= fun P =>
        takes 0 K r j (.request ts w) (v.1.1 r j) P log) := if_neg hj
  show Walk OK ((layer 0 K (MoulinUnaided.Whole.CheckLayer.net r j (.request ts w)) log).serve (commits K true MoulinUnaided.Whole.CheckLayer.padded) (n, p)) _
  rw [e]
  exact Under.map (a := (some Msg.quiet, some q)) _ (Under.call (Walk.map (fun y : (Option Msg × Option Long) × MoulinUnaided.Whole.PadLayer.State G =>
    (y.1, (n.1, n.2), y.2)) ((b.map fun y : Option Msg × MoulinUnaided.Box.State G => (y.1, y.2, p.w.2)).bind a)))
theorem pads_turn {c a d v} (ha : p.w.1.requests[c]? = some a) (hu : p.w.1.runs[a.run]? = some u)
    (h : Walk OK (p.w.1.turn u c a x) (some (m, s'))) (ht : trip (.turn c x) (some m) s' = some (d, j, v)) :
    Pads OK (.turn c x) (K, log, n, p) s' v := by
  obtain ⟨q, p', w, e⟩ := stepped (OK := OK) (p := p) ht p.w.2
  have b : Walk OK (MoulinUnaided.Box.answer (.turn c x) p.w.1) (some m, s') := by
    rw [MoulinUnaided.Box.answer, State.inRequest, ha, Option.elim_some, State.inRun, hu]
    exact h.map _
  refine ⟨((some .quiet, some q), []), q, (K, log, n, p'), Walk.map (fun y : MoulinUnaided.Whole.CheckLayer.Reply (G := G) (.up ⟨.turn c x, trivial⟩) ×
    Log G × Notes G × MoulinUnaided.Whole.PadLayer.State G => (y.1, K, y.2)) (Walk.map (fun y : (MoulinUnaided.Whole.CheckLayer.Reply (G := G) (.up ⟨.turn c x, trivial⟩) ×
      Log G) × Notes G × MoulinUnaided.Whole.PadLayer.State G => (y.1.1, y.1.2, y.2)) (a := ((((some .quiet, some q), []), log), n, p')) ?_), rfl, e⟩
  show Served OK K (layer 0 K (.up ⟨.turn c x, trivial⟩) log) (n, p) _ (n, p')
  exact Under.map (a := (some Msg.quiet, some q)) _ (Under.call (x := Low.pass (.up ⟨.turn c x, trivial⟩))
    (Walk.map (fun y : (Option Msg × Option Long) × MoulinUnaided.Whole.PadLayer.State G => (y.1, (n.1, n.2), y.2))
      ((b.map fun y : Option Msg × MoulinUnaided.Box.State G => (y.1, y.2, p.w.2)).bind w)))

def Sum3 (a b c : List Fp) : Prop := a.length = b.length ∧ c = List.zipWith (· + ·) a b
theorem Sum3.vec {a b c} (h : Sum3 a b c) : MoulinUnaided.Whole.PadLayer.vec a + MoulinUnaided.Whole.PadLayer.vec b = MoulinUnaided.Whole.PadLayer.vec c := funext fun i => by
  obtain ⟨l, rfl⟩ := h
  simp only [MoulinUnaided.Whole.PadLayer.vec, Pi.add_apply, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases e : i.val < a.length
  · rw [List.getElem?_eq_getElem e, List.getElem?_eq_getElem (l ▸ e)]; rfl
  · rw [List.getElem?_eq_none (not_lt.1 e), List.getElem?_eq_none (l ▸ not_lt.1 e)]; exact add_zero _
theorem Sum3.append {a b c a' b' c'} (h : Sum3 a b c) (h' : Sum3 a' b' c') : Sum3 (a ++ a') (b ++ b') (c ++ c') :=
  ⟨by simp [h.1, h'.1], by rw [h.2, h'.2, List.zipWith_append h.1]⟩
theorem Sum3.ofFn {n : ℕ} (f g : Fin n → Fp) : Sum3 (.ofFn f) (.ofFn g) (.ofFn (f + g)) :=
  ⟨by simp, List.ext_getElem (by simp) fun i _ _ => by simp⟩
theorem Sum3.flatten : ∀ {n : ℕ} {f g h : Fin n → List Fp}, (∀ i, Sum3 (f i) (g i) (h i)) →
    Sum3 (List.ofFn f).flatten (List.ofFn g).flatten (List.ofFn h).flatten
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, _, _, _, e => by
    simp only [List.ofFn_succ, List.flatten_cons]
    exact (e 0).append (Sum3.flatten fun i => e i.succ)
theorem tried_only {β : Type} (y : β) (f : β → List Fp) : tried (only (0, 0) y) f = f y := by
  rw [tried, List.ofFn_succ, List.flatten_cons, List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    rw [only, if_neg (by clear hl; revert i; decide)]; rfl, List.append_nil]
  rfl
theorem sum_three (x y : F) {g} (h : x + y = inF3 g) (y₂) (L : Seen G) :
    vec (field (.two y₂ :: L) (.values (only (0, 0) x))) + vec (field (.two y₂ :: L) (.values (only (0, 0) y))) = vec [g] := by
  have e := congrArg (coords · 0) h
  simp only [map_add, Pi.add_apply, Waves.vals_inF3] at e
  simp only [field, tried_only]
  exact Sum3.vec ⟨rfl, congrArg (fun v => [v]) e.symm⟩
theorem sum_four (x y : F) (y₃) (L : Seen G) : vec (field (.three y₃ :: L) (.values (only (0, 0) x))) +
    vec (field (.three y₃ :: L) (.values (only (0, 0) y))) = vec (List.ofFn (coords (x + y))) := by
  simp only [field, tried_only, map_add]
  exact (Sum3.ofFn _ _).vec
theorem sum_five (x y : Vec 5 Fp) (L : Seen G) : vec (field L (.cover (only (0, 0) x))) +
    vec (field L (.cover (only (0, 0) y))) = vec (List.ofFn (x + y)) := by
  simp only [field, tried_only]
  exact (Sum3.ofFn _ _).vec
end Moulin.Proof.Late.Wit.Later
