import Moulin.Proof.Majority.String.AfterSeats
import MoulinUnaided.Proof.Whole.Channels.AfterHide
import MoulinUnaided.Whole.Commit.CheckKeys
open Common.Hop Shared.Gauss MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits com sigma fit gap gaps)
open MoulinUnaided.Whole.CheckLayer (Reading up Reply Low Log net look ran held retag Inner Notes takes Quads Made Calm Before real loose Pay mean mean_call mean_pure mean_ret mean_draw mean_ask mean_bind mean_map val_mono val_same val_add val_avg left Pend Kept fill fill_congr fill_set fill_erase Lists)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample avg_comm avg_add avg_const avg_mono avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q : Type} {R : Q → Type}

def Keyless : Join.Ask G → Prop | .gate .. => False | _ => True
theorem Keyless.ran {x : Join.Ask G} (hx : Keyless x) (m S) : CheckLayer.ran x m S = S := by
  rcases x with _ | _ | _ <;> first | rfl | exact hx.elim
theorem yields_both {P P' : γ → Prop} {p : Prog Q R γ} (h : Yields P p) (h' : Yields P' p) : Yields (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
section
variable (h : CheckLayer.Inner G τ R)
variable (K : ℕ → ComKeys (eng G))
def making (mk : ComKey → Quads → PMF (Value × Bits)) : (x : Low G) → Notes G × τ → Prog Q R (x.Reply × Notes G × τ)
  | .commit r j, (n, w) => sample (h.due w r j) >>= fun σ => (fun o : Value × Bits =>
      (o.1, (n.1, update n.2 r (update (n.2 r) j (σ, o.2))), w)) <$> sample (mk (K r j) (sigma (Moulin.coords σ)))
  | x, z => commits K false h x z
def lating : (x : Low G) → Made G × τ → Prog Q R (x.Reply × Made G × τ)
  | .pass x, (n, w) => (fun r => (r.1, (ran x r.1 n.1, n.2), r.2)) <$> h.answer x w
  | .seats r, (n, w) => pure (n.1.getD r ∅, n, w)
  | .commit r j, (n, w) => (fun u => (u, (n.1, update n.2 r (update (n.2 r) j u)), w)) <$> sample (unif Value)
  | .opening r j σ, (n, w) => (fun b => ((σ, b), n, w)) <$> sample (fit (K r j) (sigma (Moulin.coords σ)) (n.2 r j))
  | .waive .., z => pure ((), z)
def Plain : Prog (Low G) Low.Reply γ → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Plain (k b)
  | .ask x k => (match x with | .pass y => Calm y ∧ Keyless y | .seats _ | .waive .. => True | _ => False) ∧ ∀ b, Plain (k b)
theorem layer_cases (β : ℕ → Reading G) (x : Join.Ask G) (hx : Keyless x) (log : Log G) : Plain (layer β K x log) ∨ ∃ r j y, x = net r j y ∧ j ∉ G.C ∧
    layer β K (net r j y) log = call (Low.pass look) >>= fun v : PadLayer.Reply (look (G := G)) => call (Low.seats r) >>= fun P =>
      takes (β r) (K r) r j y (v.1.1 r j) P log := by
  rcases x with ⟨x, h0⟩ | _ | _
  · cases x with
    | net r j y =>
      by_cases hj : j ∈ G.C
      · exact .inl ((show layer β K (net r j y) log = _ from if_pos hj) ▸ trivial)
      · exact .inr ⟨r, j, y, rfl, hj, if_neg hj⟩
    | toss | keygen | batch | reshare => exact h0.elim
    | _ => exact .inl ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  exacts [.inl ⟨⟨trivial, trivial⟩, fun _ => trivial⟩, hx.elim]
theorem takes_cases (K : ComKeys (eng G)) (β : Reading G) (r j y L P) (log : Log G) : Plain (takes β K r j y L P log) ∨
    (Before y ∧ takes β K r j y L P log = call (Low.pass (net r j y)) >>=
      fun m : Option Msg × Option Long => if m.1 = some .quiet then
        (fun u : Value => ((m, u.list), (j, r, y :: L, u.list) :: log)) <$> call (Low.commit r j) else pure ((m, []), log)) ∨
    ∃ l, ∃ f : Option Msg × Option Long → Prog (Low G) Low.Reply (CheckLayer.Reply (net r j y) × Log G), ∃ f' : Moulin.F × Bits → _,
      takes β K r j y L P log = call (Low.pass (net r j (.coms l))) >>= f ∧ Plain (f (none, none)) ∧
        ∀ σ, f (some (.opening σ), none) = f' <$> call (Low.opening r j σ) := by
  cases y with
  | sums d dw a => exact .inr (.inl ⟨trivial, rfl⟩)
  | opened y yq => exact .inr (.inl ⟨trivial, rfl⟩)
  | coms l =>
    by_cases c : ∀ i ∈ P \ G.C, (i, r, L, l.aux i) ∈ log
    · refine .inr (.inr ⟨valued β l, _, ?_, if_pos c, trivial, fun _ => ?_⟩)
      swap
      · rfl
    · exact .inl ((show takes β K r j (.coms l) L P log = _ from if_neg c) ▸ trivial)
  | opens l yq =>
    refine .inl ?_
    rw [takes]
    split_ifs
    · exact ⟨trivial, fun _ => ⟨⟨⟨id, nofun⟩, trivial⟩, fun _ => trivial⟩⟩
    · trivial
  | _ => exact .inl ⟨⟨⟨id, nofun⟩, trivial⟩, fun _ => trivial⟩
end
variable {g : (x : Q) → υ → PMF (R x × υ)} {h : CheckLayer.Inner G τ R} {K : ℕ → ComKeys (eng G)}
section
variable (mk : ComKey → Quads → PMF (Value × Bits)) (S : List (Finset (Party G))) (w : τ) (t : υ) (r : ℕ) (j : Party G)
theorem mk_pass (x : Join.Ask G) (F : Pay G τ υ (PadLayer.Reply x)) (κ) : CheckLayer.mean (γ := PadLayer.Reply x) g (making h K mk) F (call (Low.pass x))
    ((S, κ), w) t = Hop.val g (fun o t => F o.1 ((ran x o.1 S, κ), o.2) t) (h.answer x w) t :=
  (mean_call g (making h K mk) _ _ (Low.pass x) F).trans (val_map ..)
theorem lt_pass (x : Join.Ask G) (F : PadLayer.Reply x → Made G × τ → υ → ℝ≥0∞) (u) : CheckLayer.mean (γ := PadLayer.Reply x) g (lating h K) F
    (call (Low.pass x)) ((S, u), w) t = Hop.val g (fun o t => F o.1 ((ran x o.1 S, u), o.2) t) (h.answer x w) t :=
  (mean_call g (lating h K) _ _ (Low.pass x) F).trans (val_map ..)
theorem mk_commit (F : Pay G τ υ Value) (κ) : CheckLayer.mean (γ := Value) g (making h K mk) F (call (Low.commit r j)) ((S, κ), w) t =
    avg (h.due w r j) fun σ => avg (mk (K r j) (sigma (Moulin.coords σ))) fun o => F o.1 ((S, update κ r (update (κ r) j (σ, o.2))), w) t :=
  (mean_call g (making h K mk) _ _ (Low.commit r j) F).trans (by simp only [making, val_bind, val_map, val_sample])
theorem lt_commit (F : Value → Made G × τ → υ → ℝ≥0∞) (u) : CheckLayer.mean (γ := Value) g (lating h K) F (call (Low.commit r j)) ((S, u), w) t =
    avg (unif Value) fun v => F v ((S, update u r (update (u r) j v)), w) t :=
  (mean_call g (lating h K) _ _ (Low.commit r j) F).trans (by simp only [lating, val_map, val_sample])
theorem mk_opening (F : Pay G τ υ (Moulin.F × Bits)) (κ σ) : CheckLayer.mean (γ := Moulin.F × Bits) g (making h K mk) F (call (Low.opening r j σ))
    ((S, κ), w) t = F (κ r j) ((S, κ), h.put w (retag (h.get w) (κ r j).1)) t :=
  (mean_call g (making h K mk) _ _ (Low.opening r j σ) F).trans (val_pure ..)
theorem lt_opening (F : Moulin.F × Bits → Made G × τ → υ → ℝ≥0∞) (u σ) : CheckLayer.mean (γ := Moulin.F × Bits) g (lating h K) F
    (call (Low.opening r j σ)) ((S, u), w) t = avg (fit (K r j) (sigma (Moulin.coords σ)) (u r j)) fun b => F (σ, b) ((S, u), w) t :=
  (mean_call g (lating h K) _ _ (Low.opening r j σ) F).trans (by simp only [lating, val_map, val_sample])
end

theorem seated_retag (hh : h.Fits) {S w} (e : Seated S (h.get w)) (σ) : Seated S (h.get (h.put w (retag (h.get w) σ))) := by
  rw [hh.get]; exact e

variable {ι σ : Type} (g) (srv : (ℕ → ComKeys (eng G)) → (x : Low G) → σ → Prog Q R (x.Reply × σ))
  (β : Rings G ι → ℕ → Reading G) (key : ι → ComKeys (eng G)) (fin : α → σ → υ → ℝ≥0∞)
def served : (x : Join.Ask G × Option ι) → Rings G ι × Log G × σ → Prog Q R (CheckLayer.Reply x.1 × Rings G ι × Log G × σ) :=
  naming (fun l x w => (fun r => (r.1.1, r.1.2, r.2)) <$> (layer (β l) (l.keys key) x w.1).serve (srv (l.keys key)) w.2) fun _ i => i
def worth (B : Prog (Join.Ask G × Option ι) (fun x => CheckLayer.Reply x.1) α) (l : Rings G ι) (log : Log G) (z : σ) (t : υ) : ℝ≥0∞ :=
  Hop.val g (fun r t => fin r.1 r.2.2.2 t) (B.serve (served srv β key) (l, log, z)) t
variable (l : Rings G ι) (log : Log G) (z : σ) (t : υ)
theorem worth_ret (a : α) : worth g srv β key fin (.ret a) l log z t = fin a z t := Tool.Hyb.val_ret ..
theorem worth_draw {δ : Type} (q : PMF δ) (k) :
    worth g srv β key fin (.draw q k) l log z t = avg q fun b => worth g srv β key fin (k b) l log z t := Tool.Hyb.val_draw ..
theorem worth_ask (x k) : worth g srv β key fin (.ask x k) l log z t =
    Hop.val g (fun r t => worth g srv β key fin (k r.1) r.2.1 r.2.2.1 r.2.2.2 t) (served srv β key x (l, log, z)) t :=
  Tool.Hyb.val_bind' ..
theorem worth_keyless {x : Join.Ask G} (hx : Keyless x) (o k) : worth g srv β key fin (.ask (x, o) k) l log z t =
    CheckLayer.mean g (srv (l.keys key)) (fun r z t => worth g srv β key fin (k r.1) l r.2 z t) (layer (β l) (l.keys key) x log) z t := by
  rw [worth_ask]
  rcases x with _ | _ | _
  exacts [(val_map ..).trans (val_map ..), (val_map ..).trans (val_map ..), hx.elim]
theorem worth_none (rid a u out k) : worth g srv β key fin (.ask (.gate rid a u out, none) k) l log z t =
    worth g srv β key fin (k (none, [])) l log z t := (worth_ask ..).trans (val_pure ..)
theorem worth_gate (rid a u out i k) : worth g srv β key fin (.ask (.gate rid a u out, some i) k) l log z t =
    CheckLayer.mean (γ := PadLayer.Reply (Ask.gate rid a u out)) g (srv (l.keys key)) (fun m z t => worth g srv β key fin (k (m, []))
      (if m.isSome then l ++ [(a.t.old, i)] else l) log z t) (call (Low.pass (.gate rid a u out))) z t :=
  (worth_ask ..).trans ((val_map ..).trans ((val_map ..).trans (CheckLayer.mean_map g (srv (l.keys key))
    (fun (r : CheckLayer.Reply (Ask.gate rid a u out) × Log G) z t => worth g srv β key fin (k r.1)
      (if r.1.1.isSome then l ++ [(a.t.old, i)] else l) r.2 z t) z t (fun m : PadLayer.Reply (Ask.gate rid a u out) => ((m, []), log))
    (call (Low.pass (.gate rid a u out))))))
theorem worth_le_one (h1 : ∀ a z t, fin a z t ≤ 1) (B) : worth g srv β key fin B l log z t ≤ 1 :=
  Tool.Hyb.val_le_one _ _ (fun _ _ => h1 ..) _ _
theorem sets_gate (rid a u out i) (m : PadLayer.Reply (Ask.gate rid a u out)) :
    (if m.isSome then l ++ [(a.t.old, i)] else l).map (·.1) = ran (.gate rid a u out) m (l.map (·.1)) := by
  cases m
  exacts [rfl, List.map_append]
end MoulinUnaided.Whole.CheckKeys
