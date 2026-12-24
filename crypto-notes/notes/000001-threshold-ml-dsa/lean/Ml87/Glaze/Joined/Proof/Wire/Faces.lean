import Ml87.Glaze.Joined.Proof.Engine.Hosted
import Ml87.Glaze.Joined.Proof.Wire.Below
-- A copy of `Glaze.Joined.Proof.Wire.Faces` at the constants of ML-DSA-87.
/-! # The channel code, the parties, the compiler and the network under another face -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Faces
open Common Function Classical
open Moulin.Engine (Setup Face Mode World Crs Top Mid advance inTop PartyProg)
open MoulinUnaided.Joined (ofCoins_bind')

section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → Prog Q' R' (R x)}
/-- The program `p` under the calls `h` is `q`. -/
def Via (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (q : Prog Q' R' α) : Prop := p.via h = q
theorem Via.pure (a : α) : Via h (pure a) (pure a) := rfl
theorem Via.sample (l : PMF α) : Via h (sample l) (sample l) := rfl
theorem Via.ask (x : Q) : Via h (.ask x .ret) (h x) := via_call ..
theorem Via.bind {p q} {f : α → Prog Q R β} {g} (a : Via h p q) (b : ∀ x, Via h (f x) (g x)) : Via h (p >>= f) (q >>= g) := (via_bind ..).trans (congrArg₂ _ a (funext b))
theorem Via.map {p q} (f : α → β) (a : Via h p q) : Via h (f <$> p) (f <$> q) := (via_map ..).trans (congrArg _ a)
theorem Via.ite {c : Prop} {i : Decidable c} {p p' : Prog Q R α} {q q'} (a : Via h p q) (b : Via h p' q') : Via h (@ite _ c i p p') (@ite _ c i q q') := by cases i <;> assumption
theorem Via.right {p : Prog Q R α} {q q'} (a : Via h p q) (e : q = q') : Via h p q' := e ▸ a
theorem Via.eq {p : Prog Q R α} {q} (a : Via h p q) : p.via h = q := a
theorem Via.mapM {f : α → Prog Q R β} {g} (a : ∀ x, Via h (f x) (g x)) (l : List α) : Via h (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact .pure _
  | cons x l ih => rw [List.mapM_cons, List.mapM_cons]; exact (a x).bind fun _ => ih.bind fun _ => .pure _
end
attribute [local irreducible] Via
section
variable {G : Setup} {Φ : Suite G} {F₀ F : Face G} {α : Type} (v : F.W) (t : F.T → F₀.T)
/-- A call of the channel code under the face `F`. -/
def toOp : (y : Op F₀ ⊕ Prim Φ) → Code F Φ (Two (Op.Ans F₀) (Prim.Ans Φ) y)
  | .inl (.base _) => pure none | .inl .look => op .look | .inl (.start j a W) => op (.start j a W) | .inl (.step c r held u y) => op (.step c r held u y)
  | .inl (.pass c _) => (·.map t) <$> op (.pass c v) | .inr y => prim y
variable {v t}
theorem via_prim (x : Prim Φ) : Via (toOp v t) (prim x) (prim x) := .ask (Sum.inr x)
theorem via_look : Via (toOp (Φ := Φ) v t) (op .look) (op .look) := .ask (Sum.inl Op.look)
theorem via_tested (i e d x tags) : Via (toOp (Φ := Φ) v t) (tested i e d x tags) (tested i e d x tags) := .map _ (.mapM (fun _ => by exact via_prim _) _)
theorem via_hear (i d r sum tags) : ∀ e, Via (toOp (Φ := Φ) v t) (hear i d r sum tags e) (hear i d r sum tags e)
  | none => .pure _
  | some _ => (via_tested ..).bind fun _ => .ite (.ite
      ((via_prim _).bind fun | none => .pure _ | some _ => .ite ((via_prim _).bind fun _ => .pure _) (.pure _))
      (.ite ((via_prim _).bind fun _ => .pure _) (.pure _))) (.pure _)
theorem via_emit (i d m) : Via (toOp (Φ := Φ) v t) (emit i d m) (emit i d m) := by
  unfold emit
  cases m.echo with
  | none => exact .pure _
  | some e =>
    refine .ite (.bind (.map _ (via_prim _)) fun _ => ?_) ?_
    all_goals exact (Via.mapM (fun _ => by exact via_prim _) _).bind fun _ => .ite ((Via.mapM (fun _ => by exact via_prim _) _).bind fun _ => .pure _) (.pure _)
variable (L : Limits) (W₀) (w : Desk G)
theorem wire_start (j a) : Via (toOp (Φ := Φ) v t) (wire L W₀ (.start j a) w) (wire L W₀ (.start j a) w) := by
  simp only [wire]
  refine Via.bind via_look fun l => ?_
  cases w.matrices L W₀ a with
  | none => exact .pure _
  | some W => exact .ite ((Via.ask (Sum.inl (Op.start j a W))).bind fun | none => .pure _ | some _ => .pure _) (.pure _)
theorem wire_begin (c ns) : Via (toOp (Φ := Φ) v t) (wire L W₀ (.begin c ns) w) (wire L W₀ (.begin c ns) w) := by
  simp only [wire]
  refine Via.bind via_look fun l => ?_
  rcases l[c]? with _ | ⟨i, d, e⟩
  · exact .pure _
  · exact .ite ((Via.map _ (.mapM (fun _ => by exact .ite (.map _ (via_prim _)) (.pure _)) _)).bind fun _ => .pure _) (.pure _)
theorem wire_reply (c r held sum tags) : Via (toOp (Φ := Φ) v t) (wire L W₀ (.reply c r held sum tags) w) (wire L W₀ (.reply c r held sum tags) w) := by
  simp only [wire]
  refine Via.bind via_look fun l => ?_
  rcases l[c]? with _ | ⟨i, d, e⟩
  · exact .pure _
  dsimp only
  rcases w.nonces c with _ | ns
  · exact .pure _
  refine .ite ((via_hear ..).bind fun u => ?_) (.pure _)
  rcases u with _ | ⟨u, y⟩
  · exact .pure _
  exact (Via.ask (Sum.inl (Op.step c _ held u.1 y))).bind fun | none => .pure _ | some _ => (via_emit ..).bind fun _ => .pure _
theorem wire_pass (c v₀ tags) : Via (toOp (Φ := Φ) v t) (wire L W₀ (.pass c v₀ tags) w) ((fun y => (y.1.map t, y.2)) <$> wire L W₀ (.pass c v tags) w) := by
  simp only [wire]
  refine Via.right (Via.bind via_look fun l => ?_) (_root_.map_bind ..).symm
  rcases l[c]? with _ | ⟨i, d, e⟩
  · exact .pure _
  dsimp only
  split
  swap; · exact .pure _
  refine Via.right (Via.bind (via_tested ..) fun ok => ?_) (_root_.map_bind ..).symm
  split
  · exact Via.right (Via.map _ (.ask (Sum.inl (Op.pass c v₀)))) (by simp only [toOp, Functor.map_map])
  · exact .pure _

variable (v t) in
/-- A move of the network under the face `F`. -/
def toMove : (y : Moulin.Engine.Move F₀) → Net F y.Reply
  | .base _ => pure none | .start j a => move (.start j a) | .look => move .look | .coin e d => move (.coin e d) | .pass c _ => (·.map t) <$> move (.pass c v)
  | .reply c r held off => move (.reply c r held off) | .audit c => move (.audit c)
theorem via_tossing (S x z) : Via (toMove v t) (tossing (Γ := Φ) L S x z) (tossing L S x z) := by
  rcases x with _ | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact .sample _
  simp only [tossing]
  split
  · exact (Via.ask (Moulin.Engine.Move.coin e d)).bind fun _ => (Via.ask Moulin.Engine.Move.look).bind fun _ => (Via.sample _).bind fun _ => (Via.sample _).bind fun _ => .sample _
  · exact .sample _
theorem compiling_op (S) (y : Op F₀ ⊕ Prim Φ) (z) : (toOp v t y).serve (compiling L S) z = (compiling (F := F₀) L S y z).via (toMove v t) := by
  refine Eq.symm (Via.eq ?_)
  rcases y with y | y
  · cases y with
    | base x => exact .map _ (.map _ (.ask (Moulin.Engine.Move.base x)))
    | look => exact Via.right (Via.map _ (.map _ (.ask Moulin.Engine.Move.look))) (serve_call (compiling L S) (.inl .look) z).symm
    | start j a W =>
      exact Via.right (Via.map _ ((Via.ask Moulin.Engine.Move.look).bind fun _ => (Via.ask (Moulin.Engine.Move.start j a)).bind fun _ => .pure _)) (serve_call (compiling L S) (.inl (.start j a W)) z).symm
    | step c r held u y =>
      refine Via.right (Via.map _ ((Via.ask (Moulin.Engine.Move.reply c r held y)).bind fun _ => (Via.ask Moulin.Engine.Move.look).bind fun l => ?_)) (serve_call (compiling L S) (.inl (.step c r held u y)) z).symm
      rcases l[c]? with _ | ⟨i, d, e⟩ <;> exact .pure _
    | pass c v₀ =>
      refine Via.right (Via.map _ (.map _ (.ask (Moulin.Engine.Move.pass c v₀)))) (.symm ((serve_map ..).trans ((congrArg _ (serve_call (compiling L S) (.inl (.pass c v)) z)).trans ?_)))
      simp only [compiling, relay, toMove, Functor.map_map]
  · refine Via.right (Via.map _ ?_) (serve_call (compiling L S) (.inr y) z).symm
    cases y
    exacts [.ite (.pure _) (.map _ (.sample _)), .pure _, .ite (.pure _) (.map _ (.sample _)), .pure _, .map _ (via_tossing ..), .pure _]
end

section
variable {G : Setup} {F₀ F : Face G} {α : Type} {h : (y : Top F₀) → Prog (Top F) (Top.Reply F) (y.Reply F₀)} (hd : ∀ e l, h (.draw e l) = call (R := Top.Reply F) (.draw e l))
include hd
theorem via_advance (e : Bool) (p : PartyProg G α) : (ofCoins (advance (F := F₀) e p)).via h = ofCoins (advance (F := F) e p) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => cases x with
    | draw l => exact (congrArg (· >>= _) (hd e l)).trans (congrArg (Prog.ask _) (funext ih))
    | send m => rfl
variable {μ₀ : Mode F₀} {μ : Mode F} (he : μ₀.exact = μ.exact) (hs : μ₀.stops = μ.stops)
include he hs
theorem via_settle (w : World G) (c a p) : (ofCoins (w.settle μ₀ c a p)).via h = ofCoins (w.settle μ c a p) := by
  have e : w.after μ₀ c a = w.after μ c a := by funext y; unfold World.after; rw [hs]
  rw [Moulin.Engine.settle_eq, Moulin.Engine.settle_eq, ofCoins_map, ofCoins_map, via_map, via_advance hd, he, e]
variable {ρ : Moulin.Engine.Rules G} {s : Crs G} (hc : μ₀.code = μ.code)
include hc
theorem via_start (j a) (w : World G) : (ofCoins (Moulin.Engine.answer ρ s μ₀ (.start j a) w)).via h = ofCoins (Moulin.Engine.answer ρ s μ (.start j a) w) := by
  by_cases q : w.Starts ρ j a
  swap; · rw [Moulin.Engine.answer_start_not _ _ _ q, Moulin.Engine.answer_start_not _ _ _ q]; rfl
  rw [Moulin.Engine.answer_start _ _ _ q, Moulin.Engine.answer_start _ _ _ q, ofCoins_bind', ofCoins_bind', via_bind, via_advance hd, he]
  refine bind_congr fun | .inl x => ?_ | .inr _ => rfl
  dsimp only
  rw [show μ.steps ρ s w.runs.length j a x = μ₀.steps ρ s w.runs.length j a x by unfold Mode.steps; rw [hc]]
  exact via_settle hd he hs ..
omit hc
variable (hr : μ₀.read = μ.read) (hp : μ₀.points = μ.points) (ht : ∀ a u, (ofCoins (inTop F₀ (F₀.box none (.toss a u)))).via h = ofCoins (inTop F (F.box none (.toss a u))))
include hp ht
omit hd he hs in
theorem via_four (w : World G) (d) : (ofCoins (w.four μ₀ d)).via h = ofCoins (w.four μ d) := by
  unfold World.four
  cases w.fours.lookup d.near
  · rw [ofCoins_map, ofCoins_map, via_map, ht, hp]
  · rfl
include hr in
theorem via_reply (c x held off) (w : World G) : (ofCoins (Moulin.Engine.answer ρ s μ₀ (.reply c x held off) w)).via h = ofCoins (Moulin.Engine.answer ρ s μ (.reply c x held off) w) := by
  by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
  · rw [Moulin.Engine.answer_reply_idle _ _ _ _ _ _ hi, Moulin.Engine.answer_reply_idle _ _ _ _ _ _ hi]; rfl
  push Not at hi
  obtain ⟨a, ha, hw⟩ := hi
  obtain ⟨⟨e, f⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  rw [Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw, Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw]
  split
  swap; · rfl
  have hh (w : World G) : w.heard μ₀ a e x off = w.heard μ a e x off := by unfold World.heard; rw [hr]
  have hg (w : World G) (g) : w.got μ₀ a e x held off g = w.got μ a e x held off g := by unfold World.got; rw [hh]
  rw [ofCoins_bind', ofCoins_bind', via_bind]
  simp only [hh, hg, via_settle hd he hs]
  unfold World.fourFor
  split
  · rw [via_four hp ht]
  · rfl
omit hd he hs in
theorem via_coin (e d) (w : World G) : (ofCoins (Moulin.Engine.answer ρ s μ₀ (.coin e d) w)).via h = ofCoins (Moulin.Engine.answer ρ s μ (.coin e d) w) := by
  simp only [Moulin.Engine.answer]
  split_ifs
  · rw [ofCoins_map, ofCoins_map, via_map, via_four hp ht]
  · rfl
  · rfl
omit hd he hs hp ht in
theorem via_pass {t : F.T → F₀.T} {v₀ v} (hq : ∀ w c a, (ofCoins (μ₀.pass w c a v₀)).via h = (·.map t) <$> ofCoins (μ.pass w c a v)) (c) (w : World G) :
    (ofCoins (Moulin.Engine.answer ρ s μ₀ (.pass c v₀) w)).via h = (fun y => (y.1.map t, y.2)) <$> ofCoins (Moulin.Engine.answer ρ s μ (.pass c v) w) := by
  simp only [Moulin.Engine.answer]
  rcases w.runs[c]? with _ | a
  · rfl
  dsimp only
  split
  · simp only [ofCoins_map, via_map, hq, Functor.map_map, Option.isSome_map]
  · rfl
end
section
variable {G : Setup} {F₀ F : Face G} (v : F.W) (t : F.T → F₀.T) (b : (x : F₀.Q) → Prog (Top F) (Top.Reply F) (F₀.R x))
/-- What the runs ask of the game around them, under the face `F`. -/
def toTop : (y : Top F₀) → Prog (Top F) (Top.Reply F) (y.Reply F₀)
  | .base x => b x | .draw e l => call (R := Top.Reply F) (.draw e l) | .enter _ e => (·.map t) <$> call (R := Top.Reply F) (.enter v e)
variable {v t b} {ρ : Moulin.Engine.Rules G} {s : Crs G} {Φ : Suite G}
theorem toTop_draw (e l) : toTop v t b (.draw e l) = call (R := Top.Reply F) (.draw e l) := rfl
theorem via_real (v₀) (w : World G) (c a) : (ofCoins ((Moulin.Engine.real ρ s : Mode F₀).pass w c a v₀)).via (toTop v t b) = (·.map t) <$> ofCoins ((Moulin.Engine.real ρ s : Mode F).pass w c a v) := by
  simp only [Moulin.Engine.real]
  cases w.entry ρ s a
  exacts [rfl, via_call (toTop v t b) (.enter v₀ _)]
theorem parties_op (y : Op F₀) (hy : ∀ x, y ≠ .base x) {σ O : Type} {RO : O → Type} {k : (y : Op F ⊕ Prim Φ) → Parties G × σ → Prog O RO (Two (Op.Ans F) (Prim.Ans Φ) y × Parties G × σ)}
    {h : (y : Top F) → σ → Prog O RO (y.Reply F × σ)} (e : ∀ y u, k (.inl y) u = (fun x => (x.1.1, x.1.2, x.2)) <$> (ofCoins (parties ρ s y u.1)).serve h u.2) (u) :
    (toOp v t (.inl y)).serve k u = (fun x => (x.1.1, x.1.2, x.2)) <$> ((ofCoins (parties ρ s y u.1)).via (toTop v t b)).serve h u.2 := by
  cases y with
  | base x => exact absurd rfl (hy x)
  | look => exact (serve_call k (.inl .look) u).trans (e ..)
  | start j a W =>
    refine (serve_call k (.inl (.start j a W)) u).trans ((e ..).trans (congrArg (_ <$> Prog.serve h · u.2) (.symm ?_)))
    simp only [parties, Parties.run, ofCoins_map, via_map]
    exact congrArg _ (via_start toTop_draw (by rfl) (by rfl) (by rfl) ..)
  | step c r held x y =>
    refine (serve_call k (.inl (.step c r held x y)) u).trans ((e ..).trans (congrArg (_ <$> Prog.serve h · u.2) (.symm ?_)))
    simp only [parties]
    rcases u.1.runs[c]? with _ | a
    · rfl
    dsimp only
    rcases a.wait with _ | ⟨e, f⟩
    · rfl
    simp only [Parties.run, ofCoins_map, via_map]
    exact congrArg _ (via_settle toTop_draw (by rfl) (by rfl) ..)
  | pass c v₀ =>
    refine (serve_map ..).trans ((congrArg _ ((serve_call k (.inl (.pass c v)) u).trans (e ..))).trans ?_)
    simp only [parties]
    rcases u.1.runs[c]? with _ | a
    · rfl
    dsimp only
    split
    · simp only [ofCoins_map, via_map, via_real, serve_map, Functor.map_map, Option.isSome_map]
    · rfl
variable {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Moulin.Engine.Trapdoor G} {i : ℕ}
theorem shared_move (no : ∀ x, ¬ F₀.outer x) (ht : ∀ a u, (ofCoins (inTop F₀ (F₀.box none (.toss a u)))).via (toTop v t b) = ofCoins (inTop F (F.box none (.toss a u))))
    (hf : ∀ v₀ a u out, (ofCoins (inTop F₀ (F₀.box (some v₀) (.final a u out)))).via (toTop v t b) = (·.map t) <$> ofCoins (inTop F (F.box (some v) (.final a u out))))
    (y : Moulin.Engine.Move F₀) (w : World G) : (toMove v t y).serve (fun y w => ofCoins (Engine.Shared.answer ρ S (Engine.Shared.hybrid ρ S π i) y w)) w =
      (ofCoins (Engine.Shared.answer ρ S (Engine.Shared.hybrid ρ S π i) y w)).via (toTop v t b) := by
  cases y <;> simp only [toMove, move, serve_map, serve_call, serve_pure, Engine.Shared.answer]
  · simp only [Moulin.Engine.answer, if_neg (no _)]; rfl
  · exact (via_start (F₀ := F₀) (F := F) (μ₀ := Engine.Shared.hybrid ρ S π i) (μ := Engine.Shared.hybrid ρ S π i) toTop_draw rfl rfl rfl _ _ w).symm
  · rfl
  · split
    exacts [rfl, (via_coin (by rfl) ht ..).symm]
  · refine (via_pass (fun w c a => ?_) ..).symm
    simp only [Engine.Shared.hybrid]
    split
    swap; · exact via_real ..
    unfold World.finalCall
    rcases a.kept with _ | κ
    · rfl
    dsimp only
    rcases κ.out with _ | out
    exacts [rfl, hf ..]
  · exact (via_reply toTop_draw (by rfl) (by rfl) (by rfl) (by rfl) ht ..).symm
  · rfl
end
end MoulinUnaided.EngineWire.Faces

namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Moulin.Engine (Face)
open MoulinUnaided.EngineWire (Suite wire)
open MoulinUnaided.EngineWire.Faces
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {F₀ F : Face (setup Γ C)}
theorem act_via (v₀ : F₀.W) (v : F.W) (t : F.T → F₀.T) (L W₀) (x : Act Φ) (w) :
    ((x.on v₀).serve (wire L W₀) w).via (toOp v t) = (x.on v).serve (wire L W₀) w := by
  cases x <;> simp only [Act.on, serve_call, serve_map, via_map]
  · exact (wire_start (v := v) (t := t) L W₀ w _ _).eq
  · exact (wire_begin (v := v) (t := t) L W₀ w _ _).eq
  · exact (wire_reply (v := v) (t := t) L W₀ w _ _ _ _ _).eq
  · rw [(wire_pass ..).eq, Functor.map_map]; simp only [Option.map_map]
  · exact (Via.map _ (via_prim _)).eq
  · exact (Via.map _ (via_prim _)).eq

end Glaze.Game.Joined.OnEngine.Wire
