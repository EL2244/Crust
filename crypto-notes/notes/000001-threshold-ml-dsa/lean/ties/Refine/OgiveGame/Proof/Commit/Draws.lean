import Refine.OgiveGame.Proof.Commit.Parts
import Ogive.Proof.Shared.Eval
/-! # The draws of a block -/
noncomputable section
namespace Refine.Ogive.Play.Committing
open Classical Finset Function Common
open Common.Hop (eval)
open _root_.Ogive (Hash below stream drawn ownValues eval_drawn eval_stream eval_nonce)
variable {f : Shape} {Y : Setup f} (W : World Y)

theorem reads (n : ℕ) : Reads (W.K.φ W.g n) n W.g := W.K.reads _ _ W.drawn
theorem three_iff : formOf f = .three ↔ f = .three := by rcases f with _ | _ | _ <;> simp [formOf]
theorem mem_own (p : Fin f.places) (e : Fin f.groups) : e ∈ own f p ↔ f.Holds p e := by
  cases f with
  | three => revert p e; simp only [own, _root_.Ogive.Form.Holds]; decide
  | pairs s => simp [own, _root_.Ogive.Form.Holds, Ogive.Pairs.groupOf, Fin.ext_iff, eq_comm]
theorem mapM_all {α β : Type} (x : α → Option β) (Q : α → β → Prop) (l : List α) (h : ∀ e ∈ l, ∃ d ∈ x e, Q e d) :
    ∃ ds, l.mapM x = some ds ∧ List.Forall₂ (fun d e => Q e d) ds l := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons a l ih =>
    obtain ⟨d, hd, q⟩ := h a List.mem_cons_self
    obtain ⟨ds, e, r⟩ := ih fun e m => h e (List.mem_cons_of_mem _ m)
    exact ⟨d :: ds, by rw [List.mapM_cons, Option.mem_def.1 hd, e]; rfl, .cons q r⟩
theorem mapM_fail {α β : Type} (x : α → Option β) (l : List α) (h : ∃ e ∈ l, x e = none) : l.mapM x = none := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨e, m, z⟩ := h
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [z]; rfl
    · rw [ih ⟨e, m, z⟩]; cases x a <;> rfl

variable (pid : Hash) (P : Held Y)
/-- The link of a group of the pool. -/
abbrev linkOf (e : Fin f.groups) : Link := link (W.g (.inr (.inr (.pool (P.S.group e) pid)))) pid (P.S.group e)
/-- What DrawnIs says of one group. -/
def DrawnAt (j : ℕ) (d : Ogive.Drawn) (e : Fin f.groups) : Prop :=
  eval W.g (_root_.Ogive.nonce W.a.2 pid P.S P.toss j e) = some d.y ∧
  (f = .three → ∃ ξ ∈ eval W.g (stream pid P.S e (.noise P.toss j)), ∀ y c X, Y.ρ.count y c X d.noise = Y.Γ.D.count ξ y c X) ∧
  (f ≠ .three → d.coins = eval W.g (stream pid P.S e (.accept j)))
theorem draw_rel {j : ℕ} (hj : j < 2 ^ 16) (e : Fin f.groups) :
    Option.Rel (fun d v => DrawnAt W pid P j d.1 e ∧ Shows d.2 v)
      (draw (W.K.φ W.g 0) (Y.group W.a W.t) (linkOf W pid P e) (bits P.toss) j) (eval W.g (drawn W.a.2 pid P.S P.toss j e).run) := by
  have point (x) : Streams (W.K.φ W.g 0) 0 (linkOf W pid P e) x (eval W.g (stream pid P.S e x)) :=
    eval_stream W.g pid P.S e x ▸ (reads W 0).1 (.stream (W.g (.inr (.inr (.pool (P.S.group e) pid)))) pid (P.S.group e) x)
  have hn := point (.nonce P.toss j) hj W.a.2
  have hx := point (.noise P.toss j)
  have ha := point (.accept j) hj
  rw [← eval_nonce] at hn
  unfold DrawnAt
  rw [eval_drawn, draw]
  generalize eval W.g (_root_.Ogive.nonce W.a.2 pid P.S P.toss j e) = o at hn ⊢
  show Option.Rel _ ((nonce (W.K.φ W.g 0) Y.ρ W.a.2 (linkOf W pid P e) (bits P.toss) j).bind _) _
  generalize nonce (W.K.φ W.g 0) Y.ρ W.a.2 _ (bits P.toss) j = u at hn ⊢
  rcases u with _ | u <;> rcases o with _ | y <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hn
  · exact .none
  obtain ⟨rfl, hw⟩ := Prod.mk.inj (Option.some.inj hn)
  have hw : Shows u.w (Y.Γ.ρ.value (image W.a.2 u.y)) := congrFun hw
  simp only [Option.bind_some]
  by_cases c : f = .three
  · rw [if_pos (show (Y.group W.a W.t).τ.form = .three from three_iff.2 c)]
    replace hx := hx c hj
    generalize noise (W.K.φ W.g 0) _ (bits P.toss) j = z at hx ⊢
    generalize eval W.g (stream pid P.S e (.noise P.toss j)) = ξ at hx ⊢
    cases hx with
    | none => rw [if_pos ⟨c, rfl⟩]; exact .none
    | some r => rw [if_neg (by simp)]; exact .some ⟨⟨rfl, fun _ => ⟨_, rfl, r⟩, fun n => absurd c n⟩, hw⟩
  · rw [if_neg (show ¬ (Y.group W.a W.t).τ.form = .three from mt three_iff.1 c), if_neg fun h => c h.1]
    exact .some ⟨⟨rfl, fun h => absurd h c, fun _ => ha⟩, hw⟩

variable {W pid P} {x : Pool}
  (hl : x.links = (own f P.p).map (linkOf W pid P)) (ht : x.toss = bits P.toss) (hp : x.p = P.p) {j : ℕ} (hj : j < 2 ^ 16)
include hl ht hj
theorem attempt_none (pad : List ℕ) (h : ∃ e, f.Holds P.p e ∧ eval W.g (drawn W.a.2 pid P.S P.toss j e).run = none) :
    attempt (W.K.φ W.g 0) (Y.group W.a W.t) x j pad = none := by
  obtain ⟨e, he, z⟩ := h
  have := draw_rel W pid P hj e
  rw [z] at this
  rw [attempt, hl, ht, List.mapM_map, mapM_fail _ _ ⟨e, (mem_own ..).2 he, ?_⟩]; · rfl
  generalize h : draw _ _ _ _ _ = o at this
  cases this; exact h
include hp
theorem attempt_some (pad : Y.Γ.ρ.Half) (v : Fin f.groups → Y.Γ.ρ.Value)
    (h : ∀ e, f.Holds P.p e → eval W.g (drawn W.a.2 pid P.S P.toss j e).run = some (v e)) :
    ∃ d, attempt (W.K.φ W.g 0) (Y.group W.a W.t) x j (vals pad) = some (d, Y.ρ.enc (vals (Y.Γ.ρ.part f v P.p + pad))) ∧ DrawnIs W pid P j d := by
  obtain ⟨ds, e, r⟩ := mapM_all (fun e => draw (W.K.φ W.g 0) (Y.group W.a W.t) (linkOf W pid P e) (bits P.toss) j)
    (fun e d => DrawnAt W pid P j d.1 e ∧ Shows d.2 (v e)) (own f P.p) fun e m => by
      have := draw_rel W pid P hj e
      rw [h e ((mem_own ..).1 m)] at this
      generalize draw _ _ _ _ _ = o at this
      cases this with | some r => exact ⟨_, rfl, r⟩
  refine ⟨ds.map (·.1), ?_, List.forall₂_map_left_iff.2 (r.imp fun _ _ h => h.1)⟩
  have s := partAt_eq f P.p v (ds.map (·.2)) (List.forall₂_map_left_iff.2 (r.imp fun _ _ h => h.2))
  have ne : ds ≠ [] := by rintro rfl; cases f <;> cases r
  rw [attempt, hl, ht, List.mapM_map, Function.comp_def, e, hp, ← plus_vals, ← s]
  obtain ⟨a, ds, rfl⟩ := List.exists_cons_of_ne_nil ne
  have : ((a :: ds).map (·.2)).getLast! = (a :: ds).getLast!.2 := by
    rw [List.getLast!_eq_getLast?_getD, List.getLast!_eq_getLast?_getD, List.getLast?_map, List.getLast?_eq_getLast (List.cons_ne_nil _ _)]; rfl
  rw [this]; rfl
end Refine.Ogive.Play.Committing
