import Potluck.Threshold.Defs
/-! # Game 2 does not notice when its masks are sampled -/
namespace Faest.Thr.Masks
open Prog hiding pure bind
open Group
set_option linter.unusedSectionVars false

section
variable {κ β : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ] [Enum β] [Nonempty β] {m : Nat} (H : Query → BitVec m)

theorem lookup_cons' (x y : κ) (b : β) (tb : List (κ × β)) :
    ((y, b) :: tb).lookup x = if x = y then some b else tb.lookup x := by
  by_cases h : x = y
  · simp [h]
  · rw [List.lookup_cons, beq_false_of_ne h, ite_eq_right h]

/-- A function of a lazily sampled table that is unchanged by sampling an entry early. -/
structure Lazy (f : List (κ × β) → Rat) : Prop where
  ext : ∀ tb tb', (∀ x, tb.lookup x = tb'.lookup x) → f tb = f tb'
  early : ∀ tb x, tb.lookup x = none → f tb = avg fun b => f ((x, b) :: tb)

theorem Lazy.const (a : Rat) : Lazy fun _ : List (κ × β) => a := ⟨fun _ _ _ => rfl, fun _ _ _ => (avg_const a).symm⟩

theorem Lazy.avg {E : Type} [Enum E] {f : E → List (κ × β) → Rat} (h : ∀ e, Lazy (f e)) :
    Lazy fun tb => avg fun e => f e tb :=
  ⟨fun _ _ e => avg_congr fun a => (h a).ext _ _ e, fun _ _ e =>
    (avg_congr fun a => (h a).early _ _ e).trans (avg_comm _)⟩

theorem Lazy.ex {α : Type} (p : Prog (RO m) α) {f : α → List (κ × β) → Rat} (h : ∀ a, Lazy (f a)) :
    Lazy fun tb => ex H p fun a => f a tb := by
  induction p with
  | pure a => exact h a
  | unif k g ih => simp only [ex_unif]; exact Lazy.avg ih
  | query q g ih => exact ih (H q)

theorem ex_hit {draw : Prog (RO m) β} {x : κ} {tb b} (h : List.lookup x tb = some b) (f) :
    ex H (lazily draw x tb) f = f (b, tb) := by
  simp only [lazily, h]; rfl

theorem Lazy.lazily {draw : Prog (RO m) β} (hd : ∀ f, Thr.ex H draw f = Faest.avg f) (y : κ)
    {f : β × List (κ × β) → Rat} (h : ∀ b, Lazy fun tb => f (b, tb)) : Lazy fun tb => Thr.ex H (lazily draw y tb) f := by
  have miss {tb} (e : List.lookup y tb = none) : Thr.ex H (Group.lazily draw y tb) f = Faest.avg fun b => f (b, (y, b) :: tb) := by
    simp only [Group.lazily, e, bind_eq, pure_eq, ex_bind, ex_pure, hd]
  refine ⟨fun tb tb' e => ?_, fun tb x e => ?_⟩
  · cases hy : tb.lookup y with
    | some b => rw [ex_hit H hy, ex_hit H ((e y).symm.trans hy)]; exact (h b).ext _ _ e
    | none =>
      rw [miss hy, miss ((e y).symm.trans hy)]
      exact avg_congr fun b => (h b).ext _ _ fun x => by simp only [lookup_cons', e]
  by_cases hx : y = x
  · subst hx
    rw [miss e]; exact avg_congr fun b => (ex_hit H (by rw [lookup_cons', ite_eq_left rfl]) f).symm
  have keep (b) : ((x, b) :: tb).lookup y = tb.lookup y := by rw [lookup_cons', ite_eq_right hx]
  cases hy : tb.lookup y with
  | some b =>
    rw [ex_hit H hy]
    exact ((h b).early _ _ e).trans (avg_congr fun c => (ex_hit H ((keep c).trans hy) f).symm)
  | none =>
    rw [miss hy, avg_congr fun c => miss ((keep c).trans hy), avg_comm]
    refine avg_congr fun b => ((h b).early _ x (by rw [lookup_cons', ite_eq_right (Ne.symm hx), e])).trans
      (avg_congr fun c => (h b).ext _ _ fun z => ?_)
    simp only [lookup_cons']
    by_cases e1 : z = x <;> simp [e1, Ne.symm hx]
end

variable {G : Group} (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P)

abbrev Ms (G : Group) := G.Party × G.Party → G.Word

def block (r : Request G) (l : List (G.Party × G.Party)) (c : Ms G) (tb : Edges G) : Edges G :=
  l.foldr (fun p tb => ((r, p), c p) :: tb) tb

theorem lookup_block (r : Request G) (l c tb r' p) :
    (block r l c tb).lookup (r', p) = if r' = r ∧ p ∈ l then some (c p) else tb.lookup (r', p) := by
  induction l with
  | nil => simp [block]
  | cons a l ih =>
    rw [show block r (a :: l) c tb = ((r, a), c a) :: block r l c tb from rfl, lookup_cons', ih]
    by_cases e1 : r' = r <;> by_cases e2 : p = a <;> simp [e1, e2]

theorem Lazy.fill {f : Edges G → Rat} (h : Lazy f) {r tb} (hr : ∀ p, List.lookup (r, p) tb = none) (l) :
    f tb = Faest.avg fun c : Ms G => f (block r l c tb) := by
  induction l with
  | nil => exact (avg_const _).symm
  | cons a l ih =>
    rw [ih]
    by_cases ha : a ∈ l
    · refine avg_congr fun c => h.ext _ _ fun ⟨r', p⟩ => ?_
      by_cases e : p = a <;> simp [lookup_block, e, ha]
    · rw [avg_upd a fun c : Ms G => f (block r (a :: l) c tb)]
      refine avg_congr fun c => (h.early _ (r, a) (by rw [lookup_block, ite_eq_right (fun e => ha e.2), hr])).trans
        (avg_congr fun b => h.ext _ _ fun ⟨r', p⟩ => ?_)
      rw [lookup_cons', lookup_block, lookup_block]
      by_cases e1 : r' = r <;> by_cases e2 : p = a <;> simp [e1, e2, upd_same, upd_ne]

theorem ex_word (f : G.Word → Rat) : ex H (vec GF.random _) f = avg f := ((samples_random _).vec _).ex H f

theorem lazy_edges (r i l) {f : List G.Word × Edges G → Rat} (h : ∀ ws, Lazy fun tb => f (ws, tb)) :
    Lazy fun tb => ex H (edgesOf G r i l tb) f := by
  induction l generalizing f with
  | nil => exact h []
  | cons j l ih =>
    simp only [edgesOf, bind_eq, pure_eq, ex_bind, ex_pure]
    exact Lazy.lazily H (ex_word H) _ fun w => ih (f := fun a => f (w :: a.1, a.2)) fun ws => h (w :: ws)

theorem ex_edges {r tb} {c : Ms G} (h : ∀ p, List.lookup (r, p) tb = some (c p)) (i l f) :
    ex H (edgesOf G r i l tb) f = f (l.map fun j => c (G.pair i j), tb) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => simp only [edgesOf, bind_eq, pure_eq, ex_bind, ex_pure, ex_hit H (h _), ih, List.map_cons]

theorem lazy_mid (q : MidQ G) {f : G.MidApi.R q × Mid G → Rat} (h : ∀ a b v, Lazy fun tb => f (a, ⟨b, v, tb⟩)) (b v) :
    Lazy fun tb => ex H (mid G k pk q ⟨b, v, tb⟩) f := by
  cases q with
  | base q =>
    simp only [mid, bind_eq, pure_eq, ex_bind, ex_pure]
    exact Lazy.ex H _ fun a : G.BaseR q × Base G => h a.1 a.2 v
  | mask r i j =>
    simp only [mid]
    by_cases c : i ∉ b.corrupt
    · simp only [ite_eq_left c]; exact h _ _ _
    · simp only [ite_eq_right c, bind_eq, pure_eq, ex_bind, ex_pure]
      exact Lazy.lazily H (ex_word H) _ fun w => h w b v
  | round1 sid i Q msg =>
    simp only [mid]
    cases b.sessions.lookup sid with
    | none => exact h _ _ _
    | some e =>
      dsimp only
      by_cases c : i ∈ b.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q
      · simp only [ite_eq_left c]; exact h _ _ _
      simp only [ite_eq_right c, bind_eq, pure_eq, ex_bind]
      refine Lazy.ex H _ fun mu => ?_
      by_cases c : (G.records && v.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu) = true
      · simp only [ite_eq_left c]; exact h _ _ _
      · simp only [ite_eq_right c, ex_bind, ex_pure]
        exact lazy_edges H _ _ _ fun ws => by dsimp only; exact h _ _ _

theorem lazy_run {α : Type} (F : α → Base G → List (Vote G) → Rat) (B : Prog G.MidApi α) (b v) :
    Lazy fun tb => ex H (B.simulate (mid G k pk) ⟨b, v, tb⟩) fun r => F r.1 r.2.base r.2.votes := by
  induction B generalizing b v with
  | pure a => exact Lazy.const (F a b v)
  | unif n g ih => simp only [simulate_unif, ex_unif]; exact Lazy.avg fun i => ih i b v
  | query q g ih => simp only [simulate_query, ex_bind]; exact lazy_mid H k pk q (by intro a b v; exact ih a b v) b v

/-- Corruptions and sessions are never undone. -/
structure Grows (b b' : Base G) : Prop where
  corrupt : ∀ i ∈ b.corrupt, i ∈ b'.corrupt
  sessions : ∀ sid, (b.sessions.lookup sid).isSome → b'.sessions.lookup sid = b.sessions.lookup sid

theorem all_then {S : Sig} {α β : Type} {P : β → Prop} (p : Prog S α) {f : α → Prog S β} (h : ∀ a, All P (f a)) :
    All P (p.bind f) := all_bind.2 (all_of_forall h p)

theorem base_grows (q : BaseQ G) (b : Base G) : All (fun r => Grows b r.2) (base G k pk q b) := by
  have same (l) : Grows b { b with signed := l } := ⟨fun _ => id, fun _ _ => rfl⟩
  cases q <;> simp only [base, bind_eq, pure_eq]
  case ro => exact all_then _ fun _ => same _
  case sign => exact all_then _ fun _ => same _
  case reveal => exact same _
  case corrupt =>
    split
    · exact same _
    · exact ⟨fun _ => List.mem_cons_of_mem _, fun _ _ => rfl⟩
  case presign sid _ =>
    split
    · exact same _
    · rename_i h
      refine all_then _ fun _ => all_then _ fun _ => all_then _ fun _ => all_then _ fun _ => ⟨fun _ => id, fun s e => ?_⟩
      dsimp only
      rw [List.lookup_cons, beq_false_of_ne (by rintro rfl; exact h e)]
  case round2 =>
    split
    · exact same _
    · split
      · exact same _
      · exact all_then _ fun _ => all_then _ fun _ => same _

end Faest.Thr.Masks
