import MoulinUnaided.Witness.EngineCut
import MoulinUnaided.Proof.Active.EngineCalls
import MoulinUnaided.Proof.WireKeys.Streams
import Common.Threshold.Proof.Fixed
/-! # Behind the guard, a cut party never goes on -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open EngineWire.Witness (takes)
open WireKeys (leaves_serve leaves_via)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {i j : Party G} {s : Name G}

theorem game_zero {I Q : Type} {R : Q → Type} (Λ : Game I R α) {B : I → Prog Q R α} {P : α → Prop} (hB : ∀ x, Leaves P (B x))
    (last : ∀ a t, P a → Leaves (· = false) (Λ.last a t)) : Λ.chance B = 0 := by
  refine (congrArg ENNReal.toReal ((PMF.apply_eq_zero_iff ..).2 fun m => ?_)).trans ENNReal.toReal_zero
  have l : Leaves (· = false) (Λ.first () >>= fun y => (B y.1).serve Λ.host y.2 >>= fun r => Λ.last r.1 r.2) :=
    (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => (leaves_serve (hB y.1) Λ.host y.2).bind fun r h => last _ _ h
  exact nomatch Threshold.Witness.leaves_support (P := (· = false)) _ (Λ.run B ()) (Leaves.map _ (leaves_serve l _ _)) _ m
abbrev Cuts (F : Face G) (Γ : Suite G) := Prog ((Move F Γ ⊕ Small Γ) ⊕ Cut G) (Two (Asking F Γ) fun _ => Unit)
/-- From the guard's state `g`, each run of `p` behind the pads and the guard ends in `P`. -/
def Kept (g : Guard G) (P : β → Guard G → Prop) (p : Cuts F Γ β) : Prop := ∀ b T,
  Leaves (fun r => P r.1.1.1 r.2) (((p.serve (padded Φ) b).serve (keeps fun _ => unif (Wide.Ans Γ)) T).serve guard g)
variable {Φ}
theorem Kept.bind {g} {P : β → Guard G → Prop} {P' : γ → Guard G → Prop} {p : Cuts F Γ β} {f : β → Cuts F Γ γ} (h : Kept Φ g P p)
    (h' : ∀ a g', P a g' → Kept Φ g' P' (f a)) : Kept Φ g P' (p >>= f) := fun b T => by
  rw [serve_seq, serve_seq, serve_seq]
  exact (h b T).bind fun r m => h' _ _ m _ _
theorem Kept.map {g} {P : γ → Guard G → Prop} {p : Cuts F Γ β} {f : β → γ} (h : Kept Φ g (fun a => P (f a)) p) : Kept Φ g P (f <$> p) :=
  h.bind fun _ _ m _ _ => m
theorem Kept.draw {g} {P : γ → Guard G → Prop} {d : PMF β} {k : β → Cuts F Γ γ} (h : ∀ c, Kept Φ g P (k c)) : Kept Φ g P (.draw d k) :=
  fun b T c => h c b T
theorem Kept.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Cuts F Γ (R x × σ)} {I : σ → Guard G → Prop}
    (step : ∀ x t g, I t g → Kept Φ g (fun r => I r.2) (h x t)) (p : Prog Q R β) {t g} (m : I t g) : Kept Φ g (fun r => I r.2) (p.serve h t) := by
  induction p generalizing t g with
  | ret => exact fun _ _ => m
  | draw d k ih => exact fun b T c => ih c m b T
  | ask x k ih => exact (step x t g m).bind fun r _ m => ih r.1 m
theorem Kept.guarded {A : Cutter F Γ α} {P : α → Prop} {x} (h : Kept Φ ⟨⊥, [], fun _ => none, fun _ => False⟩ (fun a _ => P a) (A x)) :
    Leaves P (guarded Φ A x) := by
  rw [Apart.guarded, aside, serve_map, serve_map, serve_map]
  exact Leaves.map _ (Leaves.map _ (Leaves.map _ (h _ _)))
variable (i j s) in
/-- The watcher follows the guard, which has cut `i` from `j`. -/
structure Follows (w : Noted G) (g : Guard G) : Prop where
  runs : w.runs = g.runs
  nonces : w.nonces = g.nonces
  moved : ∀ c, w.moved c → g.moved c
  still : ¬ w.went
  cut : g.cut i (keyOf s i j, min i j, max i j)
theorem kept_cut {w g} (f : Follows i j s w g) (p : Cut G) : Kept Φ g (fun _ => Follows i j s w) (.ask (.inr p) .ret : Cuts F Γ Unit) :=
  fun _ _ => ⟨f.runs, f.nonces, f.moved, f.still, .inl f.cut⟩
variable (hj : j ∈ (s.1.old ∪ s.1.new).erase i \ G.C)
include hj
theorem guard_follows {w g} (f : Follows i j s w g) (x : Move F Γ ⊕ Small Γ) :
    Leaves (fun r => Follows i j s (w.note i s x r.1) r.2) (guard (.inl x) g) := by
  have alone {c} (h : w.Is i s c) : ∃ j, g.alone c j :=
    ⟨j, (i, s.1), (congrArg (·[c]?) f.runs).symm.trans h.1, s.2, (congrFun f.nonces c).symm.trans h.2, hj, f.cut⟩
  have go {c} (n : ¬ (w.Is i s c ∧ w.moved c)) : Follows i j s
      { w with moved := fun k => w.moved k ∨ k = c, went := w.went ∨ w.Is i s c ∧ w.moved c } { g with moved := fun k => g.moved k ∨ k = c } :=
    ⟨f.runs, f.nonces, fun k => Or.imp_left (f.moved k), fun q => q.elim f.still n, f.cut⟩
  rcases x with (x | ⟨k, t⟩ | ⟨c, ns⟩ | ⟨c, r, held, sum, tags⟩ | ⟨c, v, tags⟩ | x | ⟨n, a, b, k⟩) | y
  · exact fun _ => f
  · rintro (_ | _)
    exacts [f, ⟨congrArg (· ++ _) f.runs, f.nonces, f.moved, f.still, f.cut⟩]
  · rintro (_ | _)
    exacts [f, ⟨f.runs, congrArg (update · _ _) f.nonces, f.moved, f.still, f.cut⟩]
  · simp only [guard]
    split_ifs with h₁ h₂
    · exact f
    · rintro (_ | m)
      · exact f
      · exact (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (afresh g c (fun t => t.old ∪ t.new) m.tags)).bind fun _ _ =>
          (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (afresh g c (·.new) m.sealed)).bind fun _ _ => go fun q => h₂ (f.moved _ q.2)
    · rintro (_ | m)
      exacts [f, go fun q => h₁ (alone q.1)]
  · simp only [guard]
    split_ifs with h
    · exact f
    · rintro (_ | m)
      exacts [f, ⟨f.runs, f.nonces, f.moved, fun q => q.elim f.still fun q => h (alone q), f.cut⟩]
  all_goals exact fun _ => f
theorem kept_move {w g} (f : Follows i j s w g) (x : Move F Γ ⊕ Small Γ) :
    Kept Φ g (fun r => Follows i j s (w.note i s x r)) (.ask (.inl x) .ret : Cuts F Γ _) := fun b T => by
  let H (c : Cut G) : (y : (Move F Γ ⊕ Small Γ) ⊕ Read G) → Prog (((Move F Γ ⊕ Small Γ) ⊕ Cut G) ⊕ Read G)
      (Two (Two (Asking F Γ) fun _ => Unit) fun _ => Wide.Ans Γ) (Two (Asking F Γ) (fun _ => Wide.Ans Γ) y)
    | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (y.1.filter (c · y.2.handle), y.2)) .ret
  let K {β : Type} (P : β → Guard G → Prop) (p : Named.Padding F Γ β) := ∀ T,
    Leaves (fun r => P r.1.1 r.2) (((p.via (H b.2)).serve (keeps fun _ => unif (Wide.Ans Γ)) T).serve guard g)
  have ask (y : Move F Γ ⊕ Small Γ) (k : Asking F Γ y → Book Γ) :
      K (fun r => Follows i j s (w.note i s y r.1)) (.ask (.inl y) fun r => .ret (r, k r)) := fun T => by
    show Leaves _ ((guard (.inl y) g).bind _)
    exact (guard_follows hj f y).bind fun r m => by exact m
  suffices K (fun r => Follows i j s (w.note i s x r.1)) (Named.padding Φ x b.1) by
    have e : padded Φ (.inl x) b = (fun r => (r.1, r.2, b.2)) <$> (Named.padding Φ x b.1).via (H b.2) :=
      congrArg (_ <$> Prog.via · _) (funext fun y => by cases y <;> rfl)
    rw [show (Prog.ask (.inl x) .ret : Cuts F Γ _) = call (R := Two (Asking F Γ) fun _ => Unit) (Sum.inl x) from rfl, serve_call, e, serve_map, serve_map]
    exact Leaves.map _ (this T)
  rcases x with (x | ⟨k, t⟩ | ⟨c, ns⟩ | ⟨c, r, held, sum, tags⟩ | ⟨c, v, tags⟩ | x | ⟨n, a, b, k⟩) | y
  · exact ask (.inl (.base x)) _
  · exact ask (.inl (.start k t)) _
  · exact ask (.inl (.begin c ns)) _
  rotate_left
  · exact ask (.inl (.pass c v tags)) _
  · exact ask (.inl (.G x)) _
  · exact ask (.inl (.key n a b k)) _
  · exact ask (.inr y) _
  simp only [Named.padding]
  split
  swap; · exact ask (.inl (.reply c r held sum tags)) _
  split_ifs
  swap; · exact ask (.inl (.reply c r held sum tags)) _
  intro T
  rw [via_bind, serve_seq, serve_seq]
  refine Leaves.bind (P := fun r => r.2 = g) ?_ fun z m => by rw [m]; exact ask (.inl (.reply c r (cells z.1.1) sum tags)) _ _
  have quiet {β : Type} (q : Named.Padding F Γ β) (h : q.Calls Sum.isLeft 0) (T) :
      Leaves (fun r => r.2 = g) (((q.via (H b.2)).serve (keeps fun _ => unif (Wide.Ans Γ)) T).serve guard g) := by
    induction q generalizing T with
    | ret => rfl
    | draw d k ih => exact fun c => ih c (h c) T
    | ask y k ih =>
      rcases y with y | y
      · exact absurd h.1 (by simp)
      · simp only [Prog.via, Prog.bind, Prog.serve, H, keeps]
        split
        exacts [ih _ (h.2 _) _, fun c => ih _ (h.2 _) _]
  exact quiet _ (Prog.Calls.map (calls_mem fun j _ => Prog.Calls.map (by split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]))) T
omit hj in
def loud : (Move F Γ ⊕ Small Γ) ⊕ Cut G → Bool | .inl (.inl (.base _)) | .inr _ => false | _ => true
/-- Moves that pass on to the later game, and cuts, change nothing that the watcher notes. -/
theorem kept_quiet {w} {p : Cuts F Γ β} (h : p.Calls loud 0) {g} (f : Follows i j s w g) :
    Kept Φ g (fun _ => Follows i j s w) p := by
  induction p generalizing g with
  | ret => exact fun _ _ => f
  | draw d k ih => exact fun b T c => ih c (h c) f b T
  | ask y k ih =>
    rcases y with ((x | _ | _ | _ | _ | _ | _) | _) | y
    · exact (kept_move hj f (.inl (.base x))).bind fun r _ m => ih r (h.2 r) m
    iterate 7 exact absurd h.1 (by simp [loud])
    exact (kept_cut f y).bind fun r _ m => ih r (h.2 r) m
omit hj
theorem compiled_leaves (L : Limits) {A : Asker F Γ α} {P : α → Prop} (h : ∀ x, Leaves P (A x)) (x) : Leaves P (compileParts L A x) :=
  Leaves.map _ (leaves_serve (Leaves.map _ (leaves_serve (Leaves.map _ (leaves_serve (h _) _ _)) _ _)) _ _)
theorem stops (hE : Compiles) : Stops := fun G α ρ Γ Φ L A n q i j s p hG hρ hA hj hp => by
  have calls {o : Move (takes G).face Γ ⊕ Small Γ → Bool} {m} (h : ∀ x, (A x).Calls o m) (x) :
      (cutting i s p A x).Calls (Sum.elim o fun _ => false) m :=
    ⟨Nat.zero_le _, fun _ => (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (Prog.Calls.map
      ((Prog.Calls.serve (k := 1) (fun _ _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h x) _).mono (one_mul _).le))).mono (one_mul _).le⟩
  have := hE G Bool (takes G) ρ Γ Φ L (cutting i s p A) n q hG hρ (fun _ _ _ _ => rfl)
    ⟨fun x => (calls hA.messages x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
      fun x => (calls hA.hashes x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id, hA.tosses⟩
  dsimp only at this
  rwa [game_zero (P := (· = false)) _ (compiled_leaves L fun x => Kept.guarded ?_) (fun a t e => by subst e; rfl), zero_add] at this
  refine Kept.bind (P := fun _ => Follows i j s .init) (p := .ask (.inr p) .ret) (fun _ _ => ⟨rfl, rfl, fun _ => id, id, .inr hp⟩) fun _ g f => ?_
  rw [via_map, via_serve]
  exact Kept.map fun b T => (Kept.serve (I := Follows i j s) (fun x w g f => (kept_move hj f x).bind fun _ _ m _ _ => by exact m) _ f b T).mono
    fun r m => decide_eq_false m.still
end MoulinUnaided.EngineWire.Apart.Witness
