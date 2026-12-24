import Moulin.Proof.Majority.Roster.LoneChainPut
import MoulinUnaided.Proof.Shared.RarePlan
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask)
open MoulinUnaided.Whole.LatticeCommit (Value Reply piece)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.KeyStore.Chain (look_map)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ β' γ' τ : Type} {D : Finset (Fin 256)}

def Mild (x : Land.Call F D) : Prop := ∀ m, x = .lead m → m.e ≠ .four
inductive Like (P : β → γ → Prop) : Asking F D β → Telling F (Slot G) (Store D G) γ → Prop
  | ret {a b} : P a b → Like P (.ret a) (.ret b)
  | draw {δ : Type} (q : PMF δ) {k k'} : (∀ b, Like P (k b) (k' b)) → Like P (.draw q k) (.draw q k')
  | ask (x : Land.Call F D) {k k'} : Mild x → (∀ r, Like P (k r) (k' r)) → Like P (.ask (.inl x) k) (.ask x k')
  | opening (o : Opening G) {k q} : Like P (k o.y) q → Like P (.ask (.inr o) k) q
variable {P : β → γ → Prop} {P' : β' → γ' → Prop}
theorem Like.bind {p q} {f : β → Asking F D β'} {f' : γ → Telling F (Slot G) (Store D G) γ'} (h : Like P p q)
    (hf : ∀ a b, P a b → Like P' (f a) (f' b)) : Like P' (p >>= f) (q >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw q _ ih => exact .draw q ih
  | ask x hx _ ih => exact .ask x hx ih
  | opening o _ ih => exact .opening o ih
theorem Like.val_eq {h : (x : Call F D) → τ → PMF (x.Reply × τ)} (ho : ∀ o z, h (.inr o) z = .pure (o.y, z))
    {p q} (l : Like P p q) {g : β → τ → ℝ≥0∞} {g' : γ → τ → ℝ≥0∞}
    (hg : ∀ a b z, P a b → g a z = g' b z) (z : τ) : val h g p z = val (fun x => h (.inl x)) g' q z := by
  induction l generalizing z with
  | ret e => rw [val_ret, val_ret]; exact hg _ _ _ e
  | draw q _ ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b z)
  | ask x _ _ ih => rw [val_ask, val_ask]; exact congrArg _ (funext fun r : x.Reply × τ => ih r.1 r.2)
  | opening o _ ih => rw [val_ask, ho, avg_pure]; exact ih z
theorem Like.embed {σ : Type} {h : (x : Land.Call F D) → σ → PMF (x.Reply × σ)} {h' : (x : Land.Call F D) → τ → PMF (x.Reply × τ)}
    (f : τ → σ) (step : ∀ x, Mild x → ∀ t g, avg (h x (f t)) g = avg (h' x t) fun r => g (r.1, f r.2))
    {p q} (l : Like P p q) (fin : γ → σ → ℝ≥0∞) (t : τ) : val h fin q (f t) = val h' (fun a t => fin a (f t)) q t := by
  induction l generalizing t with
  | ret e => simp only [val_ret]
  | draw q _ ih => simp only [val_draw, ih]
  | ask x hx _ ih => simp only [val_ask, step x hx, ih]
  | opening o _ ih => exact ih t
def bare (x : Fin 4 → Moulin.Engine.Piece × Value) (e : Fin 4) : Moulin.Engine.Piece × Value := (if e = 3 then 0 else (x e).1, (x e).2)
def blank (u : Book G (Slot G)) : Book G (Slot G) := { u with drawn := u.drawn.map fun y => (y.1, bare y.2) }
theorem blank_drawn (u : Book G (Slot G)) (c) : (blank u).drawn.lookup c = (u.drawn.lookup c).map bare :=
  look_map _ (fun _ x => bare x) c
theorem blank_rest (u : Book G (Slot G)) (l) {e} (he : e ≠ .four) (d j) : (blank u).rest l e d j = u.rest l e d j := by
  refine sum_congr rfl fun i _ => ?_
  generalize Option.filter _ _ = o
  rcases o with _ | c
  · rfl
  rw [Option.bind_some, Option.bind_some, blank_drawn]
  have n : number e ≠ 3 := by cases e <;> first | exact absurd rfl he | decide
  cases u.drawn.lookup c <;> simp [bare, n]
abbrev Kept (r : β × Book G (Slot G)) (r' : β × Book G (Slot G)) : Prop := r = (r'.1, blank r'.2)
theorem opens_like (c : ℕ) (u : Book G (Slot G)) :
    Like Kept (opens (F := F) (D := D) c (blank u)) (CrsLayer.opens c u) := by
  refine .ask (.move .look) nofun fun s => ?_
  show Like Kept (match s[c]? with | some (j, d, some e) => _ | _ => _) (match s[c]? with | some (j, d, some e) => _ | _ => _)
  split
  swap
  · exact .ret rfl
  next j d e _ =>
  dsimp only
  rw [blank_drawn, show (blank u).notes = u.notes from rfl, show (blank u).rings = u.rings from rfl]
  split
  · exact .ret rfl
  rcases u.notes.kept.lookup (c, number e) with _ | y
  · exact .ret rfl
  have tail (o : List ℕ) (v' v : Book G (Slot G)) (b : Prop) {_ : Decidable b} (d : Moulin.Engine.Digest G) (s : Moulin.Engine.Opened G) (hv : v' = blank v) :
      Like Kept ((fun _ => (o, v')) <$> if b then tell (F := F) (D := D) (Tell.last d s) else pure ())
        ((fun _ => (o, v)) <$> if b then (call (Tell.last d s) : Telling F (Slot G) (Store D G) Unit) else pure ()) := by
    subst hv
    split
    exacts [.ask _ nofun fun _ => .ret rfl, .ret rfl]
  rcases u.rings.lookup c with _ | r
  · dsimp only; exact tail _ _ _ _ _ _ (by rfl)
  rcases u.drawn.lookup c with _ | x
  · dsimp only [Option.map_none]; exact tail _ _ _ _ _ _ (by rfl)
  dsimp only [Option.map_some]
  split
  · next now =>
    rw [blank_rest u s now.1]
    exact .ask _ (fun m q => by cases q; exact now.1) fun _ => tail _ _ _ _ _ _ (by rfl)
  · split
    exacts [.opening _ (tail _ _ _ _ _ _ (by rfl)), tail _ _ _ _ _ _ (by rfl)]
variable {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ : Drawing}
theorem layer_like (x : Moulin.Engine.Act (upper F)) (u : Book G (Slot G)) :
    Like Kept (layer D name gate nb μ x (blank u)) (CrsLayer.layer (X := Store D G) D name gate nb μ x u) := by
  have go (c r q o) (u : Book G (Slot G)) : Like Kept
      (tell (F := F) (D := D) (Tell.move (.reply c r q o)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G))) <$> opens c (blank u))
      ((call (Tell.move (F := F) (X := Store D G) (.reply c r q o)) : Telling F (Slot G) (Store D G) _) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => ((y, z.1), z.2)) <$> CrsLayer.opens c u) :=
    .ask (.move (.reply c r q o)) nofun fun y => (opens_like c u).bind fun _ _ e => .ret (by rw [e])
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, q, o⟩ | _) | p
  · exact .ask (.move (.base (y, none))) nofun fun _ => .ret rfl
  · exact .ask (.block s) nofun fun _ => .ret rfl
  · simp only [layer, CrsLayer.layer]
    rw [show (blank u).notes = u.notes from rfl, show (blank u).leads = u.leads from rfl,
      show (blank u).source D gate t = u.source D gate t from rfl]
    split
    · exact .ret rfl
    rcases u.source D gate t with _ | src
    · exact .ret rfl
    refine .ask (.move .look) nofun fun s => .ask (.start ..) nofun fun y => ?_
    rcases y with _ | y
    · exact .ret rfl
    exact .ask (.ring _) nofun fun two => .ask (.ring _) nofun fun four => .draw _ fun o => .ret rfl
  · exact .ask (.move (.audit c)) nofun fun _ => .ret rfl
  · exact .ret rfl
  · refine .ask (.move .look) nofun fun s => ?_
    show Like Kept (match s[c]? with | some (_, d, _) => _ | _ => _) (match s[c]? with | some (_, d, _) => _ | _ => _)
    split
    swap
    · exact .ret rfl
    rw [show (blank u).rings = u.rings from rfl]
    rcases u.rings.lookup c with _ | k
    · exact .ret rfl
    refine .ask (.move (.pass ..)) nofun fun y => .ret ?_
    dsimp only [Kept]
    split <;> rfl
  · have drop : Like Kept ((fun _ => (((none, []), blank u) : (Moulin.Engine.Seen G × List ℕ) × Book G (Slot G))) <$>
          tell (F := F) (D := D) (Tell.move (.audit c)))
        ((fun _ => ((none, []), u)) <$>
          (call (Tell.move (F := F) (X := Store D G) (.audit c)) : Telling F (Slot G) (Store D G) _)) :=
      .ask (.move (.audit c)) nofun fun _ => .ret rfl
    refine .ask (.move .look) nofun fun s => ?_
    show Like Kept (match s[c]? with | some (j, d, e) => _ | _ => _) (match s[c]? with | some (j, d, e) => _ | _ => _)
    split
    swap
    · exact go ..
    next j d e _ =>
    rw [show (blank u).notes = u.notes from rfl, show (blank u).rings = u.rings from rfl]
    split
    · exact drop
    rcases e with _ | e
    · exact go ..
    rcases u.rings.lookup c with _ | k
    · exact drop
    dsimp only
    generalize (if e = .four then k.four else k.two) = keys
    split
    swap
    · exact drop
    split
    swap
    · exact go ..
    refine .ask (.ask _) nofun fun v => .ask (.fix e d v) nofun fun _ => ?_
    by_cases h2 : e = .two
    · simp only [if_pos h2]; exact go c r q o { u with totals := (c, ∑ i ∈ e.pieces d.1, piece (r.aux i)) :: u.totals }
    · simp only [if_neg h2]; exact go c r q o u
  · exact .ask (.move .look) nofun fun _ => .ret rfl
  · exact .ask (.ask p) nofun fun _ => .ret rfl
theorem serve_like (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (u : Book G (Slot G)) :
    Like Kept (B.serve (layer D name gate nb μ) (blank u)) (B.serve (CrsLayer.layer (X := Store D G) D name gate nb μ) u) := by
  induction B generalizing u with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b => ih b u
  | ask x k ih => exact (layer_like x u).bind fun a b e => by rw [e]; exact ih b.1 b.2
theorem copies : Copies := fun G F α D name gate K ρ k π A bad x => by
  refine congrArg (SeedLayer.start K) (funext fun i => funext fun w => funext fun T => Eq.symm ?_)
  refine (serve_like (A i) .empty).val_eq (fun o z => PMF.pure_map _ _) (fun a b z h => ?_) _
  subst h
  rfl
end MoulinUnaided.Whole.CrsLayer.Fourth
