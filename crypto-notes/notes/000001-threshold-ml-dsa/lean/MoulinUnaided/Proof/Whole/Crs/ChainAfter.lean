import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Proof.Whole.Crs.ChainPlan
open Common MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask avg_map avg_bind')
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ ι X τ : Type}

inductive Twin (P : β → β → ℕ → Prop) : Telling F ι X β → Telling F ι X β → ℕ → Prop
  | ret {a a' i} : P a a' i → Twin P (.ret a) (.ret a') i
  | draw {δ : Type} (q : PMF δ) {k k' i} : (∀ b, Twin P (k b) (k' b) i) → Twin P (.draw q k) (.draw q k') i
  | ask (x : Tell F ι X) {k k' i} : (∀ m, x ≠ .lead m) → (∀ r, Twin P (k r) (k' r) i) → Twin P (.ask x k) (.ask x k') i
  | idle (m : Lead G) (s : Moulin.Engine.Piece) {k k' i} : ¬ m.Keys → (∀ r, Twin P (k r) (k' r) i) →
      Twin P (.ask (.lead m) k) (.ask (.lead { m with rest := s }) k') i
  | lead (m : Lead G) (s : Moulin.Engine.Piece) {k k' i} : m.Keys → i ≤ m.n → (∀ r, Twin P (k r) (k' r) (m.n + 1)) →
      Twin P (.ask (.lead m) k) (.ask (.lead { m with rest := s }) k') i
variable {P : β → β → ℕ → Prop} {P' : γ → γ → ℕ → Prop} {p p' : Telling F ι X β} {i j : ℕ}
theorem Twin.bind {f f' : β → Telling F ι X γ} (h : Twin P p p' i) (hf : ∀ a a' j, P a a' j → Twin P' (f a) (f' a') j) :
    Twin P' (p >>= f) (p' >>= f') i := by
  induction h with
  | ret h => exact hf _ _ _ h
  | draw q _ ih => exact .draw q ih
  | ask x hx _ ih => exact .ask x hx ih
  | idle m s hm _ ih => exact .idle m s hm ih
  | lead m s q hm _ ih => exact .lead m s q hm ih
theorem Twin.map {f f' : β → γ} (h : Twin P p p' i) (hf : ∀ a a' j, P a a' j → P' (f a) (f' a') j) :
    Twin P' (f <$> p) (f' <$> p') i := h.bind fun _ _ _ h => .ret (hf _ _ _ h)
theorem Twin.lower (h : Twin P p p' i) (hP : ∀ a a' i j, j ≤ i → P a a' i → P a a' j) (l : j ≤ i) : Twin P p p' j := by
  induction h with
  | ret h => exact .ret (hP _ _ _ _ l h)
  | draw q _ ih => exact .draw q fun b => ih b l
  | ask x hx _ ih => exact .ask x hx fun r => ih r l
  | idle m s hm _ ih => exact .idle m s hm fun r => ih r l
  | lead m s q hm h _ => exact .lead m s q (l.trans hm) h
theorem Twin.call (x : Tell F ι X) (hx : ∀ m, x ≠ .lead m) {f f' : x.Reply → Telling F ι X β} (h : ∀ r, Twin P (f r) (f' r) i) :
    Twin P (Common.call x >>= f) (Common.call x >>= f') i := .ask x hx h
theorem Twin.called (x : Tell F ι X) (hx : ∀ m, x ≠ .lead m) {f f' : x.Reply → β} (h : ∀ r, P (f r) (f' r) i) :
    Twin P (f <$> (Common.call x : Telling F ι X _)) (f' <$> (Common.call x : Telling F ι X _)) i := .ask x hx fun r => .ret (h r)

def Alike (u u' : Book G ι) : Prop :=
  ∃ l, u' = { u with drawn := l } ∧ l.map (fun y => (y.1, fun e => (y.2 e).2)) = u.drawn.map fun y => (y.1, fun e => (y.2 e).2)
theorem Alike.refl (u : Book G ι) : Alike u u := ⟨_, rfl, rfl⟩
def Ended (r r' : β × Book G ι) (i : ℕ) : Prop := r.1 = r'.1 ∧ Alike r.2 r'.2 ∧ i ≤ r.2.moments.length
variable {u u' : Book G ι}
theorem opens_twin (h : Alike u u') (c : ℕ) : Twin Ended (opens (F := F) (X := X) c u) (opens c u') u.moments.length := by
  obtain ⟨l, rfl, hl⟩ := h
  have same : Ended (([], u) : List ℕ × _) ([], { u with drawn := l }) u.moments.length := ⟨rfl, ⟨l, rfl, hl⟩, le_rfl⟩
  have look : (l.lookup c).map (fun x e => (x e).2) = (u.drawn.lookup c).map fun x e => (x e).2 := by
    rw [← Moulin.Engine.Maj.Com.lookup_map, ← Moulin.Engine.Maj.Com.lookup_map, hl]
  refine .call (.move .look) nofun fun s => ?_
  split
  swap
  · exact .ret same
  next j d e _ =>
  dsimp only
  split
  · exact .ret same
  split
  swap
  · exact .ret same
  next y _ =>
  have tail (N : Notes G) (o mo : List ℕ) {i} (hi : i ≤ mo.length) (b : Prop) {_ : Decidable b} (d : Moulin.Engine.Digest G) (s : Moulin.Engine.Opened G) :
      Twin Ended ((fun _ => (o, { u with notes := N, moments := mo })) <$>
        if b then (Common.call (Tell.last d s) : Telling F ι X Unit) else pure ())
      ((fun _ => (o, { u with notes := N, moments := mo, drawn := l })) <$>
        if b then (Common.call (Tell.last d s) : Telling F ι X Unit) else pure ()) i := by
    split
    exacts [.ask _ nofun fun _ => .ret ⟨rfl, ⟨l, rfl, hl⟩, hi⟩, .ret ⟨rfl, ⟨l, rfl, hl⟩, hi⟩]
  have le (b : Prop) {_ : Decidable b} : u.moments.length ≤ (if b then u.moments ++ [c] else u.moments).length := by
    split <;> simp
  rcases u.rings.lookup c with _ | r
  · exact tail _ _ _ (le _) ..
  rcases h1 : l.lookup c with _ | x <;> rcases h2 : u.drawn.lookup c with _ | x' <;> rw [h1, h2] at look
  · exact tail _ _ _ (le _) ..
  · cases look
  · cases look
  dsimp only
  rw [show (x (number e)).2 = (x' (number e)).2 from congrFun (Option.some.inj look) _]
  split
  swap
  · exact tail _ _ _ (le _) ..
  next now =>
  by_cases q : e = .two ∧ (d.under e).1.to.isSome
  · exact .lead ⟨_, _, _, _, _, _, _, _⟩ _ q le_rfl fun _ => tail _ _ _ (by rw [if_pos ⟨now, q⟩]; simp) ..
  · exact .idle ⟨_, _, _, _, _, _, _, _⟩ _ q fun _ => tail _ _ _ (le _) ..
variable {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ} {μ : Drawing}
theorem layer_twin (h : Alike u u') (x : Moulin.Engine.Act (upper F)) :
    Twin Ended (layer (X := X) D name gate nb μ x u) (layer D name gate nb μ x u') u.moments.length := by
  have go (c r q o) {u u' : Book G ι} (h : Alike u u') : Twin Ended
      ((Common.call (Tell.move (F := F) (X := X) (.reply c r q o)) : Telling F ι X _) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> opens c u)
      ((Common.call (Tell.move (F := F) (X := X) (.reply c r q o)) : Telling F ι X _) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => ((y, z.1), z.2)) <$> opens c u') u.moments.length :=
    .call (.move (.reply c r q o)) nofun fun y => (opens_twin h c).map fun _ _ _ e => ⟨congrArg (y, ·) e.1, e.2⟩
  have same {β : Type} (b : β) : Ended (b, u) (b, u') u.moments.length := ⟨rfl, h, le_rfl⟩
  have g := fun c r q o => go c r q o h
  obtain ⟨l, rfl, hl⟩ := h
  rcases x with ((y | s) | ⟨j, t⟩ | c | d | ⟨c, v⟩ | ⟨c, r, q, o⟩ | _) | p
  · exact .called (.move (.base (y, none))) nofun fun _ => same _
  · exact .called (.block s) nofun fun _ => same _
  · simp only [layer]
    split
    · exact .ret (same _)
    change Twin _ (match u.source D gate t with | some s => _ | _ => _) (match u.source D gate t with | some s => _ | _ => _) _
    split
    swap
    · exact .ret (same _)
    refine .call (.move .look) nofun fun s => .call (.start ..) nofun fun y => ?_
    rcases y with _ | y
    · exact .ret (same _)
    exact .call (.ring _) nofun fun two => .call (.ring _) nofun fun four => .draw _ fun o =>
      .ret ⟨rfl, ⟨_, rfl, congrArg (_ :: ·) hl⟩, le_rfl⟩
  · exact .called (.move (.audit c)) nofun fun _ => same _
  · exact .ret (same _)
  · refine .call (.move .look) nofun fun s => ?_
    split
    swap
    · exact .ret (same _)
    dsimp only
    split
    swap
    · exact .ret (same _)
    refine .call (.move (.pass ..)) nofun fun y => .ret ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> split
    exacts [⟨l, rfl, hl⟩, ⟨l, rfl, hl⟩, le_rfl, le_rfl]
  · have drop : Twin Ended ((fun _ => (((none, []), u) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$>
        (Common.call (Tell.move (F := F) (X := X) (.audit c)) : Telling F ι X _))
        ((fun _ => ((none, []), { u with drawn := l })) <$> (Common.call (Tell.move (F := F) (X := X) (.audit c)) : Telling F ι X _))
        u.moments.length := .called (.move (.audit c)) nofun fun _ => same _
    refine .call (.move .look) nofun fun s => ?_
    split
    swap
    · exact g ..
    dsimp only
    split
    · exact drop
    split
    swap
    · exact g ..
    split
    swap
    · exact drop
    next j d _ _ e _ _ k _ =>
    by_cases hp : u.notes.Passes (if e = .four then k.four else k.two) j e d r
    swap
    · simp only [if_neg hp]; exact drop
    simp only [if_pos hp]
    split
    swap
    · exact g ..
    refine .call (.ask _) nofun fun v => .call (.fix _ _ v) nofun fun _ => ?_
    split
    · exact go c r q o (u := { u with totals := _ }) ⟨l, rfl, hl⟩
    · exact g ..
  · exact .called (.move .look) nofun fun _ => same _
  · exact .called (.ask p) nofun fun _ => same _
theorem serve_twin (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (h : Alike u u') : Twin (fun r r' _ => r.1 = r'.1)
    (B.serve (layer (X := X) D name gate nb μ) u) (B.serve (layer D name gate nb μ) u') u.moments.length := by
  induction B generalizing u u' with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b => ih b h
  | ask x k ih =>
    refine (layer_twin h x).bind fun ⟨a, v⟩ ⟨a', v'⟩ j e => ?_
    obtain rfl : a = a' := e.1
    exact (ih a e.2.1).lower (fun _ _ _ _ _ h => h) e.2.2

theorem Twin.val_eq {h h' : (x : Tell F ι X) → τ → PMF (x.Reply × τ)} {n : ℕ} (hx : ∀ x, (∀ m, x ≠ .lead m) → h x = h' x)
    (hm : ∀ m s, (m.Keys → n < m.n) → h (.lead m) = h' (.lead { m with rest := s })) {f f' : β → τ → ℝ≥0∞}
    (hf : ∀ a a' i, P a a' i → f a = f' a') (t : Twin P p p' i) (l : n < i) (z : τ) : val h f p z = val h' f' p' z := by
  induction t generalizing z with
  | ret e => rw [val_ret, val_ret, hf _ _ _ e]
  | draw q _ ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b l z)
  | ask x e _ ih => rw [val_ask, val_ask, hx x e]; exact congrArg _ (funext fun r => ih r.1 l r.2)
  | idle m s e _ ih =>
    refine (val_ask ..).trans (Eq.trans ?_ (val_ask ..).symm)
    rw [hm m s fun q => absurd q e]
    exact congrArg _ (funext fun r => ih r.1 l r.2)
  | lead m s _ e _ ih =>
    refine (val_ask ..).trans (Eq.trans ?_ (val_ask ..).symm)
    rw [hm m s fun _ => l.trans_le e]
    exact congrArg _ (funext fun r => ih r.1 (by omega) r.2)
variable (name gate) (K : Taking F α) (ρ : Moulin.Engine.Rules G)
theorem after {n N : ℕ} (k : Supply D G) (μ : Drawing) (B : Prog (Moulin.Engine.Act (upper F)) Reply α) {u u' : Book G (ComKeys G)}
    (h : Alike u u') (hn : n < u.moments.length) (hN : N ≤ n + 1) (z) :
    worth D name gate K ρ (keeper (fun _ => False) N k) μ B u z = worth D name gate K ρ (keeper (· = n) N k) μ B u' z := by
  refine Twin.val_eq (n := n) (fun x hx => ?_) (fun m s hm => funext fun z => ?_) (fun a a' _ e => ?_) (serve_twin B h) hn z
  · rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | m
    iterate 9 rfl
    exact absurd rfl (hx m)
  · by_cases q : m.Keys
    · have := hm q
      simp only [host, keeper, if_pos q, if_pos (show Lead.Keys { m with rest := s } from q), if_false, this.ne', show ¬ m.n < N by omega]
    · simp only [host, if_neg q, if_neg (show ¬ Lead.Keys { m with rest := s } from q)]
  · rw [e]; rfl
end MoulinUnaided.Whole.CrsLayer.Chain
