import Block.Active.Proof.Apart.Reply
import Block.Active.Proof.Apart.Two
import Block.Active.Proof.Apart.One
import Block.Active.Proof.Apart.Top
/-! # Behind the guard, the game with no cuts follows the game with cuts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {L : Limits} {s : Crs G} {K : After F α} {g : Handle G × In G → Γ.Tag × Dealt}
  {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {D : Desk G} {w : Guard G}

theorem move_reply (I : Knows D.nonces b.1.1.runs T U w) (c r held sum tags) :
    Link (Post T) ((wire L s.W (.reply c r held sum tags) D).serve (codeL ρ s K g) (b, k, T, U))
      ((guard (.inl (.inl (.reply c r held sum tags))) w).serve (moveR ρ L s K g) ((D, b), k)) := by
  rw [guard, reply_eq (b := b) fun f => lookL f _]
  by_cases h : ∃ j, w.alone c j
  swap
  · rw [if_pos h]
    refine passes_on (m := .reply c r held sum tags) (next := fun y => if y.isSome then { w with moved := fun k => w.moved k ∨ k = c } else w) ?_
    rw [reply_eq (b := b) fun f => lookR f _]
    rcases e : b.1.1.runs[c]? with _ | a
    · exact .pure ⟨rfl, rfl, .rfl, I⟩
    rcases n : D.nonces c with _ | ns
    · exact .pure ⟨rfl, rfl, .rfl, I⟩
    exact reply_plain I e n h _ r held sum tags
  rw [if_neg (not_not.2 h)]
  obtain ⟨j, h⟩ := h
  obtain ⟨a, ns, e, n⟩ := I.found h
  rw [e, n, Option.elim_some, Option.elim_some]
  split_ifs with mv
  · obtain ⟨T', e', q⟩ := reply_stuck (ρ := ρ) (s := s) (g := g) (k := k) I e n h mv (earlier ((looked b).take c)) (filled Γ a ns r) held sum tags
    rw [e']; exact .pure ⟨rfl, rfl, q.2.1, I.grow q⟩
  refine (reply_first I e n mv _ r held sum tags).same (.refl _) (.of_eq ?_)
  rw [serve_seq, passR, bind_map_left, reply_eq (b := b) fun f => lookR f _, e, n, Option.elim_some, Option.elim_some]
  refine congrArg _ (funext ?_)
  have run : w.runs[c]? = some (a.party, a.dg.1) := by rw [I.runs, List.getElem?_map, e]; rfl
  rintro ⟨⟨_ | m, _⟩, _⟩
  · rfl
  simp only [serve_seq, afresh_eq _ _ run, bind_map_left, serve_pure, Option.elim_some, remade, _root_.map_bind, map_pure]
theorem move_all (hρ : ρ.Ok) (I : Knows D.nonces b.1.1.runs T U w) (m : Move F Γ) :
    Link (Post T) ((wire L s.W m D).serve (codeL ρ s K g) (b, k, T, U)) ((guard (.inl (.inl m)) w).serve (moveR ρ L s K g) ((D, b), k)) := by
  cases m with
  | base x => exact passes_on (m := .base x) (next := fun _ => w) (move_base I x)
  | start j t => exact passes_on (move_start I hρ j t)
  | begin c ns => exact passes_on (move_begin I c ns)
  | reply c r held sum tags => exact move_reply I c r held sum tags
  | pass c v tags => exact move_pass I c v tags
  | G x => exact passes_on (m := .G x) (next := fun _ => w) (move_hash I x)
  | key n i j y => exact passes_on (m := .key n i j y) (next := fun _ => w) (move_key I n i j y)
variable (ρ L s K g)
def hostL (x : Padded F Γ) (u : StTwo K Γ) := ((hostTwo ρ L s K x u).via refuse).via (fixing g)
def hostR (x : Padded F Γ) (v : StThree K Γ) := (hostThree ρ L s K x v).via (fixing g)
def Follows (u : StTwo K Γ) (v : StThree K Γ) : Prop := v.1 = u.1 ∧ v.2.2 = (u.2.1, u.2.2.1) ∧ ¬ u.2.2.2.1.late ∧
  Knows u.2.1.1.nonces u.2.1.2.1.1.runs u.2.2.2.1 u.2.2.2.2 v.2.1
variable {ρ L s K g}
theorem step_all (hρ : ρ.Ok) (x u v) (h : Follows K u v) : Link (fun r r' => r.2.2.2.2.1.late ∨ r.1 = r'.1 ∧ Follows K r.2 r'.2)
    (hostL ρ L s K g x u) (hostR ρ L s K g x v) := by
  obtain ⟨P, ⟨D, b⟩, k, T, U⟩ := u
  obtain ⟨P', w, z⟩ := v
  obtain ⟨rfl, rfl, l, I⟩ : P' = P ∧ z = ((D, b), k) ∧ ¬ T.late ∧ Knows D.nonces b.1.1.runs T U w := h
  rcases x with ((m | y) | p) | y
  · rw [hostL, hostR, hostTwo, hostThree, via_map, via_map, via_map, via_serve, via_serve, via_serve]
    erw [core_serve (primL K g) m]
    rw [Functor.map_map]
    refine .map ((move_all hρ I m).mono ?_)
    rintro r ⟨_, _⟩ ⟨e, rfl, q, J⟩
    exact .inr ⟨e, rfl, rfl, mt q.1 l, J⟩
  · exact .right (sample _) fun _ => .pure (.inr ⟨rfl, rfl, rfl, l, I⟩)
  · exact .pure ((Classical.em _).imp_right fun q => ⟨rfl, rfl, rfl, q, I.more p q⟩)
  · rw [hostL, hostR, hostTwo, hostThree, via_map, via_map, via_map, lookup_via, lookup_via]
    exact link_same _ fun _ => .inr ⟨rfl, rfl, rfl, l, I⟩
theorem stays_late (x) (u : StTwo K Γ) (h : u.2.2.2.1.late) : Leaves (·.2.2.2.2.1.late) (hostL ρ L s K g x u) := by
  refine leaves_via (leaves_via ?_ _) _
  have all (x : Prim Γ) (u : Left Γ) (h : u.2.1.late) : Leaves (·.2.2.1.late) (readAll K x u) := by
    refine leaves_map (leaves_state (B := fun u : Sides G × Own Γ => u.1.late) (fun y t h => ?_) _ h)
    rw [readBy]
    cases x.reader.filter (t.1.cut · (handle y.2))
    exacts [fun _ => h, leaves_map (leaves_all _ fun _ => h)]
  rcases x with (x | p) | y
  · refine leaves_map (leaves_state (B := fun u : Left Γ => u.2.1.late) (fun y t h => ?_) _ h)
    rcases y with y | y
    · exact fun _ => h
    have := all y t h
    cases y with
    | test e j i d x t' => rw [primTwo]; split_ifs; exacts [fun _ => h, this]
    | _ => exact this
  · exact Or.inl h
  · exact leaves_map (leaves_all _ fun _ => h)
theorem until_late {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {I : σ → τ → Prop} {B : σ → Prop} (stays : ∀ x u, B u → Leaves (B ·.2) (h x u))
    (step : ∀ x u v, I u v → Link (fun r r' => B r.2 ∨ r.1 = r'.1 ∧ I r.2 r'.2) (h x u) (h' x v))
    {f : β × σ → Prog Q' R' Prop} {f' : β × τ → Prog Q' R' Prop} (lost : ∀ r, B r.2 → Leaves (¬ ·) (f r))
    (fin : ∀ a u v, I u v → (f (a, u)).Below (f' (a, v))) (p : Prog Q R β) {u v} (i : I u v) : (p.serve h u >>= f).Below (p.serve h' v >>= f') := by
  induction p generalizing u v with
  | ret a => exact fin a u v i
  | draw μ k ih => exact .right (sample μ) fun a => ih a i
  | ask x k ih =>
    intro S H t
    show mean (lawWith H ((h x u >>= _) >>= f) t) _ ≤ mean (lawWith H ((h' x v >>= _) >>= f') t) _
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean_lawWith_seq, mean_lawWith_seq]
    refine (step x u v i S H t _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro ⟨r, t⟩ ⟨r', _⟩ ⟨c | ⟨e, i'⟩, rfl⟩
    · exact (mean_le _ fun y m => (ind_neg (lawWith_leaves (leaves_bind (leaves_state stays (k r.1) c) lost) t y m)).le).trans zero_le
    · dsimp only; rw [← e]; exact ih r.1 i' S H t
theorem play_via {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (Φ : Wider Γ) (r : (x : Q) → Prog Q' R' (R x)) (ora h) (start : K.σ → σ) (last ok A) :
    (play Φ K ora h start last ok A).via r = play Φ K (fun y => (ora y).via r) (fun s x u => (h s x u).via r) start last ok A := by
  have c : (constants (G := G)).via r = constants := by
    have := congrArg (Prod.fst <$> ·) ((serve_still r (constants (G := G)) ()).symm.trans (serve_constants _ ()))
    simpa only [Functor.map_map, id_map'] using this
  simp only [play, via_bind, c, via_via, via_serve, via_map]
theorem guardedLe : Guarded := fun G α F Γ Φ ρ L K A hρ g => by
  rw [gameTwo, gameThree, play_via, play_via, play_via]
  refine .right _ fun s => .right _ fun y => until_late (I := Follows K) (B := fun u => u.2.2.2.1.late) stays_late (step_all hρ)
    (fun r l => leaves_map (leaves_all _ fun _ q => q.2 l)) ?_ _ ⟨rfl, rfl, id, rfl, rfl, rfl, nofun, nofun, nofun, fun _ _ n => (n rfl).elim⟩
  rintro a u ⟨_, w, _⟩ ⟨rfl, rfl, -⟩
  exact .map _ fun _ q => ⟨q.1, trivial⟩
theorem compiles : Compiles := compiles_of toOne toTwo guardedLe
end MoulinBlock.EngineWire.Apart
