import MoulinTables.Witness.Wire.Controls
import MoulinTables.Witness.Small

/-! # The game on messages with a cut chain, and its moves under fixed oracles -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (beside Same Steady ends_picks)
variable {p : Profile} {R : Rings p} (cut : Chain R → Chain R) (C C' : Finset p.Party) (Q : ℕ) {α β : Type}

/-- `send`, with the chains cut. -/
def sendCut (σ : Setting R) (o : Values R) (j : p.Party) : (l : Label p) → With R Bytes (fun _ => Out) (l.Msg R × (Fin 16 → Vec 5 Fq))
  | .step v => sendBy cut C C' ⟨σ, o, 0, 0⟩ v j
  | l => send C C' σ o 0 j l
/-- `move`, with the chains cut. -/
def moveBy (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .call x named, (W, V) => if W.Admits x then do
      let ((r, B), V) ← booked C Q key C' x (W, V)
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l, chals) => (fun u => ((r, some ⟨l, u⟩), W, V)) <$> sendCut cut C C' (W.setting chals) (values key V) j l
      | none => pure ((r, none), W, V)
    else pure ((x.refuse, none), W, V)
  | x, s => move C C' Q key x s
/-- **With no cut these are the moves of the game.** -/
theorem moveBy_id (key : Key) : moveBy (R := R) id C C' Q key = move C C' Q key := by
  have : sendCut (R := R) id C C' = fun σ o j l => send C C' σ o 0 j l := by funext σ o j l; cases l <;> rfl
  funext x s
  cases x <;> simp only [moveBy, move, this]
  rfl
def hostBy (key : Key) : (x : Bytes ⊕ Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => moveBy cut C C' Q key x s
/-- A run under a key, before the last test of the game. -/
def played (key : Key) (A : Player R α) : With R Bytes (fun _ => Out) (α × Desk R × Vault p) := A.serve (hostBy cut C C' Q key) ({}, {})
def act (x : Move R) : Player R x.Reply := call (R := Two (fun _ => Out) Move.Reply) (.inr x)

variable (g : (z : Table R) → z.Val) (H : Bytes → Out) (key : Key)
/-- The vault as the book meets it on messages. -/
def early : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => pure (H x, V)
  | .inr x, V => if Stays x then Vault.answer key x V else pure (blank x, V)
theorem fixed_serve {Z Y σ : Type} {A : Z → Type} {V : Y → Type} (f : (y : Y) → V y) (h : (x : Z) → σ → Prog Y V (A x × σ)) (c : Prog Z A α) (s : σ) :
    fixed f (c.serve h s) = lawWith (fun x s => fixed f (h x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_booked (F : Finset p.Party) (x : Call p) (W : Desk R) (V : Vault p) :
    fixed (oracles g H) (booked C Q key F x (W, V)) = lawWith (early H key) (Book.step C F Q x W.book) V := by
  rw [booked, fixed_serve]
  congr 1
  funext z V
  cases z with
  | inl z => rfl
  | inr z => simp only [early]; split_ifs; exacts [PMF.bind_pure _, rfl]
/-- Each end of the program meets `P`. -/
def Ends (P : α → Desk R × Vault p → Prop) (c : Player R α) (s : Desk R × Vault p) : Prop :=
  ∀ r ∈ (fixed (oracles g H) (c.serve (hostBy cut C C' Q key) s)).support, P r.1 r.2
variable {cut C C' Q g H key} {P : β → Desk R × Vault p → Prop} {W : Desk R} {V : Vault p}
theorem mem_seq {c : Player R α} {f : α → Player R β} {s r} : r ∈ (fixed (oracles g H) ((c >>= f).serve (hostBy cut C C' Q key) s)).support ↔
    ∃ y ∈ (fixed (oracles g H) (c.serve (hostBy cut C C' Q key) s)).support,
      r ∈ (fixed (oracles g H) ((f y.1).serve (hostBy cut C C' Q key) y.2)).support := by
  rw [serve_seq, fixed_bind, PMF.mem_support_bind_iff]
theorem ends_pure {a : β} {s} (h : P a s) : Ends cut C C' Q g H key P (pure a) s := fun r hr => by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
theorem ends_seq {c : Player R α} {f : α → Player R β} {s} (h : Ends cut C C' Q g H key (fun a s => Ends cut C C' Q g H key P (f a) s) c s) :
    Ends cut C C' Q g H key P (c >>= f) s := fun r hr => let ⟨y, hy, hr⟩ := mem_seq.1 hr; h y hy r hr
theorem ends_act {x : Move R} {P : x.Reply → Desk R × Vault p → Prop} {s}
    (h : ∀ r ∈ (fixed (oracles g H) (moveBy cut C C' Q key x s)).support, P r.1 r.2) : Ends cut C C' Q g H key P (act x) s := fun r hr => by
  rw [act, serve_call] at hr; exact h r hr
theorem ends_hash {z : Hash R} {f : z.Val → Player R β} {s} (h : Ends cut C C' Q g H key P (f (g (.hash z))) s) :
    Ends cut C C' Q g H key P (act (.hash z) >>= f) s := ends_seq (ends_act fun r hr => by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h)
/-- The ends of a call that sends no message. -/
theorem mem_quiet {x : Call p} {named} (ha : W.Admits x) (quiet : ∀ B r, (W.note named B x r).2 = none) {r} :
    r ∈ (fixed (oracles g H) (moveBy cut C C' Q key (.call x named) (W, V))).support ↔
      ∃ y ∈ (lawWith (early H key) (Book.step C C' Q x W.book) V).support, r = ((y.1.1, none), (W.note named y.1.2 x y.1.1).1, y.2) := by
  simp only [moveBy, if_pos ha, fixed_bind, fixed_booked, PMF.mem_support_bind_iff]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [show W.note named y.1.2 x y.1.1 = ((W.note named y.1.2 x y.1.1).1, none) from Prod.ext rfl (quiet ..)]
  exact PMF.mem_support_pure_iff _ _
theorem ends_quiet {x : Call p} {named} {f : (Move.call x named).Reply → Player R β} (ha : W.Admits x) (quiet : ∀ B r, (W.note named B x r).2 = none)
    (h : ∀ y ∈ (lawWith (early H key) (Book.step C C' Q x W.book) V).support,
      Ends cut C C' Q g H key P (f (y.1.1, none)) ((W.note named y.1.2 x y.1.1).1, y.2)) :
    Ends cut C C' Q g H key P (act (.call x named) >>= f) (W, V) :=
  ends_seq (ends_act fun r hr => by obtain ⟨y, hy, rfl⟩ := (mem_quiet ha quiet).1 hr; exact h y hy)
/-- The ends of a call that sends a message. -/
theorem ends_sends {x : Call p} {named} {f : (Move.call x named).Reply → Player R β} (ha : W.Admits x)
    (h : ∀ y ∈ (lawWith (early H key) (Book.step C C' Q x W.book) V).support, ∃ j l chals, W.note named y.1.2 x y.1.1 = ({ W with book := y.1.2 }, some (j, l, chals)) ∧
      ∀ u ∈ (fixed (oracles g H) (sendCut cut C C' (Desk.setting { W with book := y.1.2 } chals) (values key y.2) j l)).support,
        Ends cut C C' Q g H key P (f (y.1.1, some ⟨l, u⟩)) ({ W with book := y.1.2 }, y.2)) :
    Ends cut C C' Q g H key P (act (.call x named) >>= f) (W, V) := ends_seq (ends_act fun r hr => by
  simp only [moveBy, if_pos ha, fixed_bind, fixed_booked, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨j, l, chals, e, h⟩ := h y hy
  rw [e, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  exact h u hu)
/-- Code that calls only the hash and steps that stay meets the true vault. -/
theorem early_eq (c : Code p α) (h : Only (fun | .inl _ => True | .inr x => Stays x) c) (V : Vault p) :
    lawWith (early H key) c V = lawWith (beside H key) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun b hb => ih b (h b hb) V
  | ask x k ih =>
    have e : early H key x V = beside H key x V := by cases x; exacts [rfl, if_pos h.1]
    change (early H key x V).bind _ = (beside H key x V).bind _
    rw [e]; exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)

end MoulinTables.Wire.Witness.Controls
