import RobustTables.Proof.Ahead.Feigned.Plan

/-! # No move after the message reads a pad of Commit of an honest pair -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy)

section General
variable {Q σ α β : Type} {A : Q → Type}
/-- The code has one law under both hosts. -/
def Alike (H H' : (x : Q) → σ → PMF (A x × σ)) (c : Prog Q A α) : Prop := ∀ t, lawWith H c t = lawWith H' c t
namespace Alike
variable {H H' : (x : Q) → σ → PMF (A x × σ)}
theorem ret (a : α) : Alike H H' (pure a) := fun _ => rfl
theorem seq {c : Prog Q A α} {f : α → Prog Q A β} (a : Alike H H' c) (b : ∀ x, Alike H H' (f x)) : Alike H H' (c >>= f) := fun t => by
  rw [lawWith_seq, lawWith_seq, a t]; exact congrArg _ (funext fun r => b r.1 r.2)
theorem map {c : Prog Q A α} (f : α → β) (a : Alike H H' c) : Alike H H' (f <$> c) := a.seq fun _ => ret _
theorem draws (l : PMF α) : Alike H H' (sample l) := fun _ => rfl
theorem asks {x : Q} (e : H x = H' x) : Alike H H' (call x) := fun t => by rw [lawWith_call, lawWith_call, e]
theorem ite {c : Prop} {_ : Decidable c} {a b : Prog Q A α} (u : Alike H H' a) (v : Alike H H' b) : Alike H H' (if c then a else b) := by
  split_ifs; exacts [u, v]
theorem elim {o : Option β} {a : Prog Q A α} {b : β → Prog Q A α} (u : Alike H H' a) (v : ∀ y, Alike H H' (b y)) : Alike H H' (o.elim a b) := by
  cases o; exacts [u, v _]
theorem all {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Alike H H' (f i)) : Alike H H' (each n f) := by
  induction n with
  | zero => exact ret _
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => ret _
theorem mapM {f : β → Prog Q A α} {l : List β} (h : ∀ b ∈ l, Alike H H' (f b)) : Alike H H' (l.mapM f) := by
  induction l with
  | nil => exact ret _
  | cons b l ih => rw [List.mapM_cons]; exact (h b (by simp)).seq fun _ => (ih fun c hc => h c (by simp [hc])).seq fun _ => ret _
theorem serve {Q' ρ : Type} {A' : Q' → Type} {k : (x : Q') → ρ → Prog Q A (A' x × ρ)} (h : ∀ x s, Alike H H' (k x s)) (c : Prog Q' A' α) (s : ρ) :
    Alike H H' (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact ret _
  | draw l f ih => exact fun t => congrArg l.bind (funext fun b => ih b s t)
  | ask x f ih => exact (h x s).seq fun r => ih r.1 r.2
variable {Z : Type} {Y : Z → Type} (g : (z : Z) → Y z)
theorem up {c : Prog Q A α} (a : Alike H H' c) : Alike (After.beside H g) (After.beside H' g) (lift c) := fun t => by
  rw [Pairs.law_lift, Pairs.law_lift, a t]
theorem mine (z : Z) : Alike (After.beside H g) (After.beside H' g) (own z) := asks rfl
end Alike
end General

variable {p : Profile} {X : Firm p} {C C' F : Finset p.Party} {Q : ℕ} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {β : Type}
variable (h g) in
abbrev OnWire (c : With X.R Bytes (fun _ => Out) β) : Prop := Alike (wireBy h (wiresOf g)) (wireBy h (basesOf g)) c
variable (h g) in
abbrev OnRear (c : X.Rear β) : Prop := Alike (rearBy h (wiresOf g) (latesOf g)) (rearBy h (basesOf g) (latesOf g)) c
theorem on_look {z : Table X.R} (n : ∀ a, z ≠ .pads (.commit a)) : OnWire h g (look z) := by
  refine Alike.asks ?_
  rcases z with _ | ⟨_ | _ | _⟩ | _ | _ <;> first | rfl | exact (n _ rfl).elim
theorem on_hash (z) : OnWire h g (look (.hash z)) := on_look nofun
theorem on_coin (n) : OnWire h g (look (.coinKeys n)) := on_look nofun
theorem on_kit (κ) : OnWire h g (look (.kitKeys κ)) := on_look nofun
theorem on_secrets (l : Label p) : OnWire h g (secretsOf l) := by
  cases l with
  | step v => exact (on_coin _).seq fun _ => (Alike.all fun i : Fin 16 => on_kit (position v i).kit).seq fun _ => .ret _
  | _ => exact .ret _
theorem on_locked (σ o s j l) : OnWire h g (locked C' σ o s j l) := by
  cases l with
  | step v => exact Alike.all fun i : Fin 16 => Alike.ite ((on_hash (.lock v i j _)).map _) (.ret _)
  | _ => exact .ret _
theorem on_streams (σ s j l) : OnWire h g (streams C' σ s j l) := by
  cases l with
  | step v => exact (Alike.all fun i : Fin 16 => Alike.ite (on_hash (.body v i j _)) (.ret _)).map _
  | _ => exact .ret _
theorem on_booked (x s) : OnWire h g (booked C Q key F x s) := by
  refine Alike.serve (fun z V => ?_) _ _
  rcases z with z | z
  · exact (Alike.asks rfl).map _
  · exact Alike.ite (.draws _) (.ret _)
theorem on_show (j n i k s) : OnWire h g (Wire.move C C' Q key (.show j n i k) s) :=
  Alike.elim (.ret _) fun _ => (on_kit _).seq fun _ => Alike.ite ((on_booked _ _).map _) (.ret _)
theorem on_asked (z) : OnRear h g (asked z) := Alike.mine (latesOf g) (Sum.inl z)
theorem on_masks (d) : OnRear h g (masksOf d) := Alike.mine (latesOf g) (Sum.inr d)
theorem on_pads {l : Label p} (n : ∀ a, l ≠ .commit a) : OnRear h g (padsAt C l) :=
  ((on_look fun a e => n a (by cases e; rfl)).up _).seq fun _ => (on_asked _).seq fun _ => .ret _
theorem on_pair (j v) : OnRear h g (pairPads C j v) := (Alike.mapM fun l hl => (on_pads fun a e => by
  subst e
  rcases List.mem_cons.1 hl with u | u
  · cases u
  · obtain ⟨_, -, u⟩ := List.mem_map.1 u; cases u).map _).map _
theorem on_tags (σ s j l) : OnRear h g (tags C' (fun v i k => asked (.tag v i j k)) σ s j l) := by
  cases l with
  | step v =>
    refine Alike.ite ((on_asked _).seq fun _ => ?_) ((Alike.ret _).seq fun _ => ?_) <;>
    exact (Alike.all fun _ => Alike.ite ((on_asked _).seq fun _ => (on_asked _).seq fun _ => Alike.ret _) (Alike.ret _)).seq fun _ => Alike.ret _
  | _ => exact .ret _
theorem on_send (σ o j) {l : Label p} (n : ∀ a, l ≠ .commit a) : OnRear h g (Firm.send C C' σ o j l) :=
  ((on_secrets l).up _).seq fun _ => (on_pads n).seq fun _ => ((on_locked _ _ _ _ _).up _).seq fun _ => ((on_streams _ _ _ _).up _).seq fun _ =>
    (on_tags _ _ _ _).seq fun _ => .ret _
theorem on_holds (W V j) (c : X.Aft) : OnRear h g (c.holds C' key W V j) := by
  cases c with
  | lanes => exact (on_asked _).map _
  | row => exact ((on_secrets _).up _).seq fun _ => (on_asked _).seq fun _ => (on_masks _).seq fun _ => .ret _
theorem on_showing {j n i k W V} {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ o W, OnRear h g (f o W)) :
    OnRear h g (onShowing C C' Q key j n i k W V f) :=
  Alike.elim (.ret _) fun _ => Alike.ite (((on_kit _).up _).seq fun _ => Alike.ite
    (((on_show _ _ _ _ _).up _).seq fun _ => (hf _ _).map _) (.ret _)) (.ret _)
theorem note_label (D : Desk X.R) (named B) (x : Call p) (r : x.Reply) {j l chals} (e : (D.note named B x r).2 = some (j, l, chals)) (a) :
    l ≠ .commit a := by
  rintro rfl
  cases x with
  | list => cases r <;> cases e
  | step i n =>
    cases r with
    | none => cases e
    | some r =>
      obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 e
      cases u
  | _ => cases e

theorem stepSame : StepSame := fun p X C C' Q ε ν key τ h _ g x W V t opened => by
  refine (?_ : OnRear h g _) t
  cases x with
  | hash z => exact ((on_hash z).up _).map _
  | ask z => exact (on_asked _).map _
  | masks d => exact (on_masks _).map _
  | pads l e =>
    simp only [step]
    split_ifs with u
    swap
    · exact .ret _
    intro t
    rw [lawWith_map, lawWith_map, Pairs.gives_pads, Pairs.gives_pads, PMF.pure_map, PMF.pure_map]
    simp only [After.pad, if_pos (opened e u)]
  | probe => exact ((on_secrets _).up _).map _
  | call x named =>
    refine Alike.ite (((on_booked _ _).up _).seq fun r => ?_) (.ret _)
    dsimp only
    split
    · next e => exact (on_send _ _ _ (note_label _ _ _ _ _ e)).seq fun _ => .ret _
    · exact .ret _
  | «show» => exact ((on_show _ _ _ _ _).up _).map _
  | dispute =>
    exact Alike.elim (.ret _) fun _ => Alike.ite (((on_secrets _).up _).seq fun _ => Alike.ite
      ((on_asked _).seq fun _ => (on_masks _).seq fun _ => (on_pair _ _).seq fun _ => .ret _) (.ret _)) (.ret _)
  | sign | dismiss => exact .ret _
  | pair => exact Alike.ite ((on_masks _).map _) (.ret _)
  | lanes => rw [step]; refine on_showing fun _ _ => ?_; exact (on_asked _).seq fun _ => .ret _
  | places => rw [step]; refine on_showing fun _ _ => ?_; exact .ret _
  | judge => exact (on_holds _ _ _ _).map _

end RobustTables.Ahead.Feigned
