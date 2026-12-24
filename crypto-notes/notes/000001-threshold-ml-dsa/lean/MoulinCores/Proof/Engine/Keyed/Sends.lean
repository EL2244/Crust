import MoulinCores.Proof.Engine.Keyed.Right
import MoulinCores.Proof.Engine.Keyed.Loops
import MoulinCores.Proof.Engine.Keyed.Marks
import MoulinCores.Proof.Engine.Keyed.Blend

/-! # Second kind on keys: a message under another host, and moves before the message through `relay` -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Message Table Desk Rings With look)
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed.Proof
open Run.Frame Frame.Supply Enters
open Run.Swap (hosting barePorts lift)
open Stack (move Firm Step Admitted remark isLate blend)

section General
variable {Q Q' Z σ α : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type}
theorem serve_each {h : (c : Q) → σ → Prog Q' A' (A c × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q A α} {g : Fin n → Prog Q' A' α}
    (e : ∀ i, (f i).serve h s = (·, s) <$> g i) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih (fun i => e i.succ), serve_pure, map_bind, map_pure]
theorem leaves_of_map {β : Type} {f : α → β} {P : β → Prop} {x : Prog Q A α} (h : Common.Leaves P (f <$> x)) : Common.Leaves (fun a => P (f a)) x := by
  induction x with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)
/-- The first family of calls is answered by `g`, and the second passes. -/
def up (g : (c : Q) → Prog Q' A' (A c)) : (c : Q ⊕ Z) → Prog (Q' ⊕ Z) (Two A' V) (Two A V c)
  | .inl c => (g c).via fun z => call (R := Two A' V) (.inl z)
  | .inr z => call (R := Two A' V) (.inr z)
theorem aside_via (ν : (z : Z) → PMF (V z)) (g : (c : Q) → Prog Q' A' (A c)) (x : Prog (Q ⊕ Z) (Two A V) α) : (aside ν x).via g = aside ν (x.via (up g)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  congr; funext c T
  rcases c with c | z
  · simp only [keeps, up, via_map, via_call, serve_via, serve_call]
    rw [serve_still call, via_self]
  · simp only [keeps, up, serve_call]
    split <;> rfl
theorem aside_map {β : Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (x : Prog (Q ⊕ Z) (Two A V) α) : f <$> aside ν x = aside ν (f <$> x) := by
  simp only [aside, serve_map, Functor.map_map]

variable {p : Profile} {R : Rings p} (c : p.Crew) (holds : R.Holds) (lead : High) (x : R.Values) (y : Vec 5 Fq) (j : p.Party)
theorem send_serve {h : (c : Q ⊕ Table R) → σ → With (R := R) Q' A' (Two A Table.Val c × σ)} {s : σ}
    (hl : ∀ z, (look z : With (R := R) Q A _).serve h s = (·, s) <$> look z) (l : Label) {pad pad' seed seed'}
    (hp : ∀ i, i ≠ j → (pad i).serve h s = (·, s) <$> pad' i) (hs : ∀ U : Sets p.Party p.f, j ∉ U.1 → (seed U).serve h s = (·, s) <$> seed' U) :
    (send c holds lead x y j l pad seed).serve h s = (·, s) <$> send c holds lead x y j l pad' seed' := by
  have pads : (each p.N fun i => if i = j then pure 0 else pad i).serve h s = (·, s) <$> each p.N fun i => if i = j then pure 0 else pad' i :=
    serve_each fun i => by
      split
      · rfl
      · next h => exact hp i h
  have seeds : (eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else seed U).serve h s =
      (·, s) <$> eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else seed' U := by
    rw [eachOf, eachOf, serve_map, serve_each (g := fun i => if j ∈ ((Fintype.equivFin (Sets p.Party p.f)).symm i).1 then pure 0 else seed' _) fun i => ?_,
      Functor.map_map, Functor.map_map]
    split
    · rfl
    · next h => exact hs _ h
  cases l <;> simp only [send, serve_seq, pads, seeds, hl, bind_map_left, map_bind, serve_pure, map_pure, pure_bind]
  refine congrArg _ (funext fun P => congrArg _ (funext fun χ => ?_))
  erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun v => ?_)
  erw [pure_bind, pure_bind]
  split
  · erw [serve_seq, hl, bind_map_left, map_bind]
    refine congrArg _ (funext fun _ => ?_)
    erw [serve_seq, hl, bind_map_left, map_bind]
    rfl
  · rfl
theorem send_via (g : (c : Q) → Prog Q' A' (A c)) (l : Label) (pad seed) : (send c holds lead x y j l pad seed).via (up g) =
    send c holds lead x y j l (fun i => (pad i).via (up g)) fun U => (seed U).via (up g) := by
  have := send_serve c holds lead x y j (h := fun c (s : Unit) => (·, s) <$> up g c) (s := ()) (fun z => serve_call ..) l
    (pad := pad) (seed := seed) (fun i _ => serve_still ..) fun U _ => serve_still ..
  rw [serve_still] at this
  simpa only [Functor.map_map, id_map'] using congrArg (Prod.fst <$> ·) this
theorem send_calls {o : Q ⊕ Table R → Bool} (hl : ∀ z, o (.inr z) = false) (l : Label) {pad seed} (hp : ∀ i, Prog.Calls o (pad i) 0) {U₀ : Sets p.Party p.f} {k : ℕ}
    (hs : ∀ U, Prog.Calls o (seed U) (if U = U₀ then k else 0)) {n : ℕ} (hk : ∀ a v, l = .release a v → k ≤ n) :
    (send (A := A) c holds lead x y j l pad seed).Calls o n := by
  have pads {β : Type} [Zero β] {pad : p.Party → With (R := R) Q A β} (hp : ∀ i, Prog.Calls o (pad i) 0) :
      (each p.N fun i => if i = j then pure 0 else pad i).Calls o 0 := (Calls.each (a := 0) fun i => Calls.ite (Calls.pure _ _) (hp i)).mono (by simp)
  have look (z : Table R) : (look z : With (R := R) Q A _).Calls o 0 := Calls.call_zero (hl z) 0
  cases l
  · exact (pads hp).bind_le (b := 0) (fun _ => trivial) (Nat.zero_le _)
  · exact (pads hp).bind_le (b := 0) (fun _ => trivial) (Nat.zero_le _)
  · refine Calls.bind_le (a := k) (b := 0) (Calls.map ((Loops.calls_each (k := fun i => if (Fintype.equivFin _).symm i = U₀ then k else 0)
      fun i => Calls.ite (Calls.pure _ _) (hs _)).mono ?_)) (fun P => Calls.bind_le (a := 0) (b := 0) (look _) (fun χ => Calls.bind_le (a := 0) (b := 0)
        ((pads hp).bind_le (b := 0) (fun _ => trivial) le_rfl) (fun m => ?_) le_rfl) le_rfl) (hk _ _ rfl)
    · rw [(Fintype.equivFin _).symm.sum_comp fun U => if U = U₀ then k else 0]; simp
    · split
      · exact Calls.bind_le (a := 0) (b := 0) (look _) (fun _ => Calls.bind_le (a := 0) (b := 0) (look _) (fun _ => trivial) le_rfl) le_rfl
      · trivial
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key)
/-- The calls of the functionality, as moves. -/
abbrev asMoves := moves (F := F) (C := C) (C' := C') (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c))
/-- Code on the ports, below the stack, as moves. -/
def deep {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : K.Memory Z) : F.RunPlayer C C' (β × K.Memory Z) := (x.serve (K.stack X opens Z w) s).via asMoves
/-- `relay` with no notes. -/
def plain : (x : F.Turn (K.Post B)) → K.Memory Z → F.RunPlayer C C' (Reply K RB (.inr (.inl x)) × K.Memory Z)
  | .hash z, s => (·, s) <$> move (.inr (.hash z))
  | .key a b, s => (·, s) <$> move (.inr (.key a b))
  | .collect j n, s => (·, s) <$> move (.inr (.collect j n))
  | .fail j n, s => (·, s) <$> move (.inr (.fail j n))
  | .late x m, s => (·, s) <$> move (.inr (.late x m))
  | .draw j, s => deep X opens Z w (call (R := Port.Ans RB) (.draw j)) s
  | .start j x, s => deep X opens Z w (K.run (.start j x 0)) s
  | .engine z, s => deep X opens Z w ((K.barring B RB L.own).pass z) s
theorem down_plain {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) :
    (fun r => (r.1, r.2.1)) <$> down X opens Z w x s = deep X opens Z w x s.1 := by
  rw [down, Functor.map_map]
  exact Stack.drop_notes (σ := F.Track C C') asMoves (fun t c a => t.see c a) (x.serve (K.stack X opens Z w) s.1) s.2.toTrack
theorem deep_call (c s) : deep X opens Z w (call c) s = Stack.down K X opens Z w c s := by rw [deep, serve_call]; rfl
theorem host_barred (x h s) : (hosting ν N (K.barring B RB L.own) key (.inr x) h).serve (lift (lift (Stack.bare K X opens Z w))) s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (plain X L opens Z w x s).serve (hosting ν N (barePorts F C C') key) h := by
  have e := fun x => Stack.host_bare (ν := ν) K X opens Z w N key (.inr x) h s
  rcases x with z | ⟨a, b⟩ | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
  · exact e (.hash z)
  · exact e (.key a b)
  · rw [plain, deep_call]; exact e (.draw j)
  · rw [plain, Frame.Supply.run, deep_call]
    rcases x with o | x
    exacts [e (.start j (.inl o)), e (.start j (.inr x))]
  · exact e (.collect j n)
  · exact e (.fail j n)
  · exact e (.late x m)
  · show Prog.serve _ (_ <$> port ((K.barring B RB L.own).pass z)) _ = _
    rw [serve_map, Swap.serve_port, plain, deep, Stack.serve_down N key (Loops.barred_calls X opens Z w L.own z s).1, Functor.map_map, via_serve]; rfl
theorem deep_step {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) {s : K.Memory Z} (h : Firm s) :
    Common.Leaves (fun r => Firm r.2 ∧ Step s r.2) (deep X opens Z w x s) := Ends.via (Stack.serve_step K X opens Z w x h) _
attribute [local irreducible] Common.Leaves in
theorem plain_step (x) {s : K.Memory Z} (h : Firm s) : Common.Leaves (fun r => Firm r.2 ∧ Step s r.2) (plain X L opens Z w x s) := by
  cases x <;> rw [plain]
  case draw j => exact (deep_step X opens Z w (call (R := Port.Ans RB) (.draw j)) h :)
  case start j x => exact (deep_step X opens Z w (K.run (.start j x 0)) h :)
  case engine z => exact deep_step (β := Reply K RB (.inr (.inl (.engine z)))) X opens Z w ((K.barring B RB L.own).pass z) h
  all_goals exact Ends.map _ fun _ => ⟨h, .refl s⟩
theorem down_keyed {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) : Common.Leaves (fun r => r.2.2.keyed = s.2.keyed) (down X opens Z w x s) :=
  Ends.map _ fun _ => rfl
theorem plain_blend (x g s) : plain X L opens Z (blend Z L.own w g) x s = plain X L opens Z w x s := by
  have one (c) (h : ∀ j a x, c ≠ .top (.inr (.stream j a x))) : deep X opens Z (blend Z L.own w g) (call c) s = deep X opens Z w (call c) s := by
    rw [deep, deep, serve_call, serve_call, Stack.stack_blend X opens Z L.own w g c s fun j a x e => absurd e (h j a x)]
  cases x
  case draw => exact one _ nofun
  case start => exact one _ nofun
  case engine z => rw [plain, plain, deep, deep, Stack.barred_blend]
  all_goals rfl
variable {x : F.Turn (K.Post B)} (hx : isLate (.inr x) = false)
include hx
theorem relay_plain (s : Side Z) : (fun r => (r.1, r.2.1)) <$> relay X L opens Z w (.inr (.inl x)) s = plain X L opens Z w x s.1 := by
  cases x
  case draw | start | engine => exact down_plain ..
  case late => exact absurd hx (by simp [isLate])
  case collect =>
    simp only [relay, plain, Functor.map_map]
    refine congrArg (· <$> _) (funext fun ok => ?_)
    split <;> rfl
  all_goals rfl
attribute [local irreducible] Common.Leaves in
theorem relay_keyed (s : Side Z) : Common.Leaves (fun r => r.2.2.keyed = s.2.keyed) (relay X L opens Z w (.inr (.inl x)) s) := by
  cases x
  case late => exact absurd hx (by simp [isLate])
  all_goals rw [relay]
  case collect => exact Ends.map _ fun r => by dsimp only; split <;> rfl
  case draw j => exact (down_keyed X opens Z w (call (R := Port.Ans RB) (.draw j)) s :)
  case start j x => exact down_keyed (β := Reply K RB (.inr (.inl (.start j x)))) X opens Z w (K.run (.start j x 0)) s
  case engine z => exact down_keyed (β := Reply K RB (.inr (.inl (.engine z)))) X opens Z w ((K.barring B RB L.own).pass z) s
  all_goals exact Ends.map _ fun r => rfl
theorem plain_early (s : K.Memory Z) : (plain X L opens Z w x s).Calls isLate 0 := by
  have m {β : Type} (y : Prog (F.setting C C').Both (Both.Ans _) β) : (y.via asMoves).Calls isLate 0 :=
    Stack.via_none (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> first | exact Calls.call_zero rfl 0 | trivial) y 0
  cases x
  case late => exact absurd hx (by simp [isLate])
  case draw | start | engine => exact m _
  all_goals exact (Calls.call_zero rfl 0).map

end MoulinCores.Run.Keyed
