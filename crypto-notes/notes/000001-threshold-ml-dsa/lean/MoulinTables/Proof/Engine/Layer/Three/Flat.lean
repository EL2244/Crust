import MoulinTables.Proof.Engine.Layer.Three.Low

/-! # The game with ideal pads as a program on the oracles -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame
open Layers hiding lift turn
open MoulinCores.Run.Swap (lift aside_serve)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable (N : ℕ) (key : Key) (υ : F.Dg → F.Rounds) (W : Env V.Call (Outer.Ans V.O.Ans)) (κ : Keys L) {α β : Type}

/-- The calls of the translator. -/
abbrev Outs := (Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}) ⊕ L.Ask
abbrev Outs.Ans : Outs L → Type := Two (Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans) Layers.Ask.Ans
def out (x : F.Turn C C' V.Post) (h : x.Stays := by trivial) : Prog (Outs L) (Outs.Ans L) (x.Reply (p.Party → F.Mac) Build.Post.Ans) :=
  call (R := Outs.Ans L) (.inl (.inr ⟨x, h⟩))
def own (z : L.Ask) : Prog (Outs L) (Outs.Ans L) z.Ans := call (R := Outs.Ans L) (.inr z)
/-- The pads toward corrupt parties, in the form of a message. -/
def extra (j : p.Party) (l : Label p) (pads : p.Party → l.Msg F.R) : l.Msg F.R × (Fin 16 → Vec 5 Fq) :=
  (l.gather j fun O => ∑ i ∈ (O ∩ C).erase j, signed j i (pads i), 0)
def padded (k : L.Ring) (j : p.Party) : Option (Message F.R) → Prog (Outs L) (Outs.Ans L) (Option (Message F.R))
  | some ⟨l, u⟩ => (fun pads => some ⟨l, u + extra (C := C) j l pads⟩) <$> L.pads (own L) k j l
  | none => pure none
/-- The moves of the translator. -/
def relay : (x : Move L) → L.Rings → Prog (Outs L) (Outs.Ans L) (Move.Ans L x × L.Rings)
  | .inl z, k => (·, k) <$> call (R := Outs.Ans L) (.inl (.inl z))
  | .inr ⟨.hash z, _⟩, k => (·, k) <$> out L (.hash z)
  | .inr ⟨.key a b, _⟩, k => (·, k) <$> out L (.key a b)
  | .inr ⟨.start j x, _⟩, k => (·, k) <$> out L (.start j x)
  | .inr ⟨.collect j n, _⟩, k => (·, k) <$> out L (.collect j n)
  | .inr ⟨.show j n i y, _⟩, k => (·, k) <$> out L (.show j n i y)
  | .inr ⟨.engine (.inl z), _⟩, k => (·, k) <$> out L (.engine z)
  | .inr ⟨.engine (.inr z), _⟩, k => (·, k) <$> own L z
  | .inr ⟨.draw j, _⟩, k => do
    let g : Option F.Dg ← out L (.draw j)
    if g.isSome ∧ k j = none then
      let r : L.Ring ← each p.N fun l => out L (.engine (.stream j (pair j l) L.label))
      pure (g, update k j (some fun l => if l ∈ C then r l else none))
    else pure (g, k)
  | .inr ⟨.commit j a, _⟩, k => do pure (← padded L (k.at j) j (← out L (.commit j a)), k)
  | .inr ⟨.late x, _⟩, k => do
    let r : x.Reply × Option (Message F.R) ← out L (.late x)
    (sender x).elim (pure (r, k)) fun j => (fun m => ((r.1, m), k)) <$> padded L (k.at j) j r.2
theorem unpadded_eq (P : L.Player α) : L.unpadded P = aside L.law (Prod.fst <$> P.serve (relay L) fun _ => none) := by
  simp only [unpadded]
  congr 3

/-- Code on the engine's calls as code that also has the new oracles. -/
def upV : (c : (V.Call ⊕ Bytes) ⊕ Table F.R) → Frame.Code F L.Call L.Ans (Two (Two (Outer.Ans V.O.Ans) fun _ => Out) Table.Val c)
  | .inl (.inl c) => call (R := Low.Ans L) (.inl (.inl (.inl c)))
  | .inl (.inr z) => hashed z
  | .inr z => look z
def down : (c : ((V.Call ⊕ Bytes) ⊕ Table F.R) ⊕ L.Ask) → Frame.Code F L.Call L.Ans (Two (Two (Two (Outer.Ans V.O.Ans) fun _ => Out) Table.Val) Layers.Ask.Ans c)
  | .inl c => upV L c
  | .inr z => L.ask z
/-- The honest preparers with ideal pads, behind the translator. -/
def ideals : (c : Outs L) → F.Home → Frame.Code F L.Call L.Ans (Outs.Ans L c × F.Home)
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => (turnWith ν N (keyedPorts V) key υ x.1 s).via (upV L)
  | .inr z, s => (·, s) <$> L.ask z
def hostI (x : Move L) (u : L.Rings × F.Home) : Frame.Code F L.Call L.Ans (Move.Ans L x × L.Rings × F.Home) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay L x u.1).serve (ideals L ν N key υ) u.2
def stepI (x : Move L) (u : (L.Rings × F.Home) × Set p.Party × W.σ) : Prog (Cells L) (Cells.Ans L) (Move.Ans L x × (L.Rings × F.Home) × Set p.Party × W.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostI L ν N key υ x u.1).serve (low L W κ) u.2
def gameI (P : KeyShown → L.Player (Bytes × Sig)) (s : W.σ) : Prog (Cells L) (Cells.Ans L) Prop :=
  sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w => sample (unif (F.Dg → F.Rounds)) >>= fun υ =>
    (P w).serve (stepI L ν N key υ W κ) ((fun _ => none, { fixed := True }), ∅, s) >>= fun r => last key r.1 r.2.1.2.desk.book

section Via
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {g : (c : (Q ⊕ Bytes) ⊕ Table F.R) → Frame.Code F Q' A' (Two (Two A fun _ => Out) Table.Val c)}
theorem last_via (hh : ∀ z, g (.inl (.inr z)) = hashed z) (m B) : (last key m B : Frame.Code F Q A _).via g = last key m B := by
  simp only [last, via_bind, via_pure, via_accepts', hashed, via_call, hh]; rfl
theorem booking_via (hh : ∀ z, g (.inl (.inr z)) = hashed z) (x s) : (booking N key C C' x s : Frame.Code F Q A _).via g = booking N key C C' x s := by
  rw [booking, booking, via_serve]
  congr 1; funext c W
  rcases c with z | z
  · simp only [via_map, hashed, via_call, hh]
  · simp only [via_ite, via_sample, via_pure]
theorem covers_via (ht : ∀ z, g (.inr z) = look z) (m : Mine F.R) (j chals l) : (m.covers j chals l : Frame.Code F Q A _).via g = m.covers j chals l := by
  cases l <;> simp only [Mine.covers, via_pure, via_bind, via_each, via_ite, via_map, look, via_call, ht]
theorem send_via (ht : ∀ z, g (.inr z) = look z) (m : Mine F.R) (j chals B y l) :
    (m.send C j chals B y l : Frame.Code F Q A _).via g = m.send C j chals B y l := by
  simp only [Mine.send, via_pure, via_bind, covers_via ht, look, via_call, ht]
end Via
/-- The oracles among the calls of the code. -/
def emb : (c : Cells L) → Frame.Code F L.Call L.Ans (Cells.Ans L c) | .inl (.inl z) => L.ask z | .inl (.inr z) => hashed z | .inr z => look z
theorem emb_low (c : Cells L) (u) : (emb L c).serve (low L W κ) u = (·, u) <$> call c := by
  rcases c with (z | z) | z
  · simp only [emb, Layers.ask, port, via_call, serve_call, low_ask]
  · simp only [emb, hashed, serve_call, low_hash]
  · simp only [emb, look, serve_call, low_table]
theorem serve_emb (x : Prog (Cells L) (Cells.Ans L) α) (u) : (x.via (emb L)).serve (low L W κ) u = (·, u) <$> x := by
  rw [MoulinCores.Run.Swap.serve_quiet (fun c u => emb_low L W κ c u), via_self]
theorem last_low (m B u) : (last key m B : Frame.Code F L.Call L.Ans _).serve (low L W κ) u = (·, u) <$> last key m B := by
  rw [← last_via key (g := emb L) (fun _ => rfl), serve_emb]

/-- The order of the oracles. -/
def order : (Bytes ⊕ Table F.R) ⊕ L.Ask → Cells L | .inl (.inl z) => .inl (.inr z) | .inl (.inr z) => .inr z | .inr z => .inl (.inl z)
def reorder : (z : (Bytes ⊕ Table F.R) ⊕ L.Ask) → Cells.Ans L (order L z) → Two (Two (fun _ => Out) Table.Val) Layers.Ask.Ans z
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v
theorem flat (y : Prog (((V.Call ⊕ Bytes) ⊕ Table F.R) ⊕ L.Ask) (Two (Two (Two (Outer.Ans V.O.Ans) fun _ => Out) Table.Val) Layers.Ask.Ans) α) :
    W.law (shielded V L.label (p.preparers \ C) κ (aside (fun _ => unif Out) (aside Table.law (aside L.law y)))) =
      W.start.bind fun s => lazy (laws L) (Prod.fst <$> (y.via (down L)).serve (low L W κ) (∅, s)) fun _ => none := by
  rw [shielded, aside_serve, aside_serve, aside_serve, map_aside, map_aside, map_aside, law_aside]
  refine congrArg _ (funext fun s => ?_)
  rw [aside_serve, aside_serve, map_aside, map_aside, lazy_aside, lazy_aside, ← lazy_rename (laws L) _ (order L) ?_ (reorder L) ?_]
  · congr 1
    rw [serve_map, serve_serve_pair, serve_via]
    simp only [Functor.map_map, via_map, via_serve]
    congr 2; funext c u
    rcases c with ((c | z) | z) | z
    · simp only [lift, down, upV, serve_call, low_engine, serve_via, drawing, via_serve, via_sample]
    · simp only [lift, down, upV, hashed, serve_call, low_hash, serve_map, via_map, via_call, drawing, Functor.map_map]; rfl
    · simp only [lift, down, upV, look, serve_call, low_table, serve_map, via_map, via_call, drawing, Functor.map_map]; rfl
    · simp only [lift, down, Layers.ask, port, serve_call, low_ask, serve_map, via_map, via_call, drawing, Functor.map_map]; rfl
  · rintro ((a | a) | a) ((b | b) | b) e <;> cases e <;> rfl
  · rintro ((a | a) | a) <;> exact (PMF.map_id _).symm
theorem aside_sample {Q Z : Type} {R : Q → Type} {Y : Z → Type} (μ : (z : Z) → PMF (Y z)) (l : PMF α) (f : α → Prog (Q ⊕ Z) (Two R Y) β) :
    (sample l >>= fun a => aside μ (f a)) = aside μ (sample l >>= f) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, map_bind]
/-- **The game behind the shield.** -/
theorem ideal_eq (P : KeyShown → L.Player (Bytes × Sig)) :
    W.law (shielded V L.label (p.preparers \ C) κ (onKeysShown N ν fun w => L.unpadded (P w))) =
      W.start.bind fun s => lazy (laws L) (gameI L ν N W κ P s) fun _ => none := by
  let hosting (key : Key) (υ : F.Dg → F.Rounds) : (c : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}) → F.Home →
      Frame.Code F V.Call (Outer.Ans V.O.Ans) (Two (fun _ => Out) (fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans) c × F.Home)
    | .inl z, s => (·, s) <$> hashed z
    | .inr x, s => turnWith ν N (keyedPorts V) key υ x.1 s
  have e : onKeysShown N ν (fun w => L.unpadded (P w)) = aside (fun _ => unif Out) (aside Table.law (aside L.law
      (sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w => sample (unif (F.Dg → F.Rounds)) >>= fun υ =>
        (Prod.fst <$> (P w).serve (relay L) fun _ => none).serve (lift (hosting key υ)) { fixed := True } >>= fun r =>
          (last key r.1 r.2.desk.book).via fun c => call (R := Two _ Layers.Ask.Ans) (.inl c)))) := by
    rw [onKeysShown, playShown]
    refine congrArg (aside _) (congrArg (aside _) ?_)
    simp only [← aside_sample, ← aside_bind, ← aside_serve, ← unpadded_eq]
    refine congrArg _ (funext fun key => congrArg _ (funext fun w => congrArg _ (funext fun υ => ?_)))
    have f : turnWith ν N (keyedPorts V) key υ (.fix (Classical.arbitrary _)) {} = pure ((), { fixed := True }) := if_neg not_false
    simp only [entered]
    rw [serve_seq, serve_call]
    simp only [f, pure_bind, serve_via]
    congr 2; funext c s
    rcases c with z | x <;> exact serve_call ..
  rw [e, flat]
  refine congrArg _ (funext fun s => congrArg (lazy _ · _) ?_)
  have h (key υ) : (fun c s => (lift (hosting key υ) c s).via (down L)) = ideals L ν N key υ := by
    funext c s
    rcases c with (z | x) | z
    · simp only [lift, hosting, via_via, via_call, down, via_map, hashed, ideals, upV]
    · simp only [lift, hosting, via_via, via_call, down, ideals]
    · simp only [lift, via_map, via_call, down, ideals]
  have d : (fun c => down L (.inl c)) = upV L := rfl
  simp only [via_bind, via_sample, via_serve, h, via_via, via_call, d, last_via _ (g := upV L) fun _ => rfl]
  simp only [gameI, serve_seq, serve_sample, bind_map_left, map_bind, serve_map, last_low, Functor.map_map, id_map', serve_serve_pair]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => congrArg _ (funext fun υ => ?_)))
  congr 2; funext x u
  simp only [stepI, hostI, serve_map, serve_serve_pair, Functor.map_map]

end MoulinTables.Run.Keyed
