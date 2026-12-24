import LargeTables.Statement.Programs.Joined
import LargeTables.Proof.Join.Runs.Natural
import MoulinCores.Proof.Engine.Runs.Ports

/-! # The game under a host below its ports -/
noncomputable section
namespace LargeTables.Run.Bridging
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame
open MoulinCores.Run.Swap (lift aside_serve serve_quiet serve_forM)
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} (N : ℕ)
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}

/-- The calls of a move, in the code of the game. -/
def inCode : (z : Bytes ⊕ Wire.Table F.rings) → F.Code Q A (Two (fun _ => Out) Wire.Table.Val z) | .inl z => hashed z | .inr z => Wire.look z
theorem move_eq (W : Wire.Desk F.rings) (ν : Shares → PMF Pair) (x : Wire.Move F.rings) :
    (W.move C N hashed ν x : F.Code Q A _) = (W.move C N Wire.hashed ν x).via inCode :=
  ((Wire.via_move inCode (fun _ => rfl) W C N Wire.hashed ν x).trans (by congr 1)).symm

section
variable (b : (c : Q) → σ → Prog Q' A' (A c × σ))
theorem serve_port (x : Prog Q A α) (s : σ) : (port (F := F) x).serve (lift (lift (lift b))) s = port (x.serve b s) := by
  rw [port, port, serve_via, via_serve]
  congr; funext c s
  simp only [serve_call, lift, via_via, via_call]
theorem serve_hashed (z : Bytes) (s : σ) : (hashed (F := F) z).serve (lift (lift (lift b))) s = (·, s) <$> hashed z := by
  simp only [Frame.hashed, serve_call, lift, via_map, via_call]
theorem serve_look (z : F.Table) (s : σ) : (look z : F.Code Q A _).serve (lift (lift (lift b))) s = (·, s) <$> (look z : F.Code Q' A' _) := by
  simp only [look, serve_call, lift, via_map, via_call]
theorem serve_move (W : Wire.Desk F.rings) (ν : Shares → PMF Pair) (x : Wire.Move F.rings) (s : σ) :
    (W.move C N hashed ν x : F.Code Q A _).serve (lift (lift (lift b))) s = (·, s) <$> (W.move C N hashed ν x : F.Code Q' A' _) := by
  rw [move_eq, move_eq]
  exact serve_quiet (by rintro (z | z) s; exacts [serve_hashed .., serve_call ..]) _ s
theorem port_map {γ : Type} (f : α → γ) (x : Prog Q A α) : port (F := F) (f <$> x) = f <$> port x := via_map ..
theorem port_bind {γ : Type} (x : Prog Q A α) (f : α → Prog Q A γ) : port (F := F) (x >>= f) = port x >>= fun a => port (f a) := via_bind ..
theorem serve_each {n : ℕ} {γ : Type} {g : Fin n → F.Code Q A γ} {g' : Fin n → F.Code Q' A' γ} {s : σ}
    (e : ∀ i, (g i).serve (lift (lift (lift b))) s = (·, s) <$> g' i) : (each n g).serve (lift (lift (lift b))) s = (·, s) <$> each n g' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, serve_seq, e, bind_map_left, map_bind, ih (fun i => e i.succ), serve_pure, map_pure]
theorem serve_list (h : F.Home) (j l o₁ o₂ y) (s : σ) :
    (h.list C j l o₁ o₂ y : F.Code Q A _).serve (lift (lift (lift b))) s = (·, s) <$> (h.list C j l o₁ o₂ y : F.Code Q' A' _) := by
  rw [Home.list, Home.list, serve_seq, serve_each b (g' := fun i => if i ∈ Cᶜ.erase j then look (.mac l j i y) else pure 0) fun i => ?_,
    bind_map_left, map_bind]
  · rfl
  · split
    exacts [serve_look .., rfl]

/-- The host b passes the calls of honest code but the starts. -/
structure Bridge (E : Ports F Q A Z β B) (E' : Ports F Q' A' Z' β' B') : Prop where
  store : ∀ e y s, (E.store e y).serve b s = (·, s) <$> E'.store e y
  draw : ∀ j s, (E.draw j).serve b s = (·, s) <$> E'.draw j
  result : ∀ j n s, (E.result j n).serve b s = (·, s) <$> E'.result j n
end

variable {b : (c : Q) → σ → Prog Q' A' (A c × σ)} {E : Ports F Q A Z β B} {E' : Ports F Q' A' Z' β' B'} (W : Bridge b E E')
  (d : Option KeyOnly.Key) (M : Mat) (own : p.Party → PMF F.setting.Priv) (last : F.setting.Outs → p.Party → F.Entries) (ν : Shares → PMF Pair) (h : F.Home) (s : σ)
include W
theorem turn_share (y r) : (turn C C' N E d M own last ν (.share y r) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.share y r) h := by
  simp only [turn]
  split
  · rw [serve_ite, apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [serve_seq, serve_forM fun i => (serve_port b _ s).trans ((congrArg port (W.store ..)).trans (port_map ..)), bind_map_left, map_bind]
    rfl
  · rfl
theorem turn_draw (j) : (turn C C' N E d M own last ν (.draw j) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.draw j) h := by
  simp only [turn]
  rw [serve_map, serve_port, W.draw, port_map, Functor.map_map, Functor.map_map]
theorem turn_collect (j n) :
    (turn C C' N E d M own last ν (.collect j n) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.collect j n) h := by
  simp only [turn]
  cases h.runs j n with
  | none => rfl
  | some o =>
    simp only [Option.elim]
    rw [serve_seq, serve_port, W.result, port_map, bind_map_left, map_bind]
    refine congrArg _ (funext fun r => ?_)
    dsimp only
    split
    · exact serve_list ..
    · rw [serve_seq, serve_look, bind_map_left, map_bind]; exact congrArg _ (funext fun _ => serve_list ..)
    · rfl
    · rfl
omit W
theorem turn_take (j a y) :
    (turn C C' N E d M own last ν (.take j a y) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.take j a y) h := by
  simp only [turn]
  split
  · rw [serve_seq, serve_each b (g' := fun i => if i ∈ Cᶜ.erase j then look (.mac _ i j (Entries.at y (.inl i))) else pure 0) fun i => ?_,
      bind_map_left, map_bind]
    · refine congrArg _ (funext fun t => ?_)
      dsimp only
      split_ifs <;> first | rfl | exact serve_list ..
    · split
      exacts [serve_look .., rfl]
  · rfl
theorem turn_weights (g) :
    (turn C C' N E d M own last ν (.weights g) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.weights g) h := by
  simp only [turn]
  rw [serve_map, serve_look, Functor.map_map, Functor.map_map]
theorem turn_move (x) :
    (turn C C' N E d M own last ν (.move x) h).serve (lift (lift (lift b))) s = (·, s) <$> turn C C' N E' d M own last ν (.move x) h := by
  have k (x : Wire.Move F.rings) : ((fun r => (r.1, { h with desk := r.2 })) <$> (h.desk.move C N hashed ν x : F.Code Q A _)).serve (lift (lift (lift b))) s =
      (·, s) <$> (fun r => (r.1, { h with desk := r.2 })) <$> (h.desk.move C N hashed ν x : F.Code Q' A' _) := by
    rw [serve_map, serve_move, Functor.map_map, Functor.map_map]
  rcases x with _ | _ | _ | _ | x
  iterate 4 exact k _
  cases x <;> first | exact k _ | rfl

/-- The host of the game. -/
def hosting (C C' : Finset p.Party) (N : ℕ) (E : Ports F Q A Z β B) (dealer : Bool) (ν : Shares → PMF Pair) (key : KeyOnly.Key) : (c : Bytes ⊕ F.Turn Z) → F.Home →
    F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) c × F.Home)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turn C C' N E (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s
/-- The last test. -/
def ending (m : Bytes × Sig) (s : F.Home) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop := match s.desk.book.key with
  | some k => do pure (s.split ∨ (← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk m.1 m.2) ∧ m.1 ∉ s.desk.book.signed)
  | none => pure False
theorem play_eq (dealer : Bool) (P : F.Player Z β B (Bytes × Sig)) : play C C' N E dealer ν P = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (aside Wire.Table.law (P.serve (hosting C C' N E dealer ν key) {})) >>= fun r => ending r.1 r.2 := by
  rw [play, runs, LawfulMonad.bind_assoc]
  congr! 6
theorem map_aside {Y : Type} {U : Y → Type} (μ : (y : Y) → PMF (U y)) {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
    f <$> aside μ x = aside μ (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
/-- **The game with the host below is the game with a translated adversary.** -/
theorem play_serve (dealer : Bool) {t : (c : Bytes ⊕ F.Turn Z) → σ → F.Player Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ)}
    (e : ∀ key c h s, (hosting C C' N E dealer ν key c h).serve (lift (lift (lift b))) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (hosting C C' N E' dealer ν key) h) (P : F.Player Z β B (Bytes × Sig)) :
    Prod.fst <$> (closed (play C C' N E dealer ν P)).serve b s = closed (play C C' N E' dealer ν (Prod.fst <$> P.serve t s)) := by
  have last (m h s) : (ending (F := F) (A := A) m h).serve (lift b) s = (·, s) <$> ending m h := by
    unfold ending; split
    · have := serve_quiet (L := lift b) (g := fun z : Bytes => call (R := Two A fun _ => Out) (.inr z)) (g' := fun z : Bytes => call (R := Two A' fun _ => Out) (.inr z))
        (fun z s => serve_call ..) (accepts call 55 (Public.pk ‹_›) m.1 m.2) s
      simp only [via_accepts', via_call] at this
      rw [serve_seq, this, bind_map_left, map_bind]; rfl
    · rfl
  rw [closed, closed, aside_serve, map_aside, play_eq, play_eq]
  congr 1
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, aside_serve, MoulinCores.Run.Swap.swap (e _), serve_map, ← map_aside, last, Functor.map_map, id_map']

end LargeTables.Run.Bridging
