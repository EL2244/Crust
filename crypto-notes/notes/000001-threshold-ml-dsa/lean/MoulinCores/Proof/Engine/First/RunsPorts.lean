import MoulinCores.Proof.Engine.Runs.Numbers
import MoulinCores.Statement.Engine.First.Translator

/-! # First kind: a host below the ports of the honest code may move to the side of the adversary -/
noncomputable section
namespace MoulinCores.Run.First.Swap
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Common.Prog
open Run.Swap (lift aside_serve serve_quiet serve_forM Bridge)

variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type} (ν : Vec 5 Short → PMF Pair)
variable (b : (c : Q) → σ → Prog Q' A' (A c × σ))
/-- Code of the second kind, as code of the first. -/
def conv (x : F.Code Q A α) : Code F Q A α := x.via fun | .inl z => outer z | .inr z => sample z.law
theorem common_eq (E : Ports F C C' Q A Z β B) (key x) (h : Home F C C') :
    common N ν E key x h = (fun r => (r.1, { h with base := r.2 })) <$> conv (Frame.turnWith ν N E.toPorts key x h.base) := rfl
theorem serve_conv (x : F.Code Q A α) (s : σ) : (conv x).serve (lift (lift b)) s = conv (x.serve (lift (lift b)) s) := by
  rw [conv, conv, serve_via, via_serve]
  congr; funext c s
  rcases c with z | z
  · simp only [outer, serve_call, lift, via_via, via_call]
  · simp only [serve_sample, lift, via_map, via_call]
theorem conv_port (x : Prog Q A α) : conv (Frame.port (F := F) x) = port x := by
  simp only [conv, Frame.port, port, via_via, via_call]
theorem conv_map {γ : Type} (f : α → γ) (x : F.Code Q A α) : conv (f <$> x) = f <$> conv x := via_map ..
theorem conv_bind {γ : Type} (x : F.Code Q A α) (f : α → F.Code Q A γ) : conv (x >>= f) = conv x >>= fun a => conv (f a) := via_bind ..
theorem serve_port (x : Prog Q A α) (s : σ) : (port (F := F) x).serve (lift (lift b)) s = port (x.serve b s) := by
  rw [← conv_port, serve_conv, Run.Swap.serve_port, conv_port]
theorem port_map {γ : Type} (f : α → γ) (x : Prog Q A α) : port (F := F) (f <$> x) = f <$> port x := via_map ..
theorem serve_hashed (z : Bytes) (s : σ) :
    (outer (F := F) (A := A) (.inr z)).serve (lift (lift b)) s = (·, s) <$> outer (F := F) (A := A') (.inr z) := by
  simp only [outer, serve_call, lift, via_map, via_call]
theorem serve_look (z : Wire.First.Table F.rings) (s : σ) :
    (look z : Code F Q A _).serve (lift (lift b)) s = (·, s) <$> (look z : Code F Q' A' _) := serve_call ..
theorem serve_after (x : Wire.First.Code F.rings α) (s : σ) :
    (after x : Code F Q A α).serve (lift (lift b)) s = (·, s) <$> (after x : Code F Q' A' α) :=
  serve_quiet (by rintro (z | z) s; exacts [serve_hashed .., serve_look ..]) x s

/-- The host turns the ports of the first kind into others. -/
structure Bridge' (E : Ports F C C' Q A Z β B) (E' : Ports F C C' Q' A' Z' β' B')
    (next : p.Party → F.Order ⊕ Bytes → β' → σ → Prog Q' A' (β × σ)) : Prop extends Bridge b E.toPorts E'.toPorts next where
  low : ∀ i v y s, (E.low i v y).serve b s = (·, s) <$> E'.low i v y
  high : ∀ i v y s, (E.high i v y).serve b s = (·, s) <$> E'.high i v y

variable {b} {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} {next} (W : Bridge' b E E' next) (key : Key) (h : Home F C C') (s : σ)
theorem turn_hash (z) : (turn panel N ν E key (.hash z) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.hash z) h := by
  simp only [turn]
  rw [serve_map, serve_look, Functor.map_map, Functor.map_map]
theorem send_quiet (r j l) : (h.send panel key r j l : Code F Q A _).serve (lift (lift b)) s = (·, s) <$> (h.send panel key r j l : Code F Q' A' _) :=
  serve_after ..
theorem turn_deposit (j y m) : (turn panel N ν E key (.deposit j y m) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.deposit j y m) h := by
  simp only [turn]
  split
  · rw [serve_map, serve_after, Functor.map_map, Functor.map_map]
  · rfl
theorem turn_answer (a j e) : (turn panel N ν E key (.answer a j e) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.answer a j e) h := by
  simp only [turn]
  split
  · split
    · rfl
    · rw [serve_map, send_quiet, Functor.map_map, Functor.map_map]
  · rfl
theorem turn_late (x m) : (turn panel N ν E key (.late x m) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.late x m) h := by
  simp only [turn]
  split
  · rw [serve_seq, serve_quiet (g' := fun | .inl z => outer (.inr z) | .inr z => pure z.refuse) (by rintro (z | z) s; exacts [serve_hashed .., rfl]),
      bind_map_left, map_bind]
    congr; funext r
    dsimp only
    split
    · rw [serve_seq, send_quiet, bind_map_left, map_bind]; rfl
    · rw [serve_seq, serve_look, bind_map_left, map_bind]; rfl
    · rfl
  · rfl
include W
theorem common_key (x y) : (common N ν E key (.key x y) h).serve (lift (lift b)) s = (·, s) <$> common N ν E' key (.key x y) h := by
  rw [common_eq, common_eq, serve_map, serve_conv]
  erw [Run.Swap.turn_key N W.toBridge]
  rw [conv_map, Functor.map_map, Functor.map_map]; rfl
theorem turn_key (d) : (turn panel N ν E key (.key d) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.key d) h := by
  simp only [turn]
  split
  · rfl
  · rw [serve_seq, serve_look, bind_map_left, map_bind]
    congr; funext K
    rw [serve_seq, common_key N ν W, bind_map_left, map_bind]
    congr; funext r
    rw [serve_ite, apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [serve_seq, serve_forM fun i => (serve_port b _ s).trans ((congrArg port (W.low ..)).trans (port_map ..)), bind_map_left, map_bind]
    congr; funext _
    rw [serve_seq, serve_forM fun i => (serve_port b _ s).trans ((congrArg port (W.high ..)).trans (port_map ..)), bind_map_left, map_bind]
    rfl
theorem turn_draw (j) : (turn panel N ν E key (.draw j) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.draw j) h := by
  simp only [turn]
  rw [common_eq, common_eq, serve_map, serve_conv]
  erw [Run.Swap.turn_draw N W.toBridge key]
  rw [conv_map, Functor.map_map, Functor.map_map]; rfl
theorem turn_collect (j n m) : (turn panel N ν E key (.collect j n m) h).serve (lift (lift b)) s = (·, s) <$> turn panel N ν E' key (.collect j n m) h := by
  simp only [turn]
  split
  · rw [serve_seq, serve_port, W.result, port_map, bind_map_left, map_bind]
    congr; funext o; cases o <;> rfl
  · rw [serve_map, common_eq, common_eq, serve_map, serve_conv]
    erw [Run.Swap.turn_collect N W.toBridge key]
    simp only [conv_map, Functor.map_map]; rfl
theorem turn_start (j x) : (turn panel N ν E key (.start j x) h).serve (lift (lift b)) s = turn panel N ν E' key (.start j x) h >>= fun r =>
    Option.elim r.1 (pure ((none, r.2), s)) fun y => (fun o => ((some o.1, r.2), o.2)) <$> port (next j x y s) := by
  simp only [turn]
  split
  · rw [serve_map, common_eq, common_eq, serve_map, serve_conv, Run.Swap.turn_start N W.toBridge, conv_bind]
    simp only [map_bind, bind_map_left]
    congr; funext r
    obtain ⟨_ | y, h'⟩ := r
    · rfl
    · simp only [Option.elim, conv_map, conv_port, Functor.map_map]; rfl
  · rfl

omit W
/-- The host of the game. -/
def hosting (E : Ports F C C' Q A Z β B) (key : Key) : (c : Bytes ⊕ Turn F Z) → Home F C C' →
    Code F Q A (Two (fun _ => Out) (Turn.Reply β B) c × Home F C C')
  | .inl z, s => (·, s) <$> outer (.inr z)
  | .inr x, s => turn panel N ν E key x s
theorem play_eq {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Player F Z β B (Bytes × Sig)) : play panel N ν E show' P =
    aside (fun _ => unif Out) (aside Table.law do
      let key ← sample (ideal Stock.key); let w ← sample (show' key.2.1)
      let r ← (P w).serve (hosting panel N ν E key) {}
      pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.base.desk.book.signed)) := by
  unfold play
  congr! 7
/-- **The game with the host below is the game with a translated adversary.** -/
theorem play_serve {Y : Type} {show' : Vec 5 ℤ → PMF Y} {t : (c : Bytes ⊕ Turn F Z) → σ → Player F Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ)}
    (e : ∀ key c h s, (hosting panel N ν E key c h).serve (lift (lift b)) s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (hosting panel N ν E' key) h)
    (P : Y → Player F Z β B (Bytes × Sig)) :
    Prod.fst <$> (play panel N ν E show' P).serve b s = play panel N ν E' show' fun w => Prod.fst <$> (P w).serve t s := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [play_eq, play_eq, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, Run.Swap.swap (e _), serve_map, serve_pure, map_pure]
  rfl

end MoulinCores.Run.First.Swap
