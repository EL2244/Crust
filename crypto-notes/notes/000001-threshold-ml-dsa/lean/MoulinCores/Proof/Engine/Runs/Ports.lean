import MoulinCores.Statement.Engine.Joined
import Common.Tools.Prog
import Common.Tools.Same

/-! # A host below the ports of the honest code may move to the side of the adversary -/
noncomputable section
namespace MoulinCores.Run.Swap
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame

section General
variable {Q Q' Q₁ Q₂ Z σ τ α : Type} {A : Q → Type} {A' : Q' → Type} {A₁ : Q₁ → Type} {A₂ : Q₂ → Type} {V : Z → Type}
/-- Two hosts, one below the other, may change places if they do so on each call. -/
theorem swap {k : (c : Q) → τ → Prog Q₁ A₁ (A c × τ)} {L : (c : Q₁) → σ → Prog Q₂ A₂ (A₁ c × σ)}
    {t : (c : Q) → σ → Prog Q' A' (A c × σ)} {k' : (c : Q') → τ → Prog Q₂ A₂ (A' c × τ)}
    (e : ∀ c h s, (k c h).serve L s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve k' h) (P : Prog Q A α) (h : τ) (s : σ) :
    (P.serve k h).serve L s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (P.serve t s).serve k' h := by
  induction P using Prog.induction_do generalizing h s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, e, bind_map_left, map_bind, ih]
/-- The host on the first family of calls. The second passes. -/
def lift (b : (c : Q) → σ → Prog Q' A' (A c × σ)) : (c : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two A' V) (Two A V c × σ)
  | .inl c, s => (b c s).via fun z => call (R := Two A' V) (.inl z)
  | .inr z, s => (·, s) <$> call (R := Two A' V) (.inr z)
theorem aside_serve (ν : (z : Z) → PMF (V z)) (b : (c : Q) → σ → Prog Q' A' (A c × σ)) (P : Prog (Q ⊕ Z) (Two A V) α) (s : σ) :
    (aside ν P).serve b s = aside ν (P.serve (lift b) s) := by
  rw [aside, aside, serve_map, swap (t := lift b) (k' := keeps ν), Functor.map_map]
  rintro (c | z) T s
  · simp only [keeps, lift, serve_map, serve_call, serve_via]
    rw [serve_still call, via_self, Functor.map_map]
  · simp only [lift, serve_map, serve_call, keeps]
    split <;> simp only [serve_pure, map_pure, serve_map, serve_sample, Functor.map_map]
theorem serve_quiet {g : (c : Q) → Prog Q₁ A₁ (A c)} {g' : (c : Q) → Prog Q₂ A₂ (A c)} {L : (c : Q₁) → σ → Prog Q₂ A₂ (A₁ c × σ)}
    (e : ∀ c s, (g c).serve L s = (·, s) <$> g' c) (P : Prog Q A α) (s : σ) : (P.via g).serve L s = (·, s) <$> P.via g' := by
  rw [serve_via, ← serve_still]; congr; funext c s; exact e c s
theorem serve_forM {ι : Type} {g : ι → Prog Q₁ A₁ Unit} {g' : ι → Prog Q₂ A₂ Unit} {L : (c : Q₁) → σ → Prog Q₂ A₂ (A₁ c × σ)} {s : σ}
    (e : ∀ i, (g i).serve L s = (·, s) <$> g' i) (l : List ι) : (l.forM g).serve L s = (·, s) <$> l.forM g' := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.forM_eq_forM, List.forM_cons, serve_seq, e, bind_map_left, map_bind] at ih ⊢; simp only [ih]
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}
variable (b : (c : Q) → σ → Prog Q' A' (A c × σ))
theorem serve_port (x : Prog Q A α) (s : σ) : (port (F := F) x).serve (lift (lift b)) s = port (x.serve b s) := by
  rw [port, port, serve_via, via_serve]
  congr; funext c s
  simp only [serve_call, lift, via_via, via_call]
theorem serve_hashed (z : Bytes) (s : σ) : (hashed (F := F) z).serve (lift (lift b)) s = (·, s) <$> hashed z := by
  simp only [hashed, serve_call, lift, via_map, via_call]
theorem serve_look (z : Wire.Table F.rings) (s : σ) :
    (look z : F.Code Q A _).serve (lift (lift b)) s = (·, s) <$> (look z : F.Code Q' A' _) := serve_call ..
theorem port_map {γ : Type} (f : α → γ) (x : Prog Q A α) : port (F := F) (f <$> x) = f <$> port x := via_map ..
theorem port_bind {γ : Type} (x : Prog Q A α) (f : α → Prog Q A γ) : port (F := F) (x >>= f) = port x >>= fun a => port (f a) := via_bind ..

/-- The host `b` turns the ports `E` into the ports `E'`. After a start it runs `after`. -/
structure Bridge (E : Ports F C C' Q A Z β B) (E' : Ports F C C' Q' A' Z' β' B')
    (after : p.Party → F.Order ⊕ Bytes → β' → σ → Prog Q' A' (β × σ)) : Prop where
  store : ∀ i v y s, (E.store i v y).serve b s = (·, s) <$> E'.store i v y
  draw : ∀ j s, (E.draw j).serve b s = (·, s) <$> E'.draw j
  result : ∀ j n s, (E.result j n).serve b s = (·, s) <$> E'.result j n
  start : ∀ j x w s, (E.start j x w).serve b s =
    E'.start j x w >>= fun a => a.elim (pure (none, s)) fun y => (fun o => (some o.1, o.2)) <$> after j x y s

variable {b} {E : Ports F C C' Q A Z β B} {E' : Ports F C C' Q' A' Z' β' B'} {after} (W : Bridge b E E' after) (key : Key) (h : F.Home C C') (s : σ)
include W
omit W in
theorem turn_hash (z) : (turn N E key (.hash z) h).serve (lift (lift b)) s = (·, s) <$> turn N E' key (.hash z) h := by
  simp only [turn]
  split
  · rw [serve_map, serve_look, Functor.map_map, Functor.map_map]
  · rfl
theorem turn_key (x y) : (turn N E key (.key x y) h).serve (lift (lift b)) s = (·, s) <$> turn N E' key (.key x y) h := by
  simp only [turn]
  split
  · rfl
  · rw [serve_ite, apply_ite (Functor.map _)]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [serve_seq, serve_forM fun i => (serve_port b _ s).trans ((congrArg port (W.store ..)).trans (port_map ..)), bind_map_left, map_bind]
    rfl
theorem turn_draw (j) : (turn N E key (.draw j) h).serve (lift (lift b)) s = (·, s) <$> turn N E' key (.draw j) h := by
  simp only [turn]
  split
  · rfl
  · rw [serve_map, serve_port, W.draw, port_map, Functor.map_map, Functor.map_map]
theorem turn_collect (j n) : (turn N E key (.collect j n) h).serve (lift (lift b)) s = (·, s) <$> turn N E' key (.collect j n) h := by
  simp only [turn]
  split
  · split
    · rw [serve_seq, serve_port, W.result, port_map, bind_map_left, map_bind]
      congr; funext o; cases o <;> rfl
    · rfl
  · rfl
omit W in
theorem turn_late (x m) : (turn N E key (.late x m) h).serve (lift (lift b)) s = (·, s) <$> turn N E' key (.late x m) h := by
  simp only [turn]
  split
  · rw [serve_seq, serve_quiet (g' := fun | .inl z => hashed z | .inr z => pure z.refuse) (by rintro (z | z) s; exacts [serve_hashed .., rfl]),
      bind_map_left, map_bind]
    congr; funext r
    dsimp only
    split
    · rw [serve_seq, serve_quiet (g' := fun | .inl z => hashed z | .inr z => look z) (by rintro (z | z) s; exacts [serve_hashed .., serve_look ..]),
        bind_map_left, map_bind]
      rfl
    · rfl
  · rfl
theorem turn_start (ν) (j x) : (turnWith ν N E key (.start j x) h).serve (lift (lift b)) s = turnWith ν N E' key (.start j x) h >>= fun r =>
    Option.elim r.1 (pure ((none, r.2), s)) fun y => (fun o => ((some o.1, r.2), o.2)) <$> port (after j x y s) := by
  have plain (w) : ((·, h) <$> port (F := F) (E.start j x w)).serve (lift (lift b)) s = ((·, h) <$> port (E'.start j x w)) >>= fun r =>
      Option.elim r.1 (pure ((none, r.2), s)) fun y => (fun o => ((some o.1, r.2), o.2)) <$> port (after j x y s) := by
    rw [serve_map, serve_port, W.start, port_bind, map_bind, bind_map_left]
    congr; funext a; cases a
    · rfl
    · simp only [Option.elim, port_map, Functor.map_map]
  rcases x with o | x
  · simp only [turnWith]
    split
    · split
      · rfl
      · simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, serve_port, W.start, port_bind]
        congr; funext y; congr; funext a; cases a
        · rfl
        · simp only [Option.elim, port_map, bind_map_left, pure_bind, serve_pure, bind_pure_comp]
    · exact plain _
  · exact plain _

/-- The host of the game. -/
def hosting (ν : Vec 5 Short → PMF Pair) (N : Counts) (E : Ports F C C' Q A Z β B) (key : Key) : (c : Bytes ⊕ F.Turn Z) → F.Home C C' →
    F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) c × F.Home C C')
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turnWith ν N E key x s
/-- The game, where the adversary first gets a value drawn with the key. -/
def playOn {Y : Type} (ν : Vec 5 Short → PMF Pair) (N : Counts) (μ : PMF (Key × Y)) (E : Ports F C C' Q A Z β B)
    (P : Y → F.Player Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let kw ← sample μ
  let r ← (P kw.2).serve (hosting ν N E kw.1) {}
  pure ((← accepts hashed 55 kw.1.pub.pk r.1.1 r.1.2) ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed)
omit W in
theorem turn_eq (x) : turn N E key x h = turnWith (p.noise · 0) N E key x h := by
  rcases x with _ | _ | _ | ⟨j, o | x⟩ | _ | _ | _ | _ <;> rfl
omit W in
theorem same_aside {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ : Type} {x y : Prog (Q ⊕ Y) (Two A U) γ}
    (e : x.Same y) : (aside ν x).Same (aside ν y) := (e.serve _ _).map _
omit W in
theorem play_same (P : F.Player Z β B (Bytes × Sig)) :
    (play N E P).Same (playOn (p.noise · 0) N ((ideal Stock.key).bind fun key => (PMF.pure ()).map (key, ·)) E fun _ => P) := by
  refine same_aside _ (same_aside _ fun σ g s => ?_)
  simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, comp_def]
  congr! 5
  funext x s; rcases x with z | x
  exacts [rfl, turn_eq ..]
omit W in
theorem shown_same (ν) (P : Opened → F.Player Z β B (Bytes × Sig)) :
    (playShown ν N E P).Same (playOn ν N ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) E P) := by
  refine same_aside _ (same_aside _ fun σ g s => ?_)
  simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, comp_def]
  rfl
omit W in
/-- **The game with the host below is the game with a translated adversary.** -/
theorem play_serve {ν} {Y : Type} {μ : PMF (Key × Y)} {t : (c : Bytes ⊕ F.Turn Z) → σ → F.Player Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ)}
    (e : ∀ key c h s, (hosting ν N E key c h).serve (lift (lift b)) s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (hosting ν N E' key) h)
    (P : Y → F.Player Z β B (Bytes × Sig)) :
    Prod.fst <$> (playOn ν N μ E P).serve b s = playOn ν N μ E' fun w => Prod.fst <$> (P w).serve t s := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [playOn, playOn, aside_serve, aside_serve, out, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, swap (e _), serve_map, serve_pure, map_pure]
  rfl

end MoulinCores.Run.Swap
