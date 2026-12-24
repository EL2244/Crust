import Common.Hops.Proof.On
import MoulinMajority.Proof.LinkPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) {β γ : Type}

abbrev P := Prog (Fun ⊕ Empty) (Two Fun.Ans Nothing)
abbrev ring0 : (x : KemCall G) → KemState G → Prog Empty Nothing (x.Reply × KemState G) := KemCall.answer k true fun _ => false
def left (x : SecretCall G) (σ : Safe G × KemState G) : P (x.Reply × Safe G × KemState G) :=
  Law.nest (fun x (s : Safe G) => s.answer k false x) (Hop.under Fun.Ans (ring0 k)) x σ
def rd (f : Fun) : P f.Ans := .ask (.inl f) .ret
def prf0 (key : Bytes) (w : String) (y : Bytes) : P Stream := rd (.prf key (label w) y)
def g0 (w : String) (y : List Bytes) : P Stream := rd (.g (label w) (encode y))
def drawsOf (h : Bool) (u : Stream) : Drawn := fun i => u.draw (modulus h) i
def dec0 (ρ : KemState G) (h : Party G) (ct : Bytes) : Bytes := ((ρ.2.find? fun y => y.1 = h ∧ y.2.1 = ct).map (·.2.2)).getD
  (List.ofFn (k.K.dec (k.K.gen (ρ.1 h)).2 ct))
def first0 : P ((Party G → Bytes) × Safe G × KemState G) :=
  (fun x => (fun h => (k.K.gen (x h)).1, { pk := fun h => (k.K.gen (x h)).1 }, x, [])) <$> sample (unif (Party G → Dig))
abbrev Apart0 (ρ : KemState G) : Prop := (ρ.2.map fun y => (y.1, y.2.1)).Nodup
theorem chance_left (C : Caller G) : Game.chance ((safe k false).comp (apartRing k)) C =
    (Game.on (laws Fun.law fun e : Empty => e.elim) (first0 k) (left k) fun b σ => pure (b && decide (Apart0 σ.2))).chance C := by
  rw [chance_comp, apartRing, comp_on]
  congr 2
variable (s : Safe G) (ρ : KemState G)
theorem serve_each {n : ℕ} {f : Fin n → Sf G β} {f' : Fin n → P β}
    (e : ∀ i, (f i).serve (Hop.under Fun.Ans (ring0 k)) ρ = (·, ρ) <$> f' i) :
    (each n f).serve (Hop.under Fun.Ans (ring0 k)) ρ = (·, ρ) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (Law.serve_bind _ _ _).trans ?_
    rw [e 0]
    refine (Law.bind_assoc ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    refine congrArg _ (funext fun a => (Law.serve_bind _ _ _).trans ?_)
    rw [ih fun i => e i.succ]
    exact (Law.bind_assoc ..).trans (Law.bind_assoc (each n fun i => f' i.succ) (fun v => pure (Fin.cons a v : Fin (n + 1) → β)) fun x => pure (x, ρ)).symm
theorem left_hedge (y n) : left k (.hedge y n) (s, ρ) = pure ((), { s with hedge := (y, n) }, ρ) := rfl
theorem left_seed : left k .seed (s, ρ) = .draw (unif Dig) fun x => pure (s.names.length, { s with names := s.names ++ [List.ofFn x] }, ρ) := rfl
theorem left_enc_key (key) : left k (.enc (.inr key)) (s, ρ) = (fun m : Coins => let y := k.K.enc key m
    (some (y.1, s.kems.length), { s with kems := s.kems ++ [List.ofFn y.2] }, ρ)) <$> sample (unif Coins) := by
  have (m : Coins) : (fun i : Fin 32 => (List.ofFn m).getD i 0) = m := by
    funext i; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine congrArg (Prog.draw (unif Coins)) (funext fun m => ?_)
  conv_rhs => rw [← this m]
  rfl
theorem enc_eq (h) : ring0 k (.enc h) ρ = if ρ.2.length < k.m ∧ k.host h = h then
    .draw (unif (Coins × Coins)) fun m => let y := ((k.K.enc (k.K.gen (ρ.1 h)).1 m.1).1, List.ofFn m.2); .ret (some y, ρ.1, ρ.2 ++ [(h, y)])
    else pure (none, ρ) := rfl
theorem left_enc_host (h) : left k (.enc (.inl h)) (s, ρ) = .draw (unif Coins) fun _ => if ρ.2.length < k.m ∧ k.host h = h then
    .draw (unif (Coins × Coins)) fun m => let y := (k.K.enc (k.K.gen (ρ.1 h)).1 m.1).1
      pure (some (y, s.kems.length), { s with kems := s.kems ++ [List.ofFn m.2] }, ρ.1, ρ.2 ++ [(h, y, List.ofFn m.2)])
    else pure (none, s, ρ) := by
  refine congrArg (Prog.draw (unif Coins)) (funext fun m => ?_)
  show ((second (ring0 k (.enc h) ρ)).bind _).bind _ = _
  rw [enc_eq]
  by_cases c : ρ.2.length < k.m ∧ k.host h = h
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
theorem dec_eq (h ct) : ring0 k (.dec h ct) ρ =
    pure ((dec0 k ρ h ct, (ρ.2.find? fun y => y.1 = h ∧ y.2.1 = ct).isSome), ρ) := by
  unfold ring0 KemCall.answer dec0; dsimp only; cases ρ.2.find? fun y => y.1 = h ∧ y.2.1 = ct <;> rfl
theorem left_pair (h ct n x y) : left k (.pair h ct n x y) (s, ρ) = prf0 (s.kems.getD n []) "pair" (encode x) >>= fun u =>
    (fun v => (s.pairs.length, { s with pairs := s.pairs ++ [xor64 u v] }, ρ)) <$> prf0 (dec0 k ρ h ct) "pair" (encode y) := by
  show ((second (ring0 k (.dec h ct) ρ)).bind _).bind _ = _
  rw [dec_eq]; rfl
theorem left_outside (h ct y) : left k (.outside h ct y) (s, ρ) = (·.read 0 64, s, ρ) <$> prf0 (dec0 k ρ h ct) "pair" (encode y) := by
  show ((second (ring0 k (.dec h ct) ρ)).bind _).bind _ = _
  rw [dec_eq]; rfl
theorem left_run (n y) : left k (.run n y) (s, ρ) = (fun u => (s.names.length, { s with names := s.names ++ [u.read 0 64] }, ρ)) <$>
    prf0 (s.pairs.getD n []) "run" (encode y) := rfl
theorem left_tag (n y) : left k (.tag n y) (s, ρ) = (·.read 0 32, s, ρ) <$> prf0 (s.pairs.getD n []) "echo" (encode y) := rfl
theorem left_check (n y τ) : left k (.check n y τ) (s, ρ) = (fun u => (decide (τ = u.read 0 32), s, ρ)) <$>
    prf0 (s.pairs.getD n []) "echo" (encode y) := rfl
theorem serve_read (f : Stream → β) (z : List Bytes) {w : String} :
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((f ·, s) <$> Safe.gAt w z).serve (Hop.under Fun.Ans (ring0 k)) ρ = (f ·, s, ρ) <$> g0 w z := rfl
theorem left_brief (n key y) : left k (.commitHash n key y) (s, ρ) = (·.read 0 192, s, ρ) <$>
    g0 (if key then "key" else "seed") (s.names.getD n [] :: y) := serve_read k s ρ (·.read 0 192) _
theorem serve_drawn (h : Bool) {u : Sf G Stream} {u' : P Stream} (e : u.serve (Hop.under Fun.Ans (ring0 k)) ρ = (·, ρ) <$> u') :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (s.drawn h u).serve (Hop.under Fun.Ans (ring0 k)) ρ = (drawsOf h ·, s, ρ) <$> u' := by
  have all (f : Stream → Drawn) : (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun u => (f u, s)) <$> u).serve (Hop.under Fun.Ans (ring0 k)) ρ =
      (f ·, s, ρ) <$> u' := by
    show ((u.bind _).serve _ ρ).bind _ = _
    rw [Law.serve_bind, e]
    exact ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).trans rfl
  exact all (drawsOf h)
theorem left_late (n y h) : left k (.onlinePad n y h) (s, ρ) = (drawsOf h ·, s, ρ) <$>
    prf0 (s.pairs.getD n []) "pad" (encode (y ++ [le 8 (modulus h)])) := serve_drawn k s ρ h rfl
theorem left_draws (n x) : left k (.draws n x) (s, ρ) = x.input.elim (pure (0, s, ρ)) fun y =>
    (drawsOf x.2.1 ·, s, ρ) <$> g0 y.1 (s.names.getD n [] :: y.2) := by
  unfold left Law.nest; dsimp only; unfold Safe.answer; dsimp only
  cases x.input
  exacts [rfl, serve_drawn k s ρ _ rfl]
theorem left_dith (n y r) : left k (.dither n y r) (s, ρ) = (fun v => (ditherOf r (nth v), s, ρ)) <$>
    each 8 fun j => g0 "dither" (s.names.getD n [] :: (y ++ [le 2 j])) := by
  show ((each 8 _ : Sf G _).bind _ |>.serve _ ρ).bind _ = _
  rw [Law.serve_bind, serve_each k ρ (f' := fun j => g0 "dither" (s.names.getD n [] :: (y ++ [le 2 j]))) fun _ => rfl]
  exact ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).trans rfl
theorem left_wide : left k .wideMask (s, ρ) = fresh 64 >>= fun key => (wideOf ·, s, ρ) <$> each 4 fun j => g0 "draw" [key, text "wide", le 2 j] := by
  refine congrArg (Prog.draw (unif Dig)) (funext fun m => ?_)
  show ((each 4 _ : Sf G _).bind _ |>.serve _ ρ).bind _ = _
  rw [Law.serve_bind, serve_each k ρ (f' := fun j => g0 "draw" [List.ofFn m, text "wide", le 2 j]) fun _ => rfl]
  exact ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).trans rfl
theorem left_show (n l) : left k (.disclose n l) (s, ρ) = pure (s.names.getD n [], s, ρ) := rfl
theorem left_lost (x : SecretCall G) (σ : Safe G × KemState G) (u : ¬ Apart0 σ.2) : Leaves (fun r => ¬ Apart0 r.2.2) (left k x σ) := by
  have all {β : Type} (q : Sf G β) : ∀ ρ, ¬ Apart0 ρ → Leaves (fun r => ¬ Apart0 r.2) (q.serve (Hop.under Fun.Ans (ring0 k)) ρ) := by
    induction q with
    | ret a => exact fun _ u => u
    | draw p f ih => exact fun ρ u b => ih b ρ u
    | ask z f ih =>
      intro ρ u
      rcases z with (h | ⟨h, ct⟩) | f
      · show Leaves _ ((second (ring0 k (.enc h) ρ)).bind _)
        rw [enc_eq]
        split_ifs
        · exact fun m => ih _ _ fun n => u (by unfold Apart0 at n; rw [List.map_append] at n; exact n.of_append_left)
        · exact ih _ _ u
      · exact ih _ _ u
      · exact fun v => ih v ρ u
  exact leaves_bind (all _ σ.2 u) fun _ u => u
end MoulinMajority.Linking.Name
