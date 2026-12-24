import Common.Hops.Proof.On
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
/-! # The unseeded safe over the ideal ring, call by call -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) {β γ : Type}

abbrev Cn := MoulinMajority.Coins
abbrev VS := Two Fun.Ans fun _ : ℕ × Bytes => Stream
abbrev VL := Two VS fun _ : PairPoint => Stream
abbrev P := Prog ((Fun ⊕ ℕ × Bytes) ⊕ PairPoint) VL
abbrev νL : (z : (Fun ⊕ ℕ × Bytes) ⊕ PairPoint) → PMF (VL z) := laws (laws Fun.law fun _ => unif Stream) fun _ => unif Stream
abbrev below := Hop.under VS (Ring.answer k true)
def left (x : SecretCall G) (σ : Safe G × Ring G) : P (x.Reply × Safe G × Ring G) :=
  Law.nest (fun x (s : Safe G) => s.answer k false x) (below k) x σ
def rd (f : Fun) : P f.Ans := .ask (.inl (.inl f)) .ret
def src (n : ℕ × Bytes) : P Stream := .ask (.inl (.inr n)) .ret
def cellL (z : PairPoint) : P Stream := .ask (.inr z) .ret
def prf0 (key : Bytes) (w : String) (y : Bytes) : P Stream := rd (.prf key (label w) y)
def g0 (w : String) (y : List Bytes) : P Stream := rd (.g (label w) (encode y))
def drawsOf (h : Bool) (u : Stream) : Drawn := fun i => u.draw (modulus h) i
def first0 : P ((Party G → Bytes) × Safe G × Ring G) :=
  (fun x => (fun h => (k.K.gen (x h)).1, {}, { seeds := x })) <$> sample (unif (Party G → Dig))
abbrev Apart0 (ρ : Ring G) : Prop := (ρ.made.map (·.ct)).Nodup ∧ ∀ c ∈ ρ.made, (c.host, c.ct) ∉ ρ.tried
theorem chance_left (C : Caller G) : Game.chance ((safe k false).comp (ring k true)) C =
    (Game.on νL (first0 k) (left k) fun b σ => pure (b && decide (Apart0 σ.2))).chance C := by
  rw [chance_comp, ring, comp_on]
  congr 2
variable (s : Safe G) (ρ : Ring G)
def askL : (f : Fun) → P f.Ans
  | .prf key w y => if w = label "pair" then cellL (ρ.point true key y) else rd (.prf key w y)
  | .g w y => match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | some x => let t := y.drop (encode [x.1]).length; (fun u => if t = x.2.2.1 then headed u x.2.2.2 else u) <$> src (x.2.1, t)
    | none => rd (.g w y)
  | f => rd f
def kemPt (e : ℕ ⊕ Bytes) (y : Bytes) : PairPoint := e.elim (ρ.under true · y) (ρ.point true · y)
def dec0 (h : Party G) (ct : Bytes) : ℕ ⊕ Bytes := (ρ.made.findIdx? fun c => c.host = h ∧ c.ct = ct).elim (.inr (ρ.decaps k h ct)) .inl
def tryR (h : Party G) (ct : Bytes) : Ring G := { ρ with tried := if (dec0 k ρ h ct).isRight then ρ.tried ++ [(h, ct)] else ρ.tried }
def srcd : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [⟨s.owner, s.hedge, none, []⟩] }
def notedL (n : ℕ) (x : ℕ ⊕ Bytes) : Safe G := (if 2 ^ 25 < s.pos + n then srcd s else s).note n x
def fallen (h : Party G) : Ring G := { ρ with
  down := ρ.down ++ [h]
  shown := ρ.shown ++ (List.range ρ.made.length).filter fun n => n ∉ ρ.shown ∧ ∃ c ∈ ρ.made[n]?, c.sender = h ∨ c.host = h }
def coins0 (h : Party G) (n : ℕ) : Bytes := (ρ.made[n]?.filter (·.sender = h)).elim [] (·.coins)
def revealL (coins : ℕ → Bytes) (s : Safe G) (n : ℕ) : P (Safe G) := (s.sources[n]?.filter (·.coin = none)).elim (pure s) fun x =>
  (fun c => { s with sources := s.sources.set n { x with coin := some c }
                     opened := s.opened ++ [(c, n, encode x.rest, x.items.flatMap (·.elim coins id))] }) <$> fresh 64
theorem serve_map' (f : β → γ) (p : Sf G β) : (f <$> p).serve (below k) ρ = (fun r => (f r.1, r.2)) <$> p.serve (below k) ρ :=
  Law.serve_bind _ _ _
theorem serve_each {n : ℕ} {f : Fin n → Sf G β} {f' : Fin n → P β}
    (e : ∀ i, (f i).serve (below k) ρ = (·, ρ) <$> f' i) : (each n f).serve (below k) ρ = (·, ρ) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (Law.serve_bind _ _ _).trans ?_
    rw [e 0]
    refine (Law.bind_assoc ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    refine congrArg _ (funext fun a => (Law.serve_bind _ _ _).trans ?_)
    rw [ih fun i => e i.succ]
    exact (Law.bind_assoc ..).trans (Law.bind_assoc (each n fun i => f' i.succ) (fun v => pure (Fin.cons a v : Fin (n + 1) → β)) fun x => pure (x, ρ)).symm
theorem serve_then {x : SecretCall G} {u : Sf G β} {u' : P β} {ρ' : Ring G} (e : u.serve (below k) ρ = (·, ρ') <$> u') (f : β → x.Reply × Safe G)
    (h : s.answer k false x = f <$> u) : left k x (s, ρ) = (fun b => ((f b).1, (f b).2, ρ')) <$> u' := by
  show ((s.answer k false x).serve _ ρ).bind _ = _
  rw [h, serve_map', e]
  exact ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).trans rfl
theorem serve_pub (f : Fun) : (Safe.pub f : Sf G _).serve (below k) ρ = (·, ρ) <$> rd f := rfl
theorem drawn_eq (h : Bool) (u : Sf G Stream) : s.drawn h u = (fun u => (drawsOf h u, s)) <$> u := rfl
theorem serve_read (f : Stream → β) (z : List Bytes) {w : String} :
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((f ·, s) <$> Safe.gAt w z).serve (below k) ρ = (f ·, s, ρ) <$> g0 w z := rfl
theorem serve_prf (f : Stream → β) (key : Bytes) (w : String) (z : List Bytes) : (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((f ·, s) <$> Safe.prfAt key w z).serve (below k) ρ = (f ·, s, ρ) <$> prf0 key w (encode z) := rfl
theorem serve_ask (f : Fun) : (s.ask f).serve (below k) ρ = (·, ρ) <$> askL s ρ f := by
  cases f with
  | hash y => rfl
  | prf key w y => unfold Safe.ask askL; dsimp only; split_ifs <;> rfl
  | g w y => unfold Safe.ask askL; dsimp only; cases s.opened.find? fun x => decide (w = label "source" ∧ encode [x.1] <+: y) <;> rfl
theorem left_ask (f) : left k (.ask f) (s, ρ) = (·, s, ρ) <$> askL s ρ f := serve_then k s ρ (x := .ask f) (serve_ask k s ρ f) (·, s) rfl
theorem left_hedge (y n) : left k (.hedge y n) (s, ρ) = pure ((), { s with hedge := (y, n) }, ρ) := rfl
theorem left_source (h) : left k (.source h) (s, ρ) = pure ((), srcd { s with owner := some h }, ρ) := rfl
theorem room_eq (n) : s.room false n = pure (if 2 ^ 25 < s.pos + n then srcd s else s) := by unfold Safe.room; split_ifs <;> rfl
theorem next_eq (n) : s.next false n = (fun x => (x, notedL s n (.inr x))) <$> fresh n := by unfold Safe.next; rw [room_eq]; rfl
theorem left_nonce : left k .nonce (s, ρ) = (fun x => (x, notedL s 64 (.inr x), ρ)) <$> fresh 64 :=
  serve_then k s ρ (x := .nonce) (u := fresh 64) rfl _ (next_eq s 64)
theorem left_seed : left k .seed (s, ρ) = .draw (unif Dig) fun x => let s' := notedL s 64 (.inr (List.ofFn x))
    pure (s'.names.length, { s' with names := s'.names ++ [List.ofFn x], namesOf := s'.namesOf ++ [s'.owner] }, ρ) := by
  show ((s.answer k false .seed).serve _ ρ).bind _ = _
  unfold Safe.answer; rw [next_eq]; rfl
theorem getD_ofFn (m : Cn) : (fun i : Fin 32 => (List.ofFn m).getD i 0) = m := by
  funext i; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem left_enc_key (key) : left k (.enc (.inr key)) (s, ρ) = (fun m : Cn => let y := k.K.enc key m; let s' := notedL s 32 (.inr (List.ofFn m))
    (some (y.1, s'.kems.length), { s' with kems := s'.kems ++ [.inr (List.ofFn y.2)] }, ρ)) <$> sample (unif Cn) := by
  show ((s.answer k false (.enc (.inr key))).serve _ ρ).bind _ = _
  unfold Safe.answer; dsimp only; rw [next_eq]
  refine congrArg (Prog.draw (unif Cn)) (funext fun m => ?_)
  show Prog.ret _ = Prog.ret _
  simp only [getD_ofFn]
theorem left_enc_none (h) (e : s.owner = none) : left k (.enc (.inl h)) (s, ρ) = pure (none, s, ρ) := by
  show ((s.answer k false (.enc (.inl h))).serve _ ρ).bind _ = _
  unfold Safe.answer; simp only [e]; rfl
theorem left_enc_host (h) {g} (e : s.owner = some g) : left k (.enc (.inl h)) (s, ρ) = (fun m : Cn => let y := k.K.enc (k.K.gen (ρ.seeds h)).1 m
    if ρ.May k g h then let s' := notedL s 32 (.inl ρ.made.length)
      (some (y.1, s'.kems.length), { s' with kems := s'.kems ++ [.inl ρ.made.length] },
        { ρ with made := ρ.made ++ [⟨g, h, y.1, List.ofFn y.2, List.ofFn m⟩] })
    else (none, notedL s 32 (.inr (List.ofFn m)), ρ)) <$> sample (unif Cn) := by
  show ((s.answer k false (.enc (.inl h))).serve _ ρ).bind _ = _
  unfold Safe.answer; simp only [e, Option.elim, Bool.false_eq_true, if_false, next_eq, room_eq]
  show ((second (Ring.answer k true (.enc g h none) ρ)).bind _).bind _ = _
  unfold Ring.answer Ring.step; dsimp only
  by_cases c : ρ.May k g h
  · simp only [if_pos c]; rfl
  · simp only [if_neg c]; rfl
theorem serve_kem (e : ℕ ⊕ Bytes) (y : Bytes) : (e.elim (fun c => Safe.ringed (.mine c y)) (fun b => Safe.ringed (.ask b y)) : Sf G Stream).serve (below k) ρ =
    (·, ρ) <$> cellL (kemPt ρ e y) := by cases e <;> rfl
theorem serve_theirs (h ct y) : (Safe.ringed (.theirs h ct y)).serve (below k) ρ = (·, tryR k ρ h ct) <$> cellL (kemPt ρ (dec0 k ρ h ct) y) := by
  show (second (Ring.answer k true (.theirs h ct y) ρ)).bind _ = _
  unfold Ring.answer Ring.step tryR dec0; dsimp only
  simp only [true_and]
  cases ρ.made.findIdx? fun c => decide (c.host = h ∧ c.ct = ct) <;> rfl
theorem left_pair (h ct n x y) : left k (.pair h ct n x y) (s, ρ) = cellL (kemPt ρ (s.kems.getD n (.inr [])) (encode x)) >>= fun u =>
    (fun v => (s.pairs.length, { s with pairs := s.pairs ++ [xor64 u v], pairsOf := s.pairsOf ++ [some h] }, tryR k ρ h ct)) <$>
      cellL (kemPt ρ (dec0 k ρ h ct) (encode y)) := by
  show ((s.answer k false (.pair h ct n x y)).serve _ ρ).bind _ = _
  unfold Safe.answer; dsimp only
  rw [show ∀ (p : Sf G Stream) (f : Stream → Sf G (ℕ × Safe G)), (p >>= f).serve (below k) ρ = (p.serve (below k) ρ).bind fun r => (f r.1).serve (below k) r.2
    from fun _ _ => Law.serve_bind _ _ _, serve_kem]
  refine congrArg (Prog.ask _) (funext fun u => ?_)
  show (((Safe.ringed (.theirs h ct (encode y))).bind _).serve (below k) ρ).bind _ = _
  rw [Law.serve_bind, serve_theirs]; rfl
theorem left_outside (h ct y) : left k (.outside h ct y) (s, ρ) = (·.read 0 64, s, tryR k ρ h ct) <$> cellL (kemPt ρ (dec0 k ρ h ct) (encode y)) :=
  serve_then k s ρ (x := .outside h ct y) (serve_theirs k ρ h ct _) (·.read 0 64, s) rfl
theorem left_run (n y) : left k (.run n y) (s, ρ) = (fun u => (s.names.length,
    { s with names := s.names ++ [u.read 0 64], namesOf := s.namesOf ++ [s.pairsOf.getD n none] }, ρ)) <$> prf0 (s.pairs.getD n []) "run" (encode y) := rfl
theorem left_tag (n y) : left k (.tag n y) (s, ρ) = (·.read 0 32, s, ρ) <$> prf0 (s.pairs.getD n []) "echo" (encode y) := rfl
theorem left_check (n y τ) : left k (.check n y τ) (s, ρ) = (fun u => (decide (τ = u.read 0 32), s, ρ)) <$>
    prf0 (s.pairs.getD n []) "echo" (encode y) := rfl
theorem left_brief (n key y) : left k (.commitHash n key y) (s, ρ) = (·.read 0 192, s, ρ) <$>
    g0 (if key then "key" else "seed") (s.names.getD n [] :: y) := serve_read k s ρ (·.read 0 192) _
theorem left_late (n y h) : left k (.onlinePad n y h) (s, ρ) = (drawsOf h ·, s, ρ) <$>
    prf0 (s.pairs.getD n []) "pad" (encode (y ++ [le 8 (modulus h)])) :=
  serve_prf k s ρ (drawsOf h) ..
theorem left_draws (n x) : left k (.draws n x) (s, ρ) = x.input.elim (pure (0, s, ρ)) fun y =>
    (drawsOf x.2.1 ·, s, ρ) <$> g0 y.1 (s.names.getD n [] :: y.2) := by
  cases e : x.input with
  | none => show ((s.answer k false (.draws n x)).serve _ ρ).bind _ = _; unfold Safe.answer; simp only [e]; rfl
  | some y =>
    unfold left Law.nest; dsimp only; unfold Safe.answer; simp only [e, Option.elim, drawn_eq]
    exact serve_read k s ρ (drawsOf x.2.1) _
theorem left_dith (n y r) : left k (.dither n y r) (s, ρ) = (fun v => (ditherOf r (nth v), s, ρ)) <$>
    each 8 fun j => g0 "dither" (s.names.getD n [] :: (y ++ [le 2 j])) :=
  serve_then k s ρ (x := .dither n y r) (serve_each k ρ fun _ => rfl) (fun v => (ditherOf r (nth v), s)) rfl
theorem left_wide (n) : left k (.wide n) (s, ρ) = (MoulinHelped.wideOf ·, s, ρ) <$> each 4 fun j => g0 "draw" [s.names.getD n [], text "wide", le 2 j] :=
  serve_then k s ρ (x := .wide n) (serve_each k ρ fun _ => rfl) (MoulinHelped.wideOf ·, s) rfl
theorem left_show (n l) : left k (.disclose n l) (s, ρ) = pure (s.names.getD n [], s, ρ) := rfl
theorem left_marks (n x) : left k (.refused n (.inl x)) (s, ρ) = x.input.elim (pure ([], s, ρ)) fun y =>
    (·.refused (modulus x.2.1), s, ρ) <$> g0 y.1 (s.names.getD n [] :: y.2) := by
  cases e : x.input with
  | none => show ((s.answer k false (.refused n (.inl x))).serve _ ρ).bind _ = _; unfold Safe.answer; simp only [e]; rfl
  | some y =>
    unfold left Law.nest; dsimp only; unfold Safe.answer; simp only [e, Option.elim]
    exact serve_read k s ρ (·.refused (modulus x.2.1)) _
theorem left_marks' (n y c) : left k (.refused n (.inr (y, c))) (s, ρ) = (·.refused (modulus c), s, ρ) <$>
    prf0 (s.pairs.getD n []) "pad" (encode (y ++ [le 8 (modulus c)])) :=
  serve_prf k s ρ (·.refused (modulus c)) ..
theorem serve_reveals (coins : ℕ → Bytes) (l : List ℕ) : ∀ s : Safe G,
    (l.foldlM (Safe.reveal coins) s).serve (below k) ρ = (·, ρ) <$> l.foldlM (revealL coins) s := by
  induction l with
  | nil => exact fun _ => rfl
  | cons n l ih =>
    intro s
    have one : (Safe.reveal coins s n).serve (below k) ρ = (·, ρ) <$> revealL coins s n := by
      unfold Safe.reveal revealL; cases s.sources[n]?.filter (·.coin = none) <;> rfl
    rw [List.foldlM_cons, List.foldlM_cons]
    refine (Law.serve_bind _ _ _).trans ?_
    rw [one]
    exact (Law.bind_assoc ..).trans (Eq.trans (congrArg _ (funext fun a => ih a)) (Law.bind_assoc ..).symm)
theorem left_fall (h a b) : left k (.fall h a b) (s, ρ) = (fun s => (⟨ρ.seeds h, coinsOf s.sources h, ownedBy s.pairs s.pairsOf h, ownedBy s.names s.namesOf h⟩,
    { s with pos := 2 ^ 25 }, fallen ρ h)) <$>
      ((List.range s.sources.length).filter fun n => ∃ x ∈ s.sources[n]?, x.owner = some h).foldlM (revealL (coins0 ρ h)) s := by
  show (((List.foldlM (Safe.reveal (coins0 ρ h)) s _).bind _).serve (below k) (fallen ρ h)).bind _ = _
  rw [Law.serve_bind, serve_reveals]
  exact ((Law.bind_assoc ..).trans (Law.bind_assoc ..)).trans rfl
theorem left_lost (x : SecretCall G) (σ : Safe G × Ring G) (u : ¬ Apart0 σ.2) : Leaves (fun r => ¬ Apart0 r.2.2) (left k x σ) := by
  have all {β : Type} (q : Sf G β) : ∀ ρ, ¬ Apart0 ρ → Leaves (fun r => ¬ Apart0 r.2) (q.serve (below k) ρ) := by
    induction q with
    | ret a => exact fun _ u => u
    | draw p f ih => exact fun ρ u b => ih b ρ u
    | ask z f ih =>
      intro ρ u
      rcases z with (_ | ⟨g, h, c⟩ | _ | ⟨h, ct, y⟩ | _) | f
      · exact fun v => ih v ρ u
      · show Leaves _ ((second (Ring.answer k true (.enc g h c) ρ)).bind _)
        unfold Ring.answer Ring.step; dsimp only
        split_ifs
        · have w (z : Capsule G) : ¬ Apart0 { ρ with made := ρ.made ++ [z] } := fun n =>
            u ⟨by have := n.1; rw [List.map_append] at this; exact this.of_append_left, fun c m => n.2 c (List.mem_append_left _ m)⟩
          cases c
          exacts [fun m => ih _ _ (w _), ih _ _ (w _)]
        · exact ih _ _ u
      · exact fun v => ih v ρ u
      · have := serve_theirs k ρ h ct y
        show Leaves _ (((Safe.ringed (.theirs h ct y)).bind f).serve (below k) ρ)
        rw [Law.serve_bind, this]
        refine fun v => ih v _ fun n => u ⟨n.1, fun c m w => n.2 c m ?_⟩
        simp only [tryR]; split_ifs; exacts [List.mem_append_left _ w, w]
      · exact ih _ _ u
      · exact fun v => ih v ρ u
  exact leaves_bind (all _ σ.2 u) fun _ u => u
end MoulinHelped.Adaptive.OnBytes.Linking.Name
