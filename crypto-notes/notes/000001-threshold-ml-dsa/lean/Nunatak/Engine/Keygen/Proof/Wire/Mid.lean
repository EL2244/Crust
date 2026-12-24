import Nunatak.Engine.Keygen.Proof.Wire.Fixed
import Nunatak.Engine.Proof.Wire.Tools
/-! # The games between the bytes and the ideal link

On fixed oracles and records, the byte game is a program that calls only the pads and tags of the honest pairs (`midHost`).
Its parameter says what a receiver does with the bytes from the other honest party: it unwraps them (`real`), unwraps them and
takes the ideal link's verdict (`ghost`), or takes that verdict alone (`ideal`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb X σ α : Type} {RX : X → Type} {L : ℕ} [Fintype Yb] [Nonempty Yb] (C : Code G L)
  (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party)
  (expandA : Rho → Mat) (T : (x : Call G κ) → x.Reply) (U : PrfCall (ℕ × Str64) → Rec G Yb L)

/-- A program that calls pads and tags. -/
abbrev ZProg (L : ℕ) := Prog ((Handle × Str64) ⊕ (Handle × Bytes)) (Two (fun _ => Pad L) fun _ => Tag)
/-- The tables of pads and tags. -/
abbrev Tabs₂ (L : ℕ) := PadTab L × (Handle × Bytes → Option Tag)
/-- Pads and tags from random functions. -/
abbrev zHost (L : ℕ) : (x : (Handle × Str64) ⊕ (Handle × Bytes)) → Tabs₂ L → PMF (Two (fun _ => Pad L) (fun _ => Tag) x × Tabs₂ L) :=
  both (V := fun _ => Pad L) (RX := fun _ => Tag) tabled tabled
/-- The oracles and records fixed, beside random pads and tags. -/
abbrev fixB := both (fixedAt T) (both (fixedAt (V := fun _ => Rec G Yb L) U) (zHost L))
/-- The heads that the party expects on a body. -/
abbrev headsAt (k : ℕ) (st : PState G κ) (ρ : ℕ) (j : Party) (b : Body G) : Option Heads :=
  ev (ans F c T U k) (headsFrom (st.keep ρ j b) ρ j)
/-- The answers on the link of honest party `i`, in the state `st`, with the corrupt party. -/
def foeAns (k : ℕ) (st : PState G κ) (i : Party) (ρ : ℕ) (w : Party) : (x : LCall G) → x.Reply L
  | .tag y => Mac ((F (st.keys (third i c)) (.inr st.sid)).1.2.1 (place ρ w)) y
  | .pad x => (F (st.keys (third i c)) (.inr x)).1.2.2 (place ρ w)
  | .heads b => headsAt F c T U k st ρ c b
/-- The answers on the link between the honest parties. -/
def pairAns (k : ℕ) (st : PState G κ) (ρ : ℕ) (j w : Party) : (x : LCall G) → ZProg L (x.Reply L)
  | .tag y => call (R := Two (fun _ => Pad L) fun _ => Tag) (.inr ((k, st.sid, place ρ w), y))
  | .pad x => call (R := Two (fun _ => Pad L) fun _ => Tag) (.inl ((k, st.sid, place ρ w), x))
  | .heads b => pure (headsAt F c T U k st ρ j b)
/-- The bytes shown for the messages between the honest parties of a run, by round and sender. -/
abbrev Wires := ℕ → Party → Option Bytes
omit [Fintype Yb] [Nonempty Yb] in
/-- The ideal link's verdict on the bytes from the other honest party. -/
def verdict (r : Run G κ (Yb × Link L)) (S : Wires) (i : Party) (x : Option Bytes) : Option (Option (Msg G κ)) :=
  if x = none ∨ x = S ((r.party i).stage - 1) (third i c) then some (inboxOf c r i none x.isSome (third i c)) else none
/-- What a receiver does with those bytes. -/
inductive Way | real | ghost | ideal
/-- What arrives from the other honest party. -/
def recv (way : Way) (k : ℕ) (r : Run G κ (Yb × Link L)) (S : Wires) (i : Party) (x : Option Bytes) :
    ZProg L (Option (Option (Msg G κ))) :=
  let st := r.party i
  let real := (arrive (κ := κ) C nm st.roles st.sid (st.stage - 1) (third i c) i x).via
    (pairAns F c T U k st (st.stage - 1) (third i c) (third i c))
  match way with
  | .real => real
  | .ghost => real >>= fun _ => pure (verdict c r S i x)
  | .ideal => pure (verdict c r S i x)
/-- The step on the input `ib`, if there is one, and the messages as they travel. -/
def rest (k : ℕ) (r : Run G κ (Yb × Link L)) (S : Wires) (i : Party) (ib : Option (Outbox G κ)) :
    ZProg L (Option (Party → Option (Msg G κ ⊕ Bytes)) × Run G κ (Yb × Link L) × Wires) := do
  let s := (r.party i).stage
  let y ← ib.elim (pure (none, r)) fun ib => sample (stepLaw F c expandA T U k r i ib)
  let r' := y.2.after i s y.1
  y.1.elim (pure (none, r', S)) fun x => do
    let a ← sample (fixed (foeAns Mac F c T U k (r'.party i) i s i) (travel C nm (r'.party i).sid (x.1 c)))
    let b ← (travel C nm (r'.party i).sid (x.1 (third i c))).via (pairAns F c T U k (r'.party i) s (third i c) i)
    pure (some (pairUp c i a b), r', update S s (update (S s) i (b.bind Sum.getRight?)))
/-- One delivery. -/
def midDeliver (way : Way) (k : ℕ) (r : Run G κ (Yb × Link L)) (S : Wires) (i : Party) (bad : Option (Msg G κ)) (honest : Bool)
    (xs : Party → Option Bytes) : ZProg L (Option (Party → Option (Msg G κ ⊕ Bytes)) × Run G κ (Yb × Link L) × Wires) :=
  let st := r.party i
  if st.stage ≤ 2 then rest C nm Mac F c expandA T U k r S i (some (inboxOf c r i bad honest)) else do
    let a ← sample (fixed (foeAns Mac F c T U k st i (st.stage - 1) c) (arrive C nm st.roles st.sid (st.stage - 1) c i (xs c)))
    let b ← recv C nm F c T U way k r S i (xs (third i c))
    rest C nm Mac F c expandA T U k r S i (a.bind fun a => b.map fun b => pairUp c i a b)
/-- The law of an answer of the real game's host on the fixed tables. -/
def other (x : Call G κ ⊕ Keygen.Ask G κ (Yb × Link L)) (s : List (Run G κ (Yb × Link L))) :
    PMF (Two Call.Reply Keygen.Ask.Reply x × List (Run G κ (Yb × Link L))) :=
  (lawWith (fixL T U) (Keygen.host F c expandA modeP x s) ((), ())).map (·.1)
/-- The host of the games in the middle. -/
def midHost (way : Way) : (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ (Yb × Link L)) × (ℕ → Wires) →
    ZProg L (Two Call.Reply Ask.Reply x × (List (Run G κ (Yb × Link L)) × (ℕ → Wires)))
  | .inl x, s => pure (T x, s)
  | .inr (.start ρ), s => (fun r => ((), s.1 ++ [r], s.2)) <$> Run.draw ρ
  | .inr (.deliver k i bad honest xs), s => match s.1[k]? with
    | none => pure (none, s)
    | some r => if i = c ∨ (r.party i).done then pure (none, s) else
      (fun y => (y.1, s.1.set k y.2.1, update s.2 k y.2.2)) <$> midDeliver C nm Mac F c expandA T U way k r (s.2 k) i bad honest xs
  | .inr (.share k i), s => pure (if i = c then none else (s.1[k]?).bind fun r => (r.party i).kept, s)
  | .inr (.batch k i p x), s => pure ((s.1[k]?).bind fun r => if i = c ∨ p = i ∨ (r.party i).kept.isNone then none else
      some (if p = c then U ((k, (r.party i).sid), .inl x) else F ((r.party i).keys p) (.inl x)).1.1, s)
  | .inr (.link k i), s => pure ((s.1[k]?).bind fun r => linkOf c r i, s)
/-- The chance of the guess in a game in the middle. -/
def midWins (way : Way) (B : Adversary G κ Yb) : ℝ≥0∞ :=
  wins (zHost L) (Prod.fst <$> B.serve (midHost C nm Mac F c expandA T U way) ([], fun _ _ _ => none)) (fun _ => none, fun _ => none)

variable {C nm Mac F c expandA T U}
theorem law_serve {Q Q' Z σ' τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {H : (x : Q') → σ → PMF (R' x × σ)}
    {H' : (x : Z) → σ' → PMF (V x × σ')} {lh : (x : Q) → τ → Prog Q' R' (R x × τ)} {g : (x : Q) → Prog Z V (R x)} (emb : σ' → σ)
    {t : τ} (e : ∀ x W, lawWith H (lh x t) (emb W) = (lawWith H' (g x) W).map fun y => ((y.1, t), emb y.2)) (q : Prog Q R α)
    (W : σ') : lawWith H (q.serve lh t) (emb W) = (lawWith H' (q.via g) W).map fun y => ((y.1, t), emb y.2) := by
  induction q using Prog.induction_do generalizing W with
  | hp a => simp only [serve_pure, via_pure, lawWith_pure, PMF.pure_map]
  | hs β l f ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x f ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, lawWith_seq, e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih ..)
theorem law_via {Q Z : Type} {R : Q → Type} {V : Z → Type} {H : (x : Z) → σ → PMF (V x × σ)} {g : (x : Q) → Prog Z V (R x)}
    {a : (x : Q) → R x} {u : σ} (e : ∀ x, lawWith H (g x) u = .pure (a x, u)) (q : Prog Q R α) :
    lawWith H (q.via g) u = (fixed a q).map (·, u) := by
  induction q using Prog.induction_do with
  | hp a => exact (PMF.pure_map (·, u) a).symm
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih]; exact (PMF.map_bind ..).symm
  | hc x f ih => simp only [via_bind, via_call, lawWith_seq, e, PMF.pure_bind]; exact ih _
theorem fixes_far (k : ℕ) : Fixes T U (fixB T U) k fun s x => askMac (.inl ((k, s), x)) :=
  ⟨fun x u => by rw [oracle, lawWith_call]; exact PMF.pure_map .., fun s x u => by
    rw [askMac, outerCall, lawWith_call]; simp only [both, fixedAt, PMF.pure_map]⟩
/-- A record at the name of a batch, on fixed records. -/
theorem Fixes.batch {H : (x : Call G κ ⊕ X) → σ → PMF (Two Call.Reply RX x × σ)}
    {hid : ℕ → Str64 → Name → GProg G κ X RX (Rec G Yb L)} (h : ∀ k, Fixes T U H k (hid k)) (k : ℕ) (i p : Party) (x : Str64)
    (s : List (Run G κ (Yb × Link L))) (u : σ) :
    lawWith H (Keygen.host F c expandA (fun k => modeO (hid k)) (.inr (.batch k i p x)) s) u =
      .pure (((s[k]?).bind fun r => if i = c ∨ p = i ∨ (r.party i).kept.isNone then none else
        some (if p = c then U ((k, (r.party i).sid), .inl x) else F ((r.party i).keys p) (.inl x)).1, s), u) := by
  simp only [Keygen.host]
  split
  · rename_i e; rw [e]; rfl
  rename_i r e
  rw [e, Option.bind_some]
  split_ifs
  · rfl
  · simp only [valsRec, bind_map_left, lawWith_seq, (h k).record, PMF.pure_bind, lawWith_pure]
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    rw [List.set_getElem_self]
  · rfl
theorem deliver_law {k : ℕ} (r : Run G κ (Yb × Link L)) (S : Wires) {i : Party} (hi : i ≠ c) (bad : Option (Msg G κ))
    (honest : Bool) (xs : Party → Option Bytes) (W : Tabs₂ L) :
    lawWith (fixB T U) (deliver C nm Mac F c expandA (modeM k) (srcM k) r i bad honest xs) ((), (), W) =
      (lawWith (zHost L) (midDeliver C nm Mac F c expandA T U .real k r S i bad honest xs) W).map
        fun y => ((y.1.1, y.1.2.1), (), (), y.2) := by
  have n₂ : third i (third i c) = c := (by decide : ∀ i c : Party, third i (third i c) = c) _ _
  have foe {α : Type} (r : Run G κ (Yb × Link L)) (ρ : ℕ) (w : Party) (q : LProg G L α) (Tb) (W : Tabs₂ L) :
      lawWith (fixB T U) (q.serve (linkHost Mac F c (modeM k) (srcM k) r i ρ c w) Tb) ((), (), W) =
        (fixed (foeAns Mac F c T U k (r.party i) i ρ w) q).map fun a => ((a, Tb), (), (), W) := by
    rw [law_serve (H' := zHost L) (g := fun x => pure (foeAns Mac F c T U k (r.party i) i ρ w x)) (fun W => ((), (), W)) ?_,
      law_via fun _ => rfl, PMF.map_comp]
    · rfl
    rintro (y | y | b) W <;> simp only [linkHost, linkAt, if_neg (third_ne_right hi), map_pure, lawWith_pure, PMF.pure_map, foeAns]
    exact (fixes_far k).heads ..
  have pair {α : Type} (r : Run G κ (Yb × Link L)) (ρ : ℕ) (w : Party) (q : LProg G L α) (Tb) (W : Tabs₂ L) :
      lawWith (fixB T U) (q.serve (linkHost Mac F c (modeM k) (srcM k) r i ρ (third i c) w) Tb) ((), (), W) =
        (lawWith (zHost L) (q.via (pairAns F c T U k (r.party i) ρ (third i c) w)) W).map fun y => ((y.1, Tb), (), (), y.2) := by
    refine law_serve (fun W => ((), (), W)) ?_ q W
    rintro (y | y | b) W <;> simp only [linkHost, n₂, if_true, pairAns]
    iterate 2 simp only [lawWith_map, askMac, outerCall, lawWith_call, both, PMF.map_comp]; rfl
    rw [lawWith_pure, PMF.pure_map]
    exact (fixes_far k).heads ..
  have tail (ib : Option (Outbox G κ)) (W : Tabs₂ L) : lawWith (fixB T U) (do
        let (o, r') ← ib.elim (pure (none, r)) (runStep F c expandA (modeM k) r i fun _ => none)
        o.elim (pure (none, r'.after i (r.party i).stage o)) fun x => (fun y => (some y.1, y.2)) <$>
          send C nm Mac F c (modeM k) (srcM k) (r'.after i (r.party i).stage o) i (r.party i).stage x.1) ((), (), W) =
      (lawWith (zHost L) (rest C nm Mac F c expandA T U k r S i ib) W).map fun y => ((y.1.1, y.1.2.1), (), (), y.2) := by
    rcases ib with _ | ib
    · simp only [rest, Option.elim_none, pure_bind, lawWith_pure, PMF.pure_map]
    simp only [rest, Option.elim_some, lawWith_seq, (fixes_far k).step, lawWith_sample, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | x, r'⟩
    · simp only [comp, Option.elim_none, lawWith_pure, PMF.pure_map]
    simp only [comp, Option.elim_some, send, lawWith_map, lawWith_seq, foe, pair, lawWith_sample, lawWith_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map]
  unfold deliver receive midDeliver
  dsimp only
  split
  · rw [pure_bind]; exact tail _ W
  simp only [bind_assoc, pure_bind, recv]
  simp only [lawWith_seq (h := fixB T U) (Prog.serve _ _ _), foe, pair, PMF.bind_map, lawWith_seq (h := zHost L),
    lawWith_sample, PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  simp only [comp, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun b => tail _ b.2)
/-- On fixed tables, the byte game with outer pads and tags is the first game in the middle. -/
theorem mid_real (B : Adversary G κ Yb) : wins (fixB T U) (macPlay C nm Mac F c expandA B) ((), (), fun _ => none, fun _ => none) =
    midWins C nm Mac F c expandA T U .real B := by
  unfold macPlay play midWins
  rw [wins_serve, wins_serve]
  refine (mean_abs (fun u : (List (Run G κ (Yb × Link L)) × (ℕ → Wires)) × Tabs₂ L => (u.1.1, (), (), u.2)) ?_ B
    (([], fun _ _ _ => none), fun _ => none, fun _ => none) ind).symm
  rintro (x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) ⟨⟨s, S⟩, W⟩ <;> simp only [under, midHost, host]
  · simp only [Keygen.host, lawWith_map, (fixes_far 0).oracle, lawWith_pure, PMF.pure_map]
  · simp only [Keygen.host, Run.draw, map_bind, map_pure, bind_assoc, pure_bind, lawWith_sample_seq, lawWith_pure, PMF.map_bind,
      PMF.pure_map]
  · rcases s[k]? with _ | r <;> dsimp only
    · simp only [lawWith_pure, PMF.pure_map]
    by_cases h : i = c ∨ (r.party i).done
    · simp only [if_pos h, lawWith_pure, PMF.pure_map]
    simp only [if_neg h, lawWith_map, deliver_law _ (S k) fun e => h (.inl e), PMF.map_comp]
    rfl
  · simp only [Keygen.host, lawWith_pure, PMF.pure_map]
  · simp only [lawWith_map, Fixes.batch fixes_far, lawWith_pure, PMF.pure_map, Option.map_bind]
    congr 3; funext r
    simp only [comp]
    split <;> rfl
  · simp only [Keygen.host, lawWith_pure, PMF.pure_map]
/-- Calls whose answers nothing reads may be left out. -/
theorem blind_drop {β : Type} (q : ZProg L α) (p : ZProg L β) : Engine.Wire.Blind (zHost L) (q >>= fun _ => p) p := by
  induction q using Prog.induction_do with
  | hp a => exact .refl _
  | hs γ l f ih =>
    rw [bind_assoc]
    exact (Engine.Wire.Blind.right _ ih).trans fun δ k s φ => by rw [bind_assoc, Engine.Wire.val_draw, mean_const]
  | hc x f ih =>
    rw [bind_assoc]
    refine (Engine.Wire.Blind.right _ ih).trans (.drop (fun δ p s φ => ?_) _)
    rcases x with x | x
    · have := Commutes.run (h := zHost L) (commutes_tabled x).left p (fun r => φ r.1)
        (fun _ _ => (mean_const _ _).symm) s
      simpa only [Engine.Wire.val, both, tabled, draws, mean_map] using this.symm
    · have := Commutes.run (h := zHost L) (commutes_tabled x).right p (fun r => φ r.1)
        (fun _ _ => (mean_const _ _).symm) s
      simpa only [Engine.Wire.val, both, tabled, draws, mean_map] using this.symm
theorem mid_ghost (B : Adversary G κ Yb) :
    midWins C nm Mac F c expandA T U .ghost B = midWins C nm Mac F c expandA T U .ideal B := by
  refine ((Engine.Wire.Blind.serve (fun x s => ?_) B _).map Prod.fst).val _ ind
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  any_goals exact .refl _
  simp only [midHost]
  split
  · exact .refl _
  split
  · exact .refl _
  refine .map ?_ _
  unfold midDeliver
  dsimp only
  split
  exacts [.refl _, .right _ fun a => .left (blind_drop _ _) _]

end Nunatak.Engine.Keygen.Wire
