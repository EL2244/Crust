import Nunatak.Engine.Proof.Wire.Step
import Nunatak.Engine.Proof.Wire.Tools
/-! # The games between the bytes and the ideal link

One host with two parameters: what a receiver does on the link between honest signers besides its verdict, and how a sender
makes its bytes there. The verdict is the ideal link's: the bytes are those shown at that place, or the run fails. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- The places of pads: the party that lacks the key, the name, the sender and the count. -/
abbrev PadIx := Party × Sid × Signer × Fin 1025
/-- The calls below the hosts: the world's and the engine's oracles, the link's, and the pads. -/
abbrev Q₂ (W : World) (F : Field₂) (M : EtaMac) := ((W.Q ⊕ Call F M) ⊕ Hash) ⊕ PadIx
abbrev R₂ (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) : Q₂ W F M → Type :=
  Two (Two (Two W.R (Call.Reply F M)) Hash.Reply) fun _ => Fin L → Fin 256
abbrev P₂ (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) := Prog (Q₂ W F M) (R₂ W F M L)
/-- The states of the engine and its hook. -/
abbrev U (F : Field₂) (M : EtaMac) := RState F M × RandState F M
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ}
def lift₂ (y : W.Q ⊕ Call F M) : P₂ W F M L (Two W.R (Call.Reply F M) y) := call (R := R₂ W F M L) (.inl (.inl y))
def hash₂ (y : Hash) : P₂ W F M L y.Reply := call (R := R₂ W F M L) (.inl (.inr y))
def pad₂ (p : Party) (nm : Sid) (i : Signer) (j : Fin 1025) : P₂ W F M L (Fin L → Fin 256) :=
  call (R := R₂ W F M L) (.inr (p, nm, i, j))
/-- Uniform bytes of a length. -/
def fresh {Q : Type} {R : Q → Type} (n : ℕ) : Prog Q R Bytes := List.ofFn <$> sample (unif (Fin n → Fin 256))
/-- The exchange key of a link between honest signers, as the hook holds it. -/
def xk (st : RandState F M) (v : View F) : B32 := ((st.seeds (v.plan.roles 0, v.sid)).map (·.exchangeMac)).getD 0
/-- The engine's note of a key of the forger. -/
def noteKey (z : RState F M) (st : RandState F M) (k : B32) : RState F M :=
  ({ z with forgerKeys := z.forgerKeys ++ [k] } : RState F M).keyCheck st.hiddenKeys
/-- The other signer of the link is corrupt. -/
abbrev Foe (c : Corruption) (v : View F) : Prop := c.At v.plan.roles (roleOf (1 - v.me))

variable (C : Code F M L)
def sendReal (u : U F M) (v : View F) (b : Body F) : P₂ W F M L Bytes := wrap C hash₂ (xk u.2 v) (pad₂ (v.plan.roles 0)) v b
def sendIdeal (_ : U F M) (v : View F) (b : Body F) : P₂ W F M L Bytes :=
  fresh ((C.enc v.plan v.me (placeAfter v.mine) b.shape).length + 32)
def sendGhost (u : U F M) (v : View F) (b : Body F) : P₂ W F M L Bytes := do
  let _ ← hash₂ (.name v.sid (C.transcript v))
  let _ ← hash₂ (.mac (xk u.2 v) v.me (C.transcript v ++ C.enc v.plan v.me (placeAfter v.mine) b))
  sendIdeal C u v b
def recvReal (u : U F M) (v : View F) (x : Bytes) : P₂ W F M L Unit :=
  (fun _ => ()) <$> unwrap C hash₂ (xk u.2 v) (pad₂ (v.plan.roles 0)) v x
def recvNone (_ : U F M) (_ : View F) (_ : Bytes) : P₂ W F M L Unit := pure ()

section Host
variable [EarlyRule] (c : Corruption) (Fw : PairKey → Sid → Record F M L) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
  (keys : Party → PairKey)
/-- The engine with random seeds. -/
abbrev eng := engine (Hook.random W c a s piece (seeds Fw) keys) a.2 c piece
/-- The engine with random seeds, on the calls below the hosts. -/
def eng₂ (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (u : U F M) :
    P₂ W F M L (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x × U F M) := (eng c Fw a s piece keys x u).via lift₂
/-- The exchange key and the pads of a link to a corrupt signer. -/
def foeKey (v : View F) : B32 := (Fw (keys (v.plan.roles 0)) v.sid).1.exchangeMac
def foePad {Q : Type} {R : Q → Type} (v : View F) (nm : Sid) (i : Signer) (j : Fin 1025) : Prog Q R (Fin L → Fin 256) :=
  pure ((Fw (keys (v.plan.roles 0)) nm).2 i j)
variable (recv : U F M → View F → Bytes → P₂ W F M L Unit) (send : U F M → View F → Body F → P₂ W F M L Bytes)
def reply (i : ℕ) (S : Shown) (r : Option (Option (Body F) × Bool) × U F M) :
    P₂ W F M L (Option (Option Bytes × Bool) × (Shown × U F M)) :=
  match r.1, (vw r.2.1 i).bind View.last with
  | some (some _, d), some (v, b) =>
    if Foe c v then (fun x => (some (some x, d), (S, r.2))) <$> wrap C hash₂ (foeKey Fw keys v) (foePad Fw keys v) v b
    else (fun x => (some (some x, d), (update S (v.sid, v.me, v.mine.length) (some x), r.2))) <$> send r.2 v b
  | y, _ => pure (y.map fun o => (none, o.2), (S, r.2))
def spoilt (i : ℕ) (S : Shown) (u : U F M) : P₂ W F M L (Option (Option Bytes × Bool) × (Shown × U F M)) :=
  (fun r => (none, (S, r.2))) <$> eng₂ c Fw a s piece keys (.inr (.spoil i)) u
def onBytes (i : ℕ) (x : Bytes) (S : Shown) (u : U F M) (v : View F) :
    P₂ W F M L (Option (Option Bytes × Bool) × (Shown × U F M)) :=
  if Foe c v then do
    match ← unwrap C hash₂ (foeKey Fw keys v) (foePad Fw keys v) v x with
    | some b => eng₂ c Fw a s piece keys (.inr (.body i b)) u >>= reply C c Fw keys send i S
    | none => spoilt c Fw a s piece keys i S u
  else do
    recv u v x
    if v.theirs.length < 1024 ∧ S (v.sid, 1 - v.me, v.theirs.length) = some x then
      eng₂ c Fw a s piece keys (.inr (.relay i)) u >>= reply C c Fw keys send i S
    else spoilt c Fw a s piece keys i S u
/-- The host of the games between. -/
def mid : (x : (W.Q ⊕ Call F M) ⊕ Ask F M) → Shown × U F M →
    P₂ W F M L (Two (Two W.R (Call.Reply F M)) (Ask.Reply F M) x × (Shown × U F M))
  | .inl y, (S, u) => (fun r => (r.1, (S, r.2))) <$> eng₂ c Fw a s piece keys (.inl y) u
  | .inr (.hash (.name sd T)), t => (·, t) <$> hash₂ (.name sd T)
  | .inr (.hash (.mac k i x)), (S, u) => (·, (S, (noteKey u.1 u.2 k, u.2))) <$> hash₂ (.mac k i x)
  | .inr (.pass x _), (S, u) => (fun r => (r.1, (S, r.2))) <$> eng₂ c Fw a s piece keys (.inr x) u
  | .inr (.part i x mac), (S, u) => eng₂ c Fw a s piece keys (.inr (.part i x mac)) u >>= reply C c Fw keys send i S
  | .inr (.bytes i x), (S, u) =>
    match vw u.1 i with
    | some v => if v.live then onBytes C c Fw a s piece keys recv send i x S u v else pure (none, (S, u))
    | none => pure (none, (S, u))

/-! ## Calls that nothing reads -/
variable {υ : Type} {g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)}
/-- The host below: `g` for the world and the engine's oracles, and random oracles for the link's and the pads. -/
abbrev base (L : ℕ) (g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)) :=
  both (both g Hash.ν) (fun _ : PadIx => unif (Fin L → Fin 256))
theorem blind_ite {Q σ α : Type} {R : Q → Type} {G : (x : Q) → σ → PMF (R x × σ)} {b : Prop} [Decidable b] {p p' q q' : Prog Q R α}
    (h : Blind G p p') (h' : Blind G q q') : Blind G (if b then p else q) (if b then p' else q') := by split <;> assumption
theorem blind_mid {recv recv' : U F M → View F → Bytes → P₂ W F M L Unit} {send send' : U F M → View F → Body F → P₂ W F M L Bytes}
    (hr : ∀ u v x, Blind (base L g) (recv u v x) (recv' u v x)) (hs : ∀ u v b, Blind (base L g) (send u v b) (send' u v b)) (x t) :
    Blind (base L g) (mid C c Fw a s piece keys recv send x t) (mid C c Fw a s piece keys recv' send' x t) := by
  have rp : ∀ i S r, Blind (base L g) (reply C c Fw keys send i S r) (reply C c Fw keys send' i S r) := fun i S r => by
    unfold reply; split
    · exact blind_ite (.refl _) (Blind.map (hs _ _ _) _)
    · rfl
  obtain ⟨S, u⟩ := t
  rcases x with y | y | y | ⟨i, x, mac⟩ | ⟨i, x⟩
  · rfl
  · cases y <;> rfl
  · rfl
  · exact .right _ (rp i S)
  · simp only [mid]; split
    swap; · rfl
    refine blind_ite ?_ (.refl _)
    unfold onBytes
    refine blind_ite (.right _ fun o => ?_) (.bind (hr _ _ _) fun _ => blind_ite (.right _ (rp i S)) (.refl _))
    cases o
    · rfl
    · exact .right _ (rp i S)
theorem blind_recv (u : U F M) (v : View F) (x : Bytes) : Blind (base L g) (recvReal C u v x) (recvNone u v x) := by
  unfold recvReal unwrap recvNone
  split
  · simp only [map_bind, map_pure]
    exact (Blind.right _ fun _ => (Blind.right _ fun _ => .drop (idle_inl (idle_inr _)) _).trans (.drop (idle_inr _) _)).trans
      (.drop (idle_inl (idle_inr _)) _)
  · rfl
theorem blind_send (u : U F M) (v : View F) (b : Body F) : Blind (base L g) (sendGhost C u v b) (sendIdeal C u v b) :=
  (Blind.drop (idle_inl (idle_inr _)) _).trans (.drop (idle_inl (idle_inr _)) _)

/-! ## The last game is the forger of the ideal link -/
/-- The engine and the link's oracles, as a host of `toLink`'s layer. -/
def below : (y : ((W.Q ⊕ Call F M) ⊕ RAsk F M) ⊕ Hash) → U F M →
    P₂ W F M L (Two (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) Hash.Reply y × U F M)
  | .inl y, u => eng₂ c Fw a s piece keys y u
  | .inr y, u => (·, u) <$> hash₂ y
theorem below_view {β : Type} (i : ℕ) (f : Option (View F) → LinkProg W F M β) (u : U F M) :
    (askReal (.view i) >>= f).serve (below c Fw a s piece keys) u =
      (f ((vw u.1 i).map fun v => if Foe c v then v else v.hide)).serve (below c Fw a s piece keys) u := rfl
theorem below_wrap {β : Type} (k : B32) (w v : View F) (b : Body F) (f : Bytes → LinkProg W F M β) (u : U F M) :
    (wrap C askHash k (foePad Fw keys w) v b >>= f).serve (below c Fw a s piece keys) u =
      wrap C hash₂ k (foePad Fw keys w) v b >>= fun x => (f x).serve (below c Fw a s piece keys) u := rfl
theorem below_unwrap {β : Type} (k : B32) (w v : View F) (x : Bytes) (f : Option (Body F) → LinkProg W F M β) (u : U F M) :
    (unwrap C askHash k (foePad Fw keys w) v x >>= f).serve (below c Fw a s piece keys) u =
      unwrap C hash₂ k (foePad Fw keys w) v x >>= fun o => (f o).serve (below c Fw a s piece keys) u := by
  unfold unwrap; split <;> rfl
/-- The order of the states. -/
def turn {α β γ : Type} (r : (α × β) × γ) : α × β × γ := (r.1.1, r.1.2, r.2)
omit [EarlyRule] in
theorem last_eq {v w : View F} {b : Body F} (h : v.last = some (w, b)) : w = { v with mine := v.mine.dropLast } ∧
    v.mine = v.mine.dropLast ++ [b] := by
  obtain ⟨b', e, e'⟩ := Option.map_eq_some_iff.1 h
  cases e'; exact ⟨rfl, (List.dropLast_append_getLast? _ e).symm⟩
theorem below_answer (i : ℕ) (y : Option (Option (Body F) × Bool)) (S : Shown) (u : U F M) :
    turn <$> (shownAnswer c C Fw keys i y S).serve (below (W := W) c Fw a s piece keys) u =
      reply C c Fw keys (sendIdeal C) i S (y, u) := by
  unfold shownAnswer reply
  rw [below_view]
  rcases y with _ | ⟨_ | y, d⟩
  · rfl
  · rfl
  rcases vw u.1 i with _ | v
  · rfl
  rcases e : v.last with _ | ⟨w, b⟩
  · by_cases h : Foe c v <;> simp only [Option.map_some, h, if_true, if_false, Option.bind_some, e, hide_last] <;> rfl
  have hw : Foe c w ↔ Foe c v := by rw [(last_eq e).1]
  by_cases h : Foe c v
  · simp only [Option.map_some, if_pos h, Option.bind_some, e, if_pos (hw.2 h)]
    exact (congrArg _ (below_wrap C c Fw a s piece keys _ w w b _ u)).trans (by rw [map_bind]; rfl)
  · have h' : ¬ Foe c w.hide := fun x => h (hw.1 x)
    simp only [Option.map_some, if_neg h, Option.bind_some, e, hide_last, if_neg h', if_neg (mt hw.1 h), sendIdeal]
    have key : ∀ n n' j j' : ℕ, n = n' → j = j' → turn <$> (fresh n >>= fun x =>
        pure (some (some x, d), update S (w.sid, w.me, j) (some x)) : LinkProg W F M _).serve (below c Fw a s piece keys) u =
        (fun x => (some (some x, d), update S (w.sid, w.me, j') (some x), u)) <$> fresh n' := by
      rintro _ _ _ _ rfl rfl
      simp only [fresh, serve_seq, serve_map, serve_sample, serve_pure, bind_map_left, map_bind, map_pure, turn, Functor.map_map,
        bind_pure_comp]
    exact key _ _ _ _ (by rw [← placeAfter_shape w.mine]; rfl) (List.length_map _)
theorem below_then (x : RAsk F M) {β : Type} (f : x.Reply → LinkProg W F M β) (u : U F M) :
    (askReal x >>= f).serve (below c Fw a s piece keys) u =
      eng₂ c Fw a s piece keys (.inr x) u >>= fun r => (f r.1).serve (below c Fw a s piece keys) r.2 := rfl
theorem below_layer {g : (y : W.Q) → υ → PMF (W.R y × υ)} (x) (S : Shown) (u : U F M) :
    Blind (base L (both g (ν F M))) (turn <$> (layer c C Fw keys x S).serve (below c Fw a s piece keys) u)
      (mid C c Fw a s piece keys recvNone (sendIdeal C) x (S, u)) := by
  have an : ∀ i (p : P₂ W F M L (Option (Option (Body F) × Bool) × U F M)),
      turn <$> (p >>= fun r => (shownAnswer c C Fw keys i r.1 S).serve (below c Fw a s piece keys) r.2) =
        p >>= reply C c Fw keys (sendIdeal C) i S := fun i p => by
    rw [map_bind]; exact congrArg _ (funext fun r => below_answer ..)
  rcases x with y | (⟨sd, T⟩ | ⟨k, i, x⟩) | y | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact .of_eq (by simp only [layer, serve_map, serve_call, Functor.map_map]; rfl)
  · exact .of_eq rfl
  · have e : eng₂ (W := W) c Fw a s piece keys (.inl (.inr (.mac k (.sign 0 [] 0 [])))) u =
        lift₂ (.inr (.mac k (.sign 0 [] 0 []))) >>= fun r => pure (r, (noteKey u.1 u.2 k, u.2)) := rfl
    refine .trans (.of_eq ?_) (Blind.drop (x := (Sum.inl (Sum.inl (Sum.inr (.mac k (.sign 0 [] 0 [])))) : Q₂ W F M))
      (idle_inl (idle_inl (idle_inr _))) _)
    simp only [layer, serve_seq, serve_call, below]
    rw [e]; rfl
  · exact .of_eq (by simp only [layer, askReal, serve_map, serve_call, Functor.map_map]; rfl)
  · exact .of_eq (an i _)
  refine .of_eq ?_
  have sp : turn <$> (do askReal (.spoil i); pure (none, S) : LinkProg W F M (Option (Option Bytes × Bool) × Shown)).serve
      (below (W := W) c Fw a s piece keys) u = spoilt c Fw a s piece keys i S u := by
    rw [below_then, map_bind]; rfl
  simp only [layer, mid]
  rw [below_view]
  rcases vw u.1 i with _ | v
  · rfl
  by_cases h : Foe c v
  · simp only [Option.map_some, if_pos h, onBytes]
    split
    swap; · rfl
    refine (congrArg _ (below_unwrap C c Fw a s piece keys _ v v x _ u)).trans ?_
    rw [map_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o
    · exact sp
    · exact an i _
  · have h' : ¬ Foe c v.hide := h
    simp only [Option.map_some, if_neg h, if_neg h', onBytes, recvNone, pure_bind]
    simp only [View.hide, List.length_map]
    split
    swap; · rfl
    split
    · exact an i _
    · exact sp
end Host
end Nunatak.Engine.Wire
