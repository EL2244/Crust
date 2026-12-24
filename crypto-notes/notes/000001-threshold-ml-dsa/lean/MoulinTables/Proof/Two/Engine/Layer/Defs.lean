import MoulinTables.Proof.Two.Engine.Layer.Book
import MoulinTables.Proof.Two.Engine.Late.Sends

/-! # One program for both games, and the values of its steps under fixed oracles -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinCores (Chal)
open MoulinCores.Run.Swap (lift)
open Late (law_each law_look law_garble law_locks law_rows law_bodies bareOf garbled streamsOf)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable {α β τ : Type}

abbrev Big := (L.Call ⊕ Bytes) ⊕ Wire.Table F.R
abbrev Big.Ans : Big L → Type := Two (Two L.Ans fun _ => Out) Table.Val
abbrev Mid := Prog (Big L ⊕ (scheme L ν).Want) (Two (Big.Ans L) (Scheme.Want.Ans _))
variable {L ν} in
def up (x : F.Code L.Call L.Ans α) : Mid L ν α := x.via fun c => call (R := Two (Big.Ans L) (Scheme.Want.Ans _)) (.inl c)
variable {L ν} in
def want (w : (scheme L ν).Want) : Mid L ν (w.Ans _) := call (R := Two (Big.Ans L) (Scheme.Want.Ans _)) (.inr w)
def padsD (k : L.Ring) (j : p.Party) (l : Label p) : Mid L ν (p.Party → l.Msg F.R) := each p.N fun i =>
  if h : Both C j i then want (.inl ⟨.inl l, ⟨s(j, i), h.mates⟩⟩) else up ((k i).elim (pure 0) fun κ => L.pad l <$> L.ask (.pad κ l s(j, i)))
def bothD (κ : Option L.Secret) (a : Name) (g l : p.Party) : Mid L ν (Bool → F.R.K) :=
  if h : Both C g l then do
    let x : F.R.K ← want (.inl ⟨.inr a, ⟨(g, l, false), h⟩⟩); let y : F.R.K ← want (.inl ⟨.inr a, ⟨(g, l, true), h⟩⟩); pure fun b => if b then y else x
  else up (κ.elim (pure 0) fun κ => do
    let x : F.R.K ← L.ask (.part κ a g l false); let y : F.R.K ← L.ask (.part κ a g l true); pure fun b => if b then y else x)
def partsD (k : L.Ring) (j : p.Party) (a : Name) : Mid L ν (Pairs F.R) := do
  let out ← each p.N fun l => bothD L ν (k l) a j l; let back ← each p.N fun g => bothD L ν (k g) a g j
  pure fun g l => if g = j then out l else if l = j then back g else 0
def sendD (m : Mine F.R) (k : L.Ring) (j : p.Party) (chals : List Chal) (t : Aside F.R) (A : Mat) (y : Pair) (l : Label p) :
    Mid L ν (l.Msg F.R × Bare F.R) := do
  let pads ← padsD L ν k j l
  pure ((l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), ← up (m.bare ∅ j chals t l)) + (← up (m.streams j t l)))
/-- The book after a Commit. -/
def counted (B : Book p) (a : Name) : Book p := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
/-- The memory after a Commit. -/
def committed (s : F.Home) (j : p.Party) (a : Name) (b : Bool → Bunch F.R) : F.Home := { s with
  desk := { s.desk with book := counted s.desk.book a, committed := insert (j, a) s.desk.committed }
  mine := update s.mine j { s.mine j with keys := update (s.mine j).keys a b } }
variable (N : ℕ) (key : Key)
def Commits (s : F.Home) (j : p.Party) (a : Name) : Prop := s.desk.Waits j a ∧ (a ∈ s.desk.book.committed ∨ s.desk.book.tries < N)
abbrev Reply (x : F.Turn C C' L.Post) := x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
/-- The memory after a call that comes after Commit. -/
def later (s : F.Home) (B : Book p) (W : Vault p) : F.Home := { s with desk := { s.desk with book := B }, shifts := W.shifts }
def stepD : (x : F.Turn C C' L.Post) → F.Home × L.Rings → Mid L ν (Reply L x × F.Home × L.Rings)
  | .commit j a, (s, k) => if Commits N s j a then do
      let y : Pair × Wire.Own F.R ← want (.inr (⟨.inr a, j⟩, (s.mine j).shares j a))
      let ρ ← partsD L ν (k.at j) j a
      let t : Aside F.R := fun g => (ρ g, y.2)
      (fun u => (some ⟨.commit a, u⟩, committed s j a ((s.mine j).bunch ∅ j t a), k)) <$> sendD L ν (s.mine j) (k.at j) j [] t key.1.2 y.1 (.commit a)
    else pure (none, s, k)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let r ← up (Frame.beside key (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts })
      match sends r.1.2 x r.1.1 with
      | some (j, l) => do
        let c ← up (Frame.beside key (Desk.picks { s.desk with book := r.1.2 } l) r.2)
        (fun u => ((r.1.1, some ⟨l, u⟩), later s r.1.2 c.2, k)) <$> sendD L ν (s.mine j) (k.at j) j c.1 0 key.1.2 0 l
      | none => pure ((r.1.1, none), later s r.1.2 r.2, k)
    else pure ((x.refuse, none), s, k)
  | x, s => up (L.turn N key 0 x s)
abbrev Move := Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}
abbrev Move.Ans : Move L → Type := Two (fun _ => Out) fun x => Reply L x.1
def hostD : (x : Move L) → F.Home × L.Rings → Mid L ν (x.Ans × F.Home × L.Rings)
  | .inl z, s => up ((·, s) <$> hashed z) | .inr x, s => stepD L ν N key x.1 s
/-- The last test. -/
def last {Q : Type} {A : Q → Type} (m : Bytes × Sig) (B : Book p) : F.Code Q A Prop := do
  pure ((← accepts hashed 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ m.1 ∉ B.signed)
def bodyD (P : KeyShown → L.Player (Bytes × Sig)) : Mid L ν Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let r ← (P w).serve (hostD L ν N key) ({ fixed := True }, fun _ => none)
  up (last key r.1 r.2.1.desk.book)
variable (h : (c : V.Call) → τ → PMF (c.Ans V.O.Ans × τ))
def codeD : (c : Big L ⊕ (scheme L ν).Want) → τ → (scheme L ν).Code (Two (Big.Ans L) (Scheme.Want.Ans _) c × τ)
  | .inl c, t => (lift (lift (drawing h)) c t).via fun z => call (R := Two (AV L) (Scheme.Want.Ans _)) (.inl z)
  | .inr w, t => (·, t) <$> call (R := Two (AV L) (Scheme.Want.Ans _)) (.inr w)
def progD (μ : PMF τ) (P : KeyShown → L.Player (Bytes × Sig)) : (scheme L ν).Code Prop :=
  sample μ >>= fun t => Prod.fst <$> (bodyD L ν N P).serve (codeD L ν h) t

/-! ## Hosts under fixed oracles -/
variable {L ν} (g : (z : A L) → AV L z)
abbrev gA (z : L.Ask) : z.Ans := g (.inl (.inl z))
abbrev gH (z : Bytes) : Out := g (.inl (.inr z))
abbrev gT (z : Wire.Table F.R) : z.Val := g (.inr z)
def H₁ : (c : Big L) → τ → PMF (c.Ans × τ)
  | .inl (.inl (.inl c)), t => h c t | .inl (.inl (.inr z)), t => .pure (gA g z, t) | .inl (.inr z), t => .pure (gH g z, t) | .inr z, t => .pure (gT g z, t)
theorem fixed_lift (c : Big L) (t : τ) : fixed g (lift (lift (drawing h)) c t) = H₁ h g c t := by
  rcases c with ((c | z) | z) | z
  · exact PMF.bind_pure _
  all_goals rfl
/-- Values under labels, and draws. -/
structure Wants (L : Layers V) (ν : Shares → PMF Pair) where
  (own : (l : Σ t, Co C t) → Msg F l) (draw : Name → p.Party → Shares → PMF (Pair × Wire.Own F.R))
variable (ω : Wants L ν)
def HD : (c : Big L ⊕ (scheme L ν).Want) → τ → PMF (Two (Big.Ans L) (Scheme.Want.Ans _) c × τ)
  | .inl c, t => H₁ h g c t
  | .inr (.inl l), t => .pure (ω.own l, t)
  | .inr (.inr (⟨.inr a, j⟩, u)), t => (ω.draw a j u).map (·, t)
theorem law_up (x : F.Code L.Call L.Ans α) (t : τ) : lawWith (HD h g ω) (up x) t = lawWith (H₁ h g) x t := by
  rw [up, lawWith_via]; simp only [lawWith_call]; rfl
theorem law_port (x : V.Game α) (t : τ) : lawWith (H₁ h g) (port (L.lift x)) t = lawWith h x t := by
  rw [port, Layers.lift, via_via, lawWith_via]; simp only [via_call, lawWith_call]; rfl
theorem law_ask (z : L.Ask) (t : τ) : lawWith (H₁ h g) (L.ask z) t = .pure (gA g z, t) := by
  rw [Layers.ask, port, via_call, lawWith_call]; rfl

/-! ## Values -/
def padV (κ : Option L.Secret) (j : p.Party) (l : Label p) (i : p.Party) : l.Msg F.R := κ.elim 0 fun κ => L.pad l (gA g (.pad κ l s(j, i)))
def partV (κ : Option L.Secret) (a : Name) (i l : p.Party) : Bool → F.R.K := κ.elim 0 fun κ b => gA g (.part κ a i l b)
def spread (j : p.Party) (out back : p.Party → Bool → F.R.K) : Pairs F.R := fun i l => if i = j then out l else if l = j then back i else 0
section Asks
variable {Q σ : Type} {Y : Q → Type} {H : (x : Q) → σ → PMF (Y x × σ)} {ask : (z : L.Ask) → Prog Q Y z.Ans} (s : σ)
  (e : ∀ z, lawWith H (ask z) s = .pure (gA g z, s))
include e
theorem law_pad (κ j l i) : lawWith H (Option.elim κ (pure 0) fun κ => L.pad l <$> ask (.pad κ l s(j, i))) s = .pure (padV g κ j l i, s) := by
  cases κ; exacts [rfl, by rw [Option.elim, lawWith_map, e, PMF.pure_map]; rfl]
theorem law_part (κ : Option L.Secret) (a i l) : lawWith H (Option.elim κ (pure 0) fun κ => do
    let x : F.R.K ← ask (.part κ a i l false); let y : F.R.K ← ask (.part κ a i l true); pure fun b => if b then y else x) s = .pure (partV g κ a i l, s) := by
  cases κ
  · rfl
  · rw [Option.elim, lawWith_seq, e, PMF.pure_bind, lawWith_seq, e, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, s)) (funext fun b => by cases b <;> rfl)
theorem law_pads (k j l) : lawWith H (L.pads ask k j l) s = .pure (fun i => padV g (k i) j l i, s) := law_each fun i => law_pad g s e ..
theorem law_parts (k j a) : lawWith H (L.parts ask k j a) s =
    .pure (spread j (fun l => partV g (k l) a j l) fun i => partV g (k i) a i j, s) := by
  rw [Layers.parts, lawWith_seq, law_each fun i => law_part g s e .., PMF.pure_bind, lawWith_seq, law_each fun i => law_part g s e .., PMF.pure_bind]; rfl
end Asks
def padW (k : L.Ring) (j : p.Party) (l : Label p) (i : p.Party) : l.Msg F.R :=
  if h : Both C j i then ω.own ⟨.inl l, ⟨s(j, i), h.mates⟩⟩ else padV g (k i) j l i
def partW (κ : Option L.Secret) (a : Name) (i l : p.Party) : Bool → F.R.K :=
  if h : Both C i l then fun b => ω.own ⟨.inr a, ⟨(i, l, b), h⟩⟩ else partV g κ a i l
theorem law_padsD (k j l) (t : τ) : lawWith (HD h g ω) (padsD L ν k j l) t = .pure (padW g ω k j l, t) := law_each fun i => by
  unfold padW; split_ifs
  · exact lawWith_call ..
  · rw [law_up]; exact law_pad g t (law_ask h g · t) ..
theorem law_bothD (κ a i l) (t : τ) : lawWith (HD h g ω) (bothD L ν κ a i l) t = .pure (partW g ω κ a i l, t) := by
  unfold bothD partW; split_ifs
  · rw [want, lawWith_call_seq, HD, PMF.pure_bind, want, lawWith_call_seq, HD, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, t)) (funext fun b => by cases b <;> rfl)
  · rw [law_up]; exact law_part g t (law_ask h g · t) ..
theorem law_partsD (k j a) (t : τ) : lawWith (HD h g ω) (partsD L ν k j a) t =
    .pure (spread j (fun l => partW g ω (k l) a j l) fun i => partW g ω (k i) a i j, t) := by
  rw [partsD, lawWith_seq, law_each fun i => law_bothD h g ω .., PMF.pure_bind, lawWith_seq, law_each fun i => law_bothD h g ω .., PMF.pure_bind]; rfl
/-- The parts of a message beside the pads. -/
def bareV (D : Finset p.Party) (m : Mine F.R) (j : p.Party) (chals : List Chal) (t : Aside F.R) (l : Label p) : Bare F.R :=
  bareOf (gT g) j (fun a => garbled (gT g) a j (m.ownLabel a) (t j).2 (fun b l => m.rho D t a j l b) (m.seedAt a)) (fun v i => m.response j chals v i)
    (fun v i => m.keys (attemptAt v i) true) l
def sendV (m : Mine F.R) (j : p.Party) (chals : List Chal) (t : Aside F.R) (A : Mat) (y : Pair) (l : Label p) (pads : p.Party → l.Msg F.R) :
    l.Msg F.R × Bare F.R :=
  (l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), bareV g ∅ m j chals t l) +
    streamsOf (gT g) j (t j).2.2.2 (fun v i => m.chain v i) l
section Looks
variable {Q σ : Type} {Y : Q → Type} {H : (x : Q ⊕ Wire.Table F.R) → σ → PMF (Two Y Table.Val x × σ)} (hH : ∀ z s, H (.inr z) s = .pure (gT g z, s)) (s : σ)
include hH
theorem law_bare (D) (m : Mine F.R) (j chals t l) : lawWith H (m.bare D j chals t l) s = .pure (bareV g D m j chals t l, s) := by
  cases l with
  | commit a =>
    rw [Mine.bare, bareV, bareOf]
    split_ifs
    · rw [lawWith_map]; exact (congrArg _ (law_garble hH s ..)).trans (PMF.pure_map ..)
    · rfl
  | list l => rfl
  | step v => exact law_locks hH s ..
theorem law_streams (m : Mine F.R) (j t l) : lawWith H (m.streams j t l) s = .pure (streamsOf (gT g) j (t j).2.2.2 (fun v i => m.chain v i) l, s) := by
  cases l with
  | commit a => exact law_rows hH s ..
  | list l => rfl
  | step v => exact law_bodies hH s ..
end Looks
theorem law_send (m : Mine F.R) (k j chals t A y l) (s : τ) : lawWith (H₁ h g) (L.send m k j chals t A y l) s =
    .pure (sendV g m j chals t A y l fun i => padV g (k i) j l i, s) := by
  rw [Layers.send, lawWith_seq, law_pads g s (law_ask h g · s), PMF.pure_bind, lawWith_seq, law_bare g (fun _ _ => rfl), PMF.pure_bind, lawWith_seq,
    law_streams g (fun _ _ => rfl), PMF.pure_bind]; rfl
theorem law_sendD (m : Mine F.R) (k j chals t A y l) (s : τ) : lawWith (HD h g ω) (sendD L ν m k j chals t A y l) s =
    .pure (sendV g m j chals t A y l (padW g ω k j l), s) := by
  rw [sendD, lawWith_seq, law_padsD, PMF.pure_bind, lawWith_seq, law_up, law_bare g (fun _ _ => rfl), PMF.pure_bind, lawWith_seq, law_up,
    law_streams g (fun _ _ => rfl), PMF.pure_bind]; rfl
/-- The hash and the vault beside honest code. -/
def near : (x : Bytes ⊕ Two.Ask p) → Vault p → PMF (Two (fun _ => Out) Two.Ask.Reply x × Vault p)
  | .inl z, W => .pure (gH g z, W)
  | .inr z, W => if Stays z then Vault.answer key z W else .pure (blank z, W)
theorem law_beside {Q : Type} {Y : Q → Type} {H : (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → τ → PMF (Two (Two Y fun _ => Out) Table.Val x × τ)}
    (hH : ∀ z s, H (.inl (.inr z)) s = .pure (gH g z, s)) (x : Two.Code p α) (W : Vault p) (s : τ) :
    lawWith H (Frame.beside key x W) s = (lawWith (near key g) x W).map (·, s) := by
  induction x generalizing W with
  | ret a => exact (PMF.pure_map (·, s) (a, W)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b W)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show lawWith H (_ >>= fun r : _ × Vault p => Frame.beside key (k r.1) r.2) s = ((near key g z W).bind fun r => lawWith (near key g) (k r.1) r.2).map _
    rw [lawWith_seq, PMF.map_bind]
    rcases z with z | z
    · rw [lawWith_map, hashed, lawWith_call, hH, PMF.pure_map, PMF.pure_bind, near, PMF.pure_bind]; exact ih ..
    · simp only [near]
      split_ifs
      · rw [lawWith_sample, PMF.bind_map]; exact congrArg _ (funext fun r => ih ..)
      · rw [lawWith_pure, PMF.pure_bind, PMF.pure_bind]; exact ih ..
theorem law_last {Q : Type} {Y : Q → Type} {H : (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → τ → PMF (Two (Two Y fun _ => Out) Table.Val x × τ)}
    (hH : ∀ z s, H (.inl (.inr z)) s = .pure (gH g z, s)) (m B) (s : τ) :
    lawWith H (last key m B) s = (fixed (gH g) (accepts call 55 key.pub.pk m.1 m.2)).map fun a => (a ∧ B.key ≠ none ∧ m.1 ∉ B.signed, s) := by
  have e {γ : Type} (x : Prog Bytes (fun _ => Out) γ) : lawWith H (x.via hashed) s = (fixed (gH g) x).map (·, s) := by
    induction x with
    | ret a => exact (PMF.pure_map (·, s) a).symm
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
    | ask z k ih =>
      show lawWith H (hashed z >>= fun r => (k r).via hashed) s = _
      rw [hashed, lawWith_call_seq, hH, PMF.pure_bind]; exact ih _
  have a : (accepts hashed 55 key.pub.pk m.1 m.2 : F.Code Q Y Prop) = (accepts call 55 key.pub.pk m.1 m.2).via hashed := by
    simp only [via_accepts', via_call]
  rw [last, a, lawWith_seq, e, PMF.bind_map]; rfl

end MoulinTables.Two.Run.Keying
