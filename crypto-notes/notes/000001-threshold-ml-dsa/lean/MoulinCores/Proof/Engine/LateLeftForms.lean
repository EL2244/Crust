import MoulinCores.Proof.Engine.Plan
import Common.Tools.Prog

/-! # The left side, move by move, and the host with late noise and early streams -/
noncomputable section
namespace MoulinCores.Run.LateLeft
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α β : Type}

/-- Code that calls `H` and the oracles after the message, on all oracles. -/
def plain {Q : Type} {A : Q → Type} (c : With (R := F.rings) Bytes (fun _ => Out) α) : F.Code Q A α :=
  c.via fun | .inl z => hashed z | .inr z => look z
/-- The code of a step after the message. -/
def lateCode (key : Key) (x : MoulinCores.Call p) (marks : F.rings.Marks) (s : F.Home C C') :
    With (R := F.rings) Bytes (fun _ => Out) ((x.Reply × Option (Message F.rings)) × F.Home C C') :=
  if Late x ∧ s.desk.Admits N x then do
    let (r, Bk) ← (Book.step C N x s.desk.book).via fun
      | .inl z => call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr z => pure z.refuse
    let (W, sends) := s.desk.note (fun _ => default) marks Bk x r
    let s := { s with desk := W }
    match sends.bind fun m => (Bk.requests[m.2.attempt.1]?).map (m, ·) with
    | some ((j, l), req) => do
      let a := l.attempt; let σ := { W.setting req l with holds := s.slots req a l.kit, lead := s.lead j a }
      let m ← ownSend C C'.1 σ (s.points key j a (req.nonce a.2) l.kit) (s.noise a j) j l
      pure ((r, some ⟨l, m⟩), s)
    | none => pure ((r, none), s)
  else pure ((Call.refuse x, none), s)

theorem turn_late {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key : Key) (x marks) (s : F.Home C C') :
    turn N E key (.late x marks) s = plain (lateCode N key x marks s) := by
  simp only [turn, lateCode, plain]
  split_ifs
  · rw [via_bind, via_via]
    refine congrArg₂ _ (congrArg (Prog.via · _) (funext fun z => ?_)) (funext fun r => ?_)
    · rcases z with z | z
      · simp only [via_call]
      · rfl
    · generalize Option.bind _ _ = o
      rcases o with _ | ⟨⟨j, l⟩, req⟩
      · rfl
      · simp only [via_bind]; rfl
  · rfl

theorem serve_bind (c : F.Code (F.setting C C').Both (Both.Ans _) α) (k : α → F.Code (F.setting C C').Both (Both.Ans _) β) (f) :
    serveRuns X (c >>= k) f = serveRuns X c f >>= fun r => serveRuns X (k r.1) r.2 := serve_seq ..
theorem serve_pure' (a : α) (f) : serveRuns X (pure a) f = pure (a, f) := rfl
theorem serve_map' (g : α → β) (c : F.Code (F.setting C C').Both (Both.Ans _) α) (f) :
    serveRuns X (g <$> c) f = (fun r => (g r.1, r.2)) <$> serveRuns X c f := serve_map ..
theorem serve_sample' (l : PMF α) (f) : serveRuns X (sample l) f = (·, f) <$> sample l := serve_sample ..
theorem serve_plain (c : With (R := F.rings) Bytes (fun _ => Out) α) (f) : serveRuns X (plain c) f = (·, f) <$> plain c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [plain, via_bind, via_sample, serve_bind, serve_sample', _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih]
  | hc x k ih =>
    simp only [plain, via_bind, via_call, serve_bind, _root_.map_bind] at ih ⊢
    rcases x with x | x
    · simp only [hashed, serveRuns, serve_call, bind_map_left] at ih ⊢; simp only [ih]
    · simp only [look, serveRuns, serve_call, bind_map_left] at ih ⊢; simp only [ih]
theorem serve_user (u : (F.setting C C').User) (f) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inl u))) f = port (user X.profile u f) := by
  simp only [port, via_call, serveRuns, serve_call]
theorem serve_adversary (z : (F.setting C C').Adv) (f) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inr z))) f = port (adv X z f) := by
  simp only [port, via_call, serveRuns, serve_call]
theorem port_bind {Q : Type} {A : Q → Type} (c : Prog Q A α) (k : α → Prog Q A β) :
    port (F := F) (c >>= k) = port c >>= fun a => port (k a) := via_bind ..
theorem port_map {Q : Type} {A : Q → Type} (g : α → β) (c : Prog Q A α) : port (F := F) (g <$> c) = g <$> port c := via_map ..
theorem port_pure {Q : Type} {A : Q → Type} (a : α) : port (F := F) (pure a : Prog Q A α) = pure a := rfl

variable (key : Key) (s : F.Home C C') (f : (F.setting C C').Func)
theorem left_hash (z) : left N X key (.hash z) (s, f) =
    if s.desk.Answers z then (fun y => (some y, s, f)) <$> look (.hash z) else pure (none, s, f) := by
  simp only [Over.left, turnWith, turn]; split_ifs
  · rw [serve_map', Functor.map_map]; simp only [look, serveRuns, serve_call, Functor.map_map]
  · rfl
/-- The store after the key. -/
def stored (short : F.Position × Entry → p.Party → F.short.R) (l : List (F.Position × Entry)) : (F.setting C C').Store :=
  l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (F.short.alg (key.2.1 i.2))
    (F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (key.2.1 i.2)) (short i))) f.store
theorem serve_stores (short : F.Position × Entry → p.Party → F.short.R) (l : List (F.Position × Entry)) :
    serveRuns X (l.forM fun i => port ((F.runPorts C C').store i (F.short.alg (key.2.1 i.2))
      (F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (key.2.1 i.2)) (short i)))) f = pure ((), { f with store := stored key f short l }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serve_bind, ← List.forM_eq_forM]
    exact (congrArg (· >>= _) (serve_user X _ f)).trans (ih _)
theorem left_key (named short) : left N X key (.key named short) (s, f) = pure (if s.desk.book.keyed then (s.desk.book.key, s, f) else
    let k := if KeyTest key.2.1 then some key.pub else none
    (k, { s with toFront := { s.book { s.desk.book with key := k, keyed := True } with named } },
      if k.isSome then { f with store := stored key f short univ.toList } else f)) := by
  simp only [Over.left, turnWith, turn]; split_ifs with a b c c
  · rfl
  · rw [serve_bind, serve_stores]; rfl
  · simp at c
  · simp at c
  · rfl
theorem left_draw (j) : left N X key (.draw j) (s, f) = if s.desk.book.key = none then pure (none, s, f) else
    (fun r => (r.1, if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s, r.2)) <$>
      port (user X.profile (.draw j) f) := by
  simp only [Over.left, turnWith, turn]; split_ifs
  · rfl
  · rw [serve_map', Functor.map_map]; exact congrArg _ (serve_user X _ f)
theorem left_other (j x) : left N X key (.start j (.inr x)) (s, f) = pure (none, s, f) := by
  simp only [Over.left, turnWith, turn]
  rw [serve_map', Functor.map_map]; exact congrArg _ (serve_user X _ f)
theorem left_helper {j} {o : F.Order} (h : j ∉ p.signers o.crew) : left N X key (.start j (.inl o)) (s, f) =
    (fun r => (r.1, s, r.2)) <$> port (user X.profile (.start j (.inl o) 0) f) := by
  simp only [Over.left, turnWith, turn, if_neg h]
  rw [serve_map', Functor.map_map]; exact congrArg _ (serve_user X _ f)
/-- The noise of a batch, in the memory of a signer. -/
def withNoise (n : ℕ) (j : p.Party) (y : F.Index → Pair) : Name → p.Party → Vec 5 Fq :=
  fun a => if h : a.1 = n ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a
theorem left_signer {j} {o : F.Order} (h : j ∈ p.signers o.crew) : left N X key (.start j (.inl o)) (s, f) =
    (s.join N C j o).elim (pure (none, s, f)) fun s' => sample (each F.most fun a => if o.Has .attempts a then
        Draws.law p (s.share j (p.signers o.crew) ((s'.desk.book.requests[s.number o]?.getD (s.request o)).nonce a)) else pure 0) >>= fun y =>
      (fun r : Option (F.Dg × ℕ) × _ => (r.1, r.1.elim s fun _ => { s with toFront := s', noise := withNoise s (s.number o) j y }, r.2)) <$>
        port (user X.profile (.start j (.inl o) (fun a => image key.1.2 (y a))) f) := by
  simp only [Over.left, turnWith, turn, if_pos h]
  cases s.join N C j o with
  | none => rfl
  | some s' =>
    simp only [Option.elim, serve_bind, serve_sample', bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [← bind_pure_comp]
    refine congrArg₂ _ (serve_user X _ f) (funext fun r => ?_)
    rcases r with ⟨_ | b, f⟩ <;> rfl
theorem left_collect (j m) : left N X key (.collect j m) (s, f) =
    pure (match (s.runs j m).bind fun n => (s.desk.book.requests[n]?).map (n, ·), f.stand j m with
      | some (n, r), .passed o => if s.desk.book.status j n = .joined then
          (True, { s with toFront := s.pass j n r o.digest, results := update s.results j (update (s.results j) n (some o)) }, f)
        else (False, s, f)
      | _, _ => (False, s, f)) := by
  simp only [Over.left, turnWith, turn]
  rcases (s.runs j m).bind fun n => (s.desk.book.requests[n]?).map (n, ·) with _ | ⟨n, r⟩
  · rfl
  · dsimp only
    split_ifs with h
    · rw [serve_bind]
      refine (congrArg (fun c => _ <$> (c >>= _)) (serve_user X _ f)).trans ?_
      simp only [user]
      cases f.stand j m <;> simp only [if_pos h] <;> rfl
    · cases f.stand j m <;> simp only [if_neg h] <;> rfl
theorem left_fail (j m) : left N X key (.fail j m) (s, f) =
    pure ((), (s.runs j m).elim s fun n => { s with toFront := s.book (s.local' N C (.act n (.fail j))).2 }, f) := rfl
theorem left_late (x marks) : left N X key (.late x marks) (s, f) = (fun r => (r.1, r.2, f)) <$> plain (lateCode N key x marks s) := by
  simp only [Over.left, turnWith, turn_late, serve_plain, Functor.map_map]
/-- The state in which a call of the adversary is answered: an entry stands. -/
def ready : (F.setting C C').Adv → (F.setting C C').Func
  | .enter j m .. => { f with entry := put f.entry j m (some fun _ => ()) }
  | _ => f
theorem left_engine (z) : left N X key (.engine z) (s, f) = (fun r => (r.1, s, r.2)) <$> port (adv X z (ready f z)) := by
  simp only [Over.left, turnWith, turn]
  rw [serve_map', Functor.map_map]
  refine congrArg _ ?_
  cases z
  case enter j m e offset =>
    show serveRuns X (port (call (R := Both.Ans _) (Sum.inl (User.give j m fun _ => ())) >>= fun _ => call (R := Both.Ans _) (Sum.inr _))) f = _
    rw [port_bind, serve_bind, serve_user]
    exact serve_adversary X _ _
  all_goals exact serve_adversary X _ _

/-- The left side with late noise and early streams. -/
def midLeft : (x : F.Turn (F.setting C C').Adv) → Left F C C' → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C')
  | .start j (.inl o), (s, f) =>
    let go (s' : F.Front) : O F C C' (Option (F.Dg × ℕ) × Left F C C') :=
      (fun r : Option (F.Dg × ℕ) × _ => (r.1, r.1.elim s fun _ => { s with toFront := s' }, r.2)) <$>
        port (user X.profile (.start j (.inl o) 0) f)
    if j ∈ p.signers o.crew then (s.join N C j o).elim (pure (none, s, f)) go else go s.toFront
  | .engine (.enter j m e offset), (s, f) =>
    if h : ∃ y, Next f j m y then do
      let y ← sample (noiseOf s j h.choose.2.2)
      let f := f.note h.choose.1 { h.choose.2.1 with priv := update h.choose.2.1.priv j (some fun a => image key.1.2 (y a)) }
      (fun r => (r.1, { s with noise := withNoise s (s.number h.choose.2.2) j y }, r.2)) <$>
        port (adversary X.matching (.enter j m e offset) { f with entry := put f.entry j m (some fun _ => ()) })
    else left N X key (.engine (.enter j m e offset)) (s, f)
  | x, s => left N X key x s
abbrev hostM := host (midLeft N X key) (·.1.desk.book)
end LateLeft
variable [Draws]
open LateLeft Over Classical

/-- The noise is drawn late. -/
def StepNoise : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : SeedEngine.Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (key : Common.KeyOnly.Key) (t), Given X → Under (hostL N X key) (({}, first t), fun _ => none) (hostM N X key) (({}, first t), fun _ => none)
/-- The streams are drawn late. -/
def StepStreams : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : SeedEngine.Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.RunPlayer C C' (Common.Bytes × Common.Sig)) (key : Common.KeyOnly.Key), Given X →
  (Common.mean (Common.unif _) fun t => chance P key (hostM N X key) (({}, first t), fun _ => none)) ≤
    chance P key (hostLL N X key) (({}, first fun _ => (default, 0)), fun _ => none)
theorem stepLeft_of (a : StepNoise) (b : StepStreams) : StepLeft := fun p F C C' X N P key g =>
  (Common.mean_mono _ fun t _ => a p F C C' X N key t g Prop _ Common.ind Common.ind_le_one).trans (b p F C C' X N P key g)

end MoulinCores.Run
