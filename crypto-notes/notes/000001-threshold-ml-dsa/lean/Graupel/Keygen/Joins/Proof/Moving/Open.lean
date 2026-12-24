import Graupel.Keygen.Joins.Proof.Moving.Eager
/-! # Resharing under one ML-KEM key: the game held, on the oracles of resharing -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Sender Exchanged Drawn Kept offering joint hosting under_answer under_last relabeled)
open MoulinUnaided.KeyChain (publicSide)
open AfterKeygen (Rings)
open IdealKeygen (fill)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {C : Finset (Seat L)} {R : ℕ}
  {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)}
  {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key} {F : Prims E L kem.CT} {c : Count}
  {win : Win E L (shown C J party G) α} {out : α → α}
abbrev Weighing := Digest × ByParty Digest
abbrev weights : (z : Weighing) → PMF (Fin 40 → Vec 180 (Fin 256)) := fun z => Oracles.dist (.inr z)
variable (J kem σ) in
abbrev Handler := (y : Channels.Public (capsule kem) σ (Sender J (capsule kem) ⊕ Pairing kem.CT)) → Links.Joins.OneKey.Kept J (Pairing kem.CT) (capsule kem) σ →
  Prog Oracle Oracle.Ans (Exchanged (capsule kem) σ _ y × Links.Joins.OneKey.Kept J (Pairing kem.CT) (capsule kem) σ)
variable (party G F) in
/-- The answers of holding. -/
structure Serves (h : Handler kem J σ) : Prop where
  (keys : ∀ t, h .keys t = pure (fun j => (t.1.1 j).1, t)) (send : ∀ a t, h (.send a) t = pure ((t.1.2 a).1, t))
  (pair : ∀ j x p t, h (.half j x (.inr p)) t = pure (half F (kem.decaps (t.1.1 j).2 x) p, t))
  (sender : ∀ j x z t, h (.half j x (.inl z)) t = (fun r => (r.1, t.1, r.2)) <$>
    publicSide (joint party G fun k y => half F k y.1) t.1 (.half j x (.inl z)) t.2)
variable (C party G F c win out) in
abbrev under (h : Handler kem J σ) := (offering (opener C J party G F c win out)).under h
  ((drawAll (κ := capsule kem) (σ := σ)).support_nonempty.some, fun _ => none)
variable {h : Handler kem J σ} (w : Drawn (capsule kem) σ)
/-- The calls of the later game, on fixed keys. -/
def fixes : (y : (Oracle ⊕ Channels.Public (capsule kem) σ (Pairing kem.CT)) ⊕ Weighing) → Prog Oracles Oracles.Ans
    (Two (Two Oracle.Ans (Exchanged (capsule kem) σ (Pairing kem.CT))) (fun _ => Fin 40 → Vec 180 (Fin 256)) y)
  | .inl (.inl z) => call (Sum.inl z)
  | .inl (.inr y) => pure (Links.Joins.OneKey.opens (fun k y => half F k y.1) w y)
  | .inr z => call (Sum.inr z)
omit [AddCommGroup Key] in
theorem route_fixes {γ : Type} (p : Prog Oracles Oracles.Ans γ) {route} (e : ∀ z, (route z).via (fixes (F := F) w) = call z) :
    (p.via route).via (fixes (F := F) w) = p := by rw [via_via, funext e, via_self]
variable (c win out h) in
def seen (t : Weighing → Option (Fin 40 → Vec 180 (Fin 256))) (s : Waiting C J party G F × Org kem J σ) :
    (under C party G F c win out h).S := ((s.1, t), w, s.2)
omit [AddCommGroup Key] in
theorem nest {Q Q₁ Q₂ Q₃ Q₄ τ τ' γ S : Type} {RQ : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type}
    {hw : (y : Q) → τ → Prog Q₁ R₁ (RQ y × τ)} {up : (y : Q₁) → Prog Q₂ R₂ (R₁ y)} {hh : (y : Q₂) → τ' → Prog Q₃ R₃ (R₂ y × τ')}
    {fx : (y : Q) → Prog Q₄ R₄ (RQ y)} {k : (y : Q₄) → τ → Prog Q₃ R₃ (R₄ y × τ)} {s : τ'}
    (e : ∀ y t, ((hw y t).via up).serve hh s = (·, s) <$> (fx y).serve k t) (t : τ) :
    (∀ p : Prog Q RQ (γ × S), (fun r => (r.1.1, r.1.2, r.2)) <$> (((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve hw t).via up).serve hh s =
      (fun r => (r.1.1, (r.1.2, r.2), s)) <$> (p.via fx).serve k t) ∧
    ∀ p : Prog Q RQ γ, Prod.fst <$> ((Prod.fst <$> p.serve hw t).via up).serve hh s = Prod.fst <$> (p.via fx).serve k t := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> rw [via_map, serve_map, fixing e, Functor.map_map, Functor.map_map]
variable (C J party G F) in
abbrev Open := Prog ((Oracle ⊕ Channels.Public (capsule kem) σ (Pairing kem.CT)) ⊕ Weighing)
  (Two (Two Oracle.Ans (Exchanged (capsule kem) σ (Pairing kem.CT))) fun _ => Fin 40 → Vec 180 (Fin 256))
omit [AddCommGroup Key] in
theorem ready_fixes {γ : Type} (u : Waiting C J party G F) (f : Plate C J party G F → Open γ) (f' : Plate C J party G F → Prog Oracles Oracles.Ans γ)
    (e : ∀ b, (f b).via (fixes (F := F) w) = f' b) : ((u.elim (fun l => sample (keys L (shown C J party G)) >>= fun k =>
      call (Sum.inl (Sum.inr .keys)) >>= fun ek : Fin σ.U → kem.EK => pure (l.foldr (mover C J party G F c win out).store
        (Board.first (kem := shown C J party G) F C (placed ek k)))) pure : Open _) >>= f).via (fixes (F := F) w) = settle c win out w u >>= f' := by
  rw [via_bind, funext e]
  cases u <;> rfl
omit [AddCommGroup Key] in
theorem halves_fixes (j : Fin σ.U) (v : Number → Option (kem.CT × Pairing kem.CT × Key)) : (each 256 fun k => ((v k).elim (pure 0) fun y =>
    call (Sum.inl (Sum.inr (Channels.Public.half j y.1 y.2.1))) : Open Key)).via (fixes (F := F) w) =
      pure fun k => (v k).elim 0 fun y => half F (kem.decaps (w.1 j).2 y.1) y.2.1 := by
  refine (via_each ..).trans (Eq.trans (congrArg (each 256) (funext fun k => ?_)) (each_pure _))
  cases v k <;> rfl
omit [AddCommGroup Key] in
theorem weighs {Q Q' τ : Type} {RQ : Q → Type} {R' : Q' → Type} {up : (y : Q) → Prog Q' R' (RQ y)} {hh : (y : Q') → τ → Prog Oracle Oracle.Ans (R' y × τ)}
    (s : τ) (t : Weighing → Option (Fin 40 → Vec 180 (Fin 256))) (z) : ((Suite.lookup t z).via up).serve hh s =
      (·, s) <$> (call (Sum.inr z) : Prog Oracles Oracles.Ans _).serve (keeps weights) t := by
  simp only [Suite.lookup, serve_call, keeps]
  cases t z
  · dsimp only; rw [via_map, via_sample, serve_map, serve_sample, Functor.map_map, Functor.map_map]; congr!
  · rfl
omit [AddCommGroup Key] in
theorem hit (y t) : (call (Sum.inr y) : Prog _ (Two Oracle.Ans (Exchanged (capsule kem) σ (Sender J (capsule kem) ⊕ Pairing kem.CT))) _).serve
    (Links.Joins.OneKey.hosting h) t = h y t := serve_call ..
theorem answer_open (hs : Serves party G F h) (x s t) : (under C party G F c win out h).answer x (seen c win out h w t s) =
    (fun r => (r.1.1, seen c win out h w r.2 r.1.2)) <$> (lazy' c win out w x s).serve (keeps weights) t := by
  obtain ⟨u, o⟩ := s
  refine (under_answer _ x _).trans ?_
  rcases x with x | y
  swap
  · rcases y with _ | _ | ⟨j, x, z⟩
    · exact congrArg _ ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.keys _))))
    · exact congrArg _ ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.send ..))))
    have (p : Prog Oracle Oracle.Ans _) (q : Prog Oracles Oracles.Ans _) (e : q.serve (keeps weights) t = (·, t) <$> p) :
        (fun r => (r.1, seen c win out h w t (u, r.2))) <$> p = (fun r => (r.1.1, seen c win out h w r.2 r.1.2)) <$>
          ((fun r : Key × Org kem J σ => (r.1, u, r.2)) <$> q).serve (keeps weights) t := by
      rw [serve_map, e, Functor.map_map, Functor.map_map]
    refine Eq.trans ?_ (this (publicSide (joint party G fun k y => half F k y.1) w (.half j x (.inl z)) o) _ ?_)
    · exact (congrArg _ ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.sender ..))))).trans ((Functor.map_map ..).trans (Functor.map_map ..))
    · simp only [side, publicSide, byOrigin]
      cases slotOf (κ := capsule kem) (fun a => (w.2 a).1) j x none
      · rfl
      · simp only [Option.elim]; unfold Suite.lookup; split <;> rfl
  show _ <$> Prog.serve _ (Prog.via _ (_ <$> Prog.serve _ _ t)) (w, o) = _
  refine ((nest (fx := fixes (F := F) w) (k := keeps weights) ?_ t).1 _).trans ?_
  · rintro ((z | _ | _ | _) | z) t
    · rfl
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.keys _))))
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.send ..))))
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.pair ..))))
    · exact weighs _ t z
  have last {γ : Type} {p : Prog Oracles Oracles.Ans (γ × Waiting C J party G F)} {q} (e : q = (fun r => (r.1, r.2, o)) <$> p) :
      (fun r => ((r.1.1, (r.1.2, r.2), w, o) : γ × (under C party G F c win out h).S)) <$> p.serve (keeps weights) t =
        (fun r => (r.1.1, seen c win out h w r.2 r.1.2)) <$> q.serve (keeps weights) t := by
    rw [e, serve_map, Functor.map_map]; rfl
  refine last ?_
  rcases x with ⟨m, r, x⟩ | z | x
  · refine Eq.symm ((congrArg _ (ready_fixes w u _ (fun b => Prod.map id .inr <$> (mover C J party G F c win out).answer (.inl (m, r, x))
      (relinked w b m r x)) fun b => ?_)).trans ?_)
    · unfold relinked
      split_ifs with h
      · refine (via_bind ..).trans ?_
        refine (congrArg (· >>= _) ((via_map ..).trans (congrArg _ (halves_fixes w ..)))).trans ?_
        refine (via_map ..).trans (congrArg _ (route_fixes w _ ?_))
        rintro (_ | _) <;> rfl
      · refine (via_map ..).trans (congrArg _ (route_fixes w _ ?_))
        rintro (_ | _) <;> rfl
    · refine (_root_.map_bind ..).trans (bind_congr fun b => (Functor.map_map ..).trans (Eq.symm ?_))
      exact Functor.map_map ..
  · rfl
  · refine Eq.symm ((congrArg _ ((congrArg (Prog.via _) (bind_pure_comp ..).symm).trans (ready_fixes w u _ _ fun b => rfl))).trans ?_)
    exact (_root_.map_bind ..).trans rfl
theorem last_open (hs : Serves party G F h) (a s t) : (under C party G F c win out h).last a (seen c win out h w t s) =
    Prod.fst <$> (settle c win out w s.1 >>= (mover C J party G F c win out).last a).serve (keeps weights) t := by
  refine (under_last _ a _).trans ?_
  show _ <$> Prog.serve _ (Prog.via _ (_ <$> Prog.serve _ _ t)) (w, s.2) = _
  refine ((nest (S := Unit) (fx := fixes (F := F) w) (k := keeps weights) ?_ t).2 _).trans
    (congrArg (fun p => Prod.fst <$> Prog.serve (keeps weights) p t) (ready_fixes w s.1 _ _ fun _ => ?_))
  · rintro ((z | _ | _ | _) | z) t
    · rfl
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.keys _))))
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.send ..))))
    · exact (congrArg (Prog.serve _ · _) (via_map ..)).trans ((serve_map ..).trans (congrArg _ ((hit ..).trans (hs.pair ..))))
    · exact weighs _ t z
  · refine route_fixes w _ ?_
    rintro (_ | _) <;> rfl
variable (σ) in
abbrev firsts := (drawAll (κ := capsule kem) (σ := σ)).map fun w => (((opener C J party G F c win out).init, w, fun _ => none) :
  (under C party G F c win out h).S)
theorem play_open (hs : Serves party G F h) (B : Ideal.Adversary ((under C party G F c win out h).drawn (firsts σ)))
    (B' : Ideal.Adversary (held C J party G F c win out))
    (e : ∀ K t u, ((B t).via (undrawn _ _ (seen c win out h w (fun _ => none) (.inl [], fun _ => none)))).serve
      (Ideal.answer (L.t 0) (L.n 0) (bad C 0) _ call K) u = (B' t).serve (fun
        | .later x, u => Ideal.answer (L.t 0) (L.n 0) (bad C 0) (under C party G F c win out h) call K (.later x) u
        | .oracle x, u => Ideal.answer (L.t 0) (L.n 0) (bad C 0) (under C party G F c win out h) call K (.oracle x) u
        | .choose x, u => Ideal.answer (L.t 0) (L.n 0) (bad C 0) (under C party G F c win out h) call K (.choose x) u
        | .name x, u => Ideal.answer (L.t 0) (L.n 0) (bad C 0) (under C party G F c win out h) call K (.name x) u
        | .store x, u => Ideal.answer (L.t 0) (L.n 0) (bad C 0) (under C party G F c win out h) call K (.store x) u) u) :
    Ideal.play (L.t 0) (L.n 0) (bad C 0) (Later.from _ (seen c win out h w (fun _ => none) (.inl [], fun _ => none))) call seeds (B.undrawn _) =
      (fun r => (r.1.1, r.1.2.1, seen c win out h w r.2 r.1.2.2)) <$> (lazyRun w B').serve (keeps weights) fun _ => none := by
  have keys : ((IdealKeygen.tiedKeys seeds).via routing.up).serve (keeps weights) (fun _ => none) =
      (·, fun _ => none) <$> (IdealKeygen.tiedKeys seeds).via call := by
    rw [serve_via, ← serve_still]
    exact congrArg (Prog.serve · _ _) (funext₂ fun z t => serve_call ..)
  simp only [Ideal.play, lazyRun, played, serve_seq, keys, bind_map_left, _root_.map_bind, serve_sample]
  refine bind_congr fun κ => bind_congr fun K => (e K ..).trans ?_
  rw [serve_serve_pair, Functor.map_map]
  refine Eq.symm (serve_abs (fun u : (Ideal.Stage J.late.Hist × _) × _ => (u.1.1, seen c win out h w u.2 u.1.2)) ?_ (B' _)
    ((.choosing κ, .inl [], fun _ => none), fun _ => none))
  rintro x ⟨⟨s, g⟩, t⟩
  cases x with
  | later x =>
    refine Eq.trans ?_ (congrArg ((fun r => (r.1, s, r.2)) <$> ·) (answer_open w hs x g t)).symm
    refine (Functor.map_map ..).trans ((congrArg _ (serve_map ..)).trans ((Functor.map_map ..).trans (Eq.symm ?_)))
    exact Functor.map_map ..
  | oracle z => rfl
  | choose c => cases s <;> rfl
  | name d => cases s <;> rfl
  | store i =>
    cases s
    iterate 2 rfl
    rename_i κ' d U
    by_cases m : i ∈ Whole.honest (L.n 0) (bad C 0) ∧ i ∉ U
    · simp only [host, Ideal.answer, if_pos m]; rfl
    · simp only [host, Ideal.answer, if_neg m]; rfl
end Graupel.Reshare.Joins.Moving
