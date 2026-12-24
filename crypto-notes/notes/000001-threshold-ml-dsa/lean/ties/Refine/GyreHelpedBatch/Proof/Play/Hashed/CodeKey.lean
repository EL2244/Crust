import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeCalls
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # The moves of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s₀ s' : Rec c} {B B' : Back c} {t t' : Trace c} {τ : Bool} {α : Type}

/-- Two programs that end at once, or after the same coin of key generation, with results that meet `R`. -/
def Twin {α β : Type} (R : α → β → Prop) (p : Host c α) (p' : Host c β) : Prop := (∃ a a', p = pure a ∧ p' = pure a' ∧ R a a') ∨
  ∃ y tag f f', p = f <$> ask (.coin (.inr y, tag)) ∧ p' = f' <$> ask (.coin (.inr y, tag)) ∧ ∀ r, R (f r) (f' r)
theorem Twin.map {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {p p'} (h : Twin (c := c) R p p') (f : α → γ) (g : β → δ)
    (i : ∀ a b, R a b → R' (f a) (g b)) : Twin R' (f <$> p) (g <$> p') := by
  rcases h with ⟨a, a', rfl, rfl, r⟩ | ⟨y, tag, u, u', rfl, rfl, r⟩
  · exact .inl ⟨_, _, rfl, rfl, i _ _ r⟩
  · exact .inr ⟨y, tag, f ∘ u, g ∘ u', rfl, rfl, fun v => i _ _ (r v)⟩
theorem both_ite {α β : Type} (R : α → β → Prop) {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a b a' b'} (e : P ↔ P') (h : R a a')
    (h' : R b b') : R (if P then a else b) (if P' then a' else b') := by
  by_cases p : P
  · rwa [if_pos p, if_pos (e.1 p)]
  · rwa [if_neg p, if_neg (mt e.2 p)]
/-- Logs with the same entries of key generation. -/
def SameKeyed (l l' : Log c.p) : Prop := ∀ a z, keyed z → ((a, z) ∈ l ↔ (a, z) ∈ l')
theorem SameKeyed.cons {l l' : Log c.p} (h : SameKeyed l l') (m : Log c.p) : SameKeyed (m ++ l) (m ++ l') := fun a z hz => by
  simp only [List.mem_append, h a z hz]
theorem twin_plan (r : Run c.p) (own) (j cv sent) (P : Plan 1 Fq α) (mv : Move c.p lock) (x) {l l' : Log c.p} (h : SameKeyed l l') :
    let mk : Marks c.p 1 := { echo := .keyEcho r, sealOf := some (.sealed r), coin := (fun V t => (.inr (r, V), t)), ownSend := own }
    Twin (fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ SameKeyed y.2.2 y'.2.2) (stepPlan mk j cv sent P mv x l) (stepPlan mk j cv sent P mv x l') := by
  intro mk
  unfold stepPlan
  dsimp only
  split
  · exact .inl ⟨_, _, rfl, rfl, rfl, rfl, h⟩
  split <;> first
    | exact .inl ⟨_, _, rfl, rfl, rfl, rfl, h⟩
    | exact .inl ⟨_, _, rfl, rfl, rfl, rfl, h.cons [_]⟩
    | exact .inr ⟨_, _, _, _, rfl, rfl, fun _ => ⟨rfl, rfl, h⟩⟩
    | exact .inl ⟨_, _, rfl, rfl, rfl, by simp only [mk, h _ (.keyEcho _ _) trivial, h _ (.sealed _ _ _) trivial], h⟩
/-- A move of key generation reads and changes the part of key generation alone. -/
theorem twin_answer {mv : Move c.p lock} (f : Keyed mv) (h : KeyPart s₀ s) :
    Twin (fun y y' => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧ y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧
      (y'.2.accepted = s.accepted ∨ ∃ i r rc, mv = .receive i r rc ∧ HEq y.1 true ∧ y'.2.accepted = s.accepted ++ [(i, r, rc)]))
      (answer H GyreHelped.expand slots ω mv s₀) (answer H GyreHelped.expand slots ω mv s) := by
  obtain ⟨⟨e1, e2, e3⟩, e4⟩ := id h
  have proc (mv : Move c.p lock) (n : ℕ) : Twin (fun y y' => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧ y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧
      y'.2.accepted = s.accepted) (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inr n) s₀)
      (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inr n) s) := by
    unfold procStep
    dsimp only
    rw [show s₀.keys[n]? = s.keys[n]? by rw [e1]]
    split
    swap; · exact .inl ⟨_, _, rfl, rfl, rfl, h, rfl, rfl, rfl⟩
    rename_i x _
    split
    · rename_i j _
      have fin (a a' : Rec c) (last : Option (List (List Fq))) {cv sent K}
          (g : KeyPart a a' ∧ a.batches = s₀.batches ∧ a'.takes = s.takes ∧ a'.accepted = s.accepted) :
          Twin (fun y y' => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧ y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧ y'.2.accepted = s.accepted)
            ((fun y => (last.getD y.1, { a with keys := a.keys.set n y.2.1, said := y.2.2 })) <$> stepPlan (α := KeyOut c.p lock slots)
              { echo := .keyEcho x.run, sealOf := some (.sealed x.run), coin := (fun V t => (.inr (x.run, V), t)), ownSend := fun _ v => v } j cv sent K mv x a.said)
            ((fun y => (last.getD y.1, { a' with keys := a'.keys.set n y.2.1, said := y.2.2 })) <$> stepPlan
              { echo := .keyEcho x.run, sealOf := some (.sealed x.run), coin := (fun V t => (.inr (x.run, V), t)), ownSend := fun _ v => v } j cv sent K mv x a'.said) :=
        (twin_plan _ _ _ _ _ _ _ _ g.1.said).map _ _ fun y y' ⟨r1, r2, r3⟩ =>
          ⟨by rw [r1], ⟨⟨by rw [g.1.same.1, r2], g.1.same.2.1, g.1.same.2.2⟩, r3⟩, g.2⟩
      refine fin _ _ _ ?_
      split
      · exact both_ite (fun a a' : Rec c => KeyPart a a' ∧ a.batches = s₀.batches ∧ a'.takes = s.takes ∧ a'.accepted = s.accepted) (by rw [e2])
          ⟨h, rfl, rfl, rfl⟩ ⟨⟨⟨e1, by rw [e2], e3⟩, e4⟩, rfl, rfl, rfl⟩
      · split_ifs
        · exact ⟨h, rfl, rfl, rfl⟩
        · exact ⟨⟨⟨e1, e2, e3⟩, SameKeyed.cons e4 _⟩, rfl, rfl, rfl⟩
      · exact ⟨h, rfl, rfl, rfl⟩
    · split
      · refine .inl ⟨_, _, rfl, rfl, ?_⟩
        split_ifs
        · exact ⟨rfl, ⟨⟨by rw [e1], e2, e3⟩, e4⟩, rfl, rfl, rfl⟩
        · exact ⟨rfl, h, rfl, rfl, rfl⟩
      · exact .inl ⟨_, _, rfl, rfl, rfl, h, rfl, rfl, rfl⟩
  have proc' {mv₀ : Move c.p lock} (mv : Move c.p lock) {n : PId} (hn : n.isRight = true) : Twin (fun y y' => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧
      y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧ (y'.2.accepted = s.accepted ∨ ∃ i r rc, mv₀ = .receive i r rc ∧ HEq y.1 true ∧
        y'.2.accepted = s.accepted ++ [(i, r, rc)])) (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s₀)
      (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s) := by
    obtain ⟨n, rfl⟩ := Sum.isRight_iff.1 hn
    simpa only [id_map] using (proc mv n).map id id fun _ _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, .inl r.2.2.2.2⟩
  obtain ⟨f1, f2⟩ := f
  cases mv with
  | coin x =>
    obtain ⟨y | y, tag⟩ := x
    · exact f2.elim
    · exact .inr ⟨y, tag, _, _, rfl, rfl, fun _ => ⟨rfl, h, rfl, rfl, .inl rfl⟩⟩
  | oracle x => exact f2.elim
  | keygen x r =>
    refine .inl ⟨_, _, rfl, rfl, ?_⟩
    apply both_ite (fun (y y' : Option ℕ × Rec c) => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧ y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧
      (y'.2.accepted = s.accepted ∨ ∃ i r' rc, Move.keygen x r = .receive i r' rc ∧ HEq y.1 true ∧ y'.2.accepted = s.accepted ++ [(i, r', rc)]))
    · simp only [State.keyProc, e1]
    · exact ⟨by rw [e1], ⟨⟨by rw [e1], e2, e3⟩, e4⟩, rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, h, rfl, rfl, .inl rfl⟩
  | receive i r rc =>
    refine .inl ⟨_, _, rfl, rfl, ?_⟩
    apply both_ite (fun (y y' : Bool × Rec c) => y.1 = y'.1 ∧ KeyPart y.2 y'.2 ∧ y.2.batches = s₀.batches ∧ y'.2.takes = s.takes ∧
      (y'.2.accepted = s.accepted ∨ ∃ i' r' rc', Move.receive i r rc = .receive i' r' rc' ∧ HEq y.1 true ∧
        y'.2.accepted = s.accepted ++ [(i', r', rc')]))
    · simp only [State.keyProc, e1, e3, e4 _ (.toHolder _ _ _) trivial]
    · exact ⟨rfl, ⟨⟨e1, e2, by rw [e3]⟩, e4⟩, rfl, rfl, .inr ⟨i, r, rc, rfl, .rfl, rfl⟩⟩
    · exact ⟨rfl, h, rfl, rfl, .inl rfl⟩
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact proc' _ f1
  | _ => exact f1.elim
theorem keyed_plain {mv : Move c.p lock} (f : Keyed mv) : isJoin mv = false ∧ third mv = false := by
  cases mv <;> first | exact ⟨rfl, rfl⟩ | exact f.1.elim
theorem asks_keyed {mv : Move c.p lock} (f : Keyed mv) (ω s) : AsksOnly (¬ NotKey ·) (answer H GyreHelped.expand slots ω mv s : Host c _) := by
  rcases twin_answer (ω := ω) (s₀ := s) (s := s) f ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => .rfl⟩ with ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> rw [e]
  · trivial
  · exact (asks_ask id).map _
/-- The new book after a move of key generation. -/
def afterKey (k : Notes c) : (mv : Move c.p lock) → mv.Reply → Notes c
  | .receive i r _, v => if v then { k with stored := (i, r) :: k.stored } else k
  | _, _ => k
theorem served_key {mv : {mv : Move c.p lock // Free mv}} {hq} (B : Back c) : served ω D.zero k (.inl ⟨.model mv, hq⟩) B =
    (fun y => ((y.1, afterKey k mv.1 y.1), y.2)) <$> back ω .none mv.1 B := by
  have e : shim D.zero (.inl ⟨.model mv, hq⟩) k = play mv.1 >>= fun v => pure (v, afterKey k mv.1 v) := by
    obtain ⟨mv, f⟩ := mv
    cases mv <;> first | exact f.elim | rfl | (show Prog.ask _ _ = Prog.ask _ _; congr 1; funext v; cases v <;> rfl)
  show serveT (serve ω .none) (shim D.zero _ k) B = _
  rw [e]; rfl
/-- What a move of key generation does to the model's side. -/
theorem back_key {mv : Move c.p lock} (f : Keyed mv) (S : Solid ω B) {v} (h : Go D.u τ (back ω .none mv B) t (v, B') t') :
    B'.C = B.C ∧ B.T.Le B'.T ∧ (∀ x, NotKey x → B'.T x = B.T x) ∧ Untouched B.s B'.s ∧ Extends B.s B'.s ∧ Solid ω B' ∧ B'.s.takes = B.s.takes ∧
      (B'.s.accepted = B.s.accepted ∧ afterKey k mv v = k ∨ ∃ i r rc, B'.s.accepted = B.s.accepted ++ [(i, r, rc)] ∧
        afterKey k mv v = { k with stored := (i, r) :: k.stored }) := by
  obtain ⟨e, g⟩ := (go_back (keyed_plain f).1 (keyed_plain f).2).1 h
  obtain ⟨le, un⟩ := cached_under g
  refine ⟨e, le, cached_keep (fun T₁ _ => ∀ x, NotKey x → T₁ x = B.T x) (fun x T₁ _ _ _ ok _ i _ z hz => by
    rw [update_of_ne (by rintro rfl; exact ok hz)]; exact i z hz) (asks_keyed f _ _) (fun _ _ => rfl) g,
    free_untouched (g := 0) f.1 (by rwa [answerAt_eq (keyed_plain f).2]), (S.back h).2, (S.back h).1, ?_⟩
  have : ∀ y, Under B'.T (answer H GyreHelped.expand slots (tableOf ω B.C) mv B.s) y → y.2.takes = B.s.takes ∧
      (y.2.accepted = B.s.accepted ∨ ∃ i r rc, mv = .receive i r rc ∧ HEq y.1 true ∧ y.2.accepted = B.s.accepted ++ [(i, r, rc)]) := fun y u => by
    rcases twin_answer (ω := tableOf ω B.C) (s₀ := B.s) (s := B.s) f ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => .rfl⟩ with
      ⟨_, _, e1, e2, r⟩ | ⟨_, _, _, _, -, e2, r⟩
    · cases e1.symm.trans e2; rw [e2] at u; cases under_pure.1 u; exact r.2.2.2
    · rw [e2] at u; obtain ⟨a, -, rfl⟩ := under_map.1 u; exact (r a).1 ▸ (r a).2.2.2
  obtain ⟨h1, h2 | ⟨i, r, rc, rfl, h2, h3⟩⟩ := this _ un
  · refine ⟨h1, .inl ⟨h2, ?_⟩⟩
    cases mv <;> try rfl
    simp only [answer, answerWith, under_pure] at un
    split_ifs at un <;> obtain ⟨rfl, e'⟩ := Prod.mk.inj un
    · rw [← e'] at h2; exact absurd (congrArg List.length h2) (by simp)
    · rfl
  · cases h2; exact ⟨h1, .inr ⟨i, r, rc, h3, rfl⟩⟩
theorem untouched_said (u : Untouched s s') {a z} (hz : ¬ keyed z) : (a, z) ∈ s'.said ↔ (a, z) ∈ s.said := by
  obtain ⟨l, e, hl⟩ := u.said
  rw [e, List.mem_append]; exact ⟨fun h => h.resolve_left fun m => hz (hl _ m), .inr⟩
/-- A move of key generation keeps both invariants. -/
theorem key_step {mv hq v} (M : Mirror D ω k t B) (h : Go D.u τ (step ω D.zero (.inl ⟨.model mv, hq⟩) (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) :
    Mirror D ω k' t' B' ∧ ∀ st s₀, Coded D ω k st B → KeyPart s₀ B'.s → Coded D ω k' { st with record := s₀ } B' := by
  have N := num_step M h nb
  obtain ⟨n1, n2, n3, n4, n5, sb⟩ := And.intro N.numbered (And.intro N.solid (And.intro N.noted (And.intro N.seen (And.intro N.counts N.stable))))
  have gr : Grows t t' := steady_grows.step _ _ _ _ _ _ _ h
  obtain ⟨t₁, t₂, -, g, -⟩ := go_step h
  rw [served_key, go_map] at g
  obtain ⟨⟨v₁, B₁⟩, g, e⟩ := g
  obtain ⟨rfl, rfl, rfl⟩ : v₁ = v ∧ afterKey k mv.1 v₁ = k' ∧ B₁ = B' := by cases e; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨eC, le, no, un, ex, -, tk, ac⟩ := back_key (k := k) (hq mv rfl) M.solid g
  have same : (afterKey k mv.1 v₁).procs = k.procs ∧ (afterKey k mv.1 v₁).echoes = k.echoes ∧ (afterKey k mv.1 v₁).labels = k.labels ∧
      (afterKey k mv.1 v₁).spoken = k.spoken ∧ (afterKey k mv.1 v₁).signers = k.signers ∧ (afterKey k mv.1 v₁).taken = k.taken ∧
      (afterKey k mv.1 v₁).helpers = k.helpers ∧ (afterKey k mv.1 v₁).nonces = k.nonces := by
    rcases ac with ⟨-, e⟩ | ⟨_, _, _, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := same
  refine ⟨⟨n1, n2, n3, n5, n4, fun ρ a b d e h => let ⟨r, x⟩ := M.cells ρ a b d e (eC ▸ h); ⟨r, x.mono sb⟩, fun C' lc => ?_⟩, fun st s₀ X kp => ?_⟩
  · have G := M.good C' (eC ▸ lc)
    refine ⟨n2.later lc, G.procs.frame G.reach ex (un.batches ▸ List.prefix_rfl) un.spent (fun _ _ _ => untouched_said un id) s1 s2 sb le
      (eC ▸ .refl _), G.labels.frame (fun _ _ => untouched_said un id) s3 s4 sb le (fun _ _ _ _ => no _ trivial) gr,
      ⟨fun i r z hz => (G.signers.ok i r z (s5 ▸ hz)).frame G.reach ex sb (fun _ _ _ _ e => un.nonces ▸ e) fun _ _ _ _ => by simp [un.rounds],
        fun i r => ?_, fun i r l lab m => let ⟨y, h1, h2⟩ := G.signers.taken i r l lab (s6 ▸ m); ⟨y, h1.mono sb, tk ▸ h2⟩,
        fun i lab nm m => s6 ▸ G.signers.takes i lab nm (tk ▸ m)⟩⟩
    rcases ac with ⟨e1, e2⟩ | ⟨i', r', rc', e1, e2⟩ <;> rw [e1, e2]
    · exact G.signers.stored i r
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, G.signers.stored i r, Prod.mk.injEq, List.not_mem_nil, or_false, exists_or]
      exact ⟨fun h => h.elim (fun e => .inr ⟨rc', e.1, e.2, rfl⟩) .inl, fun h => h.elim .inr fun ⟨_, e⟩ => .inl ⟨e.1, e.2.1⟩⟩
  · refine ⟨X.live, kp, ⟨X.counts.1.trans s7.symm, X.counts.2.trans s8.symm⟩, X.coins.frame sb le fun _ _ => no _ trivial, eC ▸ X.cells.frame sb,
      X.masks.frame sb fun _ _ _ _ => no _ trivial, X.pads.frame sb ⟨fun _ => no _ trivial, fun _ => no _ trivial, fun _ => no _ trivial, fun _ => no _ trivial⟩,
      ⟨(X.logs.frame sb tk un.rounds.1 (fun _ h => h) fun _ h => h).1, (X.logs.frame sb tk un.rounds.1 (fun _ h => h) fun _ h => h).2⟩, fun C' lc => ?_⟩
    exact (X.parties C' (eC ▸ lc)).frame (M.good C' (eC ▸ lc)) ex sb le none none (fun m _ => ⟨by rw [s1], rfl, fun _ => by rw [un.batches]⟩)
      (fun i r _ => ⟨by rw [s5], rfl⟩) nofun nofun
end Refine.GyreHelpedBatch.Play.Hashed
