import Block.Active.Free.Proof.PathSteps
import Block.Active.Free.Proof.PathRuns
/-! # The path of the relay behind the reduction -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought.Freed
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.all false
variable [Params]
open Block.Joined (setup_ok rules_ok mem_bad box)
open MoulinBlock.Active.Free (Barred cited taking taken)
open MoulinBlock.EngineWire.Counted (Sound len starting start_len starts_len tail_len tailOk session_tail later calm sound_init)
open MoulinBlock.EngineWire.Played (crowd session)
open MoulinUnaided.Active.Keyed (any)
open MoulinUnaided.Active.Keyed renaming Fine → Good
open MoulinUnaided.EngineWire.Apart.Witness (walk_leaves)
attribute [local irreducible] layout handed MoulinBlock.Engine.crs MoulinBlock.EngineWire.matrix Common.each MoulinBlock.EngineWire.Played.session
variable {T : Tools G₃} {σ : Streams T} {α β : Type}

def begins (e : Option ℕ) (j : Fin 3) (t : Job trio {2} 256) (z : ℕ × ℕ) (u : ℕ) : Moves T (Option (Option Bool) × ℕ × ℕ) :=
  .ask (.ideal e (.inl (.engine (.inl (.start j t))))) fun r => .ret (r, u, if r = some (some true) then z.2 + 1 else z.2)
def starts (e : Option ℕ) (j : Fin 3) (t : Job trio {2} 256) (z : ℕ × ℕ) : Option ℕ → Moves T (Option (Option Bool) × ℕ × ℕ)
  | none => begins e j t z z.1
  | some old => if z.1 < caps.blocks then .ask (.step (trio.card j) (2 ^ 80 + z.1) (.inl (.other (.coin z.2 old)))) fun r =>
      if ∃ y ∈ r, y.2 ≠ [] then begins e j t z (z.1 + 1) else pure (some (some false), z.1 + 1, z.2)
    else pure (some (some false), z)
/-- `taking` on the moves of a relay. -/
def takes : (y : Step T) → ℕ × ℕ → Moves T (y.Reply × ℕ × ℕ)
  | .step i k x, z => if Barred (Q := caps) (L := limits) (n := 4) k x then pure (none, z) else .ask (.step i k x) fun r => .ret (r, z)
  | .ideal e (.inl (.engine (.inl (.start j t)))), z => starts e j t z (cited j t)
  | .ideal e (.inl (.engine (.inl (.reply c r h x t)))), z => if c < z.2 then
      .ask (.ideal e (.inl (.engine (.inl (.reply c r h x t))))) fun y => .ret (y, z) else pure (some (some none), z)
  | .ideal e (.inl (.engine (.inl (.pass c v t)))), z => .ask (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t))))) fun y => .ret (y, z)
  | y, z => .ask y fun r => .ret (r, z)
section
variable {K₀ X : Type} {κ : Capsule K₀} {ς : Slots}
theorem via_ite {Q Q' γ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q) → Prog Q' R' (R x)} {c : Prop} {i i' : Decidable c} {p q : Prog Q R γ} {p' q'}
    (h : p' = p.via g) (h' : q' = q.via g) : @ite _ c i p' q' = (@ite _ c i' p q).via g := by
  by_cases x : c
  · rw [if_pos x, if_pos x, h]
  · rw [if_neg x, if_neg x, h']
theorem takes_eq (y : Step T) (z) : taking (κ := κ) (σ := ς) (X := X) (.inl y) z = (takes y z).via fun y => .ask (.inl y) .ret := by
  rcases y with _ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | ⟨c, r, h, x, t⟩ | ⟨c, v, t⟩ | _ | _) | _) | _) | _⟩
  · rfl
  · exact via_ite rfl rfl
  iterate 5 rfl
  · show _ = Prog.via _ (starts e j t z (cited j t))
    simp only [taking]
    generalize cited j t = o
    cases o
    · rfl
    · exact via_ite (congrArg (Prog.ask _) (funext fun r => via_ite rfl rfl)) rfl
  · rfl
  · exact via_ite rfl rfl
  all_goals rfl
theorem taken_handing (a b : Fin ς.n) (p : Moves T α) :
    taken (handing (κ := κ) (X := X) a b p) = handing a b (Prod.fst <$> p.serve takes (0, 0)) := by
  funext x
  refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
    congrArg (Prog.ask _) (funext fun _ => ?_))))
  show Prod.fst <$> (p.via _).serve taking (0, 0) = _
  rw [via_map, serve_via, via_serve]
  exact congrArg (fun h => Prod.fst <$> p.serve h (0, 0)) (funext₂ fun y z => (serve_call ..).trans (takes_eq y z))
end
/-- The moves that pass unchanged while `r` runs have started. -/
def idle (r : ℕ) : Step T → Prop
  | .step _ k x => ¬ Barred (Q := caps) (L := limits) (n := 4) k x
  | .ideal _ (.inl (.engine (.inl (.start ..)))) => False
  | .ideal _ (.inl (.engine (.inl (.reply c ..)))) => c < r
  | .ideal _ (.inl (.engine (.inl (.pass c v _)))) => v.1 = c
  | _ => True
theorem quiet {p : Moves T α} {P} {z : ℕ × ℕ} (h : Good (idle z.2) any P p) : p.serve takes z = (·, z) <$> p := by
  induction p with
  | ret => rfl
  | draw d _ ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask y k ih =>
    have e : takes y z = .ask y fun r => .ret (r, z) := by
      have o := h.1
      rcases y with _ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | ⟨c, r, h, x, t⟩ | ⟨c, ⟨v, u⟩, t⟩ | _ | _) | _) | _) | _⟩
      any_goals rfl
      · rw [takes, if_neg o]
      · exact o.elim
      · rw [takes, if_pos (show c < z.2 from o)]
      · obtain rfl : v = c := o
        rfl
    show (takes y z).bind _ = _
    rw [e]
    exact congrArg (Prog.ask y) (funext fun r => ih r (h.2 r trivial))
/-- A relay behind the reduction. -/
def Thru (σ : Streams T) (p : Moves T α) (c : Cfg T) (z : ℕ × ℕ) (P : α → ℕ × ℕ → Cfg T → Prop) : Prop := Can σ (p.serve takes z) c fun r c' => P r.1 r.2 c'
variable {c : Cfg T} {z : ℕ × ℕ}
theorem Thru.then {p : Moves T α} {k : α → Moves T β} {P P'} (h : Thru σ p c z P) (i : ∀ a z c, P a z c → Thru σ (k a) c z P') : Thru σ (p >>= k) c z P' := by
  rw [Thru, serve_seq]; exact Can.then h fun r c q => i _ _ _ q
theorem Thru.of {p : Moves T α} {P Q} (h : Good (idle z.2) any Q p) (m : Can σ p c P) : Thru σ p c z fun a z' c => z' = z ∧ P a c := by
  rw [Thru, quiet h]; exact m.then fun a c q => .pure ⟨rfl, q⟩
theorem Thru.mono {p : Moves T α} {P P' : α → _ → _ → Prop} (h : Thru σ p c z P) (i : ∀ a z c, P a z c → P' a z c) : Thru σ p c z P' :=
  Can.mono h fun _ _ q => i _ _ _ q
theorem Thru.net {p : Net T α} {k : α → Net T β} {P : α → _ → _ → Prop} {P'} (h : Thru σ p.run c z fun r z c => ∃ a, r = some a ∧ P a z c)
    (i : ∀ a z c, P a z c → Thru σ (k a).run c z P') : Thru σ (p >>= k).run c z P' :=
  Thru.then (p := p.run) h fun _ _ _ ⟨a, e, q⟩ => by subst e; exact i a _ _ q
theorem Thru.lift {p : Moves T α} {P} (h : Thru σ p c z P) : Thru σ (OptionT.lift p : Net T α).run c z fun r z c => ∃ a, r = some a ∧ P a z c :=
  Thru.then h fun a _ _ q => Can.pure ⟨a, rfl, q⟩
theorem Thru.split {γ : Type} {p₀ : MoulinBlock.EngineWire.Played.Player (face caps trio {2} 256) T.engine β} {p : MoulinBlock.EngineWire.Played.Player _ _ α} {q}
    (e : p₀ = p >>= q) {k : β → Net T γ} {P P'} (h : Thru σ (p.via inEngine) c z P)
    (i : ∀ a z c, P a z c → Thru σ (OptionT.lift ((q a).via inEngine) >>= k).run c z P') : Thru σ (OptionT.lift (p₀.via inEngine) >>= k).run c z P' := by
  rw [e, via_bind]
  show Thru σ (((_ >>= _) >>= _) >>= _) _ _ _
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  exact h.then fun a z c m => by rw [← LawfulMonad.bind_assoc]; exact i a z c m

/-! ## Moves outside the engine -/
def soft : Step T → Prop
  | .step _ k x => k ≤ 4 ∧ Still x ∧ ∀ y a t p, x ≠ .inr (y, .passed a t p)
  | .ideal _ (.inl (.engine _)) => False
  | _ => True
theorem soft_idle (r) (y : Step T) (h : soft y) : idle r y := by
  rcases y with _ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | _ | _) | _⟩ <;> first | trivial | exact h.elim | skip
  have : ¬ 2 ^ 80 ≤ k := by have := h.1; omega
  rcases x with (_ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> first | exact this | exact h.2.1.elim
def Soft (p : Net T β) : Prop := Good soft any (fun _ => True) p.run
theorem Soft.bind {γ : Type} {p : Net T β} {f : β → Net T γ} (hp : Soft p) (hf : ∀ x, Soft (f x)) : Soft (p >>= f) :=
  MoulinUnaided.Active.Keyed.Fine.bind hp fun | some x, _ => hf x | none, _ => trivial
theorem Soft.need {γ : Type} {x : Option β} {f : β → Net T γ} (hf : ∀ x, Soft (f x)) : Soft (need x >>= f) := by cases x; exacts [trivial, hf _]
def mild : T.suite.Proof → Prop | .passed .. => False | _ => True
theorem soft_go (i) {n x} {e : T.suite.Proof} (h : mild e := by trivial) (hn : n ≤ 4 := by decide) (q : Still (T := T) (x.map id (·, e)) := by trivial) :
    Soft (go i n x e) := by
  refine MoulinUnaided.Active.Keyed.Fine.map ⟨⟨hn, q, fun y a t p u => ?_⟩, fun _ _ => trivial⟩
  rcases x with _ | _ <;> cases u
  exact h
theorem soft_round {x} {e : ℕ → T.suite.Proof} (h : ∀ i, mild (e i)) (u) (q : ∀ e, Still (T := T) (x.map id (·, e)) := by exact fun _ => trivial) :
    Soft (Played.round 0 x e u) := (soft_go _ (h 0) (by decide) (q _)).bind fun _ => (soft_go _ (h 1) (by decide) (q _)).bind fun _ => .need fun _ => .need fun _ => trivial
theorem soft_vow {γ : Type} (x v u) {f : _ → Net T γ} (hf : ∀ y, (∀ i, mild (y.1 i)) → Soft (f y)) : Soft (vow 0 x v u >>= f) := by
  have gv {δ ε : Type} {p : Net T δ} {f : δ → Net T ε} {P : ε → Prop} (hp : Soft p) (hf : ∀ x, Good soft any (fun r => ∀ x ∈ r, P x) (f x).run) :
      Good soft any (fun r => ∀ x ∈ r, P x) (p >>= f).run := MoulinUnaided.Active.Keyed.Fine.bind hp fun | some x, _ => hf x | none, _ => nofun
  have nd {δ : Type} (x : Option δ) : Soft (T := T) (need x) := trivial
  have : Good soft any (fun r => ∀ x ∈ r, ∀ i, mild (x.1 i)) (vow (T := T) 0 x v u).run :=
    gv (soft_go _) fun _ => gv (soft_go _) fun _ => gv (nd _) fun _ => gv (nd _) fun _ =>
      gv (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ => gv (soft_go _) fun _ => gv (soft_go _) fun _ =>
        gv (nd _) fun _ => gv (nd _) fun _ => by rintro _ ⟨⟩ _; trivial
  exact MoulinUnaided.Active.Keyed.Fine.bind this fun | some x, h => hf x (h x rfl) | none, _ => trivial
theorem soft_ora (y) : Soft (OptionT.lift (oracle (T := T) y)) := ⟨trivial, fun _ _ => trivial⟩
theorem soft_keygen (sid me) : Soft (keygen (T := T) sid me) :=
  Soft.bind (soft_round (fun _ => by trivial) _) fun _ => Soft.bind (soft_round (fun _ => by trivial) _) fun _ => soft_vow _ _ _ fun _ h =>
    (soft_ora _).bind fun _ => (soft_ora _).bind fun _ => (soft_round h _).bind fun _ => soft_vow _ _ _ fun _ h => .need fun _ => .need fun _ =>
      Soft.bind (Soft.bind (soft_go _ (h 0)) fun _ => Soft.bind (soft_go _ (h 1)) fun _ => trivial) fun _ => trivial
theorem soft_oracles {γ : Type} (p : Prog Oracle Oracle.Answer γ) : Good soft any (fun _ => True) (p.via (oracle (T := T))) :=
  MoulinUnaided.Active.Keyed.Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩)
    (MoulinUnaided.Active.Keyed.Fine.all (fun _ => trivial) p)
theorem soft_summed {n x v w} (hn : n ≤ 4 := by decide) (q : Still (T := T) (x.map id (·, .none)) := by trivial) : Soft (summed (T := T) n x v w) :=
  (soft_go _ (e := .none) trivial hn q).bind fun _ => .need fun _ => trivial
theorem soft_sign (key old k me sh sq msg) : Soft (sign (T := T) key old k me sh sq msg) :=
  (soft_ora _).bind fun _ => Soft.bind soft_summed fun _ =>
    Soft.bind ((soft_go _).bind fun _ => .need fun _ => Soft.bind (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ =>
      (soft_go _).bind fun _ => .need fun _ => (soft_go _).bind fun _ => trivial) fun _ =>
    Soft.bind soft_summed fun _ => Soft.bind (p := .mk _) (soft_oracles _) fun _ => Soft.bind soft_summed fun _ => Soft.bind soft_summed fun _ => Soft.bind soft_summed fun _ =>
      (soft_go _).bind fun _ => (soft_go _).bind fun _ => trivial
theorem Thru.soft {p : Net T α} {P} (h : Soft p) (m : Gets σ p c P) : Thru σ p.run c z fun r z' c => ∃ a, r = some a ∧ z' = z ∧ P a c :=
  (Thru.of (h.weaken (soft_idle _)) m).mono fun _ _ _ ⟨e, a, q, h⟩ => ⟨a, q, e, h⟩

/-! ## Sessions of the engine -/
theorem calm_goes {γ : Type} {q : MoulinBlock.EngineWire.Lines (face caps trio {2} 256) T.engine γ} {ok} (le : ∀ h, ok h → σ.ok h) {log x log' P}
    (m : Walk (top σ.g ok ()) q log x log') (f : Good calm any P q) (st) :
    log' = log ∧ Goes σ ((q.serve (Flat.onStore caps) st).via fun x => .ask (.inl x) .ret) (x, st) := by
  induction m with
  | ret => exact ⟨rfl, .ret _ _⟩
  | draw b hb _ ih => exact ⟨(ih (f b)).1, .draw b hb (ih (f b)).2⟩
  | @ask y k s a s' r s₁ hy _ ih =>
    have i := ih (f.2 r trivial)
    rcases y with (x | ⟨exact, l⟩ | ⟨v', e'⟩) | y
    · exact hy.elim
    · obtain ⟨m, rfl⟩ := hy
      exact ⟨i.1, .draw r m i.2⟩
    · exact f.1.elim
    · obtain ⟨m, rfl, rfl⟩ := hy
      exact ⟨i.1, .ask _ () ⟨le _ m, rfl⟩ i.2⟩
abbrev moved (c : Cfg T) (s : Crs G₃) (w : MoulinBlock.EngineWire.Whole T.engine) : Cfg T := { c with shared := (((s, w), c.shared.1.2), c.shared.2) }
theorem ok4 : (rules 4 : MoulinBlock.Engine.Rules G₃).Ok := rules_ok Joined.Witness.fitting 4
attribute [local irreducible] MoulinBlock.EngineWire.lines in
theorem can_start {ok} (le : ∀ h, ok h → σ.ok h) {s w w₁ log log₁ j t r} (I : Sound w) (hc : c.shared.1.1 = (s, w))
    (m : Walk (top σ.g ok ()) (MoulinBlock.EngineWire.lines (F := face caps trio {2} 256) T.wider (rules 4) limits s (.inl (.start j t)) w) log (r, w₁) log₁) :
    log₁ = log ∧ Sound w₁ ∧ len w₁ = len w + (if r = true then 1 else 0) ∧
      Can σ (resource (.inl (.engine (.inl (.start j t))))) c fun a c' => a = some (some r) ∧ c' = moved c s w₁ := by
  have f := start_len (F := face caps trio {2} 256) (Φ := T.wider) (L := limits) (s := s) ok4 I j t
  obtain ⟨e, o⟩ := calm_goes le m f c.shared.1.2
  have l := walk_leaves m (f.weaken fun _ _ => trivial).ends
  refine ⟨e, l.1, l.2, can_resource (y := .inl (.engine (.inl (.start j t)))) (r := some r) (z' := (((s, w₁), c.shared.1.2), c.shared.2)) ?_⟩
  obtain ⟨lg, st, ⟨⟨s', w'⟩, sto⟩, N⟩ := c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  show Goes σ (_ <$> Prog.via _ (_ <$> Prog.serve _ (MoulinBlock.EngineWire.lines _ _ _ _ _ _) _)) _
  rw [via_map]
  exact (o.map _).map _
theorem tail_idle {t o} {v : Piece → Entry} {p : MoulinBlock.EngineWire.Played.Player (face caps trio {2} 256) T.engine α} {P}
    (h : Good (tailOk t o fun d => (o, v d)) any P p) : Good (idle (o + (crowd t).length)) any P (p.via inEngine) := by
  refine MoulinUnaided.Active.Keyed.Fine.via (fun y q => ?_) h
  refine ⟨?_, fun r _ => ?_⟩
  · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | trivial | exact q | skip
    obtain ⟨rfl, d, rfl⟩ := q; rfl
  · show Good _ _ _ (Option.elim _ _ _)
    cases r.join; exacts [fun _ => trivial, trivial]
theorem tail_later {t o v} (y : Asked caps T.engine) (h : tailOk t o v y) : later y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | trivial | exact h
theorem split_start {B : Host _ (List ((ℕ × Entry) × MoulinBlock.Engine.Outputs G₃))} {s t x l w w₁ log log₁ rs}
    (m : Walk B ((starting (F := face caps trio {2} 256) t (x :: l)).serve (MoulinBlock.EngineWire.lines T.wider (rules 4) limits s) w) log (rs, w₁) log₁) :
    ∃ r w₀ log₀ rs', rs = r :: rs' ∧ Walk B (MoulinBlock.EngineWire.lines (F := face caps trio {2} 256) T.wider (rules 4) limits s (.inl (.start x.1 t)) w) log (r, w₀) log₀ ∧
      Walk B ((starting (F := face caps trio {2} 256) t l).serve (MoulinBlock.EngineWire.lines T.wider (rules 4) limits s) w₀) log₀ (rs', w₁) log₁ := by
  rw [starting, List.mapM_cons, serve_seq] at m
  obtain ⟨⟨r, w₀⟩, log₀, m₀, m⟩ := m.split
  rw [serve_seq] at m
  obtain ⟨⟨rs', w'⟩, log', m₁, m⟩ := m.split
  cases m
  exact ⟨r, w₀, log₀, rs', rfl, (serve_call (h := MoulinBlock.EngineWire.lines T.wider (rules 4) limits s) (.inl (.start x.1 t)) w) ▸ m₀, m₁⟩
theorem starts_thru {ok} (le : ∀ h, ok h → σ.ok h) {s t} (ht : ∀ j, cited j t = none) (l) {w w₁ log log₁ rs u} (I : Sound w) (hc : c.shared.1.1 = (s, w))
    (m : Walk (top σ.g ok ()) ((starting (F := face caps trio {2} 256) t l).serve (MoulinBlock.EngineWire.lines T.wider (rules 4) limits s) w) log (rs, w₁) log₁)
    (full : len w₁ = len w + l.length) : log₁ = log ∧ Sound w₁ ∧
      Thru σ ((starting t l).via inEngine) c (u, len w) fun a z c' => a = rs ∧ z = (u, len w₁) ∧ c' = moved c s w₁ := by
  induction l generalizing w c log rs with
  | nil =>
    cases m
    exact ⟨rfl, I, Can.pure ⟨rfl, rfl, by rw [moved, ← hc]⟩⟩
  | cons x l ih =>
    obtain ⟨r, w₀, log₀, rs', rfl, m₀, m₁⟩ := split_start m
    rw [starting, List.mapM_cons]
    obtain ⟨rfl, I₀, l₀, go⟩ := can_start (c := c) le I hc m₀
    have up := (walk_leaves m₁ (starts_len ok4 t l I₀)).2
    obtain rfl : r = true := by_contra fun e => by rw [if_neg e] at l₀; simp only [List.length_cons] at full; dsimp only at up; omega
    rw [if_pos rfl] at l₀
    obtain ⟨rfl, I₁, rest⟩ := ih (c := moved c s w₀) I₀ rfl m₁ (by simp only [List.length_cons] at full; omega)
    refine ⟨rfl, I₁, ?_⟩
    rw [via_bind]
    refine Thru.then (P := fun a z c' => a = true ∧ z = (u, len w₀) ∧ c' = moved c s w₀) ?_ ?_
    · show Can σ ((starts none x.1 t (u, len w) (cited x.1 t)).bind _) _ _
      rw [ht]
      refine Can.then (p := resource _) go ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact .pure ⟨rfl, by rw [l₀]; rfl, rfl⟩
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rw [via_bind]
    refine Thru.then rest ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact Can.pure ⟨rfl, rfl, rfl⟩
theorem crowd_loaded (old) : MoulinBlock.Engine.honest (G := G₃) (loaded old).old = [0] ∧ crowd (G := G₃) (loaded old) = [0] := by
  have e : MoulinBlock.Engine.honest (G := G₃) (loaded old).old = [0] := by
    show ((({0, 2} : Finset (Fin 3)) \ G₃.C).sort (· ≤ ·)) = _
    rw [bad_eq, show ({0, 2} : Finset (Fin 3)) \ {2} = {0} by decide, sort_singleton]
  refine ⟨e, ?_⟩
  rw [crowd, e]
  show [0] ++ (((∅ \ _) \ G₃.C).sort (· ≤ ·)) = _
  rw [empty_sdiff, empty_sdiff, sort_empty]; rfl

/-! ## The two paths -/
theorem paths (hP : MoulinBlock.EngineWire.Played.Plays) {num} (codes : Codes T num) {msg p str} (F : Fine table 0 0 msg p) (values : Values str) (O : Origin str) :
    Reaches table (Flat.logged (MoulinBlock.Active.Free.signed _)).onWire (Prod.fst <$> (MoulinBlock.Active.Free.relay T num msg).serve takes (0, 0)) ∧
    Reaches table (Flat.logged (MoulinBlock.Active.Plain.early _)).onWire (Prod.fst <$> (MoulinBlock.Active.Free.forger T num msg).serve takes (0, 0)) := by
  suffices ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧ ∀ (ok : MoulinBlock.EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok Played.first → ok (stored old) →
      (∀ k, keyFor T k = .inl Played.first ∨ keyFor T k = .inl (stored old) → ok' k) →
      Thru ⟨table, g, ok, fl, ok'⟩ (MoulinBlock.Active.Free.relay T num msg) (start T str) (0, 0)
        (fun a _ c => Goes ⟨table, g, ok, fl, ok'⟩ ((Flat.logged (MoulinBlock.Active.Free.signed _)).onWire a c) True) ∧
      Thru ⟨table, g, ok, fl, ok'⟩ (MoulinBlock.Active.Free.forger T num msg) (start T str) (0, 0) fun a _ c =>
        Goes ⟨table, g, ok, fl, ok'⟩ ((Flat.logged (MoulinBlock.Active.Plain.early _)).onWire a c) True from
    ⟨fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O (Can.then (h.2 ok ok' a b c).1 fun _ _ q => .pure q)⟩,
      fun g fl => (this g fl).imp fun _ h => ⟨h.1, fun ok ok' a b c => game_walk O (Can.then (h.2 ok ok' a b c).2 fun _ _ q => .pure q)⟩⟩
  intro g fl
  obtain ⟨Idle, i₀, plays⟩ := hP G₃ (face caps trio {2} 256) T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = univ := (union_self _).trans on_eq
  obtain ⟨a, out, e, w, d, _, -, val, -, hold₁, i₁, len, seeded, walk⟩ := plays g (· = Played.first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by (first | decide | exact of_decide_eq_true rfl), by (first | decide | exact of_decide_eq_true rfl)⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)) rfl (rules_ok Joined.Witness.fitting 4 _ made_ok) (Joined.Witness.programs _ _ _ made).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) values.1
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl))
  obtain ⟨name, odd⟩ := codes (made, nonces made 0) 1 d
  generalize e₀ : num (made, nonces made 0) 1 d = old at name odd
  refine ⟨old, name, fun ok ok' ok₁ ok₂ ok₃ => ?_⟩
  let σ : Streams T := ⟨table, g, ok, fl, ok'⟩
  obtain ⟨f, hf, x₀, K, own⟩ := val e hold₁ ⟨old, keyOf 0 0, 0, 0⟩ 0
  let x : Draw := ⟨x₀, 0, 0⟩
  have nm : enrol caps false {2} .empty old gen = { Prep.empty with named := update Prep.empty.named old (some (gen, N₀)), count := (1, 0, 0) } :=
    congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), trivial⟩)
  have ne : 2 ≠ old := by rintro rfl; omega
  have w₁ := walk (fun d => (0, ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩)) () []
  obtain ⟨f₁, s₁, t₁⟩ := session_tail (F := face caps trio {2} 256) (Φ := T.wider) (s := str) (ρ := rules 4) made 0 21
    fun d => ((0, ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩) : ℕ × Entry)
  erw [s₁, serve_seq] at w₁
  obtain ⟨⟨rs, v₁⟩, log₁, m₁, w₁⟩ := w₁.split
  have snd := (walk_leaves m₁ (starts_len ok4 _ _ sound_init)).1
  have tl := walk_leaves w₁ (tail_len ((t₁ rs).weaken tail_later) snd)
  have opens : Thru σ (opening T num).run (start T str) (0, 0) fun r z c => ∃ a, r = some a ∧ a = (keyOn x, old, str, x.M, modq x.s.1) ∧ z = (0, 2) ∧
      ∃ b live l H, Both old l H 16 ∧ H 2 = [] ∧
      Played.At (cmd x old msg) ((str, w), live, []) c (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] (two (held old f x 0) (held old f x 1)) l b ∧
      b.count = (1, 0, 0) ∧ b.named 2 = none ∧ ∀ i, (i, 2, false) ∉ b.fetched := by
    refine Thru.net (P := fun a z c => z = (0, 0) ∧ str = a ∧ start T str = c) (Thru.soft (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩)
      ((can_resource (r := str) (z' := (start T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩)) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, -, go⟩ := starts_thru (σ := σ) (c := start T str) (u := 0) (ok := (· = Played.first)) (fun _ q => q ▸ ok₁) (fun _ => rfl) _ sound_init rfl m₁
      (by rw [← tl.2, List.length_zipIdx, crowd_made]; exact len)
    refine Thru.split s₁ go ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rw [← tl.2, show MoulinBlock.EngineWire.Counted.len w = 2 from len]
    refine Thru.net (Thru.of (z := (0, 2)) (crowd_made ▸ tail_idle (t₁ _)) (can_session (σ := σ) (ok := (· = Played.first)) (y := ⟨old, keyOf 0 0, 0, 0⟩) (t := gen)
        (fun _ q => q ▸ ok₁) w₁ (c := moved (start T str) str v₁) rfl (by rw [hold₁.1, e₀]; rfl)
        (by rw [hold₁.1]; exact task_made ..) (by rw [hold₁.1]; exact fun h => Bool.noConfusion h) ⟨rfl, by rw [nm]; simp⟩ hf)).lift ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    show Thru σ (keygen _ _ >>= _ : Net T _).run _ _ _
    simp only [e₀, nm, if_pos (show (2 : Fin 3) ∈ (made.old ∪ made.new) ∩ G₃.C by rw [old_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)),
      show trimmed made 2 (a 2) = a 2 from if_pos (show 2 ∈ G₃.on 0 from on_eq.symm ▸ mem_univ _)]
    refine Thru.net (Thru.soft (soft_keygen ..) (can_keygen (cmd := cmd x old msg) (N := N₀) (u := ((str, w), _, [])) F K (one msg) rfl (by simp) (by simp) rfl
      (ok₃ _ (.inl (by rw [Played.first, ← name]; rfl)))
      ⟨⟨funext fun i => by simp [Log.Corrupt, Played.start], fun _ _ _ => by simp [Log.Started, Played.start, upto], fun _ _ _ => by simp [Log.Noted, Played.start]⟩,
        fun i => ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, rfl, fun _ _ e => by simp [Played.start, Suite.Net.init] at e, rfl⟩)) ?_
    rintro _ _ c ⟨rfl, rfl, l, H, B, h2, A⟩
    exact Can.pure ⟨_, rfl, by rw [own, K.own.2]; simp [x], rfl, _, _, l, H, B, h2, A, rfl, by simp [Prep.give, Prep.empty, ne], fun i => by simp [Prep.give, Prep.empty, ne]⟩
  refine ⟨Thru.then (P := fun r _ c => ∃ a : Key, r = some a ∧
    Goes σ ((Flat.logged (MoulinBlock.Active.Free.signed _)).onWire (⟨⟨a, com⟩, 0, 4⟩, request a msg) c) True) (Thru.net opens ?_)
      fun _ _ _ ⟨a, e, q⟩ => Can.pure (by subst e; exact q), Thru.then opens ?_⟩
  swap
  · rintro _ _ c ⟨_, rfl, rfl, rfl, b, live, l, H, -, -, A, -⟩
    refine (Thru.of (Q := fun _ => True) (MoulinUnaided.Active.Keyed.Fine.weaken ?_ (soft_idle _)) ?_).mono fun _ _ _ q => q.2
    · refine ⟨trivial, fun _ _ => ?_⟩
      show Good _ _ _ (Prog.via _ (digest _ _ _) >>= _)
      exact MoulinUnaided.Active.Keyed.Fine.bind (soft_oracles _) fun _ _ => ⟨trivial, fun _ _ => trivial⟩
    refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
    refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
    refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
    exact .pure (forged rfl A.told.plain)
  rintro _ _ c ⟨rfl, rfl, b, live, l, H, B, h2, A, count, fresh, unf⟩
  obtain ⟨a', out', e', w', d', _, said, val', -, hold₂, -, len', -, walk'⟩ := plays g ok w _ _ (loaded old) 8 _ (setup_ok trio_ok) (loaded_ok old) i₁
    (by simp) nofun (by rw [len, bad_eq]; show 2 + #((({0, 2} : Finset (Fin 3)) ∪ ∅) \ {2}) ≤ 4; (first | decide | exact of_decide_eq_true rfl)) (by
      show Option.map _ (w.2.1.seeded (0, old % 2)) = _
      rw [odd, seeded 0 rfl]
      exact congrArg some (funext fun j => (ite_eq_right_iff.2 fun _ => (congrFun (nth_zero fun j => G₃.point j - 1) j).trans (congrFun O.2 j).symm))) (rules_ok Joined.Witness.fitting 4 _ (loaded_ok old))
    (Joined.Witness.programs _ _ _ (loaded old)).1 (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; exact ok₂) (values.2 old)
  rw [len, said rfl, ← hold₂.2.1] at walk'
  obtain ⟨ζ, val'⟩ := val'
  obtain ⟨lev, lv, G, hG, X, Y⟩ := val' e' hold₂ x
  have nm' : enrol caps false {2} (b.join 2) 2 (bat x old) =
      { b.join 2 with named := update b.named 2 (some (bat x old, N₀)), count := (1, 0, 1) } := by
    simp only [enrol, Prep.name, Prep.join, count]
    rw [if_pos ⟨fresh, ⟨fit, (by decide : ({0, 2} : Finset ℕ) ⊆ {0, 1, 2}), le_rfl⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 0, 1) ≤ (1, 0, 2) by (first | decide | exact of_decide_eq_true rfl), rfl⟩]; rfl
  have w₂ := walk' (fun _ => (2, ⟨0, keyOn x, fun _ => ζ, 0⟩)) () []
  obtain ⟨f₂, s₂, t₂⟩ := session_tail (F := face caps trio {2} 256) (Φ := T.wider) (s := str) (ρ := rules 4) (loaded old) 2 15
    fun _ => ((2, ⟨0, keyOn x, fun _ => ζ, 0⟩) : ℕ × Entry)
  rw [(crowd_loaded old).2] at s₂
  erw [s₂, serve_seq] at w₂
  obtain ⟨⟨rs', v₃⟩, log₃, m₂, w₂⟩ := w₂.split
  obtain ⟨r, v₂, log₂, rs'', rfl, m₂, q⟩ := split_start (x := (0, 0)) (l := []) m₂
  obtain ⟨rfl, rfl, rfl⟩ : rs'' = [] ∧ v₃ = v₂ ∧ log₃ = log₂ := by cases q; exact ⟨rfl, rfl, rfl⟩
  have tl' := walk_leaves w₂ (tail_len ((t₂ _).weaken tail_later) (walk_leaves m₂ ((start_len ok4 tl.1 _ _).weaken fun _ _ => trivial).ends).1)
  have three : MoulinBlock.EngineWire.Counted.len v₃ = 3 := by
    refine tl'.2.symm.trans (len'.trans ?_)
    rw [len, ← MoulinBlock.EngineWire.Played.crowd_length, (crowd_loaded old).2]; rfl
  refine Thru.net (P := fun a z c' => z = (0, 2) ∧ a = ζ ∧ c' = c) (Thru.soft (p := .lift (sample _)) (fun _ => trivial) (can_draw (mem_unif _) _).lift) ?_
  rintro a _ c' ⟨rfl, rfl, rfl⟩
  refine Thru.net (P := fun a z c'' => z = (0, 2) ∧ a = 0 ∧ c'' = c') (Thru.soft (p := .lift (sample _)) (fun _ => trivial)
    (can_draw (Witness.mem_each fun _ => Witness.zero_dither _ _) _).lift) ?_
  rintro _ _ c ⟨rfl, rfl, rfl⟩
  refine Thru.split s₂ (P := fun y z c' => y = [true] ∧ z = (1, 3) ∧ r = true ∧ log₃ = [] ∧ ∃ k m l' c₁, k 0 = 2 ∧ m 0 = held old f x 0 ∧ l' 0 = l 0 ∧
      At (cmd x old msg) ((str, w), live, []) c₁ k ((0, 2 ^ 80, .token ()) :: [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]) m l' (b.join 2) ∧
      c' = moved c₁ str v₃) ?_ ?_
  · show Can σ ((starts none 0 (loaded old) (0, 2) (cited (0 : Fin 3) (loaded old))).bind _) _ _
    have ci : cited (0 : Fin 3) (loaded old) = some old := if_pos (congrArg List.head? (crowd_loaded old).1)
    rw [ci, starts, if_pos (show 0 < caps.blocks by decide)]
    refine Can.then (p := call (Move.step (S := Real (closed caps T limits 4) T.suite) 0 (2 ^ 80) (.inl (.other (.coin 2 old))))) (can_take msg A (two_zero ..)) ?_
    rintro y c₁ ⟨tok, k, m, l', hk, hm, hl, A₁⟩
    obtain ⟨rfl, -, l₀, go⟩ := can_start (σ := σ) (c := c₁) (fun _ => id) tl.1 (congrArg Prod.fst A₁.shared) m₂
    obtain rfl : r = true := by_contra fun e => by rw [if_neg e, three, show MoulinBlock.EngineWire.Counted.len w = 2 from len] at l₀; omega
    show Can σ ((ite _ _ _ : Moves T _).bind _) _ _
    rw [if_pos tok]
    refine Can.then (p := resource _) go ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨rfl, rfl, rfl, rfl, k, m, l', c₁, hk, hm, hl, A₁, rfl⟩
  rintro _ _ _ ⟨rfl, rfl, rfl, rfl, k, m, l', c₁, hk, hm, hl, A, rfl⟩
  have id₂ := tail_idle (t₂ [true])
  rw [(crowd_loaded old).2] at id₂
  refine Thru.net (Thru.of (z := (1, 3)) id₂ (can_session (σ := σ) (y := ⟨2, keyOn x, fun _ => a, 0⟩) (t := bat x old) (fun _ => id) w₂ (c := moved c₁ str v₃)
      (b := b.join 2) (live := live) (coins := []) (by rw [moved, A.shared])
      (by rw [hold₂.1]; rfl) (by rw [hold₂.1, lev]; exact task_loaded ..) (fun _ => .inl rfl) ⟨fresh, by rw [nm']; simp⟩ hG)).lift ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  show Thru σ (sign _ _ _ _ _ _ _ >>= _ : Net T _).run _ _ _
  simp only [hold₂.1, show (scene (rules 4) str (loaded old)).t = loaded old from rfl, nm', lev,
    if_pos (show (2 : Fin 3) ∈ ((loaded old).old ∪ (loaded old).new) ∩ G₃.C from mem_inter.2 ⟨mem_union_left _ in2, bad_eq ▸ mem_singleton_self _⟩)]
  refine Thru.net (Thru.soft (soft_sign ..) (can_sign (N := N₀) (u := ((str, w'), _, [])) msg F ne K Y (by exact lv) (by dsimp only; rw [update_self]) (by simp) (by exact unf)
    (B 0 (.inl rfl)).2 ((congrFun (B 0 (.inl rfl)).1 2).trans h2) ⟨k, m, l', hk, hm, hl, by exact A.told, by exact A.state, rfl, by exact A.tame⟩)) ?_
  rintro _ _ c ⟨-, k, hk, W⟩
  exact Can.pure ⟨_, rfl, signs (x := x) F hk W.plain⟩
end Block.Active.Bought.Freed
