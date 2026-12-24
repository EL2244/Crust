import MoulinUnaided.Tries.Second.Proof.Top
import Common.Threshold.Proof.Idle
/-! # Moves in the game with one try, while no party has a run -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Tries.Second
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools closed keyFor seat)
open OneKey.Played (G₃ trio caps limits made Moves Net inEngine resource oracle go need)
open EngineWire.Played (nonces crowd turn)
open EngineWire.Apart (leaves_state leaves_map leaves_mono)
open EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
open Keyed (Known any Table sided Heard screen screened members lost_stays gate_keeps gate_fine sided_fine calm seated session_tail turn_fine)
open Screen
section
variable {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_and {p : Prog Q R α} {P P' : α → Prop} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem fine_of {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) : Keyed.Fine (fun _ => True) any P p := ((Keyed.Fine.all (fun _ => trivial) p).leaves h).mono fun _ => And.right
theorem lasting {ok : Q → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (h : ∀ x s, ok x → I s → Leaves (I ·.2) (k x s)) {p : Prog Q R α} {P}
    (f : Keyed.Fine ok any P p) {s} (i : I s) : Leaves (fun r => P r.1 ∧ I r.2) (p.serve k s) :=
  (Keyed.Fine.serve (fun x s o i => fine_of (leaves_mono (h x s o i) fun _ q => ⟨trivial, q⟩)) f i).ends
/-- Either all answers meet `may` and the state keeps `I`, or the state has reached `J`. -/
theorem either {ok : Q → Prop} {may : (x : Q) → R x → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I J : σ → Prop}
    (h : ∀ x s, ok x → I s → Leaves (fun r => may x r.1 ∧ I r.2 ∨ J r.2) (k x s)) (h' : ∀ x s, ok x → J s → Leaves (J ·.2) (k x s)) {p : Prog Q R α} {P}
    (f : Keyed.Fine ok any (fun _ => True) p) (f' : Keyed.Fine (fun _ => True) may P p) {s} (i : I s) : Leaves (fun r => P r.1 ∧ I r.2 ∨ J r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret => exact .inl ⟨f', i⟩
  | draw _ _ ih => exact fun b => ih b (f b) (f' b) i
  | ask x _ ih =>
    exact EngineWire.Apart.leaves_bind (h x s f.1 i) fun r q => q.elim (fun q => ih r.1 (f.2 _ trivial) (f'.2 _ q.1) q.2) fun q =>
      leaves_mono (lasting h' (f.2 _ trivial) q) fun _ q => .inr q.2
end
section
open EngineWire Moulin.Engine EngineWire.Keyed
variable {G : Setup} {F : Face G} {Γ : EngineWire.Suite G} {Φ : Wider Γ} {ρ : Rules G} {L : Limits} {s : Crs G}
def unentered : (y : Top F ⊕ Read G) → Two (Top.Reply F) (fun _ => Wide.Ans Γ) y → Prop | .inl (.enter ..), _ => False | _, _ => True
/-- The last echo gets no reply unless outputs were handed over. -/
theorem pass_none (c v tags) (w : Whole Γ) : Keyed.Fine (fun _ => True) unentered (·.1 = none) (Named.lines (F := F) Φ ρ L s (.inl (.pass c v tags)) w) := by
  refine Keyed.Fine.map ?_
  rw [Named.padding, Common.serve_map, show Named.pass (Γ := Γ) (.pass c v tags) = call (R := Two (EngineWire.Asking F Γ) fun _ => Wide.Ans Γ) (.inl (.inl (.pass c v tags))) from rfl,
    serve_call, Named.carried, wiring, serve_via]
  refine Keyed.Fine.map (Keyed.Fine.map ?_)
  rw [show (fun (y : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl y) .ret : Prog _ (EngineWire.Asked F Γ) _).serve (Named.ground ρ s) z) = EngineWire.Keyed.host ρ s from
    funext₂ fun _ _ => serve_call .., wire, look_run]
  simp only [List.getElem?_map]
  rcases e : w.2.2.1.runs[c]? with _ | a
  · rfl
  simp only [Option.map_some]
  split_ifs
  swap; · rfl
  rw [serve_seq]
  refine (Keyed.Fine.all (fun _ => trivial) _).bind fun r _ => ?_
  split_ifs
  swap; · rfl
  rw [Common.serve_map, show op (Γ := Γ) (.pass c v) = call (R := Two (Op.Ans F) (Prim.Ans Γ)) (.inl (.pass c v)) from rfl, serve_call]
  refine Keyed.Fine.map (Keyed.Fine.map (Keyed.Fine.via (ok := fun _ => True) (may := fun y r => unentered (Γ := Γ) (.inl y) r) (P := fun a : Option F.T × Parties G => a.1 = none)
    (fun y _ => by exact ⟨trivial, fun _ => id⟩) ?_))
  simp only [parties]
  rcases r.2.1.runs[c]? with _ | b
  · rfl
  dsimp only
  split_ifs
  swap; · rfl
  rw [EngineWire.ofCoins_fmap]
  refine Keyed.Fine.map ?_
  simp only [Engine.real]
  cases World.entry ρ s ⟨r.2.1.runs, [], [], []⟩ b
  exacts [rfl, ⟨trivial, fun _ m => m.elim⟩]
end
variable {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {T : Tools G₃} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Screen.Cfg 1 caps T twice 4} {t : Table T κ σ}

/-! ## The store -/
def Bare (b : Prep) : Prop := b.named = (fun _ => none) ∧ b.count = 0
def Full (T : Tools G₃) (b : Prep) : Prop := b.count.1 = 1 ∧ ∀ sid, b.named sid ≠ none → T.name sid = (made, nonces made 0)
abbrev handed' (T : Tools G₃) (first : Prop) := EngineWire.Keyed.good (F := (rest caps trio {2} 256).face) (fun _ _ => True)
  fun (v : Entry) t => t = made ∧ (first → T.name v.sid = (made, nonces made 0))
theorem store_other {S : Prep → Prop} (y) (z : Store trio {2} 256) (h : S z.1.1) (n : ∀ v e, y ≠ .inl (.enter v e)) : Leaves (S ·.2.1.1) (onStore 1 caps y z) := by
  rcases y with (((_ | _ | _ | _) | ⟨_ | _, _ | _⟩) | _ | ⟨v, e⟩) | y
  any_goals first | exact h | exact fun _ => h | exact absurd rfl (n _ _)
  refine EngineWire.Apart.leaves_via (show Leaves _ (ite _ _ _) from ?_) _
  split_ifs; exacts [fun _ => h, h]
theorem store_full {f} (y) (z : Store trio {2} 256) (o : handed' T f y) (h : Full T z.1.1) : Leaves (Full T ·.2.1.1) (onStore 1 caps y z) := by
  by_cases n : ∀ v e, y ≠ .inl (.enter v e)
  · exact store_other y z h n
  push Not at n; obtain ⟨v, e, rfl⟩ := n
  refine EngineWire.Apart.leaves_via ?_ _
  simp only [around, o.1, OneKey.Played.task_made]
  rw [if_neg fun q => ?_]; · exact h
  have := (Many.takes_count q); rw [this.1, h.1] at this; exact absurd this.2 (by decide)
theorem store_bare (y) (z : Store trio {2} 256) (o : handed' T True y) (h : Bare z.1.1) :
    Leaves (fun r => unentered (Γ := T.engine) y r.1 ∧ Bare r.2.1.1 ∨ Full T r.2.1.1) (onStore 1 caps y z) := by
  by_cases n : ∀ v e, y ≠ .inl (.enter v e)
  · exact leaves_mono (store_other y z h n) fun _ q => .inl ⟨by rcases y with (_ | _ | _) | _ <;> first | trivial | exact absurd rfl (n _ _), q⟩
  push Not at n; obtain ⟨v, e, rfl⟩ := n
  have nm : Many.name 1 caps {2} z.1.1 v.sid OneKey.Played.gen = { z.1.1 with named := update z.1.1.named v.sid (some (OneKey.Played.gen, OneKey.Played.N₀)), count := (1, 0, 0) } := by
    unfold Many.name Prep.nameUpTo; simp only [h.2]
    exact if_pos ⟨congrFun h.1 _, OneKey.Played.fit, by decide⟩
  refine EngineWire.Apart.leaves_via ?_ _
  simp only [around, o.1, OneKey.Played.task_made]
  rw [if_pos ⟨congrFun h.1 _, by rw [nm]; simp⟩, nm]
  refine fun _ => .inr ⟨rfl, fun sid m => ?_⟩
  by_cases c : sid = v.sid
  exacts [c ▸ o.2 trivial, absurd ((update_of_ne c ..).trans (congrFun h.1 _)) m]

/-! ## The play -/
/-- No party has a run or has noted anything, all runs of the engine generate a key, and the store meets `S`. -/
structure Still (S : Prep → Prop) (w : Known T σ) (g : Screen.Cfg 1 caps T twice 4) : Prop where
  inv : Screen.Inv w g
  runs : ∀ y ∈ w.runs, y.2 = made
  idle : ∀ i n, (g.state i).1.1.runs n = none
  mute : ∀ i n y, ¬ g.log.Noted i n y
  store : S g.shared.1.2.1.1
abbrev Whole (T : Tools G₃) (κ : Capsule K₀) (σ : Slots) := Known T σ × Screen.Cfg 1 caps T twice 4 × Table T κ σ × Prop
def Kept (S : Prep → Prop) (u : Whole T κ σ) : Prop := Still S u.1 u.2.1 ∧ Keyed.Agree u.1 u.2.2.1 ∧ u.2.2.2 = False
variable (party) in
def moved (y : Keyed.Asked caps T twice 4 κ σ X) (u : Whole T κ σ) := (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> played party (screen party y u.1) u.2.1 u.2.2
theorem played_serve (p : Prog (Keyed.Asked caps T twice 4 κ σ X) Keyed.Asked.Ans β) (u : Whole T κ σ) :
    played party (p.serve (screen party) u.1) u.2.1 u.2.2 = (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (moved party) u := by
  induction p generalizing u with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, played_bind, moved, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1.1 (r.1.1.2, r.1.2, r.2))
theorem asked {x : Move (Real (closed caps T twice 4) T.suite)} {f : x.Reply → Known T σ} {P} {u : Table T κ σ × Prop}
    (h : Leaves P (played (X := X) party (call (R := Keyed.Asked.Ans) (.inl x)) g u)) :
    Leaves (fun r => r.1.1.2 = f r.1.1.1 ∧ P ((r.1.1.1, r.1.2), r.2)) (played (X := X) party (.ask (.inl x) fun r => .ret (r, f r)) g u) := by
  rw [Prog.ask_eq, played_bind]; exact EngineWire.Apart.leaves_bind h fun _ q => ⟨rfl, q⟩
theorem engine_store (y) (hy : JoinedWhole.isBase caps T.engine y = false) {P : EngineWire.Asking _ T.engine y → Prep → Prop} (h : Leaves (fun r => P r.1.1 r.2.1.1)
    ((EngineWire.Named.lines T.wider (rules 4) twice g.shared.1.1.1 y g.shared.1.1.2).serve (onStore 1 caps) g.shared.1.2)) (u) :
    Leaves (fun r => (∃ a, r.1.1 = some (some a) ∧ P a r.1.2.shared.1.2.1.1) ∧ r.1.2.log = g.log ∧ r.1.2.state = g.state)
      (played (X := X) (κ := κ) party (call (R := Keyed.Asked.Ans) (.inl (.ideal none (.inl (.engine y))))) g u) := by
  refine leaves_mono (ideal_keeps (P := fun r => (∃ a, r.1 = some (some a) ∧ P a r.2.shared.1.2.1.1) ∧ r.2.log = g.log ∧ r.2.state = g.state)
    (.ite (fun _ => fine_of ?_) fun c => absurd (fun _ e => by cases e) c) u) fun _ q => q.1
  refine leaves_map (leaves_map (EngineWire.Apart.leaves_via ?_ _))
  show Leaves _ (ite _ _ _)
  rw [if_neg (by rw [hy]; nofun)]
  exact leaves_map (leaves_mono h fun _ q => ⟨⟨_, rfl, q⟩, rfl, rfl⟩)
def inPlay (T : Tools G₃) (first : Prop) : Keyed.Asked caps T twice 4 κ σ X → Prop
  | .inl (.ideal c (.inl (.engine y))) => c = none ∧ match y with
    | .inl (.start _ t) => t = made | .inl (.pass _ v _) => first → T.name v.sid = (made, nonces made 0) | _ => True
  | _ => False
def silent : (y : Keyed.Asked caps T twice 4 κ σ X) → y.Ans → Prop | .inl (.ideal _ (.inl (.engine (.inl (.pass ..))))), r => r = some (some none) | _, _ => True
attribute [local irreducible] EngineWire.Named.lines played in
/-- A move in the engine, for stores `I` and `J` that behave as `either` asks. -/
theorem engine_move {first} {I J : Prep → Prop} (h : ∀ y (z : Store trio {2} 256), handed' T first y → I z.1.1 →
      Leaves (fun r => unentered (Γ := T.engine) y r.1 ∧ I r.2.1.1 ∨ J r.2.1.1) (onStore 1 caps y z))
    (h' : ∀ y (z : Store trio {2} 256), handed' T first y → J z.1.1 → Leaves (J ·.2.1.1) (onStore 1 caps y z)) (y) (u : Whole T κ σ) (o : inPlay (X := X) T first y) (K : Kept I u) :
    Leaves (fun r => silent y r.1 ∧ Kept I r.2 ∨ Kept J r.2) (moved party y u) := by
  obtain ⟨w, g, t, _⟩ := u
  obtain ⟨S, A, rfl⟩ := K
  dsimp only at S A
  suffices Leaves (fun r => (∀ y ∈ r.1.1.2.runs, y.2 = made) ∧ (silent y r.1.1.1 ∧ I r.1.2.shared.1.2.1.1 ∨ J r.1.2.shared.1.2.1.1) ∧ r.1.2.log = g.log ∧ r.1.2.state = g.state)
      (played party (screen party y w) g (t, False)) from
    leaves_map (leaves_mono (leaves_and this (screen_leaves S.inv A y)) fun r ⟨⟨a, b, c, d⟩, e⟩ => b.imp
      (fun b => ⟨b.1, ⟨e.1, a, d ▸ S.idle, c ▸ S.mute, b.2⟩, e.2⟩) fun b => ⟨⟨e.1, a, d ▸ S.idle, c ▸ S.mute, b⟩, e.2⟩)
  have go {y} {P} (f : Keyed.Fine (handed' T first) any P (EngineWire.Named.lines T.wider (rules 4) twice g.shared.1.1.1 y g.shared.1.1.2)) {P' : EngineWire.Asking _ T.engine y → Prop}
      (f' : Keyed.Fine (fun _ => True) unentered (P' ·.1) (EngineWire.Named.lines T.wider (rules 4) twice g.shared.1.1.1 y g.shared.1.1.2)) (hy) :=
    engine_store (X := X) (party := party) y hy (P := fun a b => P' a ∧ I b ∨ J b) (either (I := fun z : Store trio {2} 256 => I z.1.1) (J := fun z => J z.1.1) h h'
      (f.mono fun _ _ => trivial) f' S.store) (t, False)
  have all (y) : Keyed.Fine (fun _ => True) (unentered (Γ := T.engine)) (fun _ => True)
    (EngineWire.Named.lines (F := (rest caps trio {2} 256).face) T.wider (rules 4) twice g.shared.1.1.1 y g.shared.1.1.2) := Keyed.Fine.all (fun _ => trivial) _
  rcases y with (_ | _ | _ | ⟨c, (_ | _ | _ | y) | _⟩) | _ <;> first | exact o.elim | skip
  obtain ⟨rfl, o⟩ := o
  rcases y with (_ | ⟨j, u⟩ | ⟨k, ns⟩ | ⟨k, r, held, sum, tags⟩ | ⟨k, v, tags⟩ | _ | _) | _
  · exact leaves_mono (asked (f := fun _ => w) (ideal_keeps (P := (·.2 = g)) (.ite (fun _ => by exact rfl) fun _ => rfl) _)) fun r ⟨e, q, _⟩ => by
      dsimp only at q; rw [e, q]; exact ⟨S.runs, .inl ⟨trivial, S.store⟩, rfl, rfl⟩
  · refine leaves_mono (asked (go (EngineWire.Keyed.lines_start S.inv.eng (rules_ok 4) j u) (P' := fun _ => True) (all _) rfl)) fun r ⟨e, ⟨_, _, q⟩, l⟩ => ⟨?_, q, l⟩
    rw [e]; split_ifs
    exacts [fun y m => (List.mem_append.1 m).elim (S.runs y) fun m => by cases List.mem_singleton.1 m; exact o, S.runs]
  · refine leaves_mono (asked (go (EngineWire.Keyed.lines_begin S.inv.eng k ns) (P' := fun _ => True) (all _) rfl)) fun r ⟨e, ⟨_, _, q⟩, l⟩ => ⟨?_, q, l⟩
    rw [e]; split_ifs <;> exact S.runs
  · simp only [screen]; split_ifs
    swap; · unfold played; exact ⟨S.runs, .inl ⟨trivial, S.store⟩, rfl, rfl⟩
    refine leaves_mono (asked (go (EngineWire.Keyed.lines_reply S.inv.eng (fun _ _ _ _ _ _ _ => trivial) r held sum tags) (P' := fun _ => True) (all _) rfl))
      fun r ⟨e, ⟨_, _, q⟩, l⟩ => ⟨?_, q, l⟩
    rw [e]; split_ifs <;> exact S.runs
  · simp only [screen]; split_ifs with c
    swap; · unfold played; exact ⟨S.runs, .inl ⟨rfl, S.store⟩, rfl, rfl⟩
    refine leaves_mono (asked (go (EngineWire.Keyed.lines_pass S.inv.eng (fun _ _ _ _ _ _ _ => trivial) v tags c.2.1
      fun y m => ⟨S.runs y (List.mem_of_getElem? m), o⟩) (P' := (· = none)) (pass_none ..) rfl)) fun r ⟨e, ⟨a, e', q⟩, l⟩ => ⟨e ▸ S.runs, q.imp_left fun q => ⟨?_, q.2⟩, l⟩
    dsimp only at e'
    rw [silent, e', q.1]
  all_goals
    exact leaves_mono (asked (f := fun _ => w) (go (EngineWire.Keyed.lines_other S.inv.eng _ trivial) (P' := fun _ => True) (all _) rfl))
      fun r ⟨e, ⟨_, _, q⟩, l⟩ => ⟨e ▸ S.runs, q, l⟩
/-- The moves outside the engine, where steps come under `st` and their commands name the session `sid`. -/
def outer (T : Tools G₃) (st : Prop) (sid : ℕ) : Keyed.Asked caps T twice 4 κ σ X → Prop
  | .inl (.oracle _) | .inl (.ideal _ (.inr (.G ..))) | .inl (.ideal _ (.inl .crs)) | .inr _ => True
  | .inl (.step _ _ x) => st ∧ (x.isRight ∨ ∃ c, x = .inl (.keygen c (.keygen sid)))
  | _ => False
theorem quiet_step {sid I} (S : Still I w g) (free : g.shared.1.2.1.1.named sid = none) (i k x) (hx : x.isRight ∨ ∃ c, x = .inl (.keygen c (.keygen sid))) :
    Leaves (fun r => (∀ i n, (r.2.state i).1.1.runs n = none) ∧ (∀ i n y, ¬ r.2.log.Noted i n y) ∧ r.2.shared.1 = g.shared.1) (Screen.answer (.step i k x) g) := by
  refine Keyed.Fine.ends (ok := fun _ => True) (.ite (fun c b => ?_) fun _ => ⟨S.idle, S.mute, rfl⟩)
  let ok : Opened (τ := τ) (Ora G₃) T.suite ⊕ JoinedWhole.Want caps T.engine ⊕ T.suite.Prim → Prop
    | .inr (.inl (.fetch s ..)) => s = sid | .inr (.inl _) => False | _ => True
  let may : (y : Opened (τ := τ) (Ora G₃) T.suite ⊕ JoinedWhole.Want caps T.engine ⊕ T.suite.Prim) →
      Two (OpenedAns (τ := τ) (Ora.Ans _) T.suite) (Two (JoinedWhole.Want.Ans caps T.engine) (Suite.Prim.Ans _)) y → Prop
    | .inr (.inl (.fetch ..)), r => r = none | _, _ => True
  have code {β : Type} (p : T.suite.Code β) : Keyed.Fine ok may (fun _ => True) ((heard 1 caps T twice 4).code T.suite (RO' := OpenedAns (τ := τ) (Ora.Ans _) T.suite) p) :=
    Keyed.Fine.via (ok := fun _ => True) (may := any) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (Keyed.Fine.all (fun _ => trivial) p)
  show Keyed.Fine _ _ _ (Prog.serve _ _ _ >>= _)
  refine Keyed.Fine.bind (Keyed.Fine.serve (ok := ok) (may := may) (P := fun r : (_ × List (Note τ)) × (Unkeyed (heard 1 caps T twice 4) T.suite).State =>
    r.1.2 = [] ∧ ∀ n, r.2.1.1.runs n = none) (I := fun z : (Unkeyed (heard 1 caps T twice 4) T.suite).Shared => z.1 = g.shared.1) (fun y z o J => ?_) ?_ rfl) fun r h => ?_
  · rcases y with y | (⟨s, t, new⟩ | _ | _ | _) | y <;> first | exact o.elim | skip
    · exact ⟨trivial, fun _ _ => ⟨trivial, J⟩⟩
    · obtain rfl : s = sid := o
      have : z.1.2.1.1.may g.log.Corrupt i s t new = none := by rw [Prep.may, J, free]; rfl
      simp only [Scheme.link, Prep.answer, this]
      exact ⟨rfl, J⟩
    · exact Keyed.Fine.map ((Keyed.Fine.all (fun _ => trivial) _).mono fun _ _ => ⟨trivial, J⟩)
  · refine (code _).bind fun u _ => Keyed.Fine.bind (P := fun v => v.1.1.2 = [] ∧ ∀ n, v.1.2.1.runs n = none) ?_ fun v hv => (code _).bind fun _ _ => by exact hv
    show Keyed.Fine _ _ _ (Prog.serve _ (Prog.via _ (ite _ _ _)) _)
    split_ifs
    · exact ⟨rfl, S.idle i⟩
    rcases hx with hx | ⟨c, rfl⟩
    · rcases x with _ | ⟨x, e⟩
      · cases hx
      show Keyed.Fine _ _ _ (Prog.serve _ (Prog.via _ (@ite _ True (Classical.propDecidable _) (_ <$> Prog.via _ (Machine.step i k _ (.inr x))) _)) _)
      erw [if_true]
      simp only [Machine.step, S.idle i k]
      exact ⟨rfl, S.idle i⟩
    · show Keyed.Fine _ _ _ (Prog.serve _ (Prog.via _ (@ite _ True (Classical.propDecidable _) _ _)) _)
      erw [if_true]
      refine ⟨rfl, fun r m => ?_⟩
      cases m
      exact ⟨rfl, S.idle i⟩
  · refine ⟨fun j n => ?_, fun j n y ⟨x', o, l, m, e⟩ => ?_, h.2⟩
    · by_cases e : j = i
      · subst e; simpa only [update_self] using h.1.2 n
      · simpa only [ne_eq, e, not_false_eq_true, update_of_ne] using S.idle j n
    · rcases List.mem_cons.1 m with m | m
      · cases m; rw [h.1.1] at e; cases e
      · exact S.mute j n y ⟨x', o, l, m, e⟩
theorem outer_move {st sid} {I : Prep → Prop} (free : st → ∀ b, I b → b.named sid = none) (y) (u : Whole T κ σ) (o : outer (X := X) T st sid y) (K : Kept I u) :
    Leaves (Kept I ·.2) (moved party y u) := by
  obtain ⟨w, g, t, _⟩ := u
  obtain ⟨S, A, rfl⟩ := K
  dsimp only at S A
  let P (g' : Screen.Cfg 1 caps T twice 4) := (∀ i n, (g'.state i).1.1.runs n = none) ∧ (∀ i n y, ¬ g'.log.Noted i n y) ∧ g'.shared.1 = g.shared.1
  have p : P g := ⟨S.idle, S.mute, rfl⟩
  suffices Leaves (fun r => r.1.1.2.runs = w.runs ∧ P r.1.2) (played party (screen party y w) g (t, False)) from
    leaves_map (leaves_mono (leaves_and this (screen_leaves S.inv A y)) fun r ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨e.1, a ▸ S.runs, b, c, d ▸ S.store⟩, e.2⟩)
  have st' (i k) (x : Command τ ⊕ In × T.suite.Proof) (hx : st ∧ (x.isRight ∨ ∃ c, x = .inl (.keygen c (.keygen sid)))) : Leaves (fun r => r.1.1.2.runs = w.runs ∧ P r.1.2) (played (X := X) party (.ask (.inl (.step i k x)) fun r => .ret (r, w)) g (t, False)) := by
    refine leaves_mono (asked (f := fun _ => w) (P := (P ·.1.2)) ?_) fun _ q => ⟨q.1 ▸ rfl, q.2⟩
    rw [played, Screen.raised, via_call]
    simp only [up, Prog.via, Prog.bind, Prog.serve]
    exact leaves_mono (gate_keeps (P := (P ·.2)) (Keyed.Fine.bind (read_fine (x := .step i k x) (P := (P ·.2)) (Keyed.Fine.bind (fine_of (quiet_step S (free hx.1 _ S.store) i k x hx.2)) fun _ => id))
      fun _ => id) _) fun _ q => q.1
  have id' (c x) (h : Keyed.Fine (fun _ => True) any (P ·.2) (Screen.answer (.ideal c x) g)) :
      Leaves (fun r => r.1.1.2.runs = w.runs ∧ P r.1.2) (played (X := X) party (.ask (.inl (.ideal c x)) fun r => .ret (r, w)) g (t, False)) :=
    leaves_mono (asked (f := fun _ => w) (ideal_keeps h _)) fun _ q => ⟨q.1 ▸ rfl, q.2.1⟩
  rcases y with (_ | ⟨i, k, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | _) | _ | ⟨a, j, r⟩ | _⟩) | _ | ⟨s, a, u, c⟩ <;> first | exact o.elim | skip
  · exact fun _ => ⟨rfl, p⟩
  iterate 4 exact st' _ _ _ o
  · simp only [screen]; split_ifs
    exacts [st' _ _ _ o, ⟨rfl, p⟩]
  · exact id' _ _ (.ite (fun _ => p) fun _ => p)
  · exact id' _ _ (.ite (fun _ => Keyed.Fine.map (Keyed.Fine.map ((Keyed.Fine.all (fun _ => trivial) _).mono fun _ _ => p))) fun _ => p)
  · exact fun _ => ⟨rfl, p⟩
  · show Leaves _ (Prog.bind (Crossed.gate party (.inl (.inr (.inr (s, a, u, c)))) (t, False)) _)
    refine EngineWire.Apart.leaves_bind (EngineWire.Apart.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨?_, p⟩
    dsimp only; split_ifs <;> rfl

end MoulinUnaided.Active.Tries.Second
