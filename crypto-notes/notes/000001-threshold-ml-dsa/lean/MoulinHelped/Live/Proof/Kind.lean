import MoulinHelped.Live.Proof.SignedOutcomes
/-! # Each session of the network has the kind that the driver names -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Kind
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {b : Bool}

def Always (ok : (x : Q) → R x → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw _ k, P => ∀ x, Always ok (k x) P
  | .ask x k, P => ∀ r, ok x r → Always ok (k r) P
variable {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop}
theorem Always.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Always ok p P) (hf : ∀ a, P a → Always ok (f a) P') :
    Always ok (p >>= f) P' := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact fun r e => ih r (h r e)
theorem Always.any (p : Prog Q R α) : Always ok p fun _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact fun r _ => ih r
theorem Always.map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Always ok (f <$> p) P := (any p).bind fun a _ => h a
theorem Always.serve {p : Prog Q R α} {P : α → Prop} (h : Always ok p P) {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hH : ∀ x s, Always ok' (H x s) fun r => ok x r.1) : ∀ s, Always ok' (p.serve H s) fun r => P r.1 := by
  induction p with
  | ret a => exact fun _ => h
  | draw q k ih => exact fun s x => ih x (h x) s
  | ask x k ih => exact fun s => (hH x s).bind fun r e => ih r.1 (h r.1 e) r.2
theorem Always.via {p : Prog Q R α} {P : α → Prop} (h : Always (fun _ _ => True) p P) (H : (x : Q) → Prog Q' R' (R x)) : Always ok' (p.via H) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact (any (H x)).bind fun r _ => ih r (h r trivial)
theorem Always.ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} {P : α → Prop} (h : Always ok p P) (h' : Always ok p' P) : Always ok (if c then p else p') P := by
  split_ifs; exacts [h, h']
theorem Always.fixed {p : X α} {P : α → Prop} (h : Always (fun _ _ => True) p P) (g : Oracles) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro a' m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro a m; obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih x (h x) a m
  | ask x k ih => exact ih _ (h _ trivial)

def Names (b : Bool) : (x : Move G ⊕ CoordRuns G × View G) → Two Move.Reply (fun _ => CorruptReply G) x → Prop
  | .inl _, _ => True
  | .inr _, a => a.fast = b
def Under (b : Bool) (p : Coordinator G α) (P : α → Prop) : Prop := ∀ m, Always (Names b) (p m) fun r => P r.1
theorem Under.bind {p : Coordinator G α} {f : α → Coordinator G β} {P : α → Prop} {P' : β → Prop} (h : Under b p P) (hf : ∀ a, P a → Under b (f a) P') :
    Under b (p >>= f) P' := fun m => (h m).bind fun r e => hf r.1 e r.2
theorem Under.any (p : Coordinator G α) : Under b p fun _ => True := fun m => Always.any (p m)
theorem Under.pure {a : α} {P : α → Prop} (h : P a) : Under b (Pure.pure a : Coordinator G α) P := fun _ => h
theorem Under.hear (v : View G) : Under b (askCorrupt v) (·.fast = b) := fun _ _ e => e
theorem sessions (t : Task G) (br i S c) (n : ℕ) : ∀ p signed, Under b (forgetCommands (Recording.sessions t br i S c n p signed)) fun y => ∀ w ∈ y.2, w.fast = b := by
  induction n with
  | zero => exact fun _ _ => .pure nofun
  | succ n ih =>
    intro p signed
    rw [Real.dropSessions_succ]
    refine (Under.hear _).bind fun a e => ?_
    rcases a.request.filter _ with _ | y
    · exact .pure nofun
    refine (Under.any _).bind fun r _ => ?_
    rcases r with f | r
    · exact .pure nofun
    exact (Under.any _).bind fun _ _ => (ih _ _).bind fun q h => .pure fun w hw => (List.mem_cons.1 hw).elim (fun e' => e' ▸ e) (h w)
theorem batch (S : List (Party G)) (i key K n) : Under b (forgetCommands (Recording.batch S i key K n)) fun y => ∀ w ∈ y.2, w.fast = b := by
  rw [Recording.batch, drop_bind]
  refine (Under.any _).bind fun y _ => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact .pure nofun
  dsimp only
  rw [drop_bind]
  refine (Under.any _).bind fun y _ => ?_
  rcases y with y | ⟨_ | p, c, l⟩
  exacts [.pure nofun, .pure nofun, sessions _ _ _ _ _ _ _ _]
theorem batches (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Under b (forgetCommands (firstBatches key K n p)) fun y => ∀ w ∈ y.2, w.fast = b := by
  induction n with
  | zero => exact fun _ => .pure nofun
  | succ n ih =>
    intro p
    rw [firstBatches, drop_bind]
    refine (Under.any _).bind fun a _ => ?_
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact .pure nofun
    · exact .pure nofun
    simp only [drop_bind, drop_pure]
    refine Under.bind (batch _ _ _ _ _) fun y h => Under.bind (ih _) fun r h' => Under.pure fun w hw => ?_
    exact (List.mem_append.1 hw).elim (h w) (h' w)
theorem network_kind (D : Driver G) (n : ℕ) : Always (fun _ _ => True) (network D n ()) fun o => ∀ w ∈ o.2.1, w.fast = D.fast := by
  rw [network, Cheaters.withRecords]
  refine Always.bind (P := fun y => ∀ w ∈ y.2, w.fast = D.fast) ?_ fun ⟨_, ws⟩ h => (Always.any _).bind fun _ _ => show ∀ w ∈ ws, w.fast = D.fast from h
  rw [besideT_drop]
  have u : Under D.fast (forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))))
      fun y => ∀ w ∈ y.2.2, w.fast = D.fast := by
    simp only [drop_bind, drop_pure]
    exact (Under.any _).bind fun _ _ => Under.bind (batches _ _ _ _) fun _ h => Under.pure h
  refine Always.bind ((u {}).serve (fun x s => ?_) _) fun _ h => h
  rcases x with x | x
  · exact Always.map fun _ => trivial
  · exact Always.ite (Always.map fun _ => rfl) (by unfold FaithfulState.answer; refine Always.via ?_ _; exact Always.map fun _ => rfl)
theorem kinds (D : Driver G) (n : ℕ) (g : Oracles) {H : (x : Move G) → σ → X (x.Reply × σ)} (z : σ) :
    ∀ r ∈ (fixed g ((network D n ()).serve H z)).support, ∀ w ∈ r.1.2.1, w.fast = D.fast :=
  ((network_kind D n).serve (fun x s => Always.any (H x s)) z).fixed g
end MoulinHelped.Live.Kind
