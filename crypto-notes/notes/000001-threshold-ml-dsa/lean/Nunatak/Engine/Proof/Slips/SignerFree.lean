import Nunatak.Engine.Statement.Sim
import Common.Tools.Law
import Common.Tools.Prog
/-! # The engine as a program over the operations of its hook

The engine reads its surroundings through four operations: an oracle call, a read of a seed, a step of signing and the joining
of a batch. Here each operation is a call, whose answer also gives the keys of the hidden seeds after it. The engine over any
hook is this one program with its calls answered by the hook. So two hooks that answer each operation alike give one run. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- An operation of a hook. -/
inductive Op (W : World) (F : Field₂) (M : EtaMac)
  | ora (y : W.Q ⊕ Call F M)
  | src (p : Party) (o : Option Request) (sd : Sid)
  | sign (x : Protocol.Ask M)
  | settle (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M)
variable {W : World} {F : Field₂} {M : EtaMac} {Q : Type} {R : Q → Type} {σ α : Type}
/-- The value that an operation gives. -/
abbrev Op.Val : Op W F M → Type
  | .ora y => Two W.R (Call.Reply F M) y | .src .. => Seed F M | .sign x => x.Reply | .settle .. => List ℕ
/-- The answer to an operation: its value and the keys of the hidden seeds after it. -/
abbrev Op.Ans (o : Op W F M) : Type := o.Val × List B32
/-- The hook whose operations are calls. Its state is the list of keys that the last answer gave. -/
def freeHook (W : World) (F : Field₂) (M : EtaMac) : Hook F M W (Op W F M) Op.Ans (List B32) where
  ora y _ := call (R := Op.Ans) (.ora y)
  hiddenKeys l := l
  src p o sd _ := call (R := Op.Ans) (.src p o sd)
  sign x _ := call (R := Op.Ans) (.sign x)
  settle seed rq sd z _ := Prod.swap <$> call (R := Op.Ans) (.settle seed rq sd z)
variable (h : Hook F M W Q R σ)
/-- An operation as the hook does it. -/
def opOf : (o : Op W F M) → σ → Prog Q R (o.Val × σ)
  | .ora y, s => h.ora y s | .src p o sd, s => h.src p o sd s | .sign x, s => h.sign x s
  | .settle seed rq sd z, s => Prod.swap <$> h.settle seed rq sd z s
/-- A value and a state, with the keys of the state beside the value. -/
def keyed (r : α × σ) : (α × List B32) × σ := ((r.1, h.hiddenKeys r.2), r.2)
/-- The host that answers the operations as the hook does. -/
def opsOf (o : Op W F M) (s : σ) : Prog Q R (o.Ans × σ) := keyed h <$> opOf h o s

theorem ora_free (y : W.Q ⊕ Call F M) (l : List B32) (s : σ) :
    ((freeHook W F M).ora y l).serve (opsOf h) s = keyed h <$> h.ora y s := serve_call _ _ _
theorem src_free (p : Party) (o : Option Request) (sd : Sid) (l : List B32) (s : σ) :
    ((freeHook W F M).src p o sd l).serve (opsOf h) s = keyed h <$> h.src p o sd s := serve_call _ _ _
theorem sign_free (x : Protocol.Ask M) (l : List B32) (s : σ) :
    ((freeHook W F M).sign x l).serve (opsOf h) s = keyed h <$> h.sign x s := serve_call _ _ _
theorem settle_free (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (l : List B32) (s : σ) :
    ((freeHook W F M).settle seed rq sd z l).serve (opsOf h) s =
      (fun r => ((h.hiddenKeys r.1, r.2), r.1)) <$> h.settle seed rq sd z s := by
  show (Prod.swap <$> call (R := Op.Ans) (Op.settle seed rq sd z)).serve (opsOf h) s = _
  rw [serve_map, serve_call]
  simp only [opsOf, opOf, Functor.map_map]
  rfl
theorem seq_free {β γ δ ε : Type} {p : Prog (Op W F M) Op.Ans β} {q : Prog Q R γ} {j : γ → β × σ} {s : σ}
    {f : β → Prog (Op W F M) Op.Ans δ} {g : γ → Prog Q R ε} {k : ε → δ × σ} (hp : p.serve (opsOf h) s = j <$> q)
    (hf : ∀ r, (f (j r).1).serve (opsOf h) (j r).2 = k <$> g r) : (p >>= f).serve (opsOf h) s = k <$> (q >>= g) := by
  rw [serve_seq, hp, bind_map_left, map_bind, funext hf]
theorem seq_keyed {β δ ε : Type} {p : Prog (Op W F M) Op.Ans (β × List B32)} {q : Prog Q R (β × σ)} {s : σ}
    {f : β × List B32 → Prog (Op W F M) Op.Ans δ} {g : β × σ → Prog Q R ε} {k : ε → δ × σ}
    (hp : p.serve (opsOf h) s = keyed h <$> q)
    (hf : ∀ a s', (f (a, h.hiddenKeys s')).serve (opsOf h) s' = k <$> g (a, s')) :
    (p >>= f).serve (opsOf h) s = k <$> (q >>= g) := seq_free h hp fun r => hf r.1 r.2
theorem seq_sample {β δ ε : Type} (l : PMF β) {s : σ} {f : β → Prog (Op W F M) Op.Ans δ} {g : β → Prog Q R ε} {k : ε → δ × σ}
    (hf : ∀ a, (f a).serve (opsOf h) s = k <$> g a) : (sample l >>= f).serve (opsOf h) s = k <$> (sample l >>= g) :=
  congrArg (Prog.draw l) (funext hf)
theorem ite_free {δ ε : Type} {c : Prop} {_ : Decidable c} {p p' : Prog (Op W F M) Op.Ans δ} {q q' : Prog Q R ε} {k : ε → δ × σ}
    {s : σ} (h₁ : c → p.serve (opsOf h) s = k <$> q) (h₂ : ¬ c → p'.serve (opsOf h) s = k <$> q') :
    (if c then p else p').serve (opsOf h) s = k <$> (if c then q else q') := by
  split; exacts [h₁ ‹_›, h₂ ‹_›]
theorem run_free (p : Ask F M α) (s : σ) :
    ((freeHook W F M).run p (h.hiddenKeys s)).serve (opsOf h) s = keyed h <$> h.run p s := by
  unfold Hook.run
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact seq_sample h l fun a => ih a s
  | ask x k ih => exact seq_keyed h (ora_free h (.inr x) _ s) fun a s' => ih a s'
theorem olds_free (p : Party) (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (s : σ) :
    (l.foldlM (fun (acc : List (Sid × Seed F M) × List B32) (x : Sid × Fin cap) => do
      let (v, s) ← (freeHook W F M).src p none x.1 acc.2
      pure (acc.1 ++ [(x.1, v)], s)) (acc, h.hiddenKeys s)).serve (opsOf h) s =
    keyed h <$> l.foldlM (fun (acc : List (Sid × Seed F M) × σ) (x : Sid × Fin cap) => do
      let (v, s) ← h.src p none x.1 acc.2
      pure (acc.1 ++ [(x.1, v)], s)) (acc, s) := by
  induction l generalizing acc s with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact seq_keyed h (seq_keyed h (src_free h _ _ _ _ _) fun _ _ => rfl) fun a s' => ih a s'
theorem fetch_free (p : Party) (rq : Request) (sd : Sid) (l : List B32) (s : σ) :
    ((freeHook W F M).fetch p rq sd l).serve (opsOf h) s = keyed h <$> h.fetch p rq sd s := by
  unfold Hook.fetch
  refine seq_keyed h (src_free h _ _ _ _ _) fun _ s' => ?_
  dsimp only
  refine seq_keyed h (olds_free h p rq.plan.old [] s') fun _ _ => ?_
  dsimp only
  rw [serve_pure, map_pure, keyed]
theorem seedsZ_free (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (l : List B32) (s : σ) :
    ((freeHook W F M).seedsZ c rq sd z l).serve (opsOf h) s =
      (fun r => ((r.1, r.2.1, h.hiddenKeys r.2.2), r.2.2)) <$> h.seedsZ c rq sd z s :=
  seq_keyed h (seq_keyed h (fetch_free h _ _ _ _ _) fun _ _ => seq_keyed h (fetch_free h _ _ _ _ _) fun _ _ =>
    seq_keyed h (fetch_free h _ _ _ _ _) fun _ _ => rfl) fun _ _ => rfl
theorem seq_seeds {δ ε : Type} (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (l : List B32) (s : σ)
    {f : (Piece → Sid → Seed F M) × RState F M × List B32 → Prog (Op W F M) Op.Ans δ}
    {g : (Piece → Sid → Seed F M) × RState F M × σ → Prog Q R ε} {k : ε → δ × σ}
    (hf : ∀ seed z' s', (f (seed, z', h.hiddenKeys s')).serve (opsOf h) s' = k <$> g (seed, z', s')) :
    ((freeHook W F M).seedsZ c rq sd z l >>= f).serve (opsOf h) s = k <$> (h.seedsZ c rq sd z s >>= g) :=
  seq_free h (seedsZ_free h c rq sd z l s) fun r => hf r.1 r.2.1 r.2.2
/-- An answer and the two states, with the keys of the hook's state in its place and the state itself beside. -/
def keyedZ (r : α × (RState F M × σ)) : (α × (RState F M × List B32)) × σ := ((r.1, (r.2.1, h.hiddenKeys r.2.2)), r.2.2)
theorem takeBody_free (z : RState F M) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (r : Run F M) (b : Body F)
    (s : σ) : (z.takeBody (freeHook W F M) A c piece i r b (h.hiddenKeys s)).serve (opsOf h) s =
      keyedZ h <$> z.takeBody h A c piece i r b s := by
  unfold RState.takeBody
  split
  · refine ite_free h (fun _ => ?_) fun _ => rfl
    refine seq_seeds h _ _ _ _ _ _ fun seed z s => seq_keyed h (run_free h _ _) fun ⟨out, st⟩ s => ?_
    cases out with
    | none => rfl
    | some o =>
      exact ite_free h (fun _ => ite_free h (fun _ => seq_free h (settle_free h _ _ _ _ _ _) fun _ => rfl) fun _ => rfl)
        fun _ => rfl
  · rfl
/-- **The engine over a hook is the engine over the operations, answered by the hook.** -/
theorem engine_free (A : Mat) (c : Corruption) (piece : Party → ModPair) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M)
    (s : σ) : (engine (freeHook W F M) A c piece x (z, h.hiddenKeys s)).serve (opsOf h) s =
      keyedZ h <$> engine h A c piece x (z, s) := by
  rcases x with y | x
  · refine seq_keyed h (ora_free h _ _ _) fun _ _ => ?_
    rcases y with y | y
    · rfl
    · cases y <;> rfl
  cases x with
  | start plan => exact ite_free h (fun _ => rfl) fun _ => rfl
  | join plan n₁ =>
    exact ite_free h (fun _ => seq_sample h _ fun n => seq_keyed h (ora_free h _ _ _) fun _ _ =>
      seq_seeds h _ _ _ _ _ _ fun _ _ _ => rfl) fun _ => rfl
  | adopt i n₂ =>
    simp only [engine]; split
    · exact ite_free h (fun _ => seq_keyed h (ora_free h _ _ _) fun _ _ => seq_seeds h _ _ _ _ _ _ fun _ _ _ => rfl) fun _ => rfl
    · rfl
  | deal rq t₁ t₂ =>
    exact ite_free h (fun _ => seq_keyed h (ora_free h _ _ _) fun _ _ => seq_seeds h _ _ _ _ _ _ fun _ _ _ =>
      ite_free h (fun _ => seq_keyed h (run_free h _ _) fun _ _ => rfl) fun _ => rfl) fun _ => rfl
  | part i x mac =>
    simp only [engine]; split
    · split
      · refine ite_free h (fun _ => ?_) fun _ => rfl
        refine seq_seeds h _ _ _ _ _ _ fun _ _ _ => ?_
        cases x
        all_goals
          refine seq_keyed h (run_free h _ _) fun _ _ => ite_free h (fun _ => ?_) fun _ => rfl
          refine seq_keyed h (run_free h _ _) fun _ _ => ite_free h (fun _ => ?_) fun _ => rfl
          exact seq_keyed h (run_free h _ _) fun ⟨_, _⟩ _ => rfl
      · rfl
    · rfl
  | body i b =>
    simp only [engine]; split
    · split
      · exact ite_free h (fun _ => takeBody_free h _ _ _ _ _ _ _ _) fun _ => rfl
      · rfl
    · rfl
  | relay i =>
    simp only [engine]; split
    · split
      · refine ite_free h (fun _ => rfl) fun _ => ?_
        split
        · split
          · exact ite_free h (fun _ => takeBody_free h _ _ _ _ _ _ _ _) fun _ => rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | sign x =>
    cases x
    all_goals first
      | rfl
      | exact seq_keyed h (sign_free h _ _ _) fun _ _ => rfl
  | spoil i =>
    simp only [engine]; split
    · exact ite_free h (fun _ => rfl) fun _ => rfl
    · rfl
  | view i => rfl
  | onlineKey i =>
    simp only [engine]; split
    · split
      · exact seq_seeds h _ _ _ _ _ _ fun _ _ _ => rfl
      · rfl
    · rfl
/-- A whole run of a program under the engine over a hook, as a program over the operations answered by the hook. -/
theorem serve_free (A : Mat) (c : Corruption) (piece : Party → ModPair)
    (p : Prog ((W.Q ⊕ Call F M) ⊕ RAsk F M) (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M)) α) (z : RState F M) (s : σ) :
    (p.serve (engine (freeHook W F M) A c piece) (z, h.hiddenKeys s)).serve (opsOf h) s =
      keyedZ h <$> p.serve (engine h A c piece) (z, s) := by
  induction p generalizing z s with
  | ret a => rfl
  | draw l k ih => exact seq_sample h l fun a => ih a z s
  | ask x k ih => exact seq_free h (engine_free h A c piece x z s) fun r => ih r.1 r.2.1 r.2.2
end Nunatak.Engine.Slips.Signer
