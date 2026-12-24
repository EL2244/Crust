import Refine.Flat203.Proof.Tape
import Common.Oracle
/-! # A check under a fixed hash -/
noncomputable section
namespace Refine.Flat203
open Classical Common Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3

/-- The outcome of a program whose calls g answers. -/
def ev {C V β : Type} (g : C → V) : Prog C (fun _ => V) (Option β) → Option β
  | .ret o => o
  | .draw _ _ => none
  | .ask c k => ev g (k (g c))
/-- The program draws no coin. -/
def Plain {C V α : Type} : Prog C (fun _ => V) α → Prop
  | .ret _ => True
  | .draw _ _ => False
  | .ask _ k => ∀ v, Plain (k v)

theorem Plain.bind {C V α β : Type} {k : α → Prog C (fun _ => V) β} (hk : ∀ a, Plain (k a)) :
    ∀ {p : Prog C (fun _ => V) α}, Plain p → Plain (p.bind k)
  | .ret a, _ => hk a
  | .draw _ _, h => h.elim
  | .ask _ _, h => fun v => Plain.bind hk (h v)
theorem ev_bind {C V β γ : Type} (g : C → V) (k : β → Prog C (fun _ => V) (Option γ)) :
    ∀ p : Prog C (fun _ => V) (Option β), ev g (p.bind fun r => r.elim (.ret none) k) = (ev g p).bind fun x => ev g (k x)
  | .ret none => rfl
  | .ret (some _) => rfl
  | .draw _ _ => rfl
  | .ask c n => ev_bind g k (n (g c))
/-- A program with no coin, whose calls pass through h to a fixed function, accepts exactly if its outcome is a value. -/
theorem leaves_iff {C C' V β Z : Type} {W : Z → Type} (h : C → C') (G : C' → V) :
    ∀ {p : Prog C (fun _ => V) (Option β)}, Plain p →
      (Leaves id ((((· ≠ none) <$> p).via fun c => call (R := fun _ => V) (h c)).via fun c => (pure (G c) : Prog Z W V)) ↔
        (ev (G ∘ h) p).isSome)
  | .ret o, _ => by
    show (o ≠ none) ↔ o.isSome
    cases o <;> simp
  | .draw _ _, hp => hp.elim
  | .ask c k, hp => leaves_iff h G (p := k (G (h c))) (hp (G (h c)))

variable [F : Frame] (g : Cell Srt → Val) {A B : Type}
/-- What a step gives under g. -/
def on (a : Act A) (t : Tx) : Option (A × Tx) := ev g (a t)
theorem on_pure (x : A) (t : Tx) : on g (pure x) t = some (x, t) := rfl
theorem on_refuse (t : Tx) : on g (refuse : Act A) t = none := rfl
theorem on_bind (a : Act A) (k : A → Act B) (t : Tx) : on g (a >>= k) t = (on g a t).bind fun x => on g (k x.1) x.2 :=
  ev_bind g (fun x : A × Tx => k x.1 x.2) (a t)
theorem on_need (p : Prop) (t : Tx) : on g (need p) t = if p then some ((), t) else none := by
  unfold need; split <;> rfl

/-- The step draws no coin. -/
def PlainAct (a : Act A) : Prop := ∀ t, Plain (a t)
theorem PlainAct.pure (x : A) : PlainAct (pure x : Act A) := fun _ => trivial
theorem PlainAct.refuse : PlainAct (refuse : Act A) := fun _ => trivial
theorem PlainAct.bind {a : Act A} {k : A → Act B} (h : PlainAct a) (hk : ∀ x, PlainAct (k x)) : PlainAct (a >>= k) :=
  fun t => Plain.bind (fun r => by cases r; exacts [trivial, hk _ _]) (h t)
theorem PlainAct.need (p : Prop) : PlainAct (need p) := by
  unfold Aggregate.Flat3.need; split; exacts [.pure _, .refuse]
theorem PlainAct.hint (n : ℕ) : PlainAct (Aggregate.Flat3.hint n) := fun _ => trivial
theorem PlainAct.absorb (w : List Word) : PlainAct (Aggregate.Flat3.absorb w) := fun _ => trivial
theorem PlainAct.recv (n : ℕ) : PlainAct (recv n) := (PlainAct.hint n).bind fun w => (PlainAct.absorb w).bind fun _ => .pure _
theorem PlainAct.draws {C : Type} (b : ℕ) (d : Decode C) : PlainAct (draws b d) :=
  (PlainAct.recv _).bind fun _ _ => by split; exacts [fun _ => trivial, trivial]
theorem PlainAct.mapM {f : A → Act B} (h : ∀ x, PlainAct (f x)) (l : List A) : PlainAct (l.mapM f) := by
  have : ∀ (l : List A) acc, PlainAct (List.mapM.loop f l acc) := fun l => by
    induction l with
    | nil => exact fun _ => .pure _
    | cons a l ih => exact fun _ => (h a).bind fun _ => ih _
  exact this l []
theorem PlainAct.foldlM {f : B → A → Act B} (h : ∀ b x, PlainAct (f b x)) : ∀ (l : List A) b, PlainAct (l.foldlM f b)
  | [], _ => .pure _
  | a :: l, b => (h b a).bind fun _ => PlainAct.foldlM h l _
theorem PlainAct.beside (a) : PlainAct (beside a) := (PlainAct.hint _).bind fun _ => .pure _
theorem PlainAct.paired : ∀ l, PlainAct (paired l)
  | [] => .pure _
  | [a] => (PlainAct.beside a).bind fun _ => .pure _
  | a :: b :: l => by
    rw [Aggregate.Flat3.paired]
    split
    · exact (PlainAct.paired l).bind fun _ => .pure _
    · exact (PlainAct.beside a).bind fun _ => (PlainAct.paired (b :: l)).bind fun _ => .pure _
theorem PlainAct.hashLeaf (tree x) : PlainAct (hashLeaf tree x) := fun _ _ => trivial
theorem PlainAct.hashNode (tree h x) : PlainAct (hashNode tree h x) := fun _ _ => trivial
theorem PlainAct.climb (tree depth rows root) : PlainAct (climb tree depth rows root) :=
  (PlainAct.mapM (PlainAct.hashLeaf _) _).bind fun _ =>
    (PlainAct.foldlM (fun k _ => (PlainAct.paired k).bind fun _ => .mapM (PlainAct.hashNode _ _) _) _ _).bind fun _ => .need _
theorem PlainAct.playOn (p : Plan) {next : A → (ℕ → Dig) → Act B} (hn : ∀ a r, PlainAct (next a r)) :
    ∀ (q : Iop F.Row A) ss gs roots, PlainAct (playOn p next q ss gs roots) := by
  intro q
  induction q with
  | done o => intro ss gs roots; rw [Aggregate.Flat3.playOn]; cases o; exacts [.refuse, hn _ _]
  | read i t xs k ih =>
    intro ss gs roots
    rw [Aggregate.Flat3.playOn]
    exact (PlainAct.mapM (fun _ => (PlainAct.hint _).bind fun _ => .pure _) _).bind fun _ =>
      (PlainAct.climb _ _ _ _).bind fun _ => ih _ _ _ _
  | send M k ih =>
    intro ss gs roots
    rw [Aggregate.Flat3.playOn.eq_def]
    split <;> first | exact .refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [(PlainAct.recv _).bind fun _ => ih _ _ _ _, .refuse]
  | commit i M k ih =>
    intro ss gs roots
    rw [Aggregate.Flat3.playOn.eq_def]
    split <;> first | exact .refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [(PlainAct.recv _).bind fun _ => ih _ _ _ _, .refuse]
  | chal C μ k ih =>
    intro ss gs roots
    rw [Aggregate.Flat3.playOn.eq_def]
    split <;> first | exact .refuse | contradiction | skip
    rename_i h; cases h
    split; exacts [(PlainAct.draws _ _).bind fun _ => ih _ _ _ _, .refuse]

end Refine.Flat203
