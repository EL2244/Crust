import Block.Proof.Many.Goal
/-! # Many keys from one -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Finset
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {C : Finset ℕ} {α : Type}

def first (C : Finset ℕ) (k : List Pair) : Cfg G Q := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨k, 0⟩), .init _⟩
def seen (C : Finset ℕ) : Unit × (ℕ → Option Machine) := ((), fun i => if i ∈ C then some .init else none)
theorem tidy_first (k) : Tidy (· ∈ C) (first C k : Cfg G Q) := by
  have st (i n c) : ¬ (first C k : Cfg G Q).log.Started i n c := by simp [first, Log.Started]
  exact ⟨funext fun i => by simp [first, Log.Corrupt], nofun, Nat.zero_le _, nofun, fun _ h => (h rfl).elim, fun _ _ _ => rfl,
    fun _ _ _ => ⟨rfl, rfl, nofun⟩, fun _ => ⟨nofun, nofun⟩, fun i n c _ h => (st i n c h).elim, nofun, by simp [first, Log.Noted], nofun,
    fun _ h => (h rfl).elim⟩
theorem tied_first {k k' : List Pair} (h : ∀ j, j ≠ g → k'.getD j 0 = k.getD j 0) : Tied (· ∈ C) g (first C k : Cfg G Q) (first C k')
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, k.getD g 0), .init _⟩ :=
  ⟨tidy_first _, rfl, ⟨fun _ _ _ => rfl, fun _ _ => .refl, fun _ _ => .refl, rfl, rfl⟩, rfl, rfl, rfl, h, fun _ _ => rfl,
    fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, fun _ _ => .refl, fun _ _ => .refl, rfl, rfl⟩, ⟨.inr ⟨rfl, Nat.zero_le _⟩, le_rfl⟩, rfl, rfl, fun _ _ _ => rfl,
    funext fun i => by simp [Log.Corrupt], by simp [Log.Started], by simp [Log.Noted], by simp [first, Log.Started],
    by simp [Log.Noted], rfl, le_rfl⟩
theorem runs (p : Prog (Move (many G Q)) Move.Reply α) {w u : Cfg G Q} {r} (H : Tied (· ∈ C) g w u r) :
    Sim (fun a b => a.1 = b.1 ∧ Tied (· ∈ C) g a.2 b.2.1 b.2.2) (p.serve (capped _ Q).answer w)
      (p.serve (fun x z => (fun r => (r.1.1, r.1.2, r.2)) <$> (keyHost g x z.1).serve (model Q).answer z.2) (u, r)) :=
  Sim.serve (Rel := fun w (z : _ × _) => Tied (· ∈ C) g w z.1 z.2) (fun x _ _ _ H => (move H x).right fun _ _ t => .ret t) p (.none p 0) H
theorem many_play (A : Adversary (many G Q) α) : (capped _ Q).play C A =
    .draw (each G fun _ => Stock.key) fun k => (A (seen C)).serve (capped _ Q).answer (first C (.ofFn k)) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  show Prog.serve _ _ _ = _
  unfold seen first; congr!
theorem one_play (g : ℕ) (A : Adversary (many G Q) α) : (model Q).play C (atKey g C A) = .draw Stock.key fun s =>
    .draw (each G fun _ => Stock.key) fun k => (fun r => (r.1, r.2.2)) <$> (A (seen C)).serve
      (fun x z => (fun r => (r.1.1, r.1.2, r.2)) <$> (keyHost g x z.1).serve (model Q).answer z.2)
      (first C (.ofFn k), ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩) := by
  refine congrArg (Prog.draw _) (funext fun s => congrArg (Prog.draw _) (funext fun k => ?_))
  show Prog.serve _ (Prod.fst <$> _) _ = _
  rw [serve_map, Prog.serve_serve, Functor.map_map]; rfl
/-- The two games run in step, and end in related states. -/
theorem plays (g : Fin G) (A : Adversary (many G Q) α) :
    Sim (fun a b => a.1 = b.1 ∧ ∃ u, Tied (· ∈ C) g a.2 u b.2) ((capped _ Q).play C A) ((model Q).play C (atKey g C A)) := by
  rw [many_play, one_play]
  refine .same (p := .draw Stock.key fun s => .draw (each G fun _ => Stock.key) fun k =>
    (A (seen C)).serve (capped _ Q).answer (first C (.ofFn (update k g s)))) ?_ fun σ h t => ?_
  swap; · simp only [lawWith]; rw [PMF.each_update _ G g]
  · refine .draw _ fun s => .draw _ fun k => ?_
    have H : Tied (· ∈ C) g (first C (.ofFn (update k g s)) : Cfg G Q) (first C (.ofFn k)) _ := tied_first fun j h => by
      by_cases e : j < G
      · simp [e, update_of_ne (show (⟨j, e⟩ : Fin G) ≠ g from fun a => h (congrArg Fin.val a))]
      · simp [e]
    rw [show (List.ofFn (update k g s)).getD g 0 = s by simp] at H
    exact (runs _ H).right fun a b t => .ret ⟨t.1, _, t.2⟩
theorem tidy_play (A : Adversary (many G Q) α) : Sim (fun a b => a = b ∧ Tidy (· ∈ C) a.2) ((capped _ Q).play C A) ((capped _ Q).play C A) := by
  rw [many_play]
  exact .draw _ fun k => (runs _ (tied_first (g := 0) fun _ _ => rfl)).surely fun _ _ t => t.2.tidy
/-- A goal that is met under a born key costs a sum over the keys, if it passes from the one game to the other. -/
theorem by_keys (E : Env Oracle Oracle.Answer) (A : Adversary (many G Q) α) {β : Type} (ask : α → Ora β) (origin : α → Holding τ)
    (win : α → β → Cfg G Q → Prop) (win' : α → β → Config (scheme Q) → Prop) (born : ∀ a b w, win a b w → w.log.Born (origin a))
    (pass : ∀ g w u r a b, Tied (· ∈ C) g w u r → BornAt g w (origin a) → win a b w → win' a b r) :
    (capped _ Q).adv E C (fun a w => (win a · w) <$> ask a) A ≤
      ∑ g ∈ range G, (model Q).adv E C (fun a r => (win' a · r) <$> ask a) (atKey g C A) := by
  let q := ((capped _ Q).play C A).bind fun r => (r, ·) <$> ask r.1
  have e (P : α → β → Cfg G Q → Prop) : q.bind (fun b => .ret (P b.1.1 b.2 b.1.2)) = ((capped _ Q).play C A).bind fun r => (P r.1 · r.2) <$> ask r.1 := by
    simp only [q, Prog.bind_assoc, Prog.map_eq, Prog.bind_ret_left]
  have one : (((capped _ Q).play C A).bind fun r => (win r.1 · r.2) <$> ask r.1).Le
      (q.bind fun b => .ret (∃ g ∈ range G, win b.1.1 b.2 b.1.2 ∧ BornAt g b.1.2 (origin b.1.1))) := by
    rw [e fun a b w => ∃ g ∈ range G, win a b w ∧ BornAt g w (origin a)]
    refine (tidy_play A).1 _ _ ?_
    rintro a _ ⟨rfl, T⟩
    exact .bind fun b => .ret fun h => let ⟨g, m, x⟩ := T.born (born _ _ _ h); ⟨g, m, h, x⟩
  refine (one.pr E).trans ((pr_le_sum E q (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q) _
    (fun g b => win b.1.1 b.2 b.1.2 ∧ BornAt g b.1.2 (origin b.1.1)) (range G) fun _ _ => id).trans (sum_le_sum fun g m => ?_))
  rw [e fun a b w => win a b w ∧ BornAt g w (origin a)]
  refine Prog.Le.pr E ((plays ⟨g, mem_range.1 m⟩ A).1 _ _ ?_)
  rintro ⟨a, w⟩ ⟨_, r⟩ ⟨rfl, u, H⟩
  exact .bind fun b => .ret fun h => pass g w u r a b H h.2 h.1
omit kit in
theorem manyKeys : ManyKeys := fun G Q C A => by
  have := by_keys (C := C) (.random Oracle.law) A (fun f => (scheme Q).verify () f.origin.key f.msg f.sig) (·.origin)
    (fun f ok w => (ok ∧ (capped _ Q).Protects w.log true f.origin) ∧ (capped _ Q).New w.log w.log.Answered true 4 f)
    (fun f ok r => (ok ∧ (model Q).Protects r.log true f.origin) ∧ (model Q).New r.log r.log.Answered true 4 f) (fun _ _ _ h => h.1.2.1)
    fun g w u r f ok H b h => ⟨⟨h.1.1, H.protects b h.1.2⟩, H.new (fun _ _ => Exists.imp fun _ => H.released) h.2⟩
  unfold forgeryMany forgery
  convert this using 2
  · funext f w; exact bind_assoc ..
  · congr 1
end Block.Many
