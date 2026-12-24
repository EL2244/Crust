import Moulin.Proof.Signer.U.GEndNext
import Moulin.Proof.Signer.U.GEndTells
open Common Moulin.Proof.Box MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {α β : Type}

abbrev Hush (p : Boxed α) : Prop := Tells (fun _ _ _ => False) p
namespace Hush
theorem bind {p : Boxed α} {f : α → Boxed β} (hp : Hush p) (hf : ∀ a, Hush (f a)) : Hush (p >>= f) :=
  Tells.bind hp hf fun _ _ _ h => h.elim
theorem map {p : Boxed α} {f : α → β} (hp : Hush p) : Hush (f <$> p) := Tells.map (hp.mono fun _ _ _ h => h)
theorem tells {p : Boxed α} (hp : Hush p) {S : α → ℕ → Ent → Prop} : Tells S p := hp.mono fun _ _ _ h => h.elim
theorem key (cls : Class) : Hush (call (Call.key cls) : Boxed _) := fun _ => ⟨trivial, fun _ _ e => e.elim⟩
theorem quiet (of : ℕ) (x : Step) (d : x.Value) (hx : ∀ u, x = .use u → ∀ w, ¬ Loud ⟨u, w⟩) :
    Hush (under of x d) := Tells.under_quiet_of of x d hx
theorem step (of : ℕ) (x : Step) (d : x.Value) (hx : ∀ u, x ≠ .use u) : Hush (under of x d) :=
  quiet of x d fun u e => absurd e (hx u)
theorem moveIn (of no : ℕ) (rid : Dig) : Hush (MoulinUnaided.Box.moveIn of no rid) := by
  unfold MoulinUnaided.Box.moveIn
  exact bind (step _ _ _ nofun) fun _ => bind (step _ _ _ nofun) fun _ => bind (step _ _ _ nofun) fun _ =>
    bind (Tells.boxed _) fun _ => Tells.pure _
theorem each {n : ℕ} {f : Fin n → Boxed α} (h : ∀ j, Hush (f j)) : Hush (Common.each n f) :=
  (Tells.each n h).mono fun _ _ _ ⟨_, e⟩ => e
end Hush

theorem later_adds (x : MoulinUnaided.Box.Call G) (v : x.Reply) (s s' : State G) (l : Book) : Book.Later l (adds x v s s' l) := by
  have refl : Book.Later l l := fun e he => ⟨e, he, .inl rfl⟩
  unfold adds
  split
  · split
    · split
      · exact fun e he => ⟨e, List.mem_append_left _ he, .inl rfl⟩
      · exact refl
    · exact refl
  · split
    · split
      · split_ifs
        · refine fun e he => ⟨_, List.mem_map_of_mem he, ?_⟩
          split_ifs; exacts [.inr rfl, .inl rfl]
        · exact refl
      · exact refl
    · exact refl
  · exact refl

theorem step_of {t : Trio G} (I : Inv t) (x : MoulinUnaided.Box.Call G) {p : Boxed (x.Reply × Sim G)} {f : ℕ → Prop}
    (hK : Yields (fun r => Keeps t.1.1 r.2 f ∧ ∀ c u a' i, f c → r.2.s.led c = some (u, a') → a'.attempts.Late i →
      LateOk r.2 (adds x r.1 t.1.1.s r.2.s t.2.1) c u a' i) p)
    (hT : Tells (fun r κ E => FirstOk r.2 κ E ∧ ThirdOk r.2 (adds x r.1 t.1.1.s r.2.s t.2.1) κ E) p) :
    ∀ r ∈ (fixed O (lifted t p)).support, Inv r.2 := by
  intro r hr
  rw [lifted, fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨K, hf⟩ := Yields.served hK O (boxL G) _ r' hr'
  exact Inv.next I K (later_adds x _ _ _ _) hf fun κ E e l => Tells.sound hT O _ _ r' hr' κ E e l

theorem Moves.weaken {s s' : State G} {f f' : ℕ → Prop} (h : Moves s s' f) (hf : ∀ c, f c → f' c) : Moves s s' f' :=
  ⟨h.runs, fun c a e => let ⟨b, hb, e1, e2, e3, e4, e5, e6, o, w⟩ := h.waves c a e
    ⟨b, hb, e1, e2, e3, e4, e5, e6, o, fun n => w fun y => n (hf c y)⟩, h.new⟩

theorem play_step {t : Trio G} (F : t.1.Facts O) (I : Inv t) (x : MoulinUnaided.Box.Call G) (hx : ∀ c, ¬ Fresh x c) :
    ∀ r ∈ (fixed O (lifted t (t.1.1.play x))).support, Inv r.2 := by
  refine step_of (f := fun _ => False) I x (Yields.play ((answer_moves x t.1.1.s).mono fun o h => ⟨?_, fun _ _ _ _ e => e.elim⟩))
    (Tells.map (Tells.boxed _))
  exact Keeps.of_moves F (h.weaken fun c y => hx c y) fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩
end Moulin.Proof.FirmUp.End
