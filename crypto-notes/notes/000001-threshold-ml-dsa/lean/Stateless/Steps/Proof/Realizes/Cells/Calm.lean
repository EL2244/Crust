import Stateless.Steps.Proof.Realizes.Claims
import Stateless.Steps.Proof.Realizes.Cells.Touch
/-! # What the ideal answers read

No answer reads a salt or a key `Δ`, only the issue and the test of a MAC read its cell or change the MACs that were given and
tested, and each answer makes at most `Op.cost` counted calls. -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open Nunatak.Engine (B32 B64)
variable {P : Setup} {α β : Type}

/-- The cells that no answer reads. -/
def Hidden : Base P → Prop | .inr (.inr (.salt _)) | .inr (.inr (.delta _)) => True | _ => False
/-- The cells of MACs. -/
def isMac : Base P → Bool | .inr (.inr (.mac _)) => true | _ => false
/-- The calls that count. -/
def counted : Base P → Bool | .inl x => x.counts | _ => false
/-- The program reads no cell and makes at most `n` counted calls. -/
structure Calm (n : ℕ) (q : OnBase P α) : Prop where
  (blind : Blind Hidden q) (mac : q.Calls isMac 0) (cost : q.Calls counted n)

namespace Calm
variable {a b n : ℕ} {q : OnBase P α}
theorem mono (h : Calm a q) (l : a ≤ b) : Calm b q := ⟨h.blind, h.mac, h.cost.mono l⟩
theorem pure (x : α) : Calm n (Pure.pure x : OnBase P α) := ⟨trivial, trivial, trivial⟩
theorem bind {f : α → OnBase P β} (h : Calm a q) (k : ∀ x, Calm b (f x)) : Calm (a + b) (q >>= f) :=
  ⟨h.blind.bind fun x => (k x).blind, h.mac.bind fun x => (k x).mac, h.cost.bind fun x => (k x).cost⟩
theorem map (f : α → β) (h : Calm a q) : Calm a (f <$> q) := ⟨h.blind.map f, h.mac.map, h.cost.map⟩
theorem pt (x : Pt P) : Calm x.counts.toNat (pt x) := ⟨Blind.call id, .call_zero rfl _, .call _⟩
theorem pub (x : Call P) : Calm 1 (pub x) := pt (.pub x)
theorem stream (V : B64) : Calm 0 (call (R := Base.Reply P) (.inr (.inl V))) := ⟨Blind.call id, .call_zero rfl _, .call_zero rfl _⟩
theorem touch {z : Cell P} (hz : Hidden (P := P) (.inr (.inr z))) (h : Calm n q) : Calm n (cell z >>= fun _ => q) := by
  refine ⟨Blind.touch _ h.blind, .bind_le (.call_zero ?_ 0) (fun _ => h.mac) le_rfl,
    .bind_le (.call_zero rfl 0) (fun _ => h.cost) (by omega)⟩
  cases z <;> first | rfl | exact hz.elim
theorem each {m : ℕ} {f : Fin m → OnBase P α} (h : ∀ i, Calm a (f i)) : Calm (m * a) (each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure (n := 0) _).mono (by ring_nf; rfl)
theorem foldlM {ι : Type} {f : α → ι → OnBase P α} (h : ∀ x i, Calm a (f x i)) (l : List ι) (x : α) :
    Calm (l.length * a) (l.foldlM f x) := by
  induction l generalizing x with
  | nil => exact pure _
  | cons i l ih => rw [List.foldlM_cons]; exact ((h x i).bind ih).mono (by rw [List.length_cons]; ring_nf; rfl)

variable (held : Held P)
theorem weights (VP h₀) : Calm 1 (weightsAt (open' held) VP h₀) := (pub _).bind fun _ => pure (n := 0) _
theorem chain (salt VP lv) : Calm 12 (chain (open' held) salt VP lv) :=
  (pub _).bind (b := 11) fun _ => (weights held _ _).bind (b := 10) fun _ =>
    bind (a := 10) (b := 0) (mono (foldlM (a := 2) (fun _ _ => (pub _).bind fun _ => (pub _).bind fun _ => pure (n := 0) _)
      (List.finRange 5) _) (by simp)) fun _ => pure _
theorem prove (k₁ k₂ salt VP T₁ T₂) : Calm 12 (prove (open' held) k₁ k₂ salt VP T₁ T₂) :=
  (chain held _ _ _).bind fun _ => pure (n := 0) _
theorem two (k₂ salt VP ms T) : Calm 12 (verifyTwo (open' held) k₂ salt VP ms T) :=
  (pure (n := 0) _).bind (b := 12) fun _ => (chain held salt VP fun _ _ => ms).bind fun _ => pure (n := 0) _
theorem simTwo (k₁ k₂ V₀ VP T₁ T₂) : Calm 12 (simTwo held k₁ k₂ V₀ VP T₁ T₂) :=
  (pt (.zk VP)).bind (b := 12) fun _ => (chain held _ _ _).bind fun _ => pure (n := 0) _
theorem simOne (k₁ k₂ V₀ VP T₁ T₂) : Calm 12 (simOne held k₁ k₂ V₀ VP T₁ T₂) :=
  touch trivial <| (pt (.hs VP 0)).bind (b := 11) fun _ => (weights held _ _).bind (b := 10) fun _ =>
    (each (a := 2) fun i => (pt (.hs VP i.succ)).bind fun _ => (pub _).map _).bind fun _ =>
      (pt (.vh VP)).bind fun _ => pure (n := 0) _
end Calm

/-- Each logged test of masks is on other masks than those under the MAC. -/
def EtaOk (L : Log P) : Prop := ∀ x ∈ L.etaTests, ∃ η₀, L.etas x.1 = some η₀ ∧ η₀ ≠ x.2.1
/-- The MACs given and tested stay, and so does `EtaOk`. -/
def Keeps (L L' : Log P) : Prop := L'.issued = L.issued ∧ L'.tests = L.tests ∧ (EtaOk L → EtaOk L')
theorem Keeps.refl (L : Log P) : Keeps L L := ⟨rfl, rfl, id⟩
theorem Keeps.trans {L L' L'' : Log P} (a : Keeps L L') (b : Keeps L' L'') : Keeps L L'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2 ∘ a.2.2⟩
theorem leaves_bind {Q : Type} {R : Q → Type} {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (h : Leaves A p) (k : ∀ x, A x → Leaves B (f x)) : Leaves B (p >>= f) := by
  induction p with
  | ret x => exact k x h
  | draw l c ih => exact fun x => ih x (h x)
  | ask x c ih => exact fun r => ih r (h r)
theorem leaves_mono {Q : Type} {R : Q → Type} {A B : α → Prop} {p : Prog Q R α} (h : Leaves A p) (i : ∀ x, A x → B x) :
    Leaves B p := by
  rw [← bind_pure p]; exact leaves_bind h i
theorem leaves_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw l c ih => exact ih
  | ask x c ih => exact ih
/-- From the state `g` the step is calm and keeps the log. -/
def At (g : Log P × Kept P) (n : ℕ) (m : Step P α) : Prop := Calm n (m.run g) ∧ Leaves (fun r => Keeps g.1 r.2.1) (m.run g)

theorem run_lift (q : OnBase P α) (f : α → Step P β) (g) : (liftM q >>= f).run g = q >>= fun x => (f x).run g := by
  rw [st_bind, st_lift, bind_map_left]

namespace At
variable {g : Log P × Kept P} {a b n : ℕ} {m : Step P α}
theorem mono (h : At g a m) (l : a ≤ b) : At g b m := ⟨h.1.mono l, h.2⟩
theorem pure (x : α) : At g n (Pure.pure x : Step P α) := ⟨.pure _, Keeps.refl _⟩
theorem bind {f : α → Step P β} (h : At g a m) (k : ∀ x g', At g' b (f x)) : At g (a + b) (m >>= f) :=
  ⟨h.1.bind fun r => (k r.1 r.2).1, leaves_bind h.2 fun r e => leaves_mono (k r.1 r.2).2 fun _ => e.trans⟩
theorem map (f : α → β) (h : At g a m) : At g a (f <$> m) := by
  rw [← bind_pure_comp]; exact h.bind (b := 0) fun _ _ => pure _
theorem lift_bind {q : OnBase P α} {f : α → Step P β} (h : Calm a q) (k : ∀ x, At g b (f x)) : At g (a + b) (liftM q >>= f) := by
  unfold At; rw [run_lift]
  exact ⟨h.bind fun x => (k x).1, leaves_bind (leaves_true q) fun x _ => (k x).2⟩
theorem lift {q : OnBase P α} (h : Calm a q) : At g a (liftM q : Step P α) := by
  rw [← bind_pure (liftM q)]; exact lift_bind (b := 0) h fun _ => pure _
theorem touch {z : Cell P} (hz : Hidden (P := P) (.inr (.inr z))) (h : At g n m) : At g n (liftM (cell z) >>= fun _ => m) := by
  unfold At; rw [run_lift]
  exact ⟨h.1.touch hz, leaves_bind (leaves_true _) fun _ _ => h.2⟩
theorem read {f : Log P × Kept P → Step P α} (h : At g n (f g)) : At g n (get >>= f) := h
theorem put {g' : Log P × Kept P} {f : PUnit → Step P α} (k : Keeps g.1 g'.1) (h : At g' n (f ⟨⟩)) : At g n (set g' >>= f) :=
  ⟨h.1, leaves_mono h.2 fun _ => k.trans⟩
theorem change {u : Log P × Kept P → Log P × Kept P} {f : PUnit → Step P α} (k : Keeps g.1 (u g).1) (h : At (u g) n (f ⟨⟩)) :
    At g n (modify u >>= f) := ⟨h.1, leaves_mono h.2 fun _ => k.trans⟩
theorem clash {x : α} : At g n (clash >>= fun _ => Pure.pure x) := change (Keeps.refl _) (pure _)

variable (J : Party) (held : Held P) (g)
theorem pad (i l V b) : At g 0 (padOf J held i l V b) := by
  unfold padOf; split
  · exact pure _
  · exact lift_bind (b := 0) (.pt (.u i l V)) fun _ => read (change (Keeps.refl _) (pure _))
theorem view (y V V₀ k sh) : At g 1 (viewOf J held y V V₀ k sh) := by
  unfold viewOf; split
  · exact lift (.pub _)
  refine touch trivial (lift_bind (b := 0) (.pt (.vp y V)) fun _ => read ?_)
  dsimp only; split_ifs
  exacts [put ⟨rfl, rfl, id⟩ (pure _), pure _, clash]
theorem prover (k₁ k₂ V₀ VP T₁ T₂) : At g 12 (proveAt J held k₁ k₂ V₀ VP T₁ T₂) := by
  unfold proveAt; split
  · exact lift (.prove ..)
  refine read ?_
  split
  · dsimp only; split_ifs
    exacts [pure _, clash]
  split_ifs
  · exact lift_bind (b := 0) (.simTwo ..) fun _ => change (Keeps.refl _) (pure _)
  · exact lift_bind (b := 0) (.simOne ..) fun _ => change ⟨rfl, rfl, id⟩ (change (Keeps.refl _) (pure _))
  · exact clash
theorem first (k₁ VP c T) : At g 1 (firstAt J held k₁ VP c T) := by
  unfold firstAt; split
  · exact lift ((Calm.weights ..).bind fun _ => .pure (n := 0) _)
  refine read ?_
  split
  · dsimp only; split_ifs
    exacts [pure _, clash]
  · exact clash
theorem second (k₂ V₀ VP ms T) : At g 12 (secondAt J held k₂ V₀ VP ms T) := by
  unfold secondAt; split
  · exact lift (.two ..)
  refine read ?_
  split
  · dsimp only; split_ifs
    exacts [pure _, clash]
  · exact clash
theorem etaMac (j V η) : At g 0 (answer J held (.etaMac j V η)) := by
  simp only [answer]; split
  · exact pure _
  refine lift_bind (b := 0) (.pt (.tag V)) fun _ => touch trivial (read ?_)
  split
  · rename_i e
    refine change ⟨rfl, rfl, fun o x hx => ?_⟩ (pure _)
    obtain ⟨η₀, e₁, e₂⟩ := o x hx
    have ne : x.1 ≠ V := fun e' => by rw [e', e] at e₁; cases e₁
    exact ⟨η₀, by dsimp only; rw [update_of_ne ne]; exact e₁, e₂⟩
  · split_ifs
    exacts [pure _, clash]
theorem etaCheck (j V η t) : At g 0 (answer J held (.etaCheck j V η t)) := by
  simp only [answer]; split
  · exact pure _
  refine read ?_
  split
  · exact clash
  rename_i η₀ e
  split_ifs with e'
  · exact (lift (.pt (.tag V))).map _
  · refine change ⟨rfl, rfl, fun o x hx => ?_⟩ (pure _)
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [⟨η₀, e, e'⟩, o x hx]
end At

/-- The issue and the test of a MAC. -/
def OnMac : Core P → Prop | .issue .. | .check .. => True | _ => False
variable (J : Party) (held : Held P) (g : Log P × Kept P)
theorem at_answer (x : Core P) (hx : ¬ OnMac x) : At g (Op.cost (Memo := Unit) (.inl x)) (answer J held x) := by
  cases x with
  | ro x => exact .lift (.pub x)
  | stream j V => simp only [answer]; split; exacts [.lift (.stream V), .pure _]
  | issue | check => exact (hx trivial).elim
  | «seal» | «unseal» => exact (At.pad ..).map _
  | etaMac => exact At.etaMac ..
  | etaCheck => exact At.etaCheck ..
  | proveD => exact At.prover ..
  | proveE => exact (At.view ..).bind (b := 12) fun _ _ => (At.prover ..).map _
  | first => exact At.first ..
  | secondD => exact At.second ..
  | secondE => exact (At.view ..).bind (b := 12) fun _ _ => (At.second ..).map _
theorem run_issue (x : Mac P) : (answer J held (.issue x)).run g = if x.key.HeldBy J then pure (x.named held, g) else
    (fun v => (v, ({ g.1 with issued := insert x g.1.issued }, g.2))) <$> cell (.mac x) := by
  simp only [answer]; split <;> rfl
theorem run_check (x : Mac P) (t : B32) : (answer J held (.check x t)).run g =
    if x.key.HeldBy J then pure (t = x.named held, g) else if x ∈ g.1.issued then (fun v => (t = v, g)) <$> cell (.mac x)
    else cell (.mac x) >>= fun _ => pure (False, ({ g.1 with tests := (x, t) :: g.1.tests }, g.2)) := by
  simp only [answer]; split
  · rfl
  · rw [run_lift]
    show (cell (.mac x) >>= fun v => StateT.run (if x ∈ g.1.issued then _ else _) g) = _
    split <;> rfl
/-- What holds of all answers. -/
theorem answer_reads (x : Core P) : Blind Hidden ((answer J held x).run g) ∧
    ((answer J held x).run g).Calls counted (Op.cost (Memo := Unit) (.inl x)) ∧
    Leaves (fun r => EtaOk g.1 → EtaOk r.2.1) ((answer J held x).run g) := by
  by_cases hx : OnMac x
  · cases x with
    | issue x =>
      rw [run_issue]; split
      exacts [⟨trivial, trivial, id⟩, ⟨(Blind.call id).map _, .map (.call_zero rfl _), fun _ => id⟩]
    | check x t =>
      rw [run_check]; split_ifs
      exacts [⟨trivial, trivial, id⟩, ⟨(Blind.call id).map _, .map (.call_zero rfl _), fun _ => id⟩,
        ⟨Blind.touch _ trivial, ⟨Nat.zero_le _, fun _ => trivial⟩, fun _ => id⟩]
    | _ => exact hx.elim
  · have := at_answer J held g x hx
    exact ⟨this.1.blind, this.1.cost, leaves_mono this.2 fun _ k => k.2.2⟩
end Stateless.Steps.Ops.Cells
