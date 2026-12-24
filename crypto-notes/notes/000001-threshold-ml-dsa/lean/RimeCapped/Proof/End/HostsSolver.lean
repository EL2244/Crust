import RimeCapped.Statement
import RimeCapped.Proof.End.HostsBase
/-! # The simulator makes at most one call of H of its own for each attempt -/
noncomputable section
namespace RimeCapped.Count
open Classical Function Common
variable {ρ : Row} {α β σ Q : Type} {R : Q → Type}

/-- The host that passes calls of H on and draws the other answers. -/
def passOn (h : (x : Q) → σ → PMF (R x × σ)) : (c : Bytes ⊕ Q) → σ → P (Two (fun _ => Out) R c × σ)
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (h x s)
theorem beside_eq (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) : beside h p s = Prod.fst <$> p.serve (passOn h) s := by
  unfold beside; congr 2

variable {early : Bool} {S : Source ρ} {A : Mat}
theorem mem_map {p : PMF α} {f : α → β} {b : β} (h : b ∈ (f <$> p).support) : ∃ a, f a = b :=
  let ⟨a, _, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h; ⟨a, e⟩
theorem mem_pure {a b : α} (h : b ∈ (pure a : PMF α).support) : b = a := (PMF.mem_support_pure_iff _ _).1 h
/-- A draw that passes its tests counts one attempt. -/
theorem draw_att {ℓ arm} {b : Box.State S} (h : b.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1) {r}
    (hr : r ∈ (Box.answer early S A (.draw ℓ arm) b).support) : r.2.books.att = b.books.att + 1 := by
  rw [Box.answer, if_pos h] at hr
  obtain ⟨x, rfl⟩ := mem_map hr
  rfl
/-- The count of attempts does not fall. -/
theorem att_le (c : Box.Call ρ) (b : Box.State S) {r} (hr : r ∈ (Box.answer early S A c b).support) : b.books.att ≤ r.2.books.att := by
  cases c with
  | books => rw [mem_pure hr]
  | slot => rw [mem_pure hr]; dsimp only; split <;> exact le_rfl
  | close ℓ => rw [mem_pure hr]; dsimp only; split <;> exact le_rfl
  | draw ℓ arm =>
    by_cases h : b.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1
    · rw [draw_att h hr]; omega
    · rw [Box.answer, if_neg h] at hr; rw [mem_pure hr]
  | refine j I =>
    rw [Box.answer] at hr
    split at hr
    · obtain ⟨x, rfl⟩ := mem_map hr; exact le_rfl
    · rw [mem_pure hr]
  | release j =>
    rw [Box.answer] at hr
    split at hr
    · split at hr
      · obtain ⟨x, rfl⟩ := mem_map hr; exact le_rfl
      · rw [mem_pure hr]
    · rw [mem_pure hr]

variable (early S A) in
/-- With n calls left, the player leaves one call for each attempt that may still be drawn, and m more. -/
def Pays (p : Box.Player ρ α) (b : Box.State S) (n m : ℕ) : Prop :=
  Law.Spends (fun _ => true) (p.serve (passOn (Box.answer early S A)) b) n fun r left => ρ.Qa - r.2.books.att + m ≤ left
theorem Pays.mono {p : Box.Player ρ α} {b n n' m} (h : Pays early S A p b n m) (l : n ≤ n') : Pays early S A p b n' m :=
  spends_mono h l fun _ _ _ l h => h.trans l
theorem pays_hash {y : Bytes} {f : Out → Box.Player ρ α} {b n m} (h : ∀ o, Pays early S A (f o) b n m) :
    Pays early S A (Sim.hash y >>= f) b (n + 1) m := ⟨Nat.le_add_left _ _, h⟩
theorem pays_box {c : Box.Call ρ} {f : c.Reply → Box.Player ρ α} {b n m}
    (h : ∀ r ∈ (Box.answer early S A c b).support, Pays early S A (f r.1) r.2 n m) : Pays early S A (Sim.box c >>= f) b n m := h
theorem pays_of_calls {p : Box.Player ρ α} {k m : ℕ} (h : p.Calls Sum.isLeft k) (b : Box.State S) :
    Pays early S A p b (k + (ρ.Qa - b.books.att + m)) m := by
  induction p generalizing k b with
  | ret a => exact Nat.le_add_left _ _
  | draw q f ih => exact fun x _ => ih x (h x) b
  | ask x f ih =>
    cases x with
    | inl y =>
      have h1 : 1 ≤ k := h.1
      exact (pays_hash (y := y) fun o => ih o (h.2 o) b).mono (by simp only [Sum.isLeft_inl, Bool.toNat_true]; omega)
    | inr c =>
      refine pays_box (c := c) fun r hr => (ih r.1 (h.2 r.1) r.2).mono ?_
      have := att_le c b hr
      simp only [Sum.isLeft_inr, Bool.toNat_false]; omega
theorem read_calls (s : Sim.State ρ) (y : Bytes) : (Sim.read s y).Calls Sum.isLeft 1 := by
  unfold Sim.read
  cases s.written y
  exacts [.call_one _, .pure _ _]
theorem box_calls (c : Box.Call ρ) : (Sim.box c).Calls Sum.isLeft 0 := .call_zero rfl 0

variable (hp : ∀ c, ρ.passes c → Peak ρ.P c) (img : Vec 6 Fq → Vec 6 Fq)
include hp
theorem pays_draw (ℓ base) (s : Sim.State ρ) (b : Box.State S) (m : ℕ) :
    Pays early S A (Sim.answer A img (.draw ℓ base) s) b (ρ.Qa - b.books.att + m) m := by
  rw [Sim.answer]
  cases s.key with
  | none => exact le_rfl
  | some key =>
    refine pays_box fun r hr => ?_
    rw [mem_pure hr]
    dsimp only
    split
    · exact le_rfl
    rename_i h
    have h := not_not.1 h
    have hb := h.1
    have last {γ : Type} (coin : Option (Out × Challenge)) (g : _ → γ) : Pays early S A (Sim.box (.draw ℓ
        ((coin.filter (ρ.passes ·.2)).map fun x => (x.2, scale x.2 key.1))) >>= fun k => pure (g k)) b
        (ρ.Qa - b.books.att + m - 1) m := by
      refine pays_box fun r hr => ?_
      have := draw_att ⟨h, fun x hx => ?_⟩ hr
      · show _ ≤ _
        dsimp only; omega
      · obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hx
        exact hp _ (by simpa using (Option.mem_filter_iff.1 hy).2)
    intro keys _ β _
    show Pays early S A (ite _ _ _) b _ m
    split
    · intro o _
      exact (pays_hash fun v => last _ _).mono (by omega)
    · exact (last none _).mono (by omega)
theorem pays_answer (c : Core.Call ρ) (s : Sim.State ρ) (b : Box.State S) (m : ℕ) :
    Pays early S A (Sim.answer A img c s) b (c.isHash.toNat + (ρ.Qa - b.books.att + m)) m := by
  cases c with
  | draw ℓ base => exact (pays_draw hp img ℓ base s b m).mono (Nat.le_add_left _ _)
  | hash y => exact pays_of_calls (read_calls s y).map b
  | books | slot | close => exact pays_of_calls (box_calls _).map b
  | deal | reveal | flag => exact pays_of_calls (.pure _ _) b
  | refine j e =>
    refine pays_of_calls ?_ b
    rw [Sim.answer]
    split
    · cases Row.places A _ _ e
      exacts [.pure _ _, (box_calls _).map]
    · exact .pure _ _
  | release j =>
    refine pays_of_calls ?_ b
    rw [Sim.answer]
    split
    exacts [(box_calls _).map, .pure _ _]
theorem pays_serve {B : Prog (Core.Call ρ) Core.Call.Reply α} {n : ℕ} (h : Law.Calls Core.Call.isHash B n) (s : Sim.State ρ)
    (b : Box.State S) (m : ℕ) : Pays early S A (B.serve (Sim.answer A img) s) b (n + (ρ.Qa - b.books.att + m)) m := by
  induction B generalizing n s b with
  | ret a => exact Nat.le_add_left _ _
  | draw q f ih => exact fun x hx => ih x (h x hx) s b
  | ask c f ih =>
    have h1 := h.1
    show Law.Spends _ ((Sim.answer A img c s >>= _).serve _ b) _ _
    rw [serve_seq]
    refine spends_bind (spends_mono (pays_answer hp img c s b (n - c.isHash.toNat + m)) (by omega) fun r _ _ l l' => ?_)
    exact (ih r.1.1 (h.2 _) r.1.2 r.2).mono (by omega)
/-- A run of the caller beside the simulator, and then a part with at most m calls of H. -/
theorem run_calls {B : Core.Player ρ} {n m : ℕ} (h : Law.Calls Core.Call.isHash B n) {f : Forgery × Sim.State ρ → Box.Player ρ α}
    (hf : ∀ r, (f r).Calls Sum.isLeft m) : Law.Calls (fun _ => true) (Box.run early S A (Sim.serve A img B >>= f)) (n + ρ.Qa + m) := by
  rw [Box.run, beside_eq, serve_seq]
  refine calls_map (calls_after (m := m) (spends_mono (pays_serve hp img h _ _ m) (by omega) fun _ _ _ l l' => by omega) fun r => ?_)
  have := Prog.Calls.serve (o := Sum.isLeft) (o' := fun _ => true) (k := 1) (h := passOn (Box.answer early S A))
    (fun x s => by cases x; exacts [(Prog.Calls.call_one _).map, .sample _ _]) (hf r.1) r.2
  rw [one_mul] at this
  exact this.law
end RimeCapped.Count
