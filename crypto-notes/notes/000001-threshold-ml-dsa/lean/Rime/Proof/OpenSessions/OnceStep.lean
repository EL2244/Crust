import Rime.Proof.OpenSessions.OnceFresh
open Common.Hop
noncomputable section
namespace Rime.Sess.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β : Type} {fs xs : List Seed} {Live : Seed → Prop} {L : Log ℓ W}
variable (C' : PieceSet (setting ℓ W)) (g : Group (setting ℓ W)) (a : Share (setting ℓ W))

theorem each_first {Q : Type} {R : Q → Type} {n : ℕ} {f : Fin (n + 1) → M ℓ W R α} {Φ : α → Log ℓ W → Prop}
    (gr : ∀ i, Grows (f i) (f i)) (mono : ∀ v l l', Φ v l → l ⊆ l' → Φ v l') (K : Kept ℓ W)
    (h : Leaves (fun r => Φ r.1 r.2.log) (f 0 K)) :
    Leaves (fun r => K.log ⊆ r.2.log ∧ Φ (r.1 0) r.2.log) (each (M := M ℓ W R) (n + 1) f K) :=
  leaves_bind (leaves_and (gr 0 K) h) fun r hr => leaves_bind
    (Post.each (P := fun K => r.2.log ⊆ K.log) (fun i K k => leaves_mono (gr i.succ K) fun _ e => List.Subset.trans k e) r.2
      (List.Subset.refl _)) fun _ e => ⟨List.Subset.trans hr.1 e, mono _ _ _ hr.2 e⟩
theorem offerWith_made (s) (K : Kept ℓ W) :
    Leaves (fun r => K.log ⊆ r.2.log ∧ Made r.2.log a.i r.1.u (s 0).1) (offerWith real g a s K) := by
  refine leaves_bind (P := fun r => r.2.log = K.log) (show _ = _ from rfl) fun ⟨no, K₀⟩ e₀ => ?_
  rw [← show K₀.log = K.log from e₀]
  refine leaves_bind (each_first (n := ℓ.K + 3) (Φ := fun (v : (Dig × Key × Dig) × Dig × B 8) (l : Log ℓ W) =>
    ((Sum.inl (Point.ns g.gid a.i 0 (s 0).1) : Pt ℓ W ⊕ Bytes), v.1.1) ∈ l) (fun k => ?_) (fun _ _ _ h e => e h) K₀ ?_) fun r hr => ?_
  · exact closed_grows.bind (closed_grows.close _ _ _) fun _ => closed_grows.bind (closed_grows.close _ _ _) fun _ => closed_grows.pure _
  · refine leaves_bind (P := fun r => ((Sum.inl (Point.ns g.gid a.i 0 (s 0).1) : Pt ℓ W ⊕ Bytes), r.1.1) ∈ r.2.log)
      (leaves_map _ fun _ => List.mem_cons_self) fun r hr => ?_
    exact leaves_bind (closed_grows.close _ _ _ r.2) fun _ e => e hr
  · refine leaves_bind (P := fun y => y.2.log = (.inl (.handle (digests r.1)), y.1) :: r.2.log)
      (leaves_look fun _ => rfl) fun y e => ?_
    change K₀.log ⊆ y.2.log ∧ Made y.2.log a.i y.1 (s 0).1
    rw [e]
    exact ⟨List.Subset.trans hr.1 (List.subset_cons_self ..), g.gid, digests r.1, List.mem_cons_self, List.mem_cons_of_mem _ hr.2⟩
theorem offer_trip (few : ℓ.K + 4 ≤ 160) : Trip (fun K T => L ⊆ K.log ∧ Cells fs xs Live K T) (offer real g a) (offer (fresh ℓ W) g a)
    (fun o K T => L ⊆ K.log ∧ ∃ f x, x ∉ xs ∧ Made K.log a.i o.u x ∧ Cells (f :: fs) xs Live K T) ((fs.length + xs.length : ℕ) * eps) := by
  rw [offer_eq, offer_eq]
  refine ((seeds_trip few g.gid a.i).bind (fun s => Trip.keep (closed_keep.offerWith g a s) fun K T h =>
    leaves_mono (offerWith_made g a s K) fun r hr T₁ e => ?_) fun s => closed_grows.offerWith g a s).mono (fun _ _ => id)
    (fun _ _ _ => id) (by simp [add_mul])
  obtain ⟨l, n, f, c⟩ := h
  exact ⟨List.Subset.trans l hr.1, f, _, n, hr.2, c.grow hr.1 e⟩
theorem Trip.grow {p : M ℓ W (VL ℓ W) α} {p'} (h : KeepM p p') (gr : Grows p p) {Φ : Log ℓ W → Prop}
    (mono : ∀ l l', Φ l → l ⊆ l' → Φ l') :
    Trip (fun K T => Φ K.log ∧ Cells fs xs Live K T) p p' (fun _ K T => Φ K.log ∧ Cells fs xs Live K T) 0 :=
  .keep h fun K _ k => leaves_mono (gr K) fun _ e _ s => ⟨mono _ _ k.1 e, k.2.grow e s⟩
def Spent (L : Log ℓ W) (gid : Dig) (i : Parties ℓ) (u : Dig) (salt : Key) (S : Set ℓ W) (tau : Dig) (x : Seed) (l : Log ℓ W) : Prop :=
  L ⊆ l ∧ (.inl (.tau gid i u salt S), tau) ∈ l ∧ Made l i u x
theorem commit_trip {o : Off ℓ} {x : Seed} (salt S) (live : Live x) (mem : x ∈ xs) :
    Trip (fun K T => (L ⊆ K.log ∧ Made K.log a.i o.u x) ∧ Cells fs xs Live K T) (commit real C' g a o salt S)
    (commit (fresh ℓ W) C' g a o salt S) (fun _ K T => L ⊆ K.log ∧ Cells fs xs (fun y => Live y ∧ y ≠ x) K T) 0 := by
  rw [commit_eq, commit_eq]
  have gr (tau : Dig) (mask) : Grows _ _ := closed_grows.bind (grows_up (real.coins a.i tau) (real.coins a.i tau))
    fun c => closed_grows.commitWith C' g a o S mask c
  rw [show (0 : ℝ≥0∞) = 0 + (0 + (0 + 0)) by simp]
  refine Trip.bind (P' := fun (tau : Dig) K T => Spent L g.gid a.i o.u salt S tau x K.log ∧ Cells fs xs Live K T)
    (.keep (closed_keep.look _) fun K T h => ?_) (fun tau => ?_)
    fun tau => closed_grows.bind (closed_grows.each fun k => closed_grows.ask (.nonce tau k)) (gr tau)
  · refine leaves_look (x := .tau g.gid a.i o.u salt S) fun v T₁ s => ?_
    have e : K.log ⊆ (K.note (.inl (.tau g.gid a.i o.u salt S)) v).log := List.subset_cons_self ..
    exact ⟨⟨List.Subset.trans h.1.1 e, List.mem_cons_self, h.1.2.mono e⟩, h.2.grow e s⟩
  refine Trip.bind (Trip.grow (closed_keep.each fun k => closed_keep.ask (.nonce tau k)) (closed_grows.each fun k => closed_grows.ask (.nonce tau k))
    (Φ := Spent L g.gid a.i o.u salt S tau x) fun _ _ h e => ⟨List.Subset.trans h.1 e, e h.2.1, h.2.2.mono e⟩) (fun mask => ?_) (gr tau)
  refine Trip.bind ((coins_trip (L := L) live mem).mono (fun _ _ h => ⟨h.1.1, h.2, h.1.2⟩) (fun _ _ _ => id) le_rfl) (fun c => ?_)
    fun c => closed_grows.commitWith C' g a o S mask c
  exact Trip.grow (closed_keep.commitWith C' g a o S mask c) (closed_grows.commitWith C' g a o S mask c)
    (Φ := (L ⊆ ·)) fun _ _ => List.Subset.trans

def Pot (P : Kept ℓ W → Tab (VL ℓ W) → Prop) (p : M ℓ W (VL ℓ W) α) (p' : M ℓ W (Low ℓ W) α)
    (P' : α → Kept ℓ W → Tab (VL ℓ W) → Prop) (e : α → ℝ≥0∞) (d : ℝ≥0∞) : Prop := ∀ K T T' F F', P K T → Agree T T' → (∀ r, F r ≤ 1) →
  (∀ r, ¬ r.1.2.Clear → F r = 0) → (∀ a K₁ T₁ T₁', Agree T₁ T₁' → P' a K₁ T₁ → F ((a, K₁), T₁) ≤ F' ((a, K₁), T₁') + e a) →
  left (p K) T F ≤ right (p' K) T' F' + d
section
variable {P : Kept ℓ W → Tab (VL ℓ W) → Prop} {P' P₁ : α → Kept ℓ W → Tab (VL ℓ W) → Prop}
  {P'' : β → Kept ℓ W → Tab (VL ℓ W) → Prop} {p : M ℓ W (VL ℓ W) α} {p' : M ℓ W (Low ℓ W) α} {c d : ℝ≥0∞}
theorem Trip.pot {e : α → ℝ≥0∞} (h : Trip P p p' P' c) (e₀ : ℝ≥0∞) (i : ∀ a K T, P' a K T → P₁ a K T ∧ e a ≤ e₀) (l : e₀ + c ≤ d) :
    Pot P p p' P₁ e d := fun K T T' F F' k ag one zero le => by
  refine (h K T T' F (fun r => F' r + e₀) k ag one zero fun a K₁ T₁ T₁' ag k =>
    (le a K₁ T₁ T₁' ag (i _ _ _ k).1).trans (add_le_add le_rfl (i _ _ _ k).2)).trans ?_
  rw [right, avg_add, add_assoc]; exact add_le_add le_rfl l
theorem Trip.andThen {f : α → M ℓ W (VL ℓ W) β} {f'} {e : β → ℝ≥0∞} (h : Trip P p p' P' 0) (h' : ∀ a, Pot (P' a) (f a) (f' a) P'' e d)
    (g : ∀ a, Grows (f a) (f a)) : Pot P (p >>= f) (p' >>= f') P'' e d := fun K T T' F F' k ag one zero le => by
  simp only [left, right, run_bind, lazyT_bind, avg_bind]
  refine (h K T T' _ (fun r => right (f' r.1.1 r.1.2) r.2 F' + d) k ag (fun r => avg_le_one _ one) (fun r n => avg_zero _
    fun y hy => zero y fun cl => n (Clear.of cl (leaves_of_path (g r.1.1 r.1.2) y hy)))
    fun a K₁ T₁ T₁' ag k => h' a K₁ T₁ T₁' F F' k ag one zero le).trans (le_of_eq ?_)
  rw [right, avg_add, add_zero]; rfl
theorem Trip.pure (b : α) : Trip P (Pure.pure b) (Pure.pure b) (fun a K T => a = b ∧ P K T) 0 := fun K T T' F F' k ag _ _ le => by
  simp only [left, right, run_pure, lazyT_pure, avg_pure, add_zero]; exact le _ _ _ _ ag ⟨rfl, k⟩
end

abbrev Result (x : Req ℓ W) := (Option x.Rep × Link ℓ W × List (Note (setting ℓ W))) × Bool
def Still (s : Link ℓ W) {x : Req ℓ W} (r : Result x) : Prop := r.1.2.1.offer = s.offer ∧ Note.offer ∉ r.1.2.2
def Ends {Q : Type} {R : Q → Type} (P : α → Prop) (p : M ℓ W R α) : Prop := ∀ K, Leaves (fun r => P r.1) (p K)
theorem Ends.bind {Q : Type} {R : Q → Type} {P : β → Prop} {p : M ℓ W R α} {f : α → M ℓ W R β} (h : ∀ a, Ends P (f a)) :
    Ends P (p >>= f) := fun K => leaves_bind (leaves_true (p K)) fun r _ => h r.1 r.2
theorem Ends.pure {Q : Type} {R : Q → Type} {P : α → Prop} {b : α} (h : P b) : Ends P (Pure.pure b : M ℓ W R α) := fun _ => h
theorem Ends.ite {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : M ℓ W R α} (h : Ends P p) (h' : Ends P q) :
    Ends P (if c then p else q) := by split <;> assumption
theorem still_reveal {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (room u pick cms sealed ctx M' s) :
    Ends (Still s) (step m C' g a room (.reveal u pick cms sealed ctx M') s) := by
  have z {x : Req ℓ W} {s s' : Link ℓ W} (b) (e : s'.offer = s.offer) : Ends (W := W) (R := R) (Still (x := x) s) (pure ((none, s', []), b)) :=
    .pure ⟨e, List.not_mem_nil⟩
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := s
  · exact z _ rfl
  · refine .ite (.ite (.bind fun mu => .bind fun ct => .ite (.bind fun sig => ?_) (z _ rfl)) (z _ rfl)) (z _ rfl)
    rcases sig with _ | sig
    · exact z _ rfl
    · refine .ite (.bind fun k => ?_) (.bind fun k => ?_) <;> rcases k with _ | k
      · exact z _ rfl
      · exact .bind fun _ => .pure ⟨rfl, by simp⟩
      · exact z _ rfl
      · exact .bind fun _ => .pure ⟨rfl, by simp⟩
  · exact z _ rfl
theorem still_sign {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (room u sd sig s) :
    Ends (Still s) (step m C' g a room (.sign u sd sig) s) := by
  have z {x : Req ℓ W} {s s' : Link ℓ W} (b) (e : s'.offer = s.offer) : Ends (W := W) (R := R) (Still (x := x) s) (pure ((none, s', []), b)) :=
    .pure ⟨e, List.not_mem_nil⟩
  obtain ⟨o, _ | ⟨k, _ | c⟩⟩ := s
  · exact z _ rfl
  · exact z _ rfl
  · exact .ite (.bind fun _ => .ite (.bind fun _ => .bind fun _ => .bind fun _ =>
      .ite (.bind fun _ => .pure ⟨rfl, by simp⟩) (.pure ⟨rfl, by simp⟩)) (z _ rfl)) (z _ rfl)
end Rime.Sess.Once
