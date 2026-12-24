import Gyre.Keyed.Proof.FollowTools
/-! # Game 4 read on the shadow alone, where the registry and the log only grow -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {α β : Type}

def Shadow.Le (s u : Shadow p π) : Prop := s.entries <+: u.entries ∧ s.hashed <+: u.hashed
theorem Shadow.Le.bad {s u : Shadow p π} (h : s.Le u) (b : s.Bad) : u.Bad :=
  b.imp (·.trans h.1.length_le) <| Or.imp (fun ⟨a, ha, b, hb, e⟩ => ⟨a, h.2.subset ha, b, h.2.subset hb, e⟩)
    fun ⟨e, he, l, hl, w, hw, c, k, hk⟩ => ⟨e, h.1.subset he, l, hl, w, hw, c, k, h.2.subset hk⟩
structure Gains (c : Sim p π α) : Prop where out : ∀ s, Leaves (fun y => s.Le y.2) (c s)
namespace Gains
theorem refl (s : Shadow p π) : s.Le s := ⟨List.prefix_refl _, List.prefix_refl _⟩
theorem pure (a : α) : Gains (Pure.pure a : Sim p π α) := ⟨refl⟩
theorem imp {Q : Type} {R : Q → Type} {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  rw [← bind_pure c]; exact leaves_bind h i
theorem bind {c : Sim p π α} {f : α → Sim p π β} (h : Gains c) (hf : ∀ a, Gains (f a)) : Gains (c >>= f) :=
  ⟨fun s => leaves_bind (h.out s) fun y a => imp ((hf y.1).out y.2) fun _ b => ⟨a.1.trans b.1, a.2.trans b.2⟩⟩
theorem map {c : Sim p π α} {f : α → β} (h : Gains c) : Gains (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → Sim p π α} (h : ∀ i, Gains (f i)) : Gains (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem lift (c : Outer p π α) : Gains (StateT.lift c : Sim p π α) := ⟨fun s => leaves_bind (leaves_true c) fun _ _ => refl s⟩
theorem get : Gains (MonadState.get : Sim p π _) := ⟨refl⟩
theorem change {f : Shadow p π → Shadow p π} (h : ∀ s : Shadow p π, s.Le (f s)) : Gains (_root_.modify f : Sim p π _) := ⟨h⟩
theorem elim {c : Sim p π β} {f : α → Sim p π β} (x : Option α) (h : Gains c) (hf : ∀ a, Gains (f a)) : Gains (x.elim c f) := by
  cases x; exact h; exact hf _
theorem ideal (mv) : Gains (ideal (π := π) (p := p) mv) := lift _
theorem idealG (x) : Gains (idealG (π := π) (p := p) x) := map (ideal _)
theorem hidden (x : In p π) : Gains (hidden x) := lift _
theorem table (x : In p π) : Gains (table x) := bind (lift _) fun _ => by
  dsimp only; split
  · exact bind (change fun _ => ⟨List.prefix_refl _, List.prefix_append ..⟩) fun _ => pure _
  · exact pure _
theorem entry (sid : Batch p π) (i w) : Gains (entry sid i w) := by
  unfold Keyed.entry
  repeat' first
    | exact change fun _ => ⟨List.prefix_append .., List.prefix_refl _⟩
    | with_reducible first | exact pure _ | exact get | exact table _ | apply map | apply bind | apply each | intro _
    | split
end Gains
structure Gains' (c : OptionT (Sim p π) α) : Prop where run : Gains c.run
namespace Gains'
theorem pure (a : α) : Gains' (Pure.pure a : OptionT (Sim p π) α) := ⟨.pure _⟩
theorem fail : Gains' (failure : OptionT (Sim p π) α) := ⟨.pure _⟩
theorem bind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Gains' c) (hf : ∀ x, Gains' (f x)) : Gains' (c >>= f) := ⟨by
  rw [OptionT.run_bind]; exact h.run.bind fun x => by cases x; exact .pure _; exact (hf _).run⟩
theorem map {c : OptionT (Sim p π) α} {f : α → β} (h : Gains' c) : Gains' (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → OptionT (Sim p π) α} (h : ∀ i, Gains' (f i)) : Gains' (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem lift {c : Sim p π α} (h : Gains c) : Gains' (OptionT.lift c) := ⟨h.bind fun _ => .pure _⟩
theorem elim {c : OptionT (Sim p π) β} {f : α → OptionT (Sim p π) β} (x : Option α) (h : Gains' c) (hf : ∀ a, Gains' (f a)) :
    Gains' (x.elim c f) := by cases x; exact h; exact hf _
theorem view (sid : Batch p π) (V) : Gains' (view sid V) := by
  unfold Keyed.view
  repeat' first
    | with_reducible first
      | exact pure _ | exact fail | exact .get | exact .entry .. | apply map | apply bind | apply each | apply lift | apply elim | intro _
    | split
theorem task (a : Job p π) : Gains' (task a) := by cases a; exact pure _; exact map (map (view ..))
theorem batch (a : Batch p π) : Gains' (batch a) := map (task _)
theorem halfOf (sid : Batch p π) (V i l) : Gains' (halfOf sid V i l) := by
  unfold Keyed.halfOf
  repeat' first
    | with_reducible first
      | exact pure _ | exact fail | exact .get | exact .entry .. | exact .table _ | exact .hidden _ | apply map | apply bind
      | apply lift | intro _
    | split
end Gains'
variable (z : Seeds p.N π) (wd : Batch p π → Script p π → ℕ) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
namespace Gains
theorem keyed (h x k) (sid : Batch p π) (i l f) : Gains (keyed h x k sid i l f) := by
  unfold Keyed.keyed
  repeat' first
    | with_reducible first | exact pure _ | exact get | exact table _ | exact hidden _ | apply map | apply bind | apply elim | intro _
    | split
theorem block (a b) (sid : Batch p π) (V G v i l w) : Gains (block wd a b sid V G v i l w) := each fun _ => by
  split; exacts [map (ideal _), pure _]
theorem read (h) (x : In p π) : Gains (read z wd h x) := by
  cases x <;> simp only [Keyed.read, Keyed.pairPad] <;> repeat' first
    | with_reducible first
      | exact pure _ | exact Gains'.pure _ | exact Gains'.fail | exact get | exact table _ | exact hidden _ | exact keyed .. | exact block ..
      | exact entry .. | exact idealG _ | exact ideal _ | exact Gains'.batch _ | exact Gains'.view .. | exact Gains'.halfOf ..
      | apply Gains'.run | apply Gains'.bind | apply map | apply bind | intro _
    | split
theorem trueRead (x : In p π) : Gains (trueRead z wd ω x) := by
  cases x <;> simp only [Keyed.trueRead, Keyed.pairPad] <;> repeat' first
    | with_reducible first
      | exact pure _ | exact Gains'.pure _ | exact get | exact table _ | exact hidden _ | exact read .. | exact block .. | exact ideal _ | exact Gains'.batch _
      | exact Gains'.view .. | apply Gains'.run | apply Gains'.bind | apply map | apply bind | intro _
    | split
theorem served {h : (x : Service p.N π ⊕ In p π) → Sim p π (Two Service.Reply In.Out x)} (hh : ∀ x, Gains (h x)) (c : Code p π α) :
    Gains (fun s => c.serve h s : Sim p π α) := by
  induction c with
  | ret a => exact pure a
  | draw l k ih => exact ⟨fun s b => (ih b).out s⟩
  | ask x k ih => exact (hh x).bind ih
theorem book {Q : Type} (c : Shadow p π → Outer p π (Q × Book p.N π)) :
    Gains (fun s => (fun y => (y.1, { s with book := y.2 })) <$> c s : Sim p π Q) :=
  ⟨fun s => leaves_bind (leaves_true _) fun _ _ => refl s⟩
theorem run (c : Code p π α) : Gains (run z wd c) := served (fun x => by cases x; exact book _; exact read ..) c
theorem trueRun (c : Code p π α) : Gains (trueRun z wd ω c) := served (fun x => by cases x; exact book _; exact trueRead ..) c
theorem hostSim (x) : Gains (hostSim z keys ω enc Γ H E x) := by
  have d n x M e a b : Gains (dealSim z keys ω enc Γ H E n x M e a b) := by
    unfold dealSim
    repeat' first
      | exact change fun _ => refl _
      | with_reducible first
        | exact pure _ | exact run .. | exact (Gains'.batch _).run | exact idealG _ | exact lift _ | exact hidden _ | apply bind
        | apply each | intro _
      | split
  have o mv : Gains (driveSim z ω enc Γ H E mv) := by
    unfold driveSim ahead
    repeat' first
      | exact change fun _ => refl _
      | with_reducible first
        | exact pure _ | exact get | exact trueRun .. | exact (Gains'.task _).run | exact (Gains'.view ..).run | apply map | apply bind
        | intro _
      | split
  cases x with
  | inl x => exact read ..
  | inr mv => exact ⟨fun s => by simp only [Keyed.hostSim]; split; exacts [(d ..).out s, (o _).out s]⟩
end Gains

variable (g : Whole p π)
theorem fixed_deep (c : Sim p π α) (m : Full p π) : (fixed g (deep c m)).map (fun y => (y.1, y.2.shadow)) = lft g c m.shadow := by
  simp only [deep, fixed_map, PMF.map_comp, lft]
  generalize c m.shadow = d, m.loose = l
  induction d generalizing l with
  | ret a => exact PMF.pure_map _ _
  | draw r k ih => exact (PMF.map_bind ..).trans (congrArg r.bind (funext fun b => ih b l))
  | ask x k ih =>
    rcases x with mv | x | x
    · cases mv <;> exact ih _ _
    · exact ih _ _
    · exact ih _ _
theorem fixed_hostDeep (x) (m : Full p π) : (fixed g (hostDeep z keys ω enc Γ H E x m)).map (fun y => (y.1, y.2.shadow)) =
    lft g (hostSim z keys ω enc Γ H E x) m.shadow := by
  have via {α γ : Type} (c : Sim p π α) (k : α × Full p π → γ × Full p π) (k' : α → Sim p π γ)
      (h : ∀ y, k' y.1 y.2.shadow = pure ((k y).1, (k y).2.shadow)) :
      (fixed g (deep c m >>= fun y => pure (k y))).map (fun y => (y.1, y.2.shadow)) = lft g (c >>= k') m.shadow := by
    rw [lft_bind, ← fixed_deep, PMF.bind_map, fixed_bind, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    simp only [comp, lft, h]; exact PMF.pure_map _ _
  cases x with
  | inl x => exact fixed_deep ..
  | inr mv =>
    simp only [hostDeep, hostSim, lft]
    split
    · rename_i n M e a b x hx
      simp only [hx]
      refine (via _ _ (fun o => pure (o.elim {} (·.1))) fun y => by cases y.1 <;> rfl).trans (congrArg (lft g · _) ?_)
      simp only [dealSim, bind_assoc]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun o => ?_))
      cases o; · rfl
      simp only [bind_assoc]
      refine congrArg _ (funext fun o => ?_)
      cases o; · rfl
      simp only [bind_assoc, pure_bind]; rfl
    · rename_i mv _ _ nd
      refine Eq.trans (b := lft g (driveSim z ω enc Γ H E mv) m.shadow) ?_ (by
        split
        · next h => exact (nd _ _ _ _ _ _ rfl h).elim
        · rfl)
      refine (via _ _ (fun o => do
        if mv matches .disclose .. ∧ o.keys ≠ [] then modify fun s => { s with
          opened := mv.proc :: s.opened
          known := update s.known mv.proc fun l => some fun t => (trim (rowsAt s mv.proc) (ω.of mv.proc) t).at l }
        pure o) fun y => by cases mv <;> dsimp only <;> split_ifs <;> first | rfl | simp_all).trans ?_
      have st : strict 3 m.mem mv = sieved m.shadow mv := by simp only [strict, sieved, Full.mem]; congr 1; simp
      rw [st]
      simp only [bind_assoc, pure_bind]; cases mv <;> rfl
end Gyre.Keyed
