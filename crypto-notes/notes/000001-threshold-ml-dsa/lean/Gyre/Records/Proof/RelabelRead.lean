import Gyre.Records.Proof.RelabelFlat
/-! # One read in game 3 and in game 4 -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ δ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {f : Full p π} {T : Big p π}
  {u : Full p π × Big p π} {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {s : Shadow p π}

def pointsAt (ω : Coins p) (sid : Batch p π) (n : ℕ) (l : Party p) : Rows p Fq := fun t =>
  sid.1.com.at (trim sid.rows (Reshare.dealt ω sid.1.com n) t) l
variable (keys ω) in
structure Side (m : Mem p π) (s : Shadow p π) : Prop where
  state : m.state = s.state
  opened : m.opened = s.opened
  fine : Fine keys m.state
  dealt : ∀ sid i w, m.state.dealer sid i = some w → ∀ l, m.streams w.1 l = pointsAt ω sid w.1 l - s.items w.1 l ∧
    s.known w.1 l = if l ∈ p.C ∩ sid.1.com.members ∨ w.1 ∈ m.opened then some (pointsAt ω sid w.1 l) else none
theorem Side.grown (h : Side keys ω m s) {s'} (e : Grown g s s') : Side keys ω m s' := by
  rw [e.eq]; exact ⟨h.state, h.opened, h.fine, h.dealt⟩
theorem sdealer (s : Shadow p π) (sid i) : s.dealer sid i = (s.state.dealer sid i).map fun y => (y.1, y.2.out, y.2.own) := by
  unfold Shadow.dealer State.dealer; cases sid.2 i <;> simp [Option.map_map, comp_def]
theorem Fine.drawn {t : State p π} (h : Fine keys t) {sid i w} (e : t.dealer sid i = some w) (l) : drawn keys sid i l = some (w.2.out l) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := dealer_iff.1 e
  obtain ⟨f1, f2, f3, -⟩ := h _ _ h2
  obtain ⟨M, hM, -⟩ := Option.map_eq_some_iff.1 h5
  simp [Records.drawn, ← h3, f1, h3 ▸ h1, f2, (f3 M hM).2, Option.filter]
theorem Side.shown (h : Side keys ω m s) {sid i l} : m.Shown sid i l ↔ ∃ y ∈ s.dealer sid i, (s.known y.1 l).isSome := by
  rw [sdealer, ← h.state, Mem.Shown]
  cases e : m.state.dealer sid i with
  | none => simp
  | some w => simp [(h.dealt _ _ _ e l).2]
theorem Side.mine (h : Side keys ω m s) {honest : Prop} {k sid i l} (hx : honest → drawn keys sid i l = some k → (m.state.dealer sid i).isSome) :
    (drawn keys sid i l = some k ∧ (honest ∨ (3 : Stage) = 0 ∨ m.Shown sid i l)) ↔
      ∃ y ∈ s.dealer sid i, y.2.1 l = k ∧ (honest ∨ (s.known y.1 l).isSome) := by
  rw [h.shown, sdealer, ← h.state]
  cases e : m.state.dealer sid i with
  | none => simpa [e] using fun a b => hx b a
  | some w => simp [h.fine.drawn e l]
theorem RR_congr {c c' : Sim p π α} (e : c u.1.shadow = c' u.1.shadow) : RR g c u = RR g c' u := by unfold RR deep; rw [e]
theorem keyed_pos {h : Prop} {x : In p π} {k sid i l st y} (e : s.dealer sid i = some y) (e1 : y.2.1 l = k) (e2 : h ∨ (s.known y.1 l).isSome) :
    keyed h x k sid i l st s = (st ((s.known y.1 l).getD (y.2.2.elim 0 (filler sid.1.com ·.sigma l)) - s.items y.1 l) <$> hidden x : Sim p π _) s := by
  have : (s.dealer sid i).filter (fun y => y.2.1 l = k ∧ (h ∨ (s.known y.1 l).isSome)) = some y := by simp [e, Option.filter, e1, e2]
  show (match (s.dealer sid i).filter _ with | some (n, _, own) => _ | _ => _ : Sim p π _) s = _
  rw [this]
theorem keyed_neg {h : Prop} {x : In p π} {k sid i l st} (e : ¬ ∃ y ∈ s.dealer sid i, y.2.1 l = k ∧ (h ∨ (s.known y.1 l).isSome)) :
    keyed h x k sid i l st s = table x s := by
  have : (s.dealer sid i).filter (fun y => y.2.1 l = k ∧ (h ∨ (s.known y.1 l).isSome)) = none :=
    Option.filter_eq_none_iff.2 fun y hy c => e ⟨y, hy, by simpa using c⟩
  show (match (s.dealer sid i).filter _ with | some (n, _, own) => _ | _ => _ : Sim p π _) s = _
  rw [this]
theorem rd_keyed (h : St g wd keys f T u) (sd : Side keys ω m u.1.shadow) {honest : Prop} {x : In p π} (c : x.Flat) {k sid i l}
    (hx : honest → drawn keys sid i l = some k → (m.state.dealer sid i).isSome) :
    Coupled (Rd g wd keys f) 1 0 (LL g (if drawn keys sid i l = some k ∧ (honest ∨ (3 : Stage) = 0 ∨ m.Shown sid i l) then priv x else pub x) T)
      (RR g (keyed honest x k sid i l fun _ => id) u) := by
  have k1 : Stuck g u.1.shadow (.inl x) ∧ Stuck g u.1.shadow (.inr x) := by cases x <;> first | exact ⟨trivial, trivial⟩ | exact c.elim
  split
  · next e => obtain ⟨y, e, e1, e2⟩ := (sd.mine hx).1 e; rw [RR_congr (keyed_pos e e1 e2), id_map]; exact fin_hidden h (.inl c) k1.2
  · next e => rw [RR_congr (keyed_neg fun a => e ((sd.mine hx).2 a))]; exact fin_table h k1.1
theorem missV_congr {s' : Shadow p π} (e : s'.dealer = s.dealer) {sid V} : MissV s' sid V = MissV s sid V := by unfold MissV; rw [e]
theorem missN_congr {s' : Shadow p π} (e : s'.dealer = s.dealer) {a} : MissN s' a = MissN s a := by
  induction a with
  | born => exact missV_congr e
  | moved old R r M V ih => rw [MissN, MissN, ih, missV_congr e]
theorem missJ_congr {s' : Shadow p π} (e : s'.dealer = s.dealer) {j} : MissJ s' j = MissJ s j := by
  cases j; exacts [rfl, missN_congr e, missN_congr e]
variable {Rel : γ → β × Full p π × Big p π → Prop} {A : PMF γ}
theorem ghost_batch (h : St g wd keys f T u) {sid : Batch p π} {k : Option (Sid p) → Sim p π β}
    (hk : ∀ o u', St g wd keys f T u' → o = trSid u'.1.shadow sid → (o = none → MissJ u'.1.shadow sid.1) → Coupled Rel 1 0 A (RR g (k o) u')) :
    Coupled Rel 1 0 A (RR g ((batch sid).run >>= k) u) :=
  ghost h (Tri.batch h.grown.listed sid) (Fo.batch u.1.shadow sid).flat ((Fo.batch u.1.shadow sid).out _ rfl) (fun _ _ a => a.1)
    fun o u' a b c => hk o u' c a.2.2.1 fun e => by rw [missJ_congr a.1.dealer]; exact b.2 e
theorem ghost_view (h : St g wd keys f T u) {sid : Batch p π} {V} {k : Option (View p) → Sim p π β}
    (hk : ∀ o u', St g wd keys f T u' → Wider u.1.shadow u'.1.shadow → o = trView u'.1.shadow sid V → (o = none → MissV u'.1.shadow sid V) →
      Coupled Rel 1 0 A (RR g (k o) u')) : Coupled Rel 1 0 A (RR g ((view sid V).run >>= k) u) :=
  ghost h (Tri.view h.grown.listed sid V) (Fo.view u.1.shadow sid V).flat ((Fo.view u.1.shadow sid V).out _ rfl) (fun _ _ a => a.1)
    fun o u' a b c => hk o u' c a.1.wider a.2.2.1 fun e => by rw [missV_congr a.1.dealer]; exact b.2 e
theorem ghost_both (h : St g wd keys f T u) {sid : Batch p π} {V} {F : Sid p → View p → OptionT (Sim p π) δ} {k : Option δ → Sim p π β}
    (hs : ∀ a b u', St g wd keys f T u' → trSid u'.1.shadow sid = some a → trView u'.1.shadow sid V = some b →
      Coupled Rel 1 0 A (RR g ((F a b).run >>= k) u'))
    (hn : ∀ u', St g wd keys f T u' → MissJ u'.1.shadow sid.1 ∨ MissV u'.1.shadow sid V → Coupled Rel 1 0 A (RR g (k none) u')) :
    Coupled Rel 1 0 A (RR g ((batch sid >>= fun a => view sid V >>= F a).run >>= k) u) := by
  rw [OptionT.run_bind, Option.elimM, bind_assoc]
  refine ghost_batch h fun o u' h' e1 e2 => ?_
  cases o with
  | none => exact hn u' h' (.inl (e2 rfl))
  | some a =>
    rw [Option.elim, OptionT.run_bind, Option.elimM, bind_assoc]
    refine ghost_view h' fun o u'' h'' w e3 e4 => ?_
    cases o with
    | none => exact hn u'' h'' (.inr (e4 rfl))
    | some b => exact hs a b u'' h'' (w.sid e1.symm) e3.symm
theorem fin_deal [Countable π.kem.EK] (h : St g wd keys f T u) {sid i w b} (t : Trans g keys u.1.shadow (.inl (.deal sid i w)) (.inl b)) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub (.deal sid i w)) T) (RR g (idealG b) u) := by
  rw [LL_pub, host_deep (z := .inl (.inl (.deal sid i w))) id, RR_idealG, ← PMF.map_id (ro _ _ T)]
  exact fin_moved h t (A := Ext Fq) rfl rfl .rfl
theorem fin_coin [Countable π.kem.EK] (h : St g wd keys f T u) {sid V b} (t : Trans g keys u.1.shadow (.inl (.coin sid V)) (.inl b)) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub (.coin sid V)) T) (RR g (idealG b) u) := by
  rw [LL_pub, host_deep (z := .inl (.inl (.coin sid V))) id, RR_idealG, ← PMF.map_id (ro _ _ T)]
  exact fin_moved h t (A := Ext Fq) rfl rfl .rfl
theorem Rd.map {A : PMF (α × Big p π)} {B} (φ : α → β) (h : Coupled (Rd g wd keys f) 1 0 A B) :
    Coupled (Rd g wd keys f) 1 0 (A.map fun r => (φ r.1, r.2)) (B.map fun r => (φ r.1, r.2)) :=
  Coupled.map (h.mono (fun _ _ e => e.imp id fun e => ⟨congrArg φ e.1, e.2⟩) le_rfl le_rfl)
theorem rd_deal [Countable π.kem.EK] (h : St g wd keys f T u) (honest : Prop) (sid i w) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub (.deal sid i w)) T) (RR g (read z wd honest (.deal sid i w)) u) := by
  refine ghost_batch h fun o u' h' e1 e2 => ?_
  cases o with
  | none => exact fin_table h' (.inl (e2 rfl))
  | some a =>
    dsimp only; split
    · next c =>
      exact ghost h' (Tri.entry h'.grown.listed c w) (.entry ..) (leaves_true _) (fun _ _ a => a.1) fun e u'' a _ h'' =>
        fin_deal h'' (.corrupt (a.1.wider.sid e1.symm) c a.2.2.1)
    · next c =>
      rw [RR_get]; split
      · next d => exact fin_deal h' (.honest e1.symm c d)
      · next d => exact fin_table h' (.inr ⟨c, d⟩)
theorem rd_coin [Countable π.kem.EK] (h : St g wd keys f T u) (honest : Prop) (sid V) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub (.coin sid V)) T) (RR g (read z wd honest (.coin sid V)) u) :=
  ghost_both h (fun _ _ _ h' e1 e2 => fin_coin h' (.coin e1 e2)) fun _ h' e => fin_table h' e
theorem rd_pair [Countable π.kem.EK] (h : St g wd keys f T u) {k sid V G v i l x y} (hx : drawn keys sid i l = some x) (hy : drawn keys sid l i = some y)
    (e : k = gPriv g (.half x sid i l) + gPriv g (.half y sid l i)) :
    Coupled (Rd g wd keys f) 1 0 (LL g (priv (.pad k sid V G v i l)) T) (RR g (pairPad wd k sid V G v i l) u) := by
  rw [pairPad]
  refine ghost_both h (fun a b u' h' e1 e2 => ?_) fun _ h' e => fin_hidden h' (.inr rfl) e
  rw [OptionT.run_pure, pure_bind]
  exact (fin_block h').2 (by rw [e]; exact .pair e1 e2 hx hy)
theorem Side.half (sd : Side keys ω m s) {sid V i l} (c : i ∈ p.C ∨ l ∈ p.C) : Tri.trHalf g s sid V i l = keyHalf g s sid V i l := by
  unfold Tri.trHalf keyHalf
  refine congrArg _ (funext fun h => ?_)
  split
  · rfl
  · next d =>
    rw [sdealer, ← sd.state]
    cases e : m.state.dealer sid i with
    | none => rfl
    | some w => by_cases k : l ∈ sid.1.com.members <;> simp [Option.filter, (sd.dealt _ _ _ e l).2, c.resolve_left d, k]
theorem rd_mixed [Countable π.kem.EK] (h : St g wd keys f T u) (sd : Side keys ω m f.shadow) (honest : Prop) {k sid V G v i l} (c : i ∈ p.C ∨ l ∈ p.C) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub (.pad k sid V G v i l)) T) (RR g (read z wd honest (.pad k sid V G v i l)) u) := by
  rw [Records.read]
  split
  · next e => exact fin_table h (.inl (.inl e))
  rename_i ne
  refine ghost_both h (fun a b u' h' e1 e2 => ?_) fun _ h' e => fin_table h' (.inr (e.imp id .inl))
  have v1 : (trView u'.1.shadow sid V).isSome := by simp [e2]
  rw [OptionT.run_bind, Option.elimM, bind_assoc]
  refine ghost h' (Tri.halfOf h'.grown.listed v1 i l) (.halfOf ..) (leaves_true _) (fun _ _ a => by rw [a.2]; exact .refl h'.grown.listed)
    fun x u2 a2 _ h2 => ?_
  obtain ⟨a2, b2⟩ := a2
  rw [(sd.grown h'.grown).half c] at a2
  rw [← b2] at e1 e2 v1 a2
  cases x with
  | none => exact fin_table h2 (.inr (.inr (.inr ⟨v1, fun x hx => by rw [← a2] at hx; cases hx⟩)))
  | some x =>
  rw [Option.elim, OptionT.run_bind, Option.elimM, bind_assoc]
  refine ghost h2 (Tri.halfOf h2.grown.listed v1 l i) (.halfOf ..) (leaves_true _) (fun _ _ a => by rw [a.2]; exact .refl h2.grown.listed)
    fun y u3 a3 _ h3 => ?_
  obtain ⟨a3, b3⟩ := a3
  rw [(sd.grown h2.grown).half c.symm] at a3
  rw [← b3] at e1 e2 v1 a2 a3
  cases y with
  | none => exact fin_table h3 (.inr (.inr (.inr ⟨v1, fun _ _ y hy => by rw [← a3] at hy; cases hy⟩)))
  | some y =>
  rw [Option.elim]; split
  · next e =>
    rw [OptionT.run_pure, pure_bind]
    exact (fin_block h3).1 (by rw [e]; exact .mixed e1 e2 ⟨ne, c⟩ a2.symm a3.symm)
  · next e =>
    exact fin_table h3 (.inr (.inr (.inr ⟨v1, fun x' hx y' hy => by
      rw [← a2] at hx; rw [← a3] at hy; cases hx; cases hy; exact e⟩)))
/-- What honest code meets when it reads. -/
def Honest (g : Whole p π) (keys : ℕ → Party p → Key) (t : State p π) : In p π → Prop
  | .kappa k sid i l | .half k sid i l | .tagKey k sid i l | .stream k sid i l => drawn keys sid i l = some k → (t.dealer sid i).isSome
  | .tag _ sid i l _ => ∀ k, drawn keys sid i l = some k → (t.dealer sid i).isSome
  | .pad k sid _ _ _ i l => i ≠ l ∧ (i ∉ p.C → l ∉ p.C → ∃ x y, drawn keys sid i l = some x ∧ drawn keys sid l i = some y ∧
      k = gPriv g (.half x sid i l) + gPriv g (.half y sid l i))
  | _ => True
theorem LL_half (k sid i l) (F : Key → Tabs p π α) : LL g (priv (.half k sid i l) >>= F) T = LL g (F (gPriv g (.half k sid i l))) T := by
  rw [LL_bind, LL_priv, host_flat (z := .inl (.inr (.half k sid i l))) trivial, PMF.pure_bind]; rfl
theorem RR_half (k sid i l) (F : Key → Sim p π α) : RR g (hidden (.half k sid i l) >>= F) u = RR g (F (gPriv g (.half k sid i l))) u := by
  rw [RR_bind, RR_hidden, host_flat (z := .inl (.inr (.half k sid i l))) trivial, PMF.pure_map, PMF.pure_bind]; rfl
theorem rd_tag (h : St g wd keys f T u) (sd : Side keys ω m u.1.shadow) {honest : Prop} {k sid i l y}
    (hx : honest → ∀ k, drawn keys sid i l = some k → (m.state.dealer sid i).isSome) :
    Coupled (Rd g wd keys f) 1 0 (LL g (look 3 z keys honest m (.tag k sid i l y)) T) (RR g (read z wd honest (.tag k sid i l y)) u) := by
  simp only [look, Records.read]
  rw [RR_get]
  cases e : (u.1.shadow.dealer sid i).filter fun a => honest ∨ (u.1.shadow.known a.1 l).isSome with
  | none =>
    have n (a) (d : drawn keys sid i l = some a) : ¬ (honest ∨ (3 : Stage) = 0 ∨ m.Shown sid i l) := fun c => by
      obtain ⟨w, hw, -, c⟩ := (sd.mine fun a => hx a _).1 ⟨d, c⟩
      exact Option.filter_eq_none_iff.1 e w hw (by simpa using c)
    split
    · next d => rw [if_neg (n _ d)]; exact fin_table h trivial
    · exact fin_table h trivial
  | some a =>
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨d, c⟩ := (sd.mine fun a => hx a _).2 ⟨a, e1, rfl, by simpa using e2⟩
    simp only [d, if_pos c]
    rw [LL_bind, LL_priv, host_flat (z := .inl (.inr (.tagKey ..))) trivial, PMF.pure_bind, RR_bind, RR_hidden,
      host_flat (z := .inl (.inr (.tagKey ..))) trivial, PMF.pure_map, PMF.pure_bind]
    dsimp only
    split; exacts [fin_hidden h (x := .tag 0 sid i l y) (.inl trivial) trivial, fin_table h (x := .tag k sid i l y) trivial]
theorem look_mixed {honest k sid V G v i l} (c : i ∈ p.C ∨ l ∈ p.C) :
    look 3 z keys honest m (.pad k sid V G v i l) = pub (.pad k sid V G v i l) := by
  simp only [look]; split; · rfl
  rcases c with c | c <;> simp only [drawn, c, if_true]
  split <;> first | rfl | simp_all
theorem rd_common [Countable π.kem.EK] (h : St g wd keys f T u) (sd : Side keys ω m f.shadow) (honest : Prop) (x : In p π) (hx : honest → Honest g keys m.state x)
    (h0 : ∀ K ct sid V i j, x ≠ .give K ct sid V i j) (h1 : ∀ k sid i l, x ≠ .stream k sid i l) (h2 : ∀ k sid V G v i l, x = .pad k sid V G v i l → i ∈ p.C ∨ l ∈ p.C) :
    Coupled (Rd g wd keys f) 1 0 (LL g (look 3 z keys honest m x) T) (RR g (read z wd honest x) u) := by
  have sd' := sd.grown h.grown
  cases x with
  | mask =>
    simp only [look, Records.read, show ((3 : Stage) = 0) = False by decide, or_false]
    split; exacts [fin_hidden h (.inl (by trivial)) (by trivial), fin_table h trivial]
  | kappa k a i l => exact rd_keyed h sd' (x := .kappa k a i l) trivial hx
  | half k a i l => exact rd_keyed h sd' (x := .half k a i l) trivial hx
  | tagKey k a i l => exact rd_keyed h sd' (x := .tagKey k a i l) trivial hx
  | tag k a i l y => exact rd_tag h sd' hx
  | stream => exact (h1 _ _ _ _ rfl).elim
  | give => exact (h0 _ _ _ _ _ _ rfl).elim
  | pad => rw [look_mixed (h2 _ _ _ _ _ _ _ rfl)]; exact rd_mixed h sd honest (h2 _ _ _ _ _ _ _ rfl)
  | deal => exact rd_deal h _ _ _ _
  | coin => exact rd_coin h _ _ _
theorem rd_adversary [Countable π.kem.EK] (h : St g wd keys f T u) (sd : Side keys ω m f.shadow) (x : In p π) :
    Coupled (Rd g wd keys f) 1 0 (LL g (look 3 z keys False m x) T) (RR g (read z wd False x) u) := by
  have sd' := sd.grown h.grown
  cases x with
  | stream k sid i l =>
    simp only [look, Records.read, if_true]
    split
    · next e =>
      obtain ⟨y, e, e1, e2⟩ := (sd'.mine False.elim).1 e
      rw [RR_congr (keyed_pos e e1 e2)]
      rw [sdealer, ← sd'.state] at e
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨d1, d2⟩ := sd'.dealt _ _ _ hw l
      have : (u.1.shadow.known w.1 l) = some (pointsAt ω sid w.1 l) := by
        have := e2.resolve_left id; rw [d2] at this ⊢; split_ifs at this ⊢; rfl; cases this
      rw [(dealer_iff.1 hw).1, this, LL_map, RR_map, Option.getD_some, Option.getD_some, d1]
      exact Rd.map _ (fin_hidden h (x := .stream k sid i l) (.inl trivial) trivial)
    · next e => rw [RR_congr (keyed_neg fun a => e ((sd'.mine False.elim).2 a))]; exact fin_table h trivial
  | pad k sid V G v i l =>
    by_cases c : i ∈ p.C ∨ l ∈ p.C
    · exact rd_common h sd False _ False.elim (by simp) (by simp) (by rintro _ _ _ _ _ _ _ ⟨⟩; exact c)
    have st : Stuck g u.1.shadow (.inl (.pad k sid V G v i l)) := .inl (.inr (not_or.1 c))
    simp only [look, Records.read, if_neg c, false_or, show ((3 : Stage) = 0) = False by decide]
    split; · exact fin_table h st
    rw [RR_get]
    have sh (i l) : m.Shown sid i l ↔ ((u.1.shadow.dealer sid i).filter fun y => (u.1.shadow.known y.1 l).isSome).isSome := by
      rw [sd'.shown]; cases u.1.shadow.dealer sid i <;> simp [Option.filter]
    have dr {i l a} (e : (u.1.shadow.dealer sid i).filter (fun y => (u.1.shadow.known y.1 l).isSome) = some a) :
        drawn keys sid i l = some (a.2.1 l) := by
      have := (Option.filter_eq_some_iff.1 e).1
      rw [sdealer, ← sd'.state] at this
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 this
      exact sd'.fine.drawn hw l
    rw [sh, sh]
    cases e1 : (u.1.shadow.dealer sid i).filter fun y => (u.1.shadow.known y.1 l).isSome with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false]; split <;> exact fin_table h st
    | some a =>
    cases e2 : (u.1.shadow.dealer sid l).filter fun y => (u.1.shadow.known y.1 i).isSome with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, and_false, if_false]; split <;> exact fin_table h st
    | some b =>
      simp only [dr e1, dr e2, Option.isSome_some, and_self, if_true]
      rw [LL_half, LL_half, RR_half, RR_half]
      split
      · next e => exact rd_pair h (dr e1) (dr e2) e
      · exact fin_table h st
  | give K ct sid V i j =>
    simp only [look, Records.read, show ((3 : Stage) = 0) = False by decide, or_false, false_and, if_false]
    exact fin_table h trivial
  | _ => exact rd_common h sd False _ False.elim (by simp) (by simp) (by simp)
theorem rd_honest [Countable π.kem.EK] (h : St g wd keys f T u) (sd : Side keys ω m f.shadow) (x : In p π) (hx : Honest g keys m.state x) :
    Coupled (Rd g wd keys f) 1 0 (LL g (look 3 z keys True m x) T) (RR g (trueRead z wd ω m.gifts x) u) := by
  have sd' := sd.grown h.grown
  cases x with
  | stream k sid i l =>
    simp only [look, trueRead, if_true, true_or, and_true]
    rw [RR_get, sdealer, ← sd'.state]
    cases e : m.state.dealer sid i with
    | none => rw [if_neg fun c => by simpa [e] using hx c]; exact fin_table h trivial
    | some w =>
      by_cases c : w.2.out l = k
      · simp only [sd'.fine.drawn e l, c, if_true, Option.map_some, Option.filter, decide_true, (dealer_iff.1 e).1, Option.getD_some]
        rw [LL_map, RR_map, (sd'.dealt _ _ _ e l).1]
        exact Rd.map _ (fin_hidden h (x := .stream k sid i l) (.inl trivial) trivial)
      · simp only [sd'.fine.drawn e l, Option.some.injEq, c, if_false, Option.map_some, Option.filter, decide_false, Bool.false_eq_true]
        exact fin_table h trivial
  | pad k sid V G v i l =>
    rw [trueRead]; split
    · next c => exact rd_common h sd True _ (fun _ => hx) (by simp) (by simp) (by rintro _ _ _ _ _ _ _ ⟨⟩; exact c)
    · next c =>
      obtain ⟨x, y, e1, e2, e⟩ := hx.2 (not_or.1 c).1 (not_or.1 c).2
      simp only [look, if_neg hx.1, e1, e2, true_or, if_true]
      rw [LL_half, LL_half, if_pos e]
      exact rd_pair h e1 e2 e
  | give K ct sid V i j =>
    simp only [look, trueRead, Records.read, true_or, true_and]
    by_cases c : secret z (sid.1.taker j) ct = some K
    · simp only [c, and_true, if_true]
      rw [LL_map, RR_map]
      exact Rd.map _ (fin_hidden h (x := .give K ct sid V i j) (.inl trivial) trivial)
    · simp only [c, and_false, if_false, id_map]
      exact fin_table h trivial
  | _ => exact rd_common h sd True _ (fun _ => hx) (by simp) (by simp) (by simp)
end Gyre.Records.Shape
