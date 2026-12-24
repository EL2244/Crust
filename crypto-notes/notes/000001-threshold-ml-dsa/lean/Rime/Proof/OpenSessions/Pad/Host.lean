import Common.Hops.Proof.On
import Common.OracleGames.Proof.WholeTop
import Rime.Proof.OpenSessions.Pad.Step
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Q Q' τ τ' α ι : Type} {R : Q → Type} {R' : Q' → Type}
  {w : (x : Q) → τ → PMF (R x × τ)} {w' : (x : Q') → τ' → PMF (R' x × τ')} {m : Sim ℓ W R} {m' : Sim ℓ W R'}
  {Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop} (C' : PieceSet (setting ℓ W))
def pending (s : State ℓ W) (p : Pend ℓ W) : Prop := ∃ g ∈ s.group, ∃ l, waits C' g.gid l.1 (s.links l) p
structure Agree (Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop) (s : State ℓ W) (t : τ) (s' : State ℓ W) (t' : τ') : Prop where
  eq : s' = { s with kept := s'.kept }
  idle : s.group = none → ∀ l, s.links l = ⟨none, none⟩
  rel : Rel (pending C' s) s.kept.next ⟨s.kept, t, s'.kept, t'⟩
theorem Cpl.ite {β β' : Type} {c : Prop} [Decidable c] {a b : Prog Q R β} {a' b' : Prog Q' R' β'} {t t' I}
    (h : c → Cpl w w' a t a' t' I) (k : ¬ c → Cpl w w' b t b' t' I) :
    Cpl w w' (if c then a else b) t (if c then a' else b') t' I := by split <;> [exact h ‹_›; exact k ‹_›]
variable {C'} (H : Match w w' m m' (seedCount W) Rel)
include H
theorem cpl_answer (y) {s t s' t'} (h : Agree C' Rel s t s' t') (own : s.Owns) :
    Cpl w w' (answer m C' y s) t (answer m' C' y s') t' fun r t r' t' => r.1 = r'.1 ∧ Agree C' Rel r.2 t r'.2 t' := by
  obtain ⟨e, idle, rel⟩ := h
  generalize s'.kept = K' at e rel
  subst e
  have stay : Agree C' Rel s t { s with kept := K' } t' := ⟨rfl, idle, rel⟩
  have twin {β γ : Type} {p : Prog Q R β} {p' : Prog Q' R' β} {f f' : β → γ × State ℓ W} (h : Twin w w' t t' p p')
      (k : ∀ b, (f b).1 = (f' b).1 ∧ Agree C' Rel (f b).2 t (f' b).2 t') :
      Cpl w w' (f <$> p) t (f' <$> p') t' fun r t r' t' => r.1 = r'.1 ∧ Agree C' Rel r.2 t r'.2 t' :=
    Cpl.map h fun b _ _ _ ⟨e, e1, e2⟩ => by subst e e1 e2; exact k b
  cases y with
  | s y => exact twin (H.h y rel) fun _ => ⟨rfl, stay⟩
  | f y => exact twin (H.f _ _ y) fun _ => ⟨rfl, stay⟩
  | tries =>
    have e1 : m.tries = sample (pieceLaw (setting ℓ W) (List.finRange 64)) := by rw [H.left]; rfl
    have e2 : m'.tries = sample (pieceLaw (setting ℓ W) (List.finRange 64)) := by rw [H.right]; rfl
    simp only [answer, e1, e2]
    split
    · exact twin (.sample _) fun _ => ⟨rfl, rfl, idle, rel⟩
    · exact .pure ⟨rfl, stay⟩
  | deal img =>
    have e1 (A y z) : m.deal A y z = pure (image A y) := by rw [H.left]; rfl
    have e2 (A y z) : m'.deal A y z = pure (image A y) := by rw [H.right]; rfl
    simp only [answer, e1, e2]
    split
    · exact twin (.pure _) fun _ => ⟨rfl, rfl, idle, rel⟩
    · exact .pure ⟨rfl, stay⟩
  | load i E k =>
    have hc (j y z) : Twin w w' t t' (m.check j y z) (m'.check j y z) := by rw [H.left, H.right]; exact .pure _
    simp only [answer]
    split
    swap
    · exact .pure ⟨rfl, stay⟩
    refine Cpl.ite (fun _ => Cpl.ite (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, idle, rel⟩) fun _ => .pure ⟨rfl, stay⟩
    refine Cpl.bind (Twin.mapM (fun S => Twin.map _ (hc _ _ _)) _) fun ok _ _ _ ⟨e, e1, e2⟩ => ?_
    subst e e1 e2
    refine Cpl.pure ?_
    obtain ⟨n1, n2, n3⟩ := H.same rel
    have := H.set s.kept.next s.kept.passed (s.kept.rows ++ (ok.filter Prod.snd).map fun y : Set ℓ W × Bool => (i, y.1)) rel
    rw [show ({ K' with next := s.kept.next, passed := s.kept.passed, rows := _ } : Kept ℓ W) =
      { K' with rows := K'.rows ++ (ok.filter Prod.snd).map fun y : Set ℓ W × Bool => (i, y.1) } by
        simp only at n1 n2 n3; rw [← n1, ← n2, ← n3]] at this
    split <;> exact ⟨rfl, rfl, idle, this⟩
  | name gid vs =>
    simp only [answer]
    refine .pure ⟨trivial, ?_⟩
    split
    swap
    · exact stay
    split
    swap
    · exact stay
    rename_i c
    refine ⟨rfl, fun e => (nomatch e), H.mono rel (fun p ⟨_, _, l, i⟩ => ?_) le_rfl⟩
    have := i.num
    rw [idle c.1 l] at this; cases this
  | request i l free y =>
    simp only [answer]
    split
    swap
    · exact .pure ⟨rfl, stay⟩
    rename_i g E eg _
    have n := own.next; have n' := own.commits
    have c (h : (free && (room (G := setting ℓ W) (s.log.map (g.gid, ·)) g.gid).offer) = true) :
        2 * (ℓ.K + 4) * offers s + 2 * (ℓ.K + 4) ≤ 2 * (ℓ.K + 4) * W.qOff := by
      rw [Bool.and_eq_true, room_offer, decide_eq_true_eq] at h
      exact Nat.mul_le_mul_left _ h.2
    refine Cpl.map (both_step (x := ⟨s.kept, t, K', t'⟩) g ⟨i, s.ks i, E⟩ H (O := fun p => ∃ l' ≠ (i, l), waits C' g.gid l'.1 (s.links l') p)
      _ y (s.links (i, l)) (fun p ⟨l', e, u⟩ v => own.apart _ _ e u.num v) (own.nodup _)
      (fun h => by have := c h; unfold seedCount; omega) (fun h h' => ?_) ⟨H.mono rel (fun p u => ⟨g, eg, ?_⟩) le_rfl, rfl⟩)
      fun ⟨r, K⟩ _ ⟨_, K₁⟩ _ ⟨e, u⟩ => ?_
    · have := c h
      rw [room_commit, decide_eq_true_eq] at h'
      unfold seedCount; omega
    · exact u.elim (fun ⟨l', _, u⟩ => ⟨l', u⟩) fun u => ⟨_, u⟩
    · cases e
      refine ⟨rfl, rfl, fun e => (nomatch eg.symm.trans e), H.mono u (fun p ⟨g', e', l', v⟩ => ?_) le_rfl⟩
      cases eg.symm.trans e'
      by_cases e : l' = (i, l)
      · subst e; exact .inr (by simpa only [update_self] using v)
      · exact .inl ⟨l', e, by simpa only [update_of_ne e] using v⟩
def Ends (Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop) (E E' : Event ℓ W) (out : Bool → τ → Bool) (out' : Bool → τ' → Bool) : Prop :=
  ∀ ok (s : State ℓ W) t K' t' P n, Rel P n ⟨s.kept, t, K', t'⟩ → out (decide (E ok s)) t → out' (decide (E' ok { s with kept := K' })) t'
theorem cpl_ending {E E' out out'} (l : Ends Rel E E' out out') (c o) {s t s' t'} (h : Agree C' Rel s t s' t') :
    Cpl w w' (ending m c E o s) t (ending m' c E' o s') t' fun b t b' t' => out b t → out' b' t' := by
  obtain ⟨e, -, rel⟩ := h
  generalize s'.kept = K' at e rel
  subst e
  have two {β γ : Type} (o : Option β) {a b a' b'} {I : γ → τ → γ → τ' → Prop} (h : Cpl w w' a t a' t' I)
      (k : ∀ y, Cpl w w' (b y) t (b' y) t' I) : Cpl w w' (o.elim a b) t (o.elim a' b') t' I := by
    cases o <;> [exact h; exact k _]
  refine two s.group (.pure (l _ s _ _ _ _ _ rel)) fun g => ?_
  refine Cpl.bind (twin_verdict (H.f _ _) _ _ _ _ _ _ _ _) fun ok _ _ _ ⟨e, e1, e2⟩ => ?_
  subst e e1 e2
  exact Cpl.bind (both_muOf H (x := ⟨s.kept, _, K', _⟩) _ _ ⟨rel, rfl⟩) fun r _ r' _ ⟨_, u, _⟩ =>
    .pure (l _ { s with kept := r.2 } _ _ _ _ _ u)
omit H

abbrev lowLaw : (z : Bytes ⊕ Own ℓ W) → PMF (Low ℓ W z) := laws fipsLaw Own.law
instance (z : Bytes ⊕ Own ℓ W) : Countable (Low ℓ W z) := by
  rcases z with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> infer_instance
variable (C')
def pres (u : (y : Q) → τ → Prog _ (Low ℓ W) (R y × τ)) (t : τ) (m : Sim ℓ W R) (c : Win) (E : Event ℓ W) (out : Bool → τ → Bool) :
    Game (Input ℓ W) (Replies ℓ W) Dealt.Output :=
  .on lowLaw ((fun y => (y.1, y.2, t)) <$> first) (Law.nest (answer m C') u)
    fun o s => (fun r => out r.1 r.2) <$> (ending m c E o s.1).serve u s.2
theorem avg_serve {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (u : (y : Q) → τ → Prog Z V (R y × τ)) (p : Prog Q R α) (t : τ)
    (f : α × τ → β) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> p.serve u t)) F = val (fun y t => fixed g (u y t)) (fun a t => F (f (a, t))) p t := by
  rw [fixed_map, avg_map, fixed_serve]; rfl
theorem avg_first {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : Input ℓ W × State ℓ W → β) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> first)) F = avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Parties ℓ → Key)) fun ks =>
      F (f ((rho, A, fun i => (W.identity.gen (ks i)).1), .start rho A ks fun i => (W.identity.gen (ks i)).1)) := by
  have e {γ : Type} (p : PMF γ) : fixed g (sample p) = p := PMF.bind_pure p
  simp only [first, starts, fixed_map, fixed_bind, Tool.Hyb.avg_map, Tool.Hyb.avg_bind', e]
theorem pres_le {u : (y : Q) → τ → Prog _ (Low ℓ W) (R y × τ)} {u' : (y : Q') → τ' → Prog _ (Low ℓ W) (R' y × τ')} {t t' c E E' out out'}
    (tame : m.Tame) (Rel : ((z : _) → Low ℓ W z) → (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop)
    (H : ∀ g, Match (fun y t => fixed g (u y t)) (fun y t => fixed g (u' y t)) m m' (seedCount W) (Rel g))
    (start : ∀ g, Rel g (fun _ => False) 0 ⟨.empty, t, .empty, t'⟩) (l : ∀ g, Ends (Rel g) E E' out out') (B : Player ℓ W) :
    (pres C' u t m c E out).chance B ≤ (pres C' u' t' m' c E' out').chance B := by
  refine on_le _ (fun g s s' => Agree C' (Rel g) s.1 s.2 s'.1 s'.2 ∧ s.1.Owns) (fun g F F' le => ?_)
    (fun g y s s' F F' h le => ?_) (fun g o s s' h => ?_) B
  · rw [avg_first, avg_first]
    exact Tool.Hyb.avg_mono _ fun _ => Tool.Hyb.avg_mono _ fun _ => Tool.Hyb.avg_mono _ fun _ => le _ _ _
      ⟨⟨rfl, fun _ _ => rfl, (H g).mono (start g) (fun _ ⟨_, e, _⟩ => nomatch e) le_rfl⟩, owns_start ..⟩
  · rw [Law.nest, Law.nest, avg_serve, avg_serve]
    exact (cpl_answer (H g) y h.1 h.2).leaves (owns_answer tame C' y h.2) _ _ fun ⟨_, _⟩ _ ⟨_, _⟩ _ ⟨⟨e, i⟩, o⟩ => by
      cases e; exact le _ _ _ ⟨i, o⟩
  · rw [← Tool.Hyb.avg_ind, ← Tool.Hyb.avg_ind, avg_serve, avg_serve]
    refine cpl_ending (H g) (l g) c o h.1 _ _ fun b t b' t' i => ?_
    cases e : out b t
    · exact zero_le
    · rw [i e]
def bare (z : Bytes ⊕ Own ℓ W) (_ : Unit) : Prog _ (Low ℓ W) (Low ℓ W z × Unit) := (·, ()) <$> call z
theorem serve_bare (p : Prog _ (Low ℓ W) α) : p.serve bare () = (·, ()) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem low_eq (m : Sim ℓ W (Low ℓ W)) (c E) (B : Player ℓ W) :
    (low C' m c E).chance B = (pres C' bare () m c E fun b _ => b).chance B := by
  have a (g) (y s F) : avg (fixed g (Law.nest (answer m C') bare y s)) F = avg (fixed g (answer m C' y s.1)) fun r => F (r.1, r.2, ()) := by
    rw [Law.nest, serve_bare, fixed_map, fixed_map, avg_map, avg_map]; rfl
  have b (o s) : (fun r : Bool × Unit => r.1) <$> (ending m c E o s).serve bare () = ending m c E o s := by
    rw [serve_bare, Functor.map_map]; exact id_map' _
  refine le_antisymm (on_le _ (fun _ s s' => s = s'.1) (fun g F F' le => ?_) (fun g y s s' F F' h le => ?_) (fun g o s s' h => ?_) B)
    (on_le _ (fun _ s' s => s = s'.1) (fun g F F' le => ?_) (fun g y s' s F F' h le => ?_) (fun g o s' s h => ?_) B)
  · rw [fixed_map, avg_map]; exact Tool.Hyb.avg_mono _ fun _ => le _ _ _ rfl
  · rw [a, h]; exact Tool.Hyb.avg_mono _ fun _ => le _ _ _ rfl
  · rw [b, h]
  · rw [fixed_map, avg_map]; exact Tool.Hyb.avg_mono _ fun _ => le _ _ _ rfl
  · rw [a, h]; exact Tool.Hyb.avg_mono _ fun _ => le _ _ _ rfl
  · rw [b, h]
def simLayer {Z₀ : Type} {V₀ : Z₀ → Type} (ν₀ : (z : Z₀) → PMF (V₀ z)) (m : Sim ℓ W (Common.Two R V₀)) (c : Win) (E : Event ℓ W) :
    Layer (Input ℓ W) (Replies ℓ W) Dealt.Output Unit R Bool :=
  ⟨State ℓ W, Z₀, V₀, ν₀, fun _ => first, answer m C', ending m c E⟩
theorem lift {Z₀ Z : Type} {V₀ : Z₀ → Type} {V : Z → Type} (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z))
    (m : Sim ℓ W (Common.Two R V₀)) (c E) (t : τ) (h : (y : Q) → τ → Prog Z V (R y × τ)) (out : Bool → τ → Bool)
    (r : (z : Z₀ ⊕ Z) → Prog _ (Low ℓ W) (Common.Two V₀ V z))
    (keep : ∀ p : Prog _ (Common.Two V₀ V) Bool, lazy lowLaw (p.via r) (fun _ => none) = lazy (laws ν₀ ν) p fun _ => none) (B : Player ℓ W) :
    (Game.on ν (pure ((), t)) h fun b t => pure (out b t)).chance ((simLayer C' ν₀ m c E).run B) =
      (pres C' (fun y t => (Hop.under V₀ h y t).via r) t m c E out).chance B := by
  rw [comp_on]
  refine (on_via r keep ..).symm.trans (congrArg (Game.chance · B) ?_)
  unfold pres
  congr 1
  · funext y s; exact (Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..))
  · funext o s; exact (Hop.via_bind ..).trans (congrArg₂ _ (Hop.via_serve ..) rfl)
end Rime.Sess.Pair
