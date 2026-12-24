import Ml87.Glaze.Centred.Proof.Plants.FoldsTie
-- A copy of `Glaze.Centred.Proof.Plants.FoldsActs` at the constants of ML-DSA-87.
/-! # The operations that write no deal and fix no opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {m : Mach π D R} {b b' : Safe π Γ R₀} {g : Lab Γ π R} {i : Party Γ.ρ} {run : ℕ} {s : Kept π Γ.ρ}

theorem does_ora (ok : Ok C (m, b) g) (y) : Does test C U n Qr z u X i run (act (.ora y)) (m, b) s g
    fun a b' s' => s' = s ∧ b'.1 = b.1 ∧ Grows b.2 b'.2 ∧ b'.2 (.pub y) = some a := does ok fun _ => by
  simp only [acting, coded, serve_map]
  rw [sim_hashed]
  exact (pub_le y ok.1.alike).map fun v b' r x => ⟨(ok.1.read x.2.1.1 x.2.1.2).1.after _ _ nofun, x.1, rfl, x.2.1.1, x.2.1.2.2.2, x.2.2⟩
theorem asks_le (c x) (v : Register Γ π) : Below D test C n Qr z u X (register (· ∈ C) c x v) b (register (· ∈ C) c x v) fun a b' a' => a = a' ∧ b' = b := by
  cases x
  exacts [.pure ⟨rfl, rfl⟩, .pure ⟨rfl, rfl⟩, (Le.sample _ (L := fun a b' a' => a = a' ∧ b' = b) fun _ => ⟨rfl, rfl⟩).map fun _ _ _ x => ⟨by rw [x.1], x.2⟩]
theorem asking_le (t : Tie m b g) (c x) : Below D test C n Qr z u X (asking C 7 c x m) b (g.ask C c x) fun r b' r' => r.1 = r'.1 ∧ b' = b ∧ Tie r.2 b r'.2 := by
  have own (x) : Below D test C n Qr z u X ((fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) c x m.register) b
      ((fun r => (r.1, { g with register := r.2 })) <$> register (· ∈ C) c x g.register) fun r b' r' => r.1 = r'.1 ∧ b' = b ∧ Tie r.2 b r'.2 := by
    rw [t.register]
    exact (asks_le c x m.register).map fun _ _ _ e => ⟨by rw [e.1], e.2, t.1, by rw [e.1], t.3, t.4, t.5, t.6, t.7, t.8, t.9, t.10, t.11⟩
  cases x with
  | coins kid y =>
    simp only [asking, Lab.ask, Nat.reduceLeDiff, if_true]
    rw [show g.keyed kid = m.keyed kid from congrFun t.keyed kid]
    cases m.keyed kid
    · exact own _
    refine (offer_le _).bind ?_
    rintro (_ | a) _ _ ⟨rfl, rfl⟩
    exacts [own _, .pure ⟨rfl, rfl, t⟩]
  | _ => exact own _
theorem does_describe (ok : Ok C (m, b) g) : Does test C U n Qr z u X i run (act .describe) (m, b) s g (Quiet b s) :=
  quiet (y := .describe) (f := id) ok rfl fun _ => (asking_le ok.1 (some i) .describe).mono fun _ _ _ x => ⟨x.2.1 ▸ x.2.2.after _ _ nofun, x.1, x.2.1 ▸ .refl⟩
theorem uniform_le {y : Inner π Γ} (t : Tie m b g) (l : PMF y.Ans) (e : ∀ i run r lst kid v x, y ≠ .act i run (.store r lst kid v x)) :
    Below D test C n Qr z u X ((·, m) <$> sample l) b ((·, g) <$> sample l) fun r b' c => Tie (r.2.after C y r.1) b' c.2 ∧ r.1 = c.1 ∧ Still b b' :=
  (Le.sample _ (L := fun a b' a' => a = a' ∧ b' = b) fun _ => ⟨rfl, rfl⟩).map fun _ _ _ x =>
    ⟨x.2 ▸ t.after _ _ fun _ _ _ _ _ _ _ c => (e _ _ _ _ _ _ _ c).elim, x.1, x.2 ▸ .refl⟩
theorem does_toss (ok : Ok C (m, b) g) : Does test C U n Qr z u X i run (act .toss) (m, b) s g (Quiet b s) :=
  quiet (y := .toss) (f := id) ok rfl fun _ => uniform_le (y := .act i run .toss) ok.1 _ nofun
theorem does_commit (ok : Ok C (m, b) g) (r) : Does test C U n Qr z u X i run (act (.commit r)) (m, b) s g (Quiet b s) :=
  quiet (y := .commit (s.fill r)) (f := id) ok rfl fun _ => uniform_le (y := .act i run (.commit r)) ok.1 _ nofun
theorem does_sign (ok : Ok C (m, b) g) (t) : Does test C U n Qr z u X i run (act (.sign t)) (m, b) s g (Quiet b s) :=
  quiet (y := .crypt (.sign t)) (f := id) ok rfl fun al => by
    simp only [acting, pretend₅, byService, serve_call, Stock.serve, serving, if_neg al.2.1, Functor.map_map, ok.1.signed]
    exact (Le.closed _ (L := fun a b' a' => a = a' ∧ b' = b) fun _ => ⟨rfl, rfl⟩).map fun _ _ _ x =>
      ⟨x.2 ▸ ⟨ok.1.1, ok.1.2, rfl, ok.1.4, ok.1.5, ok.1.6, ok.1.7, ok.1.8, ok.1.9, ok.1.10, ok.1.11⟩, x.1, x.2 ▸ .refl⟩
theorem does_verify (ok : Ok C (m, b) g) (l vk t σ) : Does test C U n Qr z u X i run (act (.verify l vk t σ)) (m, b) s g (Quiet b s) :=
  quiet (y := .crypt (.verify l vk t σ)) (f := id) ok rfl fun _ => by
    simp only [acting, pretend₅, byService, checkBy]
    split
    · exact .pure ⟨ok.1.after _ _ nofun, rfl, .refl⟩
    · next c => exact .pure ⟨ok.1.after _ _ nofun, by simp [c, rekey, ok.1.signed], .refl⟩
theorem does_load (ok : Ok C (m, b) g) (kid) : Does test C U n Qr z u X i run (act (.load kid)) (m, b) s g (Quiet b s) :=
  quiet (y := .load kid) (f := id) ok rfl fun _ => .pure ⟨ok.1.after (.act i run (.load kid)) _ nofun, rfl, .refl⟩
theorem does_session (ok : Ok C (m, b) g) (kid y) : Does test C U n Qr z u X i run (act (.session kid y)) (m, b) s g (Quiet b s) :=
  quiet (y := .session kid y) (f := id) ok rfl fun _ => by
    simp only [acting, pretend₅, Nat.reduceLeDiff, if_false, ok.1.keyed]
    cases m.keyed kid
    · exact .pure ⟨ok.1.after _ _ nofun, rfl, .refl⟩
    · exact (offer_le _).map fun _ _ _ x => ⟨x.2 ▸ ok.1.after _ _ nofun, by rw [x.1]; rfl, x.2 ▸ .refl⟩
theorem does_draw (ok : Ok C (m, b) g) {r coins y A} (e : b.2 (.pub (.toss r.sid coins)) = some y) (e' : b.2 (.pub (.matrix y.1)) = some A) :
    Does test C U n Qr z u X i run (act (.draw r coins)) (m, b) s g (Quiet b s) :=
  quiet (y := .draw (s.fill r)) (f := id) ok rfl fun _ => by
    simp only [acting, pretend₅, Nat.reduceLeDiff, if_false, if_true, ok.1.number, Kept.fill]
    refine .left ((repub e).mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine .left ((repub e').mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine .left (stopIf_le.mono ?_)
    rintro _ _ _ ⟨-, rfl⟩
    cases m.number r.sid
    · exact .pure ⟨ok.1.after _ _ nofun, rfl, .refl⟩
    · exact (offer_le _).map fun _ _ _ x => ⟨x.2 ▸ ok.1.after _ _ nofun, x.1, x.2 ▸ .refl⟩
theorem does_store (ok : Ok C (m, b) g) {r lst kid v t} (e : b.2 (.pub (.list r.sid r.coms)) = some lst) (e' : b.2 (.pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, t⟩)) = some kid) :
    Does test C U n Qr z u X i run (act (.store r lst kid v t)) (m, b) s g (Quiet b s) :=
  quiet (y := .store (s.fill r) kid (r.a, t) v) (f := id) ok rfl fun _ => by
    simp only [acting, pretend₅, Nat.reduceLeDiff, Nat.reduceEqDiff, false_and, if_false, if_true]
    refine .left ((repub e).mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine .left ((repub e').mono ?_)
    rintro _ _ _ ⟨rfl, rfl⟩
    refine .left (stopIf_le.mono ?_)
    rintro _ _ _ ⟨-, rfl⟩
    exact .pure ⟨ok.1.after _ _ (by rintro _ _ _ _ _ _ _ ⟨⟩; exact e'), trivial, .refl⟩

/-! ## The values under agree -/
theorem agreeing_le (t : Tie m b g) {r l} (out : Bool) (root : Rooted b.1 b.2 i r.cm r.sid s.seeds s.roots) : Below D test C n Qr z u X (agreeing C U 7 X i r out l m) b
    (sim C U z u (shows C U X) i run (.agree (s.fill r) l out) g) fun y b' c => y.1 = c.1 ∧ Tie y.2 b' c.2 ∧ Still b b' := by
  have cells (y) : Below D test C n Qr z u X ((fun y => (y.1, { m with agreed := y.2 })) <$> cell m.agreed y (sample (Common.unif B32))) b
      ((fun y => (y.1, { g with agreed := y.2 })) <$> cell g.agreed y (sample (Common.unif B32))) fun y b' c => y.1 = c.1 ∧ Tie y.2 b' c.2 ∧ Still b b' := by
    rw [t.agreed, cell, cell]
    cases m.agreed y
    · exact ((Le.sample _ (L := fun a b' a' => a = a' ∧ b' = b) fun _ => ⟨rfl, rfl⟩).map (L' := fun a b' a' => a = a' ∧ b' = b) fun _ _ _ x => ⟨by rw [x.1], x.2⟩).map
        fun _ _ _ x => ⟨by rw [x.1], x.2 ▸ ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, by rw [x.1], t.9, t.10, t.11⟩, x.2 ▸ .refl⟩
    · exact .pure ⟨rfl, ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, rfl, t.9, t.10, t.11⟩, .refl⟩
  have mixed (c : l ∈ C) (a a' sum) (e : {a, a'} = ({i, l} : Finset _)) : Below D test C n Qr z u X ((·, m) <$> fetch C i r.cm (.agree r.salt a a' sum)) b
      (g.read (.agree r.salt a a' (s.roots l) sum)) fun y b' c => y.1 = c.1 ∧ Tie y.2 b' c.2 ∧ Still b b' := by
    rw [fetch, if_neg (by rw [Use.group, e]; exact fun d => disjoint_left.1 d (by simp) c)]
    refine .mapL (.left ((reroot root l e).mono ?_))
    rintro _ _ _ ⟨rfl, rfl⟩
    exact (pub_le (.agree r.salt a a' (s.roots l) sum) t.alike).mono fun _ _ _ x => ⟨x.1, t.read x.2.1.1 x.2.1.2⟩
  by_cases c : l ∈ C <;> cases out <;> simp only [agreeing, pretend₅, Nat.reduceLeDiff, if_false, if_true, Bool.false_eq_true, c]
  · rw [t.number]; exact mixed c l i _ (pair_comm ..)
  · rw [t.number]; exact mixed c i l _ rfl
  exacts [cells (r.sid, l, i), cells (r.sid, i, l)]
theorem does_agree (ok : Ok C (m, b) g) {r} (l) (root : Rooted b.1 b.2 i r.cm r.sid s.seeds s.roots) :
    Does test C U n Qr z u X i run (act (.agree r l)) (m, b) s g (Quiet b s) :=
  quiet (y := .agree (s.fill r) l true) (f := id) ok rfl fun _ => (agreeing_le ok.1 true root).mono fun _ _ _ x => ⟨x.2.1.after _ _ nofun, x.1, x.2.2⟩
theorem each_both {Q Q' σ τ : Type} {V : Q → Type} {V' : Q' → Type} {k : (x : Q) → σ → Code π D R (V x × σ)} {k' : (x : Q') → τ → OnOffer D R (V' x × τ)}
    {I : σ → Safe π Γ R₀ → τ → Prop} {l : ℕ} {f : Fin l → Prog Q V α} {f' : Fin l → Prog Q' V' α}
    (h : ∀ j m b g, I m b g → Below D test C n Qr z u X ((f j).serve k m) b ((f' j).serve k' g) fun a b' r => a.1 = r.1 ∧ I a.2 b' r.2) {m g} (i : I m b g) :
    Below D test C n Qr z u X ((each l f).serve k m) b ((each l f').serve k' g) fun a b' r => a.1 = r.1 ∧ I a.2 b' r.2 := by
  induction l generalizing m b g with
  | zero => exact .pure ⟨rfl, i⟩
  | succ l ih =>
    simp only [each_succ, serve_seq, serve_pure]
    exact (h 0 _ _ _ i).bind fun _ _ _ x => (ih (fun j => h j.succ) x.2).bind fun _ _ _ y => .pure ⟨by rw [x.1, y.1], y.2⟩
theorem does_check (ok : Ok C (m, b) g) {r} (agree) (root : Rooted b.1 b.2 i r.cm r.sid s.seeds s.roots) :
    Does test C U n Qr z u X i run (act (.check r agree)) (m, b) s g (Quiet b s) := does ok fun _ => by
  simp only [acting, coded, serve_map, others, forMembers]
  refine (each_both (I := fun m b' g => Tie m b' g ∧ Still b b') (fun j m b' g t => ?_) ⟨ok.1, .refl⟩).map fun _ _ _ x =>
    ⟨x.2.1.after _ _ nofun, by rw [x.1], rfl, x.2.2⟩
  split
  · rw [op₅, serve_call, serve_call]
    exact (agreeing_le t.1 false (root.still t.2)).mono fun _ _ _ x => ⟨x.1, x.2.1, t.2.trans x.2.2⟩
  · exact .pure ⟨rfl, t⟩

/-! ## The first rounds -/
theorem nameless {cm} (ok : Ok C (m, b) g) (h : (b.1.sec (i, cm)).stage ≤ 2) : (b.1.sec (i, cm)).sid = none :=
  by_contra fun c => absurd (((ok.2.2.stage i cm).2.1 c).trans h) (by decide)
theorem does_deal (ok : Ok C (m, b) g) (cm count keys) : Does test C U n Qr z u X i run (act (.deal cm count keys)) (m, b) s g
    fun _ b' s' => Moves (i, cm) b b' ∧ Cur C z u b'.1 i cm s' ∧ (b.1.sec (i, cm)).stage = 0 := does ok fun _ => by
  simp only [acting, stopIf, Nat.reduceEqDiff, false_and, if_false, pure_bind]
  refine .mapL (safe_le (fun op => (deal_le op.1 op.2.2 ok.1.alike).mono fun _ _ _ x => ?_) rfl)
  exact ⟨(ok.1.early x.2.2.1 x.2.1 (nameless ok (op.2.1 ▸ Nat.zero_le _))).after _ _ nofun, x.1, ⟨x.2.2.1, x.2.1.2.2.keeps⟩, x.2.2.2, op.2.1⟩
theorem does_take (ok : Ok C (m, b) g) {cm} (cms parcels) (cur : Cur C z u b.1 i cm s) : Does test C U n Qr z u X i run (act (.take cm cms parcels)) (m, b) s g
    fun a b' s' => Moves (i, cm) b b' ∧ (a → Cur C z u b'.1 i cm s' ∧ ∀ j, s'.got j = ((b'.1.sec (i, cm)).got j).map (full C z u i)) := does ok fun _ => by
  refine .mapL (safe_le (fun op => (take_le op.1 cur ok.1.alike).mono fun _ _ _ x => ?_) rfl)
  exact ⟨(ok.1.early x.2.2.1 x.2.1 (nameless ok (op.2.1 ▸ one_le_two))).after _ _ nofun, x.1, ⟨x.2.2.1, x.2.1.2.2.keeps⟩, x.2.2.2⟩
theorem does_greet (ok : Ok C (m, b) g) {cm} (sid) (cur : Cur C z u b.1 i cm s) (got : ∀ j, s.got j = ((b.1.sec (i, cm)).got j).map (full C z u i)) :
    Does test C U n Qr z u X i run (act (.greet cm sid)) (m, b) s g
      fun _ b' s' => Moves (i, cm) b b' ∧ Cur C z u b'.1 i cm s' ∧ Rooted b'.1 b'.2 i cm sid s'.seeds s'.roots := does ok fun _ => by
  simp only [acting, stopIf, Nat.reduceEqDiff, false_and, if_false, pure_bind]
  refine .mapL (safe_le (fun op => (greet_le cur got ok.1.alike).mono fun _ _ _ x => ?_) rfl)
  exact ⟨(ok.1.early x.2.2.1 x.2.1 (nameless ok op.2.1.le)).after _ _ nofun, x.1, ⟨x.2.2.1, x.2.1.2.2.keeps⟩, x.2.2.2⟩
theorem does_meet (ok : Ok C (m, b) g) {r} (same) (cur : Cur C z u b.1 i r.cm s) (root : Rooted b.1 b.2 i r.cm r.sid s.seeds s.roots) :
    Does test C U n Qr z u X i run (act (.meet r same)) (m, b) s g
      fun _ b' s' => s' = s ∧ Moves (i, r.cm) b b' ∧ Cur C z u b'.1 i r.cm s ∧ Rooted b'.1 b'.2 i r.cm r.sid s.seeds s.roots := does ok fun _ => by
  refine .mapL (safe_le (fun op => (meet_le cur root ok.1.alike).mono ?_) rfl)
  rintro ⟨a, _⟩ T c ⟨e, e', al, k, ne, rfl⟩
  have keep {l cm sid seeds roots} (h : Rooted b.1 b.2 l cm sid seeds roots) :
      Rooted { b.1 with sec := update b.1.sec (i, r.cm) { b.1.sec (i, r.cm) with stage := k } } T l cm sid seeds roots := by
    refine ⟨?_, ?_, fun j => al.2.2 _ _ (h.2.2 j)⟩ <;> by_cases c : (l, cm) = (i, r.cm)
    · simpa [c] using h.1
    · simpa [update_of_ne c] using h.1
    · simpa [c] using h.2.1
    · simpa [update_of_ne c] using h.2.1
  have t := (ok.1.read (b' := (b.1, T)) rfl al).1
  exact ⟨Tie.after (m := m) (by exact ⟨t.1, t.2, t.3, t.4, t.5, t.6, t.7, t.8, t.9, fun _ _ _ h => keep (ok.1.roots _ _ _ (by rw [al.2.1] at h; exact h)), t.11⟩)
    (.act i run (.meet r same)) a nofun, e, e',
    ⟨fun _ ne => update_of_ne ne .., al.2.2.keeps⟩, ⟨by simpa using ne, by simpa using cur.2.1, by simpa using cur.2.2⟩, keep root⟩

end Glaze.Game.Generated.Plants.Folding
