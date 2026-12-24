import LargeRobust.Proof.Wire.Board.Rare

/-! # Blinds are drawn late and take up the keys, until a guess is right -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open MoulinTables (Name)
open LargeTables (Profile)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_each reads_sample)
open LargeTables.Wire.Thin (reads_via reads_foldlM reads_ite)
open LargeFew.Wire (Fair)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {α β : Type} {g : Fix R} {B : Rec W} {M : Notes W} {S : Sup W}
  {v : View W} {N : Names W} {x : Values W} {j : p.Party} {σ : Sets W}

def still (g : Fix R) (z : Table R) : OnCells R z.Val := pure (g z)
theorem fixed_still (g g' : Fix R) (q : OnCells R α) : fixed g q = fixed g' (q.via (still g)) := by
  induction q with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, fixed, ih]
  | ask z k ih => exact ih _
def IsBlind : Table R → Prop | .blinds _ => True | _ => False
variable (C g) in
def resolve (y : (Fin p.T → W.E) × Option (View W × W.E)) : Fin p.T → W.E := y.2.elim y.1 fun u => y.1 - lift C u.1 u.2 fun j => g (.key u.1 j)
variable (C g) in
def viewOf (S : Sup W) : Maps R | .blinds a => fun w => ((S.lam a).elim w.1 (resolve C g), (S.ref a).getD w.2) | _ => id
theorem viewOf_update {S' : Sup W} {a : Name} (h : ∀ a', a' ≠ a → S'.lam a' = S.lam a' ∧ S'.ref a' = S.ref a') :
    viewOf C g S' = update (viewOf C g S) (.blinds a) (viewOf C g S' (.blinds a)) := by
  funext z
  by_cases c : z = .blinds a
  · subst c; rw [update_self]
  · rw [update_of_ne c]; cases z <;> try rfl
    simp only [viewOf, h _ fun e => c (congrArg _ e)]
abbrev worth (g : Fix R) (q : OnCells R Prop) (a : Maps R) := val Table.law IsBlind g q a
theorem review_lam (e : S.lam v.attempt = none) (o : Option (View W × W.E)) (q : OnCells R Prop) : worth g q (viewOf C g S) =
    mean (unif (Fin p.T → W.E)) fun y => worth g q (viewOf C g { S with lam := update S.lam v.attempt (some (y, o)) }) := by
  have s (y : Fin p.T → W.E) : resolve C g (y, o) = y - o.elim 0 fun u => lift C u.1 u.2 fun j => g (.key u.1 j) := by cases o <;> simp [resolve]
  refine (review (z := .blinds v.attempt) (unif (Fin p.T → W.E)) (fun y => viewOf C g { S with lam := update S.lam v.attempt (some (y, o)) } (.blinds v.attempt))
    (fun φ => ?_) q).trans (mean_congr _ fun y _ => congrArg (worth g q) (viewOf_update (S' := { S with lam := update S.lam v.attempt (some (y, o)) }) fun a n => ⟨update_of_ne n .., rfl⟩).symm)
  simp only [viewOf, e, update_self, Option.elim, s, Table.law, mean_unif_prod, mean_const]
  exact (mean_unif_equiv (Equiv.subRight _) fun y => mean (unif W.E) fun b => φ (y, (S.ref v.attempt).getD b)).symm
theorem review_ref (q : OnCells R Prop) : worth g q (viewOf C g S) =
    mean (fixed g ((S.ref v.attempt).elim (sample (unif W.E)) pure : OnCells R W.E)) fun ρ => worth g q (viewOf C g { S with ref := update S.ref v.attempt (some ρ) }) := by
  rcases e : S.ref v.attempt with _ | ρ
  swap; · rw [Option.elim, LowBits.fixed_pure, mean_pure, ← e, update_eq_self]
  rw [Option.elim, LowBits.fixed_sample]
  refine (review (z := .blinds v.attempt) (unif W.E) (fun y => viewOf C g { S with ref := update S.ref v.attempt (some y) } (.blinds v.attempt))
    (fun φ => ?_) q).trans (mean_congr _ fun y _ => congrArg (worth g q) (viewOf_update (S := S) (S' := { S with ref := update S.ref v.attempt (some y) }) fun a n => ⟨rfl, update_of_ne n ..⟩).symm)
  simp only [viewOf, e, update_self, Option.getD, Table.law, mean_unif_prod, mean_const]
  exact mean_comm ..
variable (C g) in
/-- The blinds r.1 that a step works with, beside the true ones. -/
def Gave (m : Mode) (v : View W) (c : W.E) (r : Blinds W × Sup W) : Prop := ∀ w, let b : Blinds W := viewOf C g r.2 (.blinds v.attempt) w
  b.2 = r.1.2 ∧ (m = .shut → b.1 = r.1.1 - lift C v c fun j => g (.key v j)) ∧ (m = .shown → b.1 = r.1.1)
theorem supply_le {m c} (new : m = .shut → S.lam v.attempt = none) (q : OnCells R Prop) (Φ : Blinds W × Sup W → ℝ≥0∞)
    (h : ∀ r, Gave C g m v c r → S.Next m v c r.2 → worth g q (viewOf C g r.2) ≤ Φ r) : worth g q (viewOf C g S) ≤ mean (fixed g (supply C S m v c)) Φ := by
  rw [review_ref (v := v), supply, LowBits.fixed_bind, mean_bind]
  refine mean_mono _ fun ρ _ => ?_
  cases m
  · rw [LowBits.fixed_pure, mean_pure]; refine le_of_eq_of_le (by rfl) (h _ (fun w => ⟨by simp [viewOf], nofun, nofun⟩) rfl)
  · dsimp only
    rw [review_lam (S := { S with ref := update S.ref v.attempt (some ρ) }) (v := v) (new rfl) (some (v, c)), LowBits.fixed_map, LowBits.fixed_sample, mean_map]
    exact mean_mono _ fun y _ => le_of_eq_of_le (by rfl) (h _ (fun w => ⟨by simp [viewOf], fun _ => by simp [viewOf, resolve], nofun⟩) ⟨y, rfl⟩)
  · dsimp only
    rcases e : S.lam v.attempt with _ | y
    · rw [review_lam (S := { S with ref := update S.ref v.attempt (some ρ) }) (v := v) e none, Option.elim, LowBits.fixed_map, LowBits.fixed_sample, mean_map]
      exact mean_mono _ fun y _ => le_of_eq_of_le (by rfl) (h _ (fun w => ⟨by simp [viewOf], nofun, fun _ => by simp [viewOf, resolve]⟩) (.inr ⟨e, y, rfl⟩))
    · have t : fixed g (trueLam C y) = .pure (resolve C g y) := by
        obtain ⟨l, _ | u⟩ := y
        · rfl
        · rw [fixed_still g g]; simp only [trueLam, Option.elim, via_map, via_each, via_call, still]; erw [each_pure]; rfl
      rw [Option.elim, LowBits.fixed_map, t, PMF.pure_map, mean_pure]
      exact le_of_eq_of_le (by rfl) (h _ (fun w => ⟨by simp [viewOf], nofun, fun _ => by simp [viewOf, e]⟩) (.inl ⟨by simp [e], rfl⟩))

/-! ## Steps read the blinds of one attempt -/
variable (R) in
def One (a : Name) : Empty ⊕ Table R → Prop := fun y => ∀ a', y = .inr (.blinds a') → a' = a
section
variable {a : Name}
theorem one_look {z : Table R} (h : ¬ IsBlind z) : Reads (One R a) (look z : Bare R z.Val) := ⟨by rintro _ ⟨⟩; exact (h trivial).elim, fun _ => trivial⟩
theorem one_points (h : v.attempt = a) : Reads (One R a) (M.points C' v : Bare R _) := Reads.map _ ⟨by rintro _ ⟨⟩; exact h, fun _ => trivial⟩
theorem one_terms (h : v.attempt = a) (u) : Reads (One R a) (M.terms C C' u v : Bare R _) :=
  (one_points h).bind fun _ => reads_each fun _ => reads_ite (Reads.map _ (one_look id)) trivial
theorem one_say (h : v.attempt = a) (u last) : Reads (One R a) (M.say C C' u v j last : Bare R _) := by
  refine Reads.bind ?_ fun _ => trivial
  rcases M.pads u v with _ | π
  exacts [reads_ite (Reads.map _ (one_terms h u)) (Reads.map _ (reads_sample _)), Reads.map _ (one_terms h u)]
theorem one_fix (h : v.attempt = a) (u) : Reads (One R a) (M.fix C C' u v : Bare R _) := reads_ite ((one_terms h u).bind fun _ => (one_look id).bind fun _ => trivial) trivial
theorem one_reveal (h : v.attempt = a) : Reads (One R a) (M.reveal C C' v : Bare R _) := by
  refine (one_points h).bind fun _ => reads_foldlM (fun _ _ => ?_) _ _
  exact (one_look id).bind fun _ => (one_look id).bind fun _ => (one_look id).bind fun _ => (one_look id).bind fun _ => trivial
theorem one_cells {q : Bare R α} (h : Reads (One R a) q) : Reads (fun y => IsBlind y → y = .blinds a) (onCells q) := by
  refine reads_via (fun z hz => ?_) h
  rcases z with z | z
  · exact z.elim
  · exact ⟨fun b => by cases z <;> first | exact b.elim | rw [hz _ rfl], fun _ => trivial⟩
end
theorem one_saying (last) : Reads (One R v.attempt) (sayingBy C C' (fun M v => M.reveal C C' v) M v j last) :=
  reads_ite (Reads.map _ (one_say rfl ..)) (reads_ite trivial (reads_ite
    ((one_say rfl ..).bind fun _ => reads_ite ((one_reveal rfl).bind fun _ => (one_look id).bind fun _ => (one_look id).bind fun _ => trivial)
      ((one_look id).bind fun _ => (one_look id).bind fun _ => trivial))
    ((one_say rfl ..).bind fun _ => (one_say rfl ..).bind fun _ => reads_ite ((one_reveal rfl).bind fun _ => (one_look id).bind fun _ => (one_look id).bind fun _ => trivial)
      ((one_look id).bind fun _ => (one_look id).bind fun _ => trivial))))
theorem one_showing (o signer) : Reads (One R v.attempt) (showingBy C C' (fun M v => M.reveal C C' v) M o v j signer) := by
  refine Reads.bind ?_ fun _ => Reads.bind ?_ fun _ => (one_points rfl).bind fun _ => reads_ite (Reads.bind ?_ fun _ => trivial) trivial
  · cases o; exacts [one_fix (v := { list := v.list }) rfl _, one_fix (v := v) rfl _, trivial, trivial]
  · rcases (o.uses v).2 with _ | u; exacts [trivial, (one_fix rfl _).bind fun _ => one_reveal rfl]
  · rcases (o.uses v).2 with _ | u; exacts [trivial, one_look id]

/-! ## The steps -/
theorem gives_left (b : Blinds W) : Gives (still (update g (.blinds v.attempt) b)) g v b fun j => g (.key v j) := by
  constructor <;> intros <;> rw [still] <;> first | rw [update_self] | rw [update_of_ne (by simp)]
theorem gives_right (b : Blinds W) (hide : Prop) [Decidable hide] : Gives (fun z => (sub v b hide z).via (still g)) g v b (if hide then 0 else fun j => g (.key v j)) :=
  ⟨rfl, fun j => by by_cases c : hide <;> simp only [sub, c, not_true, not_false_iff, and_false, and_true, if_true, if_false] <;> rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem via_ev {Z : Type} {V : Z → Type} (s : (z : Table R) → OnCells R z.Val) (s' : (z : Table R) → Prog Z V z.Val) (q : Bare R α) : (ev s q).via s' = ev (fun z => (s z).via s') q := by
  rw [ev, via_via, ev]; congr 1; funext z; rcases z with z | z; exacts [z.elim, rfl]
variable (C g) in
def SameSets (B : Rec W) (σ σ' : Sets W) : Prop := (∀ z, σ z ≠ none → Spot C g z) ∧ (∀ z, σ' z ≠ none → Spot C g z) ∧ ∀ z, ¬ Shut R C B z → σ z = σ' z
theorem SameSets.step {σ'} (h : SameSets C g B σ σ') {B' : Rec W} {c c' : Prop} [Decidable c] [Decidable c'] (a : c' → c) (b : c → B'.Shown R C v → c')
    (n : ∀ z : Hash W, Shape C z → B'.Shown R C (at' z).1 → B.Shown R C (at' z).1 ∨ (at' z).1 = v ∧ c) :
    SameSets C g B' (if c then shownSet C C' g N v x σ else σ) (if c' then shownSet C C' g N v x σ' else σ') := by
  have spot {σ : Sets W} (h : ∀ z, σ z ≠ none → Spot C g z) (c : Prop) [Decidable c] (z) (e : (if c then shownSet C C' g N v x σ else σ) z ≠ none) : Spot C g z := by
    split_ifs at e
    · unfold shownSet at e; split_ifs at e with k; exacts [k.1, h z e]
    · exact h z e
  refine ⟨spot h.1 c, spot h.2.1 c', fun z hz => ?_⟩
  by_cases s : Spot C g z
  swap; · rw [by_contra fun e => s (spot h.1 c z e), by_contra fun e => s (spot h.2.1 c' z e)]
  have sh : B'.Shown R C (at' z).1 := by_contra fun e => hz ⟨s.1, e⟩
  by_cases k : (at' z).1 = v ∧ c
  · simp only [if_pos k.2, if_pos (b k.2 (k.1 ▸ sh)), shownSet, if_pos (And.intro s k.1)]
  · have e := h.2.2 z fun u => u.2 ((n z s.1 sh).resolve_right k)
    by_cases d : (at' z).1 = v
    · rw [if_neg fun q => k ⟨d, q⟩, if_neg fun q => k ⟨d, a q⟩, e]
    · split_ifs <;> simp only [shownSet, d, and_false, if_false, e]
theorem sendOn_congr {Z : Type} {V : Z → Type} {last t t'} (a : t .list = t' .list) (b : t .refusal = t' .refusal) (c : v.toss ≠ none → v.chal ≠ none →
    (M.pads (main v) v = none → last → ∑ i ∈ hon C v, t (main v) i = ∑ i ∈ hon C v, t' (main v) i) ∧ (M.pads (main v) v ≠ none → t (main v) j = t' (main v) j)) :
    sendOn (Z := Z) (V := V) C g M v j last t = sendOn C g M v j last t' := by
  unfold sendOn; split_ifs with c₁ c₂ c₃
  · rw [a]
  · rfl
  · have := c c₁ c₂; rw [main, if_pos c₃] at this; rw [sayOn_congr this.1 this.2]
  · have := c c₁ c₂; rw [main, if_neg c₃] at this; rw [sayOn_congr this.1 this.2, b]
theorem tm_coin (b b' k k') : tm R C C' b k N v x .list = tm R C C' b' k' N v x .list := tm_list (w := v) (w' := v) (fun _ => by simp) rfl rfl ..

theorem bare_congr {o signer} {b b' : Blinds W} {k k'} (e : b.2 = b'.2) (big : Opening.Big o → b.1 = b'.1) (key : (o.uses v).2 ≠ none → k = k') {ψ : Notes W → β} :
    (let M' := fixes C g M o v fun u w => tm R C C' b k N w x u; (bareOn C M' o v j signer (pts R C' b N v x j) (k j), ψ M')) =
      let M' := fixes C g M o v fun u w => tm R C C' b' k' N w x u; (bareOn C M' o v j signer (pts R C' b' N v x j) (k' j), ψ M') := by
  cases o
  · obtain rfl : b = b' := Prod.ext (big (.inl rfl)) e
    by_cases c : v.chal = none
    · simp only [fixes, bareOn, Opening.uses, if_pos c, Option.elim, tm_coin b b k k']
    · rw [key (by simp [Opening.uses, c])]
  · simp only [fixes, bareOn, Opening.uses, Option.elim, tm_refusal (k := k) (k' := k') e, Opening.cut, pts, points, e]
  · obtain rfl : b = b' := Prod.ext (big (.inr rfl)) e
    rw [key (by simp [Opening.uses])]
  · simp only [fixes, bareOn, Opening.uses, Option.elim, Opening.cut, pts, points]
theorem leaves_fixed {P : α → Prop} {q : OnCells R α} (h : Leaves P q) : ∀ r ∈ (fixed g q).support, P r := by
  induction q with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hr
  | ask z k ih => exact ih _ (h _)
theorem leaves_sendOn {last t} : Leaves (fun r => r.2.pads = M.pads) (sendOn (Z := Table R) (V := Table.Val) C g M v j last t) := by
  have say (M' : Notes W) (e : M'.pads = M.pads) (u t) : Leaves (fun r => r.2.pads = M.pads) (sayOn (Z := Table R) (V := Table.Val) C M' u v j last t) := by
    rw [sayOn, ← bind_pure_comp]; exact leaves_then _ fun _ => e
  unfold sendOn; simp only [← bind_pure_comp]; split_ifs
  exacts [leaves_seq (say M rfl _ _) fun _ e => e, rfl, leaves_seq (say M rfl _ _) fun _ e => e, leaves_seq (say M rfl _ _) fun r e => leaves_seq (say r.2 e _ _) fun _ e => e]
theorem send_right {last b} {hide : Prop} [Decidable hide] : ev (fun z => (sub v b hide z).via (still g)) (sayingBy C C' (fun M v => if hide then pure M else M.reveal C C' v) (knowing M N x) v j last) =
    (fun r => (r.1, ws r.2 (if Opens v x last then if hide then M.set else shownSet C C' g N v x M.set else M.set))) <$>
      sendOn C g (knowing M N x) v j last (tm R C C' b (if hide then 0 else fun j => g (.key v j)) N v x) :=
  ev_saying (M := M) (σ := M.set) (ρ := fun σ => if hide then σ else shownSet C C' g N v x σ) (gives_right b hide) fun t c M e e' => by
    have := gives_right (g := g) (v := v) b hide
    split_ifs at this ⊢; exacts [rfl, ev_reveal this t c e e']
theorem send_left {last b} (ok : Bounded W C C') (kept : Kept R C B M S) (al : B.Allows R C (.send N v x j last)) (gave : Gave C g (mode R M v x last) v (factor R v x) b) (w) :
    fixed (update g (.blinds v.attempt) (viewOf C g b.2 (.blinds v.attempt) w)) (onCells (sayingBy C C' (fun M v => M.reveal C C' v) (knowing (ws M σ) N x) v j last)) =
    fixed g ((fun r => (r.1, ws r.2 (if Opens v x last then shownSet C C' g N v x σ else σ))) <$> sendOn C g (knowing M N x) v j last
      (tm R C C' b.1 (if ¬ (B.after (.send N v x j last) {}).Shown R C v then 0 else fun j => g (.key v j)) N v x)) := by
  have gv := gave w
  dsimp only at gv
  generalize viewOf C g b.2 (.blinds v.attempt) w = b₀ at gv ⊢
  rw [fixed_still _ g, via_onCells, ev_saying (gives_left b₀) fun t c M e e' => ev_reveal (gives_left b₀) t c e e']
  refine congrArg (fun q => fixed g (_ <$> q)) (sendOn_congr (tm_coin ..) (tm_refusal gv.1) fun t c => ⟨fun (q : M.pads _ _ = none) l => ?_, fun (q : M.pads _ _ ≠ none) => ?_⟩)
  · rcases m : mode R M v x last with _ | _ | _
    · have z : factor R v x = 0 := by unfold mode at m; rw [if_pos ⟨t, c⟩, if_neg (not_not.2 q)] at m; split_ifs at m with d; exact by_contra fun n => d ⟨l, n⟩
      rw [if_neg (not_not.2 ((shown_send kept.good al).2 (.inr ⟨rfl, l, (factor_zero t).1 z⟩))), show b₀ = (b₀.1, b.1.2) from Prod.ext rfl gv.1]
      exact sum_open ok al.2.1 z b.1.2
    · obtain ⟨-, -, -, -, z, -, d⟩ := kept.new al m
      rw [if_pos d, show b₀ = (b.1.1 - lift C v (factor R v x) fun j => g (.key v j), b.1.2) from Prod.ext (gv.2.1 m) gv.1]
      exact sum_shut ok al.2.1 z
    · unfold mode at m; rw [if_pos ⟨t, c⟩, if_neg (not_not.2 q)] at m; split_ifs at m
  · have m : mode R M v x last = .shown := by unfold mode; rw [if_pos ⟨t, c⟩, if_pos q]
    rw [if_neg (not_not.2 (shown_after _ (shown_iff.2 (.inl ((kept.pads v c).1 q))))), show b₀ = b.1 from Prod.ext (gv.2.2 m) gv.1]
theorem bare_left {o signer b} (t : v.toss ≠ none) (four : o = .fourth → v.chal ≠ none) (gave : Gave C g (if Opening.Big o then .shown else .idle) v 0 b) (w) :
    let k := if (o.uses v).2 = none then 0 else fun j => g (.key v j)
    let M' := fixes C g (signing C' (knowing M N x) v signer) o v fun u w => tm R C C' b.1 k N w x u
    fixed (update g (.blinds v.attempt) (viewOf C g b.2 (.blinds v.attempt) w))
      (onCells (showingBy C C' (fun M v => M.reveal C C' v) (signing C' (knowing (ws M σ) N x) v signer) o v j signer)) =
    .pure (bareOn C M' o v j signer (pts R C' b.1 N v x j) (k j), ws M' (if (o.uses v).2 = none then σ else shownSet C C' g N v x σ)) := by
  have gv := gave w
  dsimp only at gv ⊢
  generalize viewOf C g b.2 (.blinds v.attempt) w = b₀ at gv ⊢
  rw [fixed_still _ g, via_onCells, ev_showing (gives_left b₀) (fun _ => rfl) t four, LowBits.fixed_pure]
  exact congrArg PMF.pure (bare_congr gv.1 (fun z => gv.2.2 (if_pos z)) (fun z => (if_neg z).symm) (ψ := fun M' => ws M' _))
variable (C g) in
def Thinned (B : Rec W) (s : Logged W (Notes W)) (a : Maps R) (t : Logged W (Notes W × Sup W)) : Prop :=
  s.2 = t.2 ∧ t.2.1 = B ∧ a = viewOf C g t.1.2 ∧ Kept R C B t.1.1 t.1.2 ∧ ∃ σ, s.1 = ws t.1.1 σ ∧ SameSets C g B σ t.1.1.set
theorem thin_step (ok : Bounded W C C') {y : Post W} {s a t} (al : B.Allows R C y) (h : Thinned C g B s a t) (k : y.Reply × Logged W (Notes W) → OnCells R Prop)
    (Φ : y.Reply × Logged W (Notes W × Sup W) → ℝ≥0∞) (e : ∀ r s' a' t', Thinned C g (B.after y r) s' a' t' → worth g (k (r, s')) a' ≤ Φ (r, t'))
    (bad : ∀ r, Bad g r.2.2.2 → 1 ≤ Φ r) : worth g (second R C C' y s >>= k) a ≤ mean (fixed g (third R C C' y t)) Φ := by
  obtain ⟨⟨M, S⟩, B', log⟩ := t
  obtain ⟨L, _⟩ := s
  obtain ⟨rfl, eB, rfl, kept, σ, rfl, same⟩ := h
  obtain rfl : B = B' := eB.symm
  dsimp only at kept same
  rw [second, third, logged, logged, bind_map_left, LowBits.fixed_map, mean_map]
  dsimp only
  have keep := leaves_thin (C' := C') kept al
  have hard {r : y.Reply} (n : Quiet y) (a : (lean R C C' y (ws M σ)).via (seen IsBlind g (viewOf C g S)) = pure (r, ws M σ))
      {r'} (b : fixed g (thin R C C' y B (M, S)) = .pure (r', M, S)) (c : r = r' ∨ Bad g (guesses R C B y)) : worth g (lean R C C' y (ws M σ) >>= fun r =>
        k (r.1, r.2, B.after y r.1, guesses R C B y ++ log)) (viewOf C g S) ≤ mean (fixed g (thin R C C' y B (M, S))) fun r => Φ (r.1, r.2, B.after y r.1, guesses R C B y ++ log) := by
    rw [b, mean_pure]
    rcases c with rfl | ⟨q, c, d⟩
    · rw [worth, val, via_bind, a, pure_bind]
      exact e _ _ _ _ ⟨rfl, rfl, rfl, kept.other al n _, σ, rfl, same.1, same.2.1, fun z hz => same.2.2 z fun u => hz ⟨u.1, fun w => u.2 ((shown_same n).1 w)⟩⟩
    · exact (val_le ..).trans (bad _ ⟨q, List.mem_append_left _ c, d⟩)
  have hs (z : Table R) (n : ¬ IsBlind z) : seen IsBlind g (viewOf C g S) z = pure (g z) := if_neg n
  cases y with
  | vote w j =>
    refine hard trivial (by rw [lean, via_onCells, ev_map, ev_voting C fun _ _ _ => hs _ id]; rfl) ?_ (.inl rfl)
    rw [fixed_still g g, thin, via_onCells, ev_map, ev_voting C fun _ _ _ => rfl]; rfl
  | key v j c o =>
    refine hard (r' := B.Shown R C v ∧ c = g (.key v j) ∧ o) trivial (by rw [lean, via_onCells, ev_map, ev_look, hs (.key v j) id]; rfl) ?_ ?_
    · rw [thin]; split_ifs with d <;> simp only [d, true_and, false_and] <;> rfl
    · by_cases d : B.Shown R C v
      · exact .inl (by simp [d])
      · exact (Classical.em (c = g (.key v j))).elim (fun z => .inr ⟨.key v j c, by simp [guesses, d], z⟩) fun z => .inl (by simp [d, z])
  | count w j G t voted =>
    refine hard (r' := ({i ∈ G | i ∈ C ∨ i = j ∨ i ∈ B.voted w ∧ t i = g (.vote w i j)} : Finset p.Party)) trivial
      (by rw [lean, via_onCells, ev_map, ev_counted C fun _ _ _ => hs _ id]; rfl) ?_ ?_
    · rw [fixed_still g g, thin, via_map, via_each]
      simp only [via_ite, via_call, via_pure, still]; erw [each_ite_pure]
      refine congrArg (fun G => PMF.pure (G, M, S)) (filter_congr fun i _ => ?_)
      by_cases d : i ∈ B.voted w <;> simp [d]
    · by_cases c : ∃ i ∈ G \ C, i ≠ j ∧ i ∉ B.voted w ∧ t i = g (.vote w i j)
      · obtain ⟨i, a, b, c, d⟩ := c
        exact .inr ⟨.vote w i j (t i), List.mem_map.2 ⟨i, mem_toList.2 (mem_filter.2 ⟨a, b, c⟩), rfl⟩, d⟩
      · refine .inl ((filter_filter ..).trans (filter_congr fun i hi => ?_))
        by_cases a : i ∈ C <;> by_cases b : i = j <;> simp only [a, b, true_or, or_true, false_or, and_self]
        exact ⟨fun z => ⟨by_contra fun n => c ⟨i, mem_sdiff.2 ⟨hi, a⟩, b, n, z.1⟩, z.1⟩, fun z => ⟨z.2, al i z.1⟩⟩
  | hash z =>
    refine hard (r := (σ z).getD (g (.hash z))) (r' := if Shut R C B z then g (.hash z) else (M.set z).getD (g (.hash z))) trivial ?_ ?_ ?_
    · rw [lean, via_onCells, ev_map, show (ws M σ).set z = σ z from rfl]
      rcases σ z with _ | w; exacts [by rw [Option.elim, ev_look, hs (.hash z) id]; rfl, rfl]
    · rw [thin]; split_ifs
      · rfl
      · dsimp only; rcases M.set z with _ | w <;> rfl
    · split_ifs with d
      · rcases q : σ z with _ | w
        · exact .inl rfl
        · exact .inr ⟨.key _ _ _, by rw [guesses, if_pos d]; exact List.mem_singleton_self _, (same.1 z (by simp [q])).2⟩
      · exact .inl (by rw [same.2.2 z d])
  | send N v x j last =>
    rw [thin, LowBits.fixed_bind, mean_bind]
    refine supply_le (fun m => (kept.new al m).1) _ _ fun b gave next => ?_
    rw [fixed_still g g, via_map, via_ev, send_right, lean, saying_eq, worth, val_step (z := .blinds v.attempt) trivial (one_cells (one_saying last)) (send_left ok kept al gave)]
    simp only [LowBits.fixed_map, mean_map]
    refine mean_mono _ fun r hr => ?_
    have hp : r.2.pads = M.pads := leaves_fixed (leaves_sendOn (M := knowing M N x)) r hr
    refine e _ _ _ _ ⟨rfl, rfl, rfl, kept.send al (by exact hp) next _, if Opens v x last then shownSet C C' g N v x σ else σ, rfl, ?_⟩
    have := same.step (C' := C') (N := N) (v := v) (x := x) (B' := B.after (.send N v x j last) {}) (c := Opens v x last)
      (c' := Opens v x last ∧ (B.after (.send N v x j last) {}).Shown R C v) And.left
      (fun a b => ⟨a, b⟩) fun z s d => ((shown_send kept.good al).1 d).imp_right fun ⟨d₁, d₂, d₃⟩ => ⟨d₁, d₁ ▸ s.2.1, d₁ ▸ s.2.2.1, d₂, fun c => by simpa [c] using d₃⟩
    refine Eq.mp (congrArg _ ?_) this
    by_cases a : Opens v x last <;> by_cases b : (B.after (.send N v x j last) {}).Shown R C v <;> simp only [ws, a, b, and_self, and_false, false_and, not_true, not_false_iff, if_true, if_false]
  | bare o N v x j signer =>
    rw [thin, LowBits.fixed_bind, mean_bind]
    refine supply_le (by split_ifs <;> nofun) _ _ fun b gave next => ?_
    have four : o = .fourth → v.chal ≠ none := by rintro rfl; exact al.2.2.2.2.2.2.1.2.1
    have lv : Leaves _ (ev (fun z => (sub v b.1 ((o.uses v).2 = none) z).via (still g)) _) :=
      leaves_via (leaves_showing (R := R) (C := C) (C' := C') (v := v) (j := j) (signing C' (knowing M N x) v signer) o signer) _
    have right := ev_showing (C := C) (C' := C') (M := M) (N := N) (x := x) (j := j) (σ := M.set) (signer := signer) (gives_right (g := g) b.1 ((o.uses v).2 = none)) (if_neg ·) al.2.2.1 four
    rw [show ws M M.set = M from rfl] at right
    rw [right] at lv
    rw [fixed_still g g, via_map, via_ev, right, lean, showing_eq, worth, val_step (z := .blinds v.attempt) trivial (one_cells (one_showing o signer)) (bare_left al.2.2.1 four gave)]
    simp only [map_pure, LowBits.fixed_pure, mean_pure]
    refine e _ _ _ _ ⟨rfl, rfl, rfl, ?_, if (o.uses v).2 = none then σ else shownSet C C' g N v x σ, rfl, ?_⟩
    · exact Kept.bare kept al (fun u w => lv u w) next _
    have := same.step (C' := C') (N := N) (v := v) (x := x) (B' := B.after (.bare o N v x j signer) {}) (c := (o.uses v).2 ≠ none) (c' := (o.uses v).2 ≠ none) id (fun a _ => a)
      fun z s d => ((shown_bare kept.good al).1 d).imp_right fun d => ⟨d.1, by
        have c := d.1 ▸ s.2.2.1
        rw [d.2]; split_ifs <;> simp [Opening.uses, c]⟩
    simp only [ite_not] at this
    exact this
theorem thin_le (ok : Bounded W C C') {D : Prog (Post W) Post.Reply Prop} (fair : Fair (Rec.Allows R C) (fun _ _ => True) Rec.after D {}) :
    ends R (second R C C') ({}, {}, []) D (fun r => lost R r.2.2.2) ≤ ends R (third R C C') (({}, {}), {}, []) D fun r => lost R r.2.2.2 := by
  refine LargeFew.Wire.Fresh.lazy_le_of_pin Table.law IsBlind (fun _ => False) _ _ fun g => ?_
  rw [← val_pin, via_bind, via_serve, LargeFew.Wire.Fresh.lazy_true, mean_lawWith_seq, mean_lawWith_serve]
  have lose {F : Table R → Prop} (hF : ∀ z, F z → IsBlind z) (l) : (lost R l).via (LargeFew.Wire.Fresh.pin F g) = pure (Bad g l) :=
    via_lost (fun v j => if_neg fun c => hF (.key v j) c) (fun w i j => if_neg fun c => hF (.vote w i j) c) l
  refine view_sim (Inv := fun B s a t => Thinned C g B s a t.1) (Bad := fun t => Bad g t.1.2.2) (fun B y s a t al h k Φ e bad => ?_) (bad_stays _)
    (fun y _ s a t h => ?_) (fun r b => ?_) D fair ⟨rfl, rfl, funext fun z => by cases z <;> rfl, ⟨.first, by simp, nofun, nofun, by simp, nofun, nofun, nofun⟩, _, rfl,
      fun _ n => (n rfl).elim, fun _ n => (n rfl).elim, fun _ _ => rfl⟩
  · rw [under, LargeFew.Wire.Fresh.via_none, PMF.map_comp, mean_map]
    exact thin_step ok al h k _ (fun r s' a' t' z => e r s' a' (t', t.2) z) fun r b => bad (r.1, r.2, t.2) b
  · rw [lose nofun, mean_lawWith_pure, val, via_lost (g := g) (fun _ _ => if_neg id) fun _ _ _ => if_neg id, h.1]; exact (pure_true _).le
  · rw [lose nofun, mean_lawWith_pure]; exact (ind_pos b).ge

end LargeRobust.Wire.Board
