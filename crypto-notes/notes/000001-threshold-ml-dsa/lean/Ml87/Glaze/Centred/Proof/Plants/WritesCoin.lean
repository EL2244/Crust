import Ml87.Glaze.Centred.Proof.Plants.WritesFill
-- A copy of `Glaze.Centred.Proof.Plants.WritesCoin` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: the call that opens a coin -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

def opening (m : Mach π D R) (i : Party Γ.ρ) (r : Run π Γ.ρ) (c : Dig) : Mach π D R := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
variable (C) in
def runOf (m : Mach π D R) (sid : Dig) (G : Finset (Party Γ.ρ)) : Option (Party Γ.ρ × Run π Γ.ρ) := (anyOf (· ∈ G \ C)).bind fun l => (m.opened sid l).map fun y => (l, y.2)
variable (C) in
def coinsOf (m : Mach π D R) (sid : Dig) (T : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))) (l : Party Γ.ρ) : Dig :=
  (m.opened sid l).elim ((anyOf fun c => ∃ y ∈ runOf C m sid univ, T (.coin l c) = some (y.2.cms l)).getD 0) (·.1)
def counted (m : Mach π D R) (sid : Dig) (k : Fin R) (coins : Party Γ.ρ → Dig) : Mach π D R :=
  { m with count := m.count + 1, number := update m.number sid (some k), coins := update m.coins sid coins }
variable (C) in
def roots (m : Mach π D R) (b : Notes π Γ.ρ) (sid : Dig) (G : Finset (Party Γ.ρ)) : OnLow π Γ R₀ (Option Dig) := if Disjoint G C ∨ Γ.ρ.m < #G then pure none else
  (runOf C m sid G).elim (pure none) fun y => some <$> low (.pub (.root sid G (among (b.sec (y.1, y.2.cm)).seeds G)))
variable (C) in
/-- The roots that a deal is written at. -/
def Rooted (b : Notes π Γ.ρ) (sid : Dig) (G : Finset (Party Γ.ρ)) (x : Option Dig) (T : Cells π Γ R₀) : Prop := (∀ y, x = some y → ¬ Disjoint G C) ∧
  (¬ Disjoint G C → #G ≤ Γ.ρ.m → ∀ i ∈ G, i ∉ C → ∃ l ∈ G, ∃ cm y, x = some y ∧ (b.sec (l, cm)).sid = some sid ∧ T (.pub (.root sid G (among (b.sec (l, cm)).seeds G))) = some y)
variable {sid : Dig} {k : Fin R}
theorem runOf_some {G y} (h : runOf C m sid G = some y) : y.1 ∈ G \ C ∧ ∃ c, m.opened sid y.1 = some (c, y.2) := by
  simp only [runOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨l, a, x, e, rfl⟩ := h; exact ⟨Keys.anyOf_spec a, x.1, e⟩
theorem rooted (all : ∀ l ∉ C, m.opened sid l ≠ none) (own : ∀ l y, m.opened sid l = some y → (b.sec (l, y.2.cm)).sid = some sid) :
    ∀ r ∈ (lawWith (ro Low.law) (across (roots C m b sid)) T).support, ∀ G, Rooted C b sid G (r.1 G) r.2 := fun r hr G => by
  rw [across, mem_lawWith_map] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have := each_holds (P := fun j => Rooted C b sid ((Fintype.equivFin _).symm j)) (fun j T r hr => ?_)
    (fun j a T T' h e => ⟨h.1, fun c d i g w => let ⟨l, p, cm, y, o, v, t⟩ := h.2 c d i g w; ⟨l, p, cm, y, o, v, e _ _ t⟩⟩) r hr (Fintype.equivFin _ G)
  · simpa using this
  generalize (Fintype.equivFin _).symm j = G at hr ⊢
  unfold roots at hr; split at hr
  · next c => cases mem_lawWith_pure.1 hr; exact ⟨nofun, fun a d => (c.elim a d.not_gt).elim⟩
  next c =>
  rcases e : runOf C m sid G with _ | y <;> rw [e] at hr
  · cases mem_lawWith_pure.1 hr
    refine ⟨nofun, fun _ _ i g w => ?_⟩
    obtain ⟨l, a, p⟩ := Keys.anyOf_some (P := (· ∈ G \ C)) (mem_sdiff.2 ⟨g, w⟩)
    rw [runOf, a] at e; simp [all l (mem_sdiff.1 p).2] at e
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨p, _, o⟩ := runOf_some e
    rw [low, lawWith_call] at ha
    exact ⟨fun _ _ d => c (.inl d), fun _ _ _ _ _ => ⟨y.1, (mem_sdiff.1 p).1, y.2.cm, a.1, rfl, own _ _ o, by rw [(mem_ro _ ha).1, update_self]⟩⟩
theorem roots_quiet {o : Low π Γ R₀ → Bool} (h : ∀ s G y, o (.pub (.root s G y)) = false) : (across (roots C m b sid)).Calls o 0 :=
  q_across fun _ => .ite trivial (q_elim trivial fun _ => .map (.call_zero (h ..) _))
theorem laid_keeps {coins salt root a d} (free : T (.pub (.toss sid coins)) = none) (c₁ : .inr (.inl a.1) ∉ names T) (c₂ : .inr (.inr salt) ∉ names T)
    (apart : ∀ y, drop y → T (.cell sid y) = none) (y v) (e : T y = some v) : laid C sid coins salt root a d T y = some v := by
  have s : update (update T (.pub (.toss sid coins)) (some (a.1, salt))) (.pub (.matrix a.1)) (some a.2) y = some v :=
    (update_of_ne (by rintro rfl; exact c₁ ⟨_, e.trans_ne nofun, rfl⟩) ..).trans ((update_of_ne (by rintro rfl; simp [e] at free) ..).trans e)
  rcases y with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> first | exact s | skip
  · exact (if_neg fun c => c₂ ⟨_, e.trans_ne nofun, by rw [← c.1]; rfl⟩).trans s
  · exact (if_neg fun c => c₂ ⟨_, e.trans_ne nofun, by rw [← c.1]; rfl⟩).trans s
  · exact (if_neg fun c => by rw [c.1, apart _ rfl] at e; cases e).trans s
  · exact (if_neg fun c => by rw [c.1, apart _ rfl] at e; cases e).trans s
theorem laid_other {coins salt root a d sid' y} (h : sid' ≠ sid ∨ y matches .agree ..) : laid C sid coins salt root a d T (.cell sid' y) = T (.cell sid' y) := by
  have s : update (update T (.pub (.toss sid coins)) (some (a.1, salt))) (.pub (.matrix a.1)) (some a.2) (.cell sid' y) = T (.cell sid' y) := by simp
  cases y <;> first | exact s | exact (if_neg fun c => h.elim (· c.1) nofun).trans s
theorem laid_tie {coins salt root a d} (t : Tie T T') : Tie (laid C sid coins salt root a d T) (written (entries sid coins salt root a d) T') := fun y j => by
  have := t y j
  rcases y with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> (try cases j) <;> simp only [laid, layNoises, layPieces, written, entries, ← this] <;> (try split) <;>
    first | (obtain ⟨rfl, rfl⟩ := ‹_ = sid ∧ _ = coins›; simp) | (obtain rfl := ‹_ = a.1›; simp) | simp_all
theorem Core.number (I : Core C μ ν xs m b T m' T') (lt : ∀ sid k, m.number sid = some k → k < m.count) (new : m.number sid = none) (hk : k.val = m.count)
    (unmade : ∀ l, m.made (sid, l) = none) (unseeded : m.seed sid = none) (undrawn : ∀ l, (sid, l) ∉ m.drawn) {coins salt root} {x : Drawn Γ.ρ}
    (hx : x.2.1 ∈ (deal Γ.ρ).support) (free : T (.pub (.toss sid coins)) = none) (c₁ : .inr (.inl x.1.1) ∉ names T) (c₂ : .inr (.inr salt) ∉ names T)
    (rt : ∀ G, Rooted C b sid G (root G) T) : Core C (μ.map (update · k x)) ν (update xs k x) (counted m sid k coins) b (laid C sid coins salt root x.1 x.2.1 T)
      (counted m' sid k coins) (written (entries sid coins salt root x.1 x.2.1) T') := by
  have keeps := laid_keeps (C := C) (root := root) (d := x.2.1) free c₁ c₂ (I.empty sid new).1
  refine ⟨by rw [I.alt]; rfl, I.op, laid_tie I.tie, fun sid' w => ?_, fun y hy k' w => ?_, fun sid' k' w => ?_, fun k' w => ?_, fun k' l w => ?_⟩
  · have ne : sid' ≠ sid := by rintro rfl; simp [counted] at w
    have := I.empty sid' (by simpa [counted, ne] using w)
    exact ⟨fun y j => (laid_other (.inl ne)).trans (this.1 y j), this.2⟩
  · obtain ⟨y, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    by_cases c : k' = k
    · simp [c]
    · simp only [update_of_ne c]; exact I.pin y hz k' (by have := Fin.val_ne_of_ne c; simp only [counted] at w; omega)
  · by_cases c : sid' = sid
    · subst c; obtain rfl : k = k' := by simpa [counted] using w
      simp only [update_self]
      refine ⟨salt, ⟨?_, ?_, deal_zero hx, fun V a => if_pos ⟨rfl, rfl, a⟩, fun G a c d => if_pos ⟨rfl, rfl, a, c, d⟩, fun G a c i g h => ?_⟩,
        fun s w => by simp [counted, unseeded] at w, fun l w => (undrawn l w).elim,
        fun a _ c _ => ((laid_other (.inr rfl)).trans ((I.empty _ new).1 _ rfl)).trans ((I.empty _ new).2 a c).symm⟩
      · rw [show (counted m sid' k coins).coins sid' = coins from update_self ..]; simp [laid, layNoises, layPieces]
      · simp [laid, layNoises, layPieces]
      · obtain ⟨l, p, cm, y, e, o, v⟩ := (rt G).2 a c i g h
        exact ⟨l, p, cm, y, o, keeps _ _ v, fun V w => if_pos ⟨rfl, w ▸ e⟩, fun w => if_pos ⟨rfl, e, w⟩⟩
    · have w' : m.number sid' = some k' := by simpa [counted, c] using w
      obtain ⟨salt', H⟩ := I.fits sid' k' w'
      rw [update_of_ne (by rintro rfl; exact (lt _ _ w').ne hk)]
      exact ⟨salt', by simpa [counted, c] using H.laid.mono (fun y v _ => keeps y v) (.refl b), H.seed, H.key, fun a ha c' hc => (laid_other (.inl c)).trans (H.agree a ha c' hc)⟩
  · simp only [counted] at w; exact (I.deals k' (by omega)).map (by rintro rfl; omega) x
  · refine I.noises k' l fun sid' e => ?_
    by_cases c : sid' = sid <;> [exact c ▸ unmade l; exact w sid' (by simpa [counted, c] using e)]
variable (C) in
abbrev Due (m : Mach π D R) (sid : Dig) (cms : Party Γ.ρ → Dig) : Prop := m.Full C sid cms ∧ m.number sid = none ∧ m.count < R
variable {s : Outer D R} {cms : Party Γ.ρ → Dig}
theorem val_two (d : Due C m sid cms) (G) : val (under test C n Qr 5 z u X₀) early₁ (numbering C U 2 X sid cms m) G ((b, T), s) =
    G (counted m sid ⟨m.count, d.2.2⟩ (coinsOf C m sid (shown T)), (b, T), s) := by
  rw [numbering, dif_pos d, val_seq, safe, val_peek, if_neg (by norm_num), val_pure]; rfl
theorem val_three (sub : C ⊆ U.1) (d : Due C m sid cms) (own : ∀ l y, m.opened sid l = some y → (b.sec (l, y.2.cm)).sid = some sid) (x ψ G) :
    val (under test C n Qr 5 z u X₀) early₁ (numbering C U 3 (build C x ψ) sid cms m) G ((b, T), s) = mean (Common.unif Dig) fun salt =>
      mean (lawWith (ro Low.law) (across (roots C m b sid)) T) fun y => G (counted m sid ⟨m.count, d.2.2⟩ (coinsOf C m sid (shown T)),
        (b, written (entries sid (coinsOf C m sid (shown T)) salt y.1 (x ⟨m.count, d.2.2⟩).1 (x ⟨m.count, d.2.2⟩).2.1) y.2), s) := by
  rw [numbering, dif_pos d, val_seq, safe, val_peek, if_pos le_rfl, val_seq, val_sample]
  refine congrArg _ (funext fun salt => ?_)
  rw [val_seq, Reads.across (g := roots C m b sid) fun G => ?_]
  · refine mean_congr _ fun y hy => ?_
    have rt := rooted (fun l h e => by obtain ⟨y, w, -⟩ := d.1 l h; simp [e] at w) own y hy
    rw [val_map, planted_eq _ _ _ _ sub fun G v e => (rt G).1 v e, safe, val_put (entries_open ..)]; rfl
  · unfold roots; split
    · exact .pure _
    · next c =>
      change Reads _ _ _ _ _ _ _ _ ((runOf C m sid G).elim _ _) _
      rcases e : runOf C m sid G with _ | y
      · exact .pure _
      · obtain ⟨p, _, o⟩ := runOf_some e
        exact (Reads.root (mem_sdiff.1 p).2 (own _ _ o) fun w => c (.inl w)).map _
theorem rare {κ : Type} [Fintype κ] [Nonempty κ] {e : ℝ≥0∞} (big : (Fintype.card κ : ℝ≥0∞) = e) {S : Set β} (h : S.encard ≤ Q) {f : κ → β} (inj : Injective f) :
    mean (Common.unif κ) (fun a => ind (f a ∈ S)) ≤ Q / e :=
  big ▸ mean_unif_set (f ⁻¹' S) Q ((Set.encard_le_encard_of_injOn (f := f) (t := S) (fun _ k => k) inj.injOn).trans h)
/-- The name gets its number. -/
theorem numbered (sub : C ⊆ U.1) {F F'} (N : Next (β := β) (D := D) C Q q F F') (a : β) {sec ag} (I : Core C μ ν xs m b T (alt m sec ag) T') (d : Due C m sid cms)
    (own : ∀ l y, m.opened sid l = some y → (b.sec (l, y.2.cm)).sid = some sid) (lt : ∀ sid k, m.number sid = some k → k < m.count)
    (unmade : ∀ l, m.made (sid, l) = none) (unseeded : m.seed sid = none) (undrawn : ∀ l, (sid, l) ∉ m.drawn) {S : Set ((Dig × (Party Γ.ρ → Dig)) ⊕ Rho ⊕ Dig)} (small : S.encard ≤ Q) (hS : names T ⊆ S) :
    val (under test C n Qr 5 z u X₀) early₁ (numbering C U 2 X₀ sid cms m) (fun y => F ((a, y.1), y.2)) ((b, T), s) ≤
      both C μ ν (fun X => val (under test C n Qr 5 z u X₀) early₁ (numbering C U 3 X sid cms (alt m sec ag)) (fun y => F' X ((a, y.1), y.2)) ((b, T'), s)) +
      ((R - (m.count + 1) : ℕ) * (Q / 2 ^ 256) + q * (2 * Q / 2 ^ 512) + (Q / 2 ^ 256 + Q / 2 ^ 512) + ind (.inl (sid, coinsOf C m sid (shown T)) ∈ S)) := by
  have sh : shown T' = shown T := funext fun y => by simp only [shown, I.tie (.pub y) rfl]
  set k : Fin R := ⟨m.count, d.2.2⟩
  set coins := coinsOf C m sid (shown T)
  let G (salt : Dig) (x : Drawn Γ.ρ) (y : (Finset (Party Γ.ρ) → Option Dig) × Cells π Γ R₀) := both C (μ.map (update · k x)) ν fun X =>
    F' X ((a, counted (alt m sec ag) sid k coins), (b, written (entries sid coins salt y.1 x.1 x.2.1) y.2), s)
  have right : both C μ ν (fun X => val (under test C n Qr 5 z u X₀) early₁ (numbering C U 3 X sid cms (alt m sec ag)) (fun y => F' X ((a, y.1), y.2)) ((b, T'), s)) =
      mean (lawWith (ro Low.law) (across (roots C m b sid)) T') fun y => mean (Common.unif Dig) fun salt => mean (drawing (deal Γ.ρ)) (G salt · y) := by
    rw [both, I.deals k le_rfl]
    simp only [val_three (m := alt m sec ag) sub d own, sh, G, both, mean_map]
    generalize hL : lawWith (ro Low.law) (across (roots C (alt m sec ag) b sid)) T' = L
    rw [show lawWith (ro Low.law) (across (roots C m b sid)) T' = L from hL]
    simp only [mean_comm ν (Common.unif Dig), mean_comm ν L, mean_comm μ (Common.unif Dig), mean_comm μ L, mean_comm (drawing _) (Common.unif Dig), mean_comm (drawing _) L,
      mean_comm (Common.unif Dig) L]
    refine congrArg _ (funext fun y => congrArg _ (funext fun salt => congrArg _ (funext fun x => congrArg _ (funext fun x' => congrArg _ (funext fun ψ => ?_)))))
    rw [show update x' k x ⟨(alt m sec ag).count, d.2.2⟩ = x from update_self ..]; rfl
  have all : ∀ l ∉ C, m.opened sid l ≠ none := fun l h e => by obtain ⟨y, w, -⟩ := d.1 l h; simp [e] at w
  have fills := N.fills a (counted m sid k coins) b s
  rw [right, val_two d, ← mean_add_const]
  refine (fills_run fills (p := across (roots C m b sid)) (roots_quiet fun _ _ _ => by simp) T).trans_le ((mean_mono (g' := fun y =>
    if names y.2 ⊆ S ∧ ∀ G, Rooted C b sid G (y.1 G) y.2 then F ((a, counted m sid k coins), (b, y.2), s) else 0) _ fun y hy =>
    (if_pos ⟨(low_subset (roots_quiet fun _ _ _ => rfl) y hy).trans hS, rooted all own y hy⟩).ge).trans
    (low_quiet (roots_quiet fun _ _ _ => rfl) I.tie fun root T₁ T₁' t mv => ?_))
  dsimp only; split; swap
  · exact zero_le
  next w =>
  by_cases free : T₁ (.pub (.toss sid coins)) = none; swap
  · rw [ind_pos (w.1 ⟨_, free, rfl⟩)]; exact (N.one _).trans (le_add_self.trans le_add_self)
  have J := I.move (.refl m) t mv (.refl b)
  calc _ = mean (Common.unif Rho) fun rho => mean (Common.unif Dig) fun salt =>
        F ((a, counted m sid k coins), (b, update T₁ (.pub (.toss sid coins)) (some (rho, salt))), s) := (fills (.pub (.toss sid coins)) T₁ nofun free).trans (mean_unif_prod _)
    _ ≤ mean (Common.unif Rho) fun rho => mean (Common.unif Dig) fun salt => ((mean (Common.unif Mat) fun A => mean (deal Γ.ρ) fun d =>
          mean (Common.unif (PairKeys Γ.ρ)) fun K => G salt ((rho, A), d, K) (root, T₁')) + left Q q (counted m sid k coins)) +
          (ind (.inr (.inl rho) ∈ S) + ind (.inr (.inr salt) ∈ S)) := by
        refine mean_mono _ fun rho _ => mean_mono _ fun salt _ => ?_
        by_cases c₁ : .inr (.inl rho) ∈ S
        · rw [ind_pos c₁]; exact (N.one _).trans (le_self_add.trans le_add_self)
        by_cases c₂ : .inr (.inr salt) ∈ S
        · rw [ind_pos c₂]; exact (N.one _).trans (le_add_self.trans le_add_self)
        refine le_trans (le_of_eq_of_le (fill_law (C := C) (root := root) fills (fun G => (w.2 G).1) (mt (@w.1 _) c₁) (mt (@w.1 _) c₂) (J.empty sid d.2.1).1) ?_) le_self_add
        simp only [← mean_add_const]
        refine mean_mono _ fun A _ => mean_mono _ fun x hx => le_mean _ fun K _ => ?_
        exact N.le _ _ _ _ _ _ _ _ _ _ (J.number (x := ((rho, A), x, K)) lt d.2.1 rfl unmade unseeded undrawn hx free (mt (@w.1 _) c₁) (mt (@w.1 _) c₂) w.2)
    _ ≤ _ := by
        simp only [mean_add, mean_const, mean_drawing, add_assoc, left]
        rw [mean_comm]
        gcongr
        · exact le_rfl
        · exact rare (by simp; norm_num) small fun _ _ e => by simpa using e
        · exact (rare card_Dig small fun _ _ e => by simpa using e).trans le_self_add
theorem write_open (y : Ora₅ π Γ.ρ) (h : y matches .coin ..) (v) : b.Open C R₀ (.put 1 (update (fun _ => none) y (some v))) :=
  ⟨(Tab.size_update_le ..).trans (by simp [Tab.size, Tab.dom]), fun w k => by
    by_cases c : w = y <;> [(subst c; cases w <;> first | rfl | cases h); simp [update_of_ne c] at k]⟩
theorem val_coin {j} (hj : 2 ≤ j) {run} (a : m.Allows C n Qr (.act i run (.coin r))) (F) :
    val (under test C n Qr 5 z u X₀) early₁ (machine test C U n Qr j z X (.act i run (.coin r)) m) F ((b, T), s) = mean (Common.unif Dig) fun c =>
      if (opening m i r c).Full C r.sid r.cms ∧ R ≤ m.count then 0 else val (under test C n Qr 5 z u X₀) early₁ (numbering C U j X r.sid r.cms (opening m i r c))
        (fun y => F ((c, y.1), y.2)) ((b, written (update (fun _ => none) (.coin i c) (some r.cm)) T), s) := by
  rw [machine_of a, val_map]
  simp only [answer, acting, if_pos hj, bind_assoc, pure_bind]
  rw [val_seq, val_sample]
  refine congrArg _ (funext fun c => ?_)
  rw [val_seq, write, safe, val_put (write_open _ rfl _), val_seq, stopIf]
  by_cases h : (opening m i r c).Full C r.sid r.cms ∧ R ≤ m.count
  · rw [if_pos h, if_pos (by exact h), val_stop, early_false]
  · rw [if_neg h, if_neg (by exact h), val_pure, val_map]; rfl
theorem step_coin (sub : C ⊆ U.1) (run) : Step (D := D) test C U n Qr (.act i run (.coin r)) := by
  intro R R₀ z u X₀ Q q F F' m b T s m' T' μ ν xs N I t f size a
  obtain ⟨sec, ag, rfl⟩ : ∃ sec ag, m' = alt m sec ag := ⟨_, _, I.alt⟩
  have lazy (c) (y : Low π Γ R₀) (l : Lazy y) (T) : written (update (fun _ => none) (.coin i c) (some r.cm)) T y = T y := by
    cases y with
    | pub y => simp only [written]; rw [update_of_ne (by rintro rfl; exact l rfl)]; rfl
    | _ => rfl
  have J (c) : Core C μ ν xs (opening m i r c) b (written (update (fun _ => none) (.coin i c) (some r.cm)) T) (alt (opening m i r c) sec ag)
      (written (update (fun _ => none) (.coin i c) (some r.cm)) T') :=
    I.move ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun y j => by cases y <;> simp only [written, I.tie _ j])
      ⟨fun y v l e => (lazy c y l T).trans e, fun y j => by cases y <;> first | rfl | cases j⟩ (.refl b)
  simp only [val_coin le_rfl a, val_coin (show 2 ≤ 3 by norm_num) ((allows_alt m sec ag _).2 a), both, mean_comm ν (Common.unif Dig), mean_comm μ (Common.unif Dig)]
  have one : 1 ≤ cost (.act i run (.coin r)) := Nat.le_add_left 1 _
  let e (c : Dig) : ℝ≥0∞ := (R - (m.count + 1) : ℕ) * (Q / 2 ^ 256) + q * (2 * Q / 2 ^ 512) + (Q / 2 ^ 256 + Q / 2 ^ 512) +
    ind (.inl (r.sid, coinsOf C (opening m i r c) r.sid (shown (written (update (fun _ => none) (.coin i c) (some r.cm)) T))) ∈ names T)
  refine (mean_mono (g' := fun c => _ + if m.count < R then e c else left Q q m) _ fun c _ => ?_).trans ((mean_add ..).trans_le (add_le_add le_rfl ?_))
  · split
    · exact zero_le
    next stop =>
    simp only [show (opening (alt m sec ag) i r c).Full C r.sid r.cms = (opening m i r c).Full C r.sid r.cms from rfl, show (alt m sec ag).count = m.count from rfl, if_neg stop]
    by_cases d : Due C (opening m i r c) r.sid r.cms
    · have no : m.seed r.sid = none := by_contra fun k => t.seed _ k d.2.1
      have un (l) : (r.sid, l) ∉ m.drawn := fun k => (t.drawn _ _ k).1 no
      rw [if_pos (show m.count < R from d.2.2)]
      refine numbered sub N c (J c) d (fun l y w => (f.owner ..).1 (t.owner ▸ ?_)) (fun _ _ w => (t.number _ _ w).1) (fun l => by_contra fun k => un l (t.passed (t.made _ k))) no un
        (le_self_add.trans size) fun x ⟨y, w, v⟩ => ⟨y, by rwa [lazy c y (by rintro k; cases y <;> (try cases k); next y => cases y <;> cases v <;> cases k)] at w, v⟩
      by_cases g : l = i
      · subst g; obtain rfl : (c, r) = y := by simpa [opening] using w
        exact a.2.2.1
      · exact (t.opened _ _ _ (by simpa [opening, g] using w)).2.1
    · rw [numbering, dif_neg d, val_pure]
      simp only [show ∀ X, numbering C U 3 X r.sid r.cms (opening (alt m sec ag) i r c) = pure _ from fun _ => dif_neg d, val_pure]
      refine (N.le _ _ _ _ _ _ _ _ _ _ (J c)).trans (add_le_add le_rfl ?_)
      split
      · next lt =>
        simp only [e, left, opening]
        rw [show R - m.count = R - (m.count + 1) + 1 by omega, Nat.cast_add_one, add_one_mul, add_right_comm]
        exact (add_le_add_right le_self_add _).trans le_self_add
      · exact le_rfl
  · split
    · next lt =>
      have hit := rare card_Dig (le_self_add.trans size) (S := names T) (f := fun c => .inl (r.sid, coinsOf C (opening m i r c) r.sid
        (shown (written (update (fun _ => none) (.coin i c) (some r.cm)) T)))) fun c c' w => by
          simpa [coinsOf, opening] using congrFun (Prod.mk.inj (Sum.inl.inj w)).2 i
      simp only [e, mean_add, mean_const]
      refine (add_le_add le_rfl hit).trans (le_trans (le_of_eq ?_) (left_mono (m₁ := m) (Nat.add_le_add_left one q) rfl))
      rw [left, show R - m.count = R - (m.count + 1) + 1 by omega]
      simp only [div_eq_mul_inv]; push_cast; ring
    · rw [mean_const]; exact left_mono (Nat.le_add_right ..) rfl

end Glaze.Game.Generated.Plants.Writing
