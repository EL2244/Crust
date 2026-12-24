import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NamesLists
/-! # Names: with unequal names, the early game is world true -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ}

theorem Rest.point_inj {n n' : Dig} {r r' : Rest G} (e : r.point n = r'.point n') : n = n' ∧ r = r' := by
  cases r <;> cases r' <;> cases e <;> exact ⟨rfl, rfl⟩
variable (f : Names G M)
/-- No name claims the cell. -/
def Loose (z : Cell G ⊕ Ora) : Prop := ∀ h r, may h r → z ≠ .inl (.base (r.point (f h)))
structure Same (T : Tab (Below G)) (T' : Tab (Wide G M)) : Prop where
  loose : ∀ z, Loose f z → T z = T' (.inl z)
  owned : ∀ h r, may h r → (T (.inl (.base (r.point (f h))))).map (cast (r.ans _)) = T' (.inr (h, r))
variable {f} {T : Tab (Below G)} {T' : Tab (Wide G M)}
theorem loose_step (e : Same f T T') {z} (l : Loose f z) {F : Below G z → _ → ℝ≥0∞} {F' : Wide G M (.inl z) → _ → ℝ≥0∞}
    (h : ∀ y T T', Same f T T' → F y T ≤ F' y T') : Key.cell (belowLaw G) z T F ≤ Key.cell (wideLaw G M) (.inl z) T' F' := by
  refine cell_le (V := Below G) (V' := Wide G M) (μ := belowLaw G) (μ' := wideLaw G M) (z := z) (z' := .inl z) (T := T) (T' := T') (fun y => y) (PMF.map_id _) (Option.map_id'.trans (e.loose z l)) fun y => h y _ _ ⟨fun w u => ?_, fun g r m => ?_⟩
  · by_cases c : w = z
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ fun v => c (Sum.inl.inj v)]; exact e.loose w u
  · rw [put_ne _ _ (l g r m).symm, put_ne _ _ (by nofun)]; exact e.owned g r m
theorem owned_step (inj : Injective f) (e : Same f T T') {g r} (m : may g r) {F : Below G (.inl (.base (r.point (f g)))) → _ → ℝ≥0∞}
    {F' : Wide G M (.inr (g, r)) → _ → ℝ≥0∞} (h : ∀ y T T', Same f T T' → F y T ≤ F' (cast (r.ans _) y) T') :
    Key.cell (belowLaw G) (.inl (.base (r.point (f g)))) T F ≤ Key.cell (wideLaw G M) (.inr (g, r)) T' F' := by
  refine cell_le (V := Below G) (V' := Wide G M) (μ := belowLaw G) (μ' := wideLaw G M) (z := .inl (.base (r.point (f g)))) (z' := .inr (g, r))
    (T := T) (T' := T') (cast (r.ans _)) (by cases r <;> rfl) (e.owned g r m) fun y => h y _ _ ⟨fun w u => ?_, fun g' r' m' => ?_⟩
  · rw [put_ne _ _ (u g r m), put_ne _ _ (by nofun)]; exact e.loose w u
  · by_cases c : (g', r') = (g, r)
    · cases c; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun v => c (by
        obtain ⟨a, b⟩ := Rest.point_inj (Cell.base.inj (Sum.inl.inj v)); rw [inj a, b]), put_ne _ _ fun v => c (Sum.inr.inj v)]
      exact e.owned g' r' m'
theorem own_step (inj : Injective f) (e : Same f T T') (g) (r : Rest G) (m : may g r) {σ τ : Type} (s : σ) (t : τ)
    {F : (r.point (f g)).Ans × σ → _ → ℝ≥0∞} {F' : r.Ans × τ → _ → ℝ≥0∞} (h : ∀ y T T', Same f T T' → F (y, s) T ≤ F' (cast (r.ans _) y, t) T') :
    (at₁ (.base (r.point (f g))) s).val (belowLaw G) T F ≤ (own' g r t).val (wideLaw G M) T' F' := owned_step inj e m h
theorem ask_step (inj : Injective f) (e : Same f T T') (u : Pub G) (n : Dig) (r : Rest G) {σ τ : Type} (s : σ) (t : τ)
    {F : (r.point n).Ans × σ → _ → ℝ≥0∞} {F' : r.Ans × τ → _ → ℝ≥0∞} (h : ∀ y T T', Same f T T' → F (y, s) T ≤ F' (cast (r.ans n) y, t) T') :
    (at₁ (.base (r.point n)) s).val (belowLaw G) T F ≤ (rd n r t (reader true (f, u) n r)).val (wideLaw G M) T' F' := by
  have some' (g) (a : f g = n) (m : may g r) : (at₁ (.base (r.point n)) s).val (belowLaw G) T F ≤ (rd n r t (some g)).val (wideLaw G M) T' F' := by
    subst a; exact owned_step inj e m h
  unfold reader
  split
  · next v => exact some' _ v.choose_spec.2.1 v.choose_spec.2.2
  split
  · next v => exact some' _ v.2.choose_spec.1 v.2.choose_spec.2
  · next v =>
    refine loose_step e (fun g r' m c => v ⟨rfl, g, ?_⟩) h
    obtain ⟨a, b⟩ := Rest.point_inj (Cell.base.inj (Sum.inl.inj c))
    exact ⟨a.symm, b ▸ m⟩
theorem loose_free {c : Cell G} (u : ¬ Barred c) : Loose f (.inl c) := fun g r m e => u (by
  cases Sum.inl.inj e
  cases r <;> trivial)

theorem early_le (inj : Injective f) (p : Prog (Ser G) Ser.Ans Bool) : ∀ (t : Pub G) (u : Shelf G) T T', Like f t u → Same f T T' →
    Law.Calls Ser.barred p 0 → worth (belowLaw G) (numbered false) (fun a _ => indB a) p ⟨f, u, t.rids, t.sown⟩ T ≤
      worth (wideLaw G M) (veiled true) (fun a _ => indB a) p (f, t) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => by rw [worth_ret, worth_ret]
  | draw q k ih => exact fun s t T T' l e c => by rw [worth_draw, worth_draw]; exact avg_le_avg fun b m => ih b s t T T' l e (c b m)
  | ask x k ih =>
    rintro t ⟨ks, sw, rl, st, di, li, fa⟩ T T' l e c
    obtain ⟨rfl, rfl⟩ : li = t.listed ∧ fa = t.fallen := ⟨l.listed, l.fallen⟩
    have look (x) : sw.lookup x = _ := l.lookup x
    have go (r) {t u} (l : Like f t u) (T T') (e : Same f T T') := ih r t u T T' l e (by simpa using c.2 r)
    have far {z} (o : ∀ x, z ≠ Sum.inl (Cell.base x)) : Loose f z := fun _ _ _ => o _
    rw [worth_ask, worth_ask]
    rcases x with x | ⟨rid, a, b⟩ | rid | x | z | z
    · cases x with
      | cell c' => exact loose_step e (loose_free fun v => by simpa [Ser.barred, v] using c.1) fun y => go y l
      | ask x =>
        cases x with
        | streams n a b => exact ask_step inj e t n (.streams a b) _ _ fun y => go y l
        | bindKey n rid p => exact ask_step inj e t n (.bindKey rid p) _ _ fun y => go y l
        | bindSeed n w i d => exact ask_step inj e t n (.bindSeed w i d) _ _ fun y => go y l
        | dither n rid salt i d => exact ask_step inj e t n (.dither rid salt i d) _ _ fun y => go y l
        | _ => exact loose_step e (loose_free id) fun y => go y l
      | list rid S => simp only [numbered, veiled]; exact go _ (l.list rid S) _ _ e
      | bindKey rid p =>
        simp only [numbered, veiled, if_false, Bool.false_eq_true]
        split_ifs
        swap; · exact go _ l _ _ e
        cases num M t.rids rid with
        | none => exact go _ l _ _ e
        | some j => exact own_step inj e (.inl (j, p)) (.bindKey rid p) rfl _ _ fun y => go y l
      | showKey rid p =>
        simp only [numbered, veiled]
        split_ifs with w
        swap; · exact go _ l _ _ e
        cases o : num M t.rids rid with
        | none => exact go _ l _ _ e
        | some j => exact go _ (l.show w o) _ _ e
      | runKey rid p =>
        have key := l.runKey rid p
        simp only [numbered, veiled, ← key]
        split
        · exact go _ l _ _ e
        split
        exacts [loose_step e (far fun _ v => by cases v) fun y => go y l, go _ l _ _ e]
      | bindSeed x d =>
        simp only [numbered, veiled, l.free, if_false, Bool.false_eq_true]
        split_ifs with w
        swap; · exact go _ l _ _ e
        cases o : num M (enter M t.sown x) x with
        | none => exact go _ l _ _ e
        | some j => exact own_step inj e (.inr (j, x.i, d)) (.bindSeed x.nonce x.i d) rfl _ _ fun y => go y (l.sow w.1 o)
      | showSeed x d =>
        simp only [numbered, veiled, look]
        cases num M t.sown x with
        | none => exact go _ l _ _ e
        | some j => exact go _ (l.release _) _ _ e
      | addSeeds x y d =>
        simp only [numbered, veiled, look]
        cases num M t.sown x <;> cases num M t.sown y <;> exact go _ l _ _ e
      | seedsOf i r th =>
        simp only [numbered, veiled]
        split
        swap; · exact go _ l _ _ e
        cases sownAt M t.sown i r th
        exacts [loose_step e (far fun _ v => by cases v) fun y => go y l, go _ l _ _ e]
      | dither x salt d =>
        simp only [numbered, veiled, look, if_false, Bool.false_eq_true]
        cases num M t.sown x with
        | none => exact go _ l _ _ e
        | some j => exact own_step inj e (.inr (j, x.i, d)) (.dither x.rid salt x.i d) rfl _ _ fun y => go y l
      | setStreams => exact go _ l _ _ e
      | setDither => exact go _ l _ _ e
      | fall j => simp only [numbered, veiled]; exact go _ (l.fall j) _ _ e
    · simp only [numbered, veiled, if_false, Bool.false_eq_true]
      split
      · cases num M t.rids rid with
        | none => exact go _ l _ _ e
        | some j => exact own_step inj e (.inl (j, pairOf a b)) (.streams a b) rfl _ _ fun y => go y l
      split
      exacts [loose_step e (far fun _ v => by cases v) fun y => go y l, go _ l _ _ e]
    · simp only [numbered, veiled]
      exact go _ l _ _ e
    · simp only [numbered, veiled, look, Option.isSome_map]
      exact go _ l _ _ e
    · exact loose_step e (far fun _ v => by cases v) fun y => go y l
    · exact loose_step e (far fun _ v => by cases v) fun y => go y l
theorem earlyIs : EarlyIs := fun _ _ B f inj c => early_le inj (B ()) {} {} _ _ (like_nil f) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ c
end MoulinMajority.Adaptive.Sealed.OnBytes.Naming
