import MoulinHelped.Sealed.OnBytes.Proof.NamesBase
import MoulinHelped.Sealed.Proof.Inner.Fill
/-! # Names: with unequal names, the early game is world true -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Linking.Guess (put put_self put_ne)
variable {G : Setup} {M : ℕ} {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type}

theorem cell_le {μ : (z : Z) → PMF (V z)} {μ' : (z : Z') → PMF (V' z)} {T : Tab V} {T' : Tab V'} {z : Z} {z' : Z'} (c : V z → V' z')
    (law : (μ z).map c = μ' z') (same : (T z).map c = T' z') {F : V z → Tab V → ℝ≥0∞} {F' : V' z' → Tab V' → ℝ≥0∞}
    (h : ∀ y, F y (put T z y) ≤ F' (c y) (put T' z' (c y))) : Key.cell μ z T F ≤ Key.cell μ' z' T' F' := by
  unfold Key.cell
  rcases u : T z with _ | v
  · rw [u] at same
    rw [← same, ← law]
    exact (Key.avg_mono _ h).trans_eq (Key.avg_map (μ z) c fun y => F' y (put T' z' y)).symm
  · rw [u] at same
    have := h v
    rw [Sessions.put_same u, Sessions.put_same same.symm] at this
    rw [← same]; exact this
theorem Rest.point_inj {n n' : Dig} {r r' : Rest G} (e : r.point n = r'.point n') : n = n' ∧ r = r' := by
  cases r <;> cases r' <;> cases e <;> exact ⟨rfl, rfl⟩
theorem num_other {l : List β} {x z : β} (u : z ≠ x) : num M (l ++ [x]) z = num M l z := by
  unfold num
  by_cases m : z ∈ l
  · simp only [List.mem_append, m, true_or, true_and, List.idxOf_append_of_mem m]
  · rw [dif_neg fun h => m (by simpa [u] using h.1), dif_neg fun h => m h.1]
theorem num_mem {l : List β} {x : β} {k : Fin M} (e : num M l x = some k) : x ∈ l := by
  unfold num at e; split at e
  · next h => exact h.1
  · cases e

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
  rcases g with g | g <;> cases r <;> first | trivial | exact m.elim | (show Shut _; rw [← m.1]; exact m.2))

/-- The states of the two games. -/
structure Like (f : Names G M) (s : Held G M) (t : Kept G M) : Prop where
  (left : s.f = f) (right : t.1 = f) (rids : s.rids = t.2.rids) (sown : s.sown = t.2.sown)
  look : ∀ x, s.u.sown.lookup x = (num M t.2.sown x).map fun k c => f (.inr (k, x.i, c))
  mem : ∀ z, (∃ y, (z, y) ∈ s.u.sown) ↔ z ∈ t.2.sown
theorem Like.free {s : Held G M} {t : Kept G M} (l : Like f s t) (x : Sown G) : s.u.Free x ↔ t.2.Free x :=
  ⟨fun h z m e => let ⟨y, w⟩ := (l.mem z).2 m; h (z, y) w e, fun h z m e => h z.1 ((l.mem z.1).1 ⟨z.2, m⟩) e⟩
theorem Like.sow {s : Held G M} {t : Kept G M} (l : Like f s t) {x : Sown G} {k} (e : num M (enter M t.2.sown x) x = some k) :
    Like f { s with sown := enter M t.2.sown x, u.sown := s.u.sown ++ [(x, fun c => f (.inr (k, x.i, c)))] }
      (t.1, { t.2 with sown := enter M t.2.sown x }) := by
  refine ⟨l.left, l.right, l.rids, rfl, fun z => ?_, fun z => ?_⟩
  · show (s.u.sown ++ _).lookup z = (num M (enter M t.2.sown x) z).map _
    rw [List.lookup_append, l.look]
    by_cases c : z = x
    · subst c
      rw [e]
      unfold enter at e; split at e
      · rw [e]; rfl
      · next v => rw [num, dif_neg fun h => v (.inl h.1)]; simp
    · have : [(x, fun c => f (.inr (k, x.i, c)))].lookup z = none := by simp [List.lookup, beq_false_of_ne c]
      rw [this, Option.or_none]
      unfold enter; split
      · rfl
      · rw [num_other c]
  · show (∃ y, (z, y) ∈ s.u.sown ++ _) ↔ z ∈ enter M t.2.sown x
    have m := num_mem e
    have : z ∈ enter M t.2.sown x ↔ z ∈ t.2.sown ∨ z = x := by
      unfold enter at m ⊢; split
      · next v => rw [if_pos v] at m; exact ⟨.inl, fun h => h.elim id fun h => h ▸ m⟩
      · simp
    rw [this, ← l.mem]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, exists_or, exists_and_left, exists_eq, and_true]

theorem early_le (inj : Injective f) (p : Prog (Ser G) Ser.Ans Bool) : ∀ (s : Held G M) (t : Kept G M) T T', Like f s t → Same f T T' →
    Law.Calls Ser.barred p 0 → worth (belowLaw G) (numbered false) (fun a _ => indB a) p s T ≤
      worth (wideLaw G M) (veiled true) (fun a _ => indB a) p t T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => by rw [worth_ret, worth_ret]
  | draw q k ih => exact fun s t T T' l e c => by rw [worth_draw, worth_draw]; exact avg_le_avg fun b m => ih b s t T T' l e (c b m)
  | ask x k ih =>
    rintro ⟨_, u, _, _⟩ ⟨_, t⟩ T T' l e c
    obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨l.left.symm, l.right.symm, l.rids.symm, l.sown.symm⟩
    have go (r s t T T') (l : Like f s t) (e : Same f T T') := ih r s t T T' l e (by simpa using c.2 r)
    have rids (v) : Like f ⟨f, u, v, t.sown⟩ (f, { t with rids := v }) := ⟨rfl, rfl, rfl, rfl, l.look, l.mem⟩
    rw [worth_ask, worth_ask]
    rcases x with x | ⟨rid, a, b⟩ | x | z | z | ⟨rid, p⟩
    · cases x with
      | cell c' => exact loose_step e (loose_free fun v => by simpa [Ser.barred, v] using c.1) fun y T T' => go y _ _ T T' l
      | ask x =>
        cases x with
        | streams n a b => exact ask_step inj e t n (.streams a b) _ _ fun y T T' => go y _ _ T T' l
        | bindKey n rid p => exact ask_step inj e t n (.bindKey rid p) _ _ fun y T T' => go y _ _ T T' l
        | bindSeed n w i d => exact ask_step inj e t n (.bindSeed w i d) _ _ fun y T T' => go y _ _ T T' l
        | dither n rid salt i d => exact ask_step inj e t n (.dither rid salt i d) _ _ fun y T T' => go y _ _ T T' l
        | _ => exact loose_step e (loose_free id) fun y T T' => go y _ _ T T' l
      | bindKey rid p =>
        by_cases w : Shut p <;> simp only [numbered, veiled, w, if_true, if_false, Bool.false_eq_true]
        swap; · exact go _ _ _ _ _ l e
        cases num M (enter M t.rids rid) rid with
        | none => exact go _ _ _ _ _ (rids _) e
        | some j => exact own_step inj e (.inl (j, p)) (.bindKey rid p) ⟨rfl, w⟩ _ _ fun y T T' => go y _ _ T T' (rids _)
      | showKey rid p =>
        by_cases w : Shut p <;> simp only [numbered, veiled, w, if_true, if_false, Bool.false_eq_true]
        swap; · exact go _ _ _ _ _ l e
        cases num M (enter M t.rids rid) rid with
        | none => exact go _ _ _ _ _ (rids _) e
        | some j => exact go _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, l.look, l.mem⟩ e
      | bindSeed x d =>
        have fr : u.Free x ↔ t.Free x := l.free x
        by_cases w : t.Free x <;> simp only [numbered, veiled, fr, w, if_true, if_false, Bool.false_eq_true]
        swap; · exact go _ _ _ _ _ l e
        cases o : num M (enter M t.sown x) x with
        | none => exact go _ _ _ _ _ l e
        | some j =>
          exact own_step inj e (.inr (j, x.i, d)) (.bindSeed x.nonce x.i d) rfl _ _ fun y T T' => go y _ _ T T' (l.sow o)
      | showSeed x d =>
        simp only [numbered, veiled, show u.sown.lookup x = _ from l.look x]
        cases num M t.sown x with
        | none => exact go _ _ _ _ _ l e
        | some j => exact go _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, l.look, l.mem⟩ e
      | addSeeds x y d =>
        simp only [numbered, veiled, show u.sown.lookup x = _ from l.look x, show u.sown.lookup y = _ from l.look y]
        cases num M t.sown x <;> cases num M t.sown y <;> exact go _ _ _ _ _ l e
      | dither x salt d =>
        simp only [numbered, veiled, show u.sown.lookup x = _ from l.look x, if_false, Bool.false_eq_true]
        cases num M t.sown x with
        | none => exact go _ _ _ _ _ l e
        | some j =>
          exact own_step inj e (.inr (j, x.i, d)) (.dither x.rid salt x.i d) rfl _ _ fun y T T' => go y _ _ T T' l
      | setStreams => exact go _ _ _ _ _ l e
      | setDither => exact go _ _ _ _ _ l e
    · by_cases w : Shut (pairOf a b) <;> simp only [numbered, veiled, w, if_true, if_false, Bool.false_eq_true]
      swap; · exact loose_step e (fun _ _ _ v => by cases v) fun y T T' => go y _ _ T T' l
      cases num M (enter M t.rids rid) rid with
      | none => exact go _ _ _ _ _ (rids _) e
      | some j => exact own_step inj e (.inl (j, pairOf a b)) (.streams a b) ⟨rfl, w⟩ _ _ fun y T T' => go y _ _ T T' (rids _)
    · simp only [numbered, veiled, show u.sown.lookup x = _ from l.look x, Option.isSome_map]
      exact go _ _ _ _ _ l e
    · exact loose_step e (fun _ _ _ v => by cases v) fun y T T' => go y _ _ T T' l
    · exact loose_step e (fun _ _ _ v => by cases v) fun y T T' => go y _ _ T T' l
    · exact loose_step e (fun _ _ _ v => by cases v) fun y T T' => go y _ _ T T' l
theorem earlyIs : EarlyIs := fun _ _ B f inj c => early_le inj (B ()) _ _ _ _
  ⟨rfl, rfl, rfl, rfl, fun _ => by simp [num], fun _ => by simp⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ c
end MoulinHelped.Sealed.OnBytes.Naming
