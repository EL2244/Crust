import ExactSeeds.Robust.Proof.Join.TidyLow
/-! # All calls of the preparation with marks -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Tidying
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SlotBatch.Joined.Proof (Safe put_self put_ne ForAsk about)
open SeedEngine.Setting (User put user adversary)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {c : J.extra.Call}
  {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {want : Option J.E.Dg}

/-- The call of the preparation fits the call `c` of the environment. -/
def ForPrep (c : J.extra.Call) : SlotBatch.Prep.Ask J.E (J.ρ h) → Prop
  | .fix _ => ∃ t t', c = .inr (.fix t t')
  | .go i n | .take i n => runOf c = some (i, n) ∧ ∀ j m y, c ≠ .inr (.ready j m y)
  | .judge i n o => runOf c = some (i, n) ∧ (o ≠ none → ∃ y, c = .inr (.ready i n y))
  | _ => True
theorem about_asOld (c : J.extra.Call) : about (asOld c) = runOf c := by
  rcases c with _ | c
  · rfl
  · cases c <;> rfl
theorem forPrep_of {y : SlotBatch.Prep.Ask J.E (J.ρ h)} (k : ForAsk (asOld c) y) : ForPrep c y := by
  have step {i n} (k : about (asOld c) = some (i, n) ∧ ∀ j m y, asOld c ≠ .verdict j m y) :
      runOf c = some (i, n) ∧ ∀ j m y, c ≠ .inr (.ready j m y) :=
    ⟨about_asOld c ▸ k.1, fun j m y e => k.2 j m 0 (by rw [e]; rfl)⟩
  cases y with
  | fix t =>
    obtain ⟨t, e⟩ := k
    rcases c with _ | c
    · cases e
    · cases c <;> first | exact ⟨_, _, rfl⟩ | cases e
  | go i n => exact step k
  | take i n => exact step k
  | judge i n o =>
    refine ⟨about_asOld c ▸ k.1, fun q => ?_⟩
    obtain ⟨y, e⟩ := k.2 q
    rcases c with _ | c
    · cases e
    · cases c <;> cases e
      exact ⟨_, rfl⟩
  | _ => trivial
def ForLow (c : J.extra.Call) : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h) → Prop := Sum.elim (ForUser c) (ForPrep c)
/-- After a step from `d` a mark is set, or the facts hold. -/
def Good (c : J.extra.Call) (d : J.Desk h) (r : J.Desk h × Flags J) : Prop := r.2.clash ∨ r.2.missed ∨ Fine c d r.1 r.2.salts

theorem good_of {φ : Flags J} {x d a d'} (hx : drawn x a = none) (k : Meets d d'.table ∨ Fine c d d' φ.salts) :
    Good (h := h) c d (d', φ.low want x d a d') := by
  rcases k with k | k
  · exact Or.inl (Or.inr (Or.inl k))
  · exact Or.inr (Or.inr (by simpa only [Flags.low, hx, Option.toFinset_none, union_empty] using k))

/-- The record that the first start on a name makes. -/
def newRecord (s : J.E.Func) (x : J.E.Name) (y : J.E.Request) : J.E.Record :=
  ⟨x, y, fun k c => ((y.prog.reads k c).bind fun _ => ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    s.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
/-- What a start does at the preparation. -/
theorem safe_start {s v T o w S} (t : Core (h := h) ⟨(s, v), T, o, w⟩ S) (e : EndsOk (h := h) ends ⟨(s, v), T, o, w⟩)
    (i : J.E.H) (x : J.E.Name) (p : J.E.Priv) :
    Safe (fun _ => True) (fun r => Meets (h := h) ⟨(s, v), T, o, w⟩ r.2.table ∨ (r.1 = none ∧ r.2 = ⟨(s, v), T, o, w⟩) ∨
      ∃ rid y B, r.1 = some (rid, s.count i) ∧ J.X.parse x = some y ∧
        y.Fits i (s.salt i) p (fun g k o => if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none) (s.stood i) ∧
        B = (s.records rid).getD (newRecord s x y) ∧
        B.x = x ∧ B.req = y ∧ B.priv i = none ∧ (T (.name x) = none ∨ T (.name x) = some rid) ∧
        r.2 = ⟨({ s with
          salt := update s.salt i none, records := update s.records rid (some { B with priv := update B.priv i (some p) })
          stand := put s.stand i (s.count i) (.joined rid) }, v), update T (.name x) (some rid), o, w⟩ ∧ Core r.2 S)
      (base (truth J h) ends want (.inl (.start i x p)) ⟨(s, v), T, o, w⟩) := by
  unfold base
  dsimp only
  rw [user]
  split
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rename_i y hp
    split
    · rename_i hf
      refine Safe.map ?_
      rw [serve_map, serve_seq, serve_call]
      have tab : Safe (fun _ => True) (fun r => (T (.name x) = none ∨ T (.name x) = some r.1) ∧
          r.2 = (update T (.name x) (some r.1), o)) (answers (truth J h) ends (.name x) (T, o)) := by
        unfold answers
        split
        · rename_i a k; exact ⟨Or.inr k, by rw [← show T _ = _ from k, update_eq_self]⟩
        · rename_i k; exact fun a _ => ⟨Or.inl k, rfl⟩
      refine Safe.map (((safe_answers t e (.name x)).and tab).bind ?_)
      rintro ⟨rid, T', o'⟩ ⟨⟨hT, -, k⟩, k₁, k₂⟩
      obtain ⟨rfl, rfl⟩ : T' = update T (.name x) (some rid) ∧ o' = o := Prod.mk.inj k₂
      rcases k with k | k
      · exact Or.inl k
      · refine Or.inr (Or.inr ?_)
        cases hB : s.records rid with
        | none =>
          refine ⟨rid, y, newRecord s x y, by simp [hB], hp, hf, by simp [hB], rfl, rfl, rfl, k₁, ?_⟩
          simp only [hB, Option.getD_none, and_self, if_true]
          exact ⟨rfl, core_start (B := newRecord s x y) k hp hf.1 hf.2.1 hT (Or.inr ⟨hB, rfl, rfl, rfl, id, rfl⟩) p⟩
        | some B =>
          obtain ⟨b₁, b₂, b₃⟩ := k.newcomer hp hf.2.1 hT hB
          refine ⟨rid, y, B, by simp [hB, b₁, b₃], hp, hf, by simp [hB], b₁, b₂, b₃, k₁, ?_⟩
          subst b₁
          simp only [hB, Option.getD_some, b₃, and_self, if_true]
          exact ⟨rfl, core_start k hp hf.1 hf.2.1 hT (Or.inl hB) p⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem safe_marked {d : J.Desk h} {φ : Flags J} (t : Core d φ.salts) (e : EndsOk ends d) (x) (hx : ForLow c x) :
    Safe (fun _ => True) (fun r => Good c d r.2) (marked ends want x (d, φ)) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  refine Safe.map ?_
  have same : Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s, v), T, o, w⟩ φ.salts := fine_of t (Mv.refl ..)
  rcases x with x | x
  · cases x with
    | store k l a y => exact good_of rfl (Or.inr (fine_same t rfl rfl rfl rfl rfl rfl))
    | give i n y => exact good_of rfl (Or.inr (fine_same t rfl rfl rfl rfl rfl rfl))
    | result i n => exact good_of rfl (Or.inr same)
    | peek i n late => exact good_of rfl (Or.inr same)
    | draw i =>
      unfold base
      dsimp only
      rw [user]
      split
      · rename_i k
        intro a _
        by_cases q : a ∈ φ.salts
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a, rfl, q⟩)))
        · obtain ⟨j, hj⟩ := hx
          exact Or.inr (Or.inr (fine_of (core_salt t k.1 (Option.isSome_iff_ne_none.1 k.2) q _) (Mv.of_quiet (fun _ => rfl)
            (fun _ _ e => e) (fun _ _ => Or.inl rfl) (fun _ k => (k j hj).elim) fun _ => rfl)))
      · exact good_of rfl (Or.inr same)
    | start i x p =>
      refine (safe_start t e i x p).weaken fun r k => good_of rfl (k.imp id ?_)
      rintro (⟨-, k⟩ | ⟨rid, y, B, -, -, -, hB, -, -, -, -, k, k'⟩)
      · rw [k]; exact same
      · refine ⟨k', ?_, fun n => (n _ _ _ hx).elim⟩
        rw [k]
        rintro r ⟨C, q, q'⟩
        by_cases a : r = rid
        · subst a
          refine ⟨{ B with priv := update B.priv i (some p) }, by simp, fun j j₁ j₂ => ?_⟩
          rw [show s.records r = some C from q] at hB
          subst hB
          by_cases b : j = i
          · subst b; simp
          · simpa [update_of_ne b] using q' j j₁ j₂
        · exact ⟨C, by simpa [update_of_ne a] using q, q'⟩
  · cases x with
    | hash z =>
      unfold base
      dsimp only
      rw [SlotBatch.Prep.preparing]
      refine Safe.map ?_
      rw [serve_map, serve_call]
      exact Safe.map ((safe_answers t e z).weaken fun r k => good_of rfl (k.2.2.imp id fun k => fine_of k mv_table))
    | fix k =>
      obtain ⟨j, j', hj⟩ := hx
      exact good_of rfl (Or.inr (fine_of (core_quiet (s' := { s with known := some (s.known.getD k) }) t rfl
        (fun _ => by simp) rfl rfl rfl fun _ _ e => e) (Mv.of_quiet (fun _ => rfl)
        (fun _ _ e => e) (fun _ _ => Or.inl rfl) (fun _ _ => ⟨rfl, rfl⟩) fun k => (k j j' hj).elim)))
    | points => exact good_of rfl (Or.inr same)
    | look => exact good_of rfl (Or.inr same)
    | go i n =>
      refine good_of rfl (Or.inr ?_)
      dsimp only
      split
      · rename_i rid k
        split
        · split
          · exact fine_stand t rfl rfl rfl rfl rfl rfl hx.1 (Or.inl k) (Or.inr ⟨_, rfl, hx.2⟩)
          · exact same
        · exact same
      · exact same
    | take i n =>
      refine good_of rfl (Or.inr ?_)
      dsimp only
      split
      · rename_i rid r k
        exact fine_stand t rfl rfl rfl rfl rfl rfl hx.1 (Or.inr ⟨_, k⟩) (Or.inr ⟨_, rfl, hx.2⟩)
      · exact same
    | draw rid z named gives =>
      unfold base
      dsimp only
      split
      · rename_i B hB
        split
        · rename_i k
          refine (Safe.trivial _).seq fun g => (Safe.trivial _).seq fun held => ?_
          by_cases q : o g = some ⟨rid, z, named⟩ ∨ ¬ Used (h := h) ⟨(s, v), T, o, w⟩ g
          · refine good_of rfl (Or.inr ⟨core_draw (y := ⟨rid, z, named⟩) t hB k.1 k.2.1 q _, fun _ k => k, fun _ => ?_⟩)
            refine Mv.of_quiet (fun _ => rfl) (fun r y e => ?_) (fun _ _ => Or.inl rfl) (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
            dsimp only at e ⊢
            rwa [update_of_ne fun a => by subst a; rw [k.2.1] at e; cases e]
          · rw [not_or, not_not] at q
            exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rid, g, (t.went rid).1.2 k.2.1, by simp, fun a => q.1 (a.2.trans (by simp)), q.2⟩)))
        · exact good_of rfl (Or.inr same)
      · exact good_of rfl (Or.inr same)
    | spoil rid =>
      have prep : Safe (fun _ => True) (fun y => Good c ⟨(s, v), T, o, w⟩ (y.2, φ.low want (.inr (.spoil rid)) ⟨(s, v), T, o, w⟩ y.1 y.2))
          ((fun y => (y.1.1, (⟨y.1.2, y.2.1, y.2.2, w⟩ : J.Desk h))) <$>
            (SlotBatch.Prep.preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) (.spoil rid) (s, v)).serve
              (answers (truth J h) ends) (T, o)) := by
        refine good_of rfl (Or.inr ?_)
        dsimp only
        split
        · rename_i B held gives hB hv
          split
          · rename_i k; exact fine_spoil t hB (by simp [hv]) k
          · exact same
        · exact same
      unfold base
      dsimp only
      split
      · rename_i B held gives hB hv
        split
        · have e₁ : s.note rid { B with car := B.car } = s := by
            unfold SeedEngine.Setting.Func.note; rw [← show _ = some B from hB, update_eq_self]
          have e₂ : update v rid (some (held, gives)) = v := by rw [← show _ = _ from hv, update_eq_self]
          refine Safe.bind (mid := fun a => a = (held, B.car)) rfl ?_
          rintro _ rfl
          dsimp only
          rw [e₁, e₂]; exact prep
        · exact prep
      · exact prep
    | judge i n y =>
      have fail {rid} (k : s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r) :
          Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨({ s with stand := put s.stand i n .over }, v), T, o, w⟩ φ.salts :=
        fine_stand t rfl rfl rfl rfl rfl rfl hx.1 k (Or.inl rfl)
      have fin (s' : J.E.Func) (k : (∃ rid r out, s.stand i n = .going rid r ∧ s'.stand i n = .passed out ∧ w rid ≠ some out.digest) ∨
          Fine (h := h) c ⟨(s, v), T, o, w⟩ ⟨(s', v), T, o, w⟩ φ.salts) : Good c ⟨(s, v), T, o, w⟩
          (⟨(s', v), T, o, w⟩, φ.low want (.inr (.judge i n y)) ⟨(s, v), T, o, w⟩ () ⟨(s', v), T, o, w⟩) :=
        k.elim (fun ⟨rid, r, out, k⟩ => Or.inr (Or.inl (Or.inr ⟨i, n, rid, r, out, k⟩))) fun k => good_of rfl (Or.inr k)
      refine fin _ ?_
      dsimp only
      split
      · rename_i rid r g shown y hs
        split
        · rename_i B held gives hB hv
          split
          · rename_i k
            obtain ⟨k₁, rfl, k₃⟩ := k
            by_cases q : w rid = some g
            · exact Or.inr (fine_pass t y (hx.2 nofun) hs hB hv k₁ k₃ q ⟨rfl, rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl)
            · exact Or.inl ⟨rid, r, _, hs, put_self .., q⟩
          · exact Or.inr (fail (Or.inr ⟨_, hs⟩))
        · exact Or.inr (fail (Or.inr ⟨_, hs⟩))
      · rename_i hs; exact Or.inr (fail (Or.inr ⟨_, hs⟩))
      · rename_i hs; exact Or.inr (fail (Or.inl hs))
      · exact Or.inr same
end ExactSeeds.Robust.Join.Proof.Tidying
