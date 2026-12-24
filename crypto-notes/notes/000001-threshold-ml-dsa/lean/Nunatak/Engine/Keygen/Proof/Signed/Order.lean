import Nunatak.Engine.Keygen.Statement.Signed.Order
import Nunatak.Engine.Keygen.Proof.Signed.Top
import Nunatak.Engine.Keygen.Proof.Bind.Order
/-! # Signed broadcasts, in time: the proofs -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole
open Bind (OProg Lock Stale tracedOn hostOn draws law_leaves)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α : Type} {L : ℕ} (c : Party) {code : Party → Said κ → Bytes}

theorem stale_level {past : List (List (Bind.Note κ))} {N} (h : Stale c past N) : Stale c (past.map (·.map level)) (N.map level) := by
  obtain ⟨k, i, a, hi, p, M, hM, q, n, e, d⟩ := h
  refine ⟨k, i, a, hi, paired_level.2 p, _, List.mem_map_of_mem hM, fun m x => ?_, _, level_at.2 ⟨n, e, rfl⟩, by simpa [level] using d⟩
  obtain ⟨u, a₁, rfl⟩ := level_at.1 x
  exact q u a₁
variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
variable (code) in
/-- The honest parties with their keys and the earlier notes. -/
def tracedBy (ks : Party → Γ.PK × Γ.SK) (x : Call G κ ⊕ Ask G κ Γ Yb) (u : Runs G κ Γ Yb L × List (List (Bind.Note κ))) :
    OProg G κ (Two Call.Reply Ask.Reply x × Runs G κ Γ Yb L × List (List (Bind.Note κ))) :=
  (fun y => (y.1, y.2, bases (u.1.map Run.note) :: u.2)) <$> keyed c code C nm Mac F expandA dg ks x u.1
theorem same_game : SameGame := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg α E B
  rw [timed, chance, play, map_bind]
  congr 2
  funext ks
  rw [← via_map, ← serve_abs (h := traced c code C nm Mac F expandA dg fun i => (ks i).1) Prod.fst
    (fun x s => by rw [traced, Functor.map_map]; exact id_map _) B ([], []), Functor.map_map]
  congr 1
theorem timed_eq (h : Plain Γ code) (E : α → List (List (Bind.Note κ)) → List (Note κ Γ) → Prop) (B : Adversary G κ Γ Yb α) :
    timed c code C nm Mac F expandA dg E B = (Env.random Call.law).Pr ((fun y => E y.1 y.2.2 (y.2.1.map Run.note)) <$>
      (keys c >>= fun ks => B.serve (tracedBy c code C nm Mac F expandA dg ks) ([], []))) := by
  rw [timed, map_bind]
  congr 2
  funext ks
  rw [via_map, via_serve]
  congr 2
  funext x u
  rw [traced, via_map, tracedBy]
  congr 1
  rw [host_eq c _ C nm Mac F expandA dg h, via_bind, via_via]
  unfold keyed hostBy
  congr 1
  · exact (congrArg (Prog.via · _) (funext fun x => via_call ..)).trans (via_self _)
  · funext y
    rw [via_map]
    rcases y with ⟨_ | ⟨i, m⟩, y⟩
    · rfl
    · exact congrArg _ (via_call ..)
/-- An event of the game with its past lies in the union of two. -/
theorem timed_le (h : Plain Γ code) {A A₁ A₂ : α → List (List (Bind.Note κ)) → List (Note κ Γ) → Prop} (B : Adversary G κ Γ Yb α)
    (i : ∀ y past (s : Runs G κ Γ Yb L), Inv c s → A y past (s.map Run.note) → A₁ y past (s.map Run.note) ∨ A₂ y past (s.map Run.note)) :
    timed c code C nm Mac F expandA dg A B ≤ timed c code C nm Mac F expandA dg A₁ B + timed c code C nm Mac F expandA dg A₂ B := by
  simp only [timed_eq c C nm Mac F expandA dg h]
  refine Env.pr_le_add_of_imp _ _ fun y hy => i _ _ _ (law_leaves (P := fun y : α × Runs G κ Γ Yb L × _ => Inv c y.2.1) _ ?_ y hy)
  exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ks _ => leaves_serve
    (Inv := fun u : Runs G κ Γ Yb L × _ => Inv c u.1) (fun x u hu => leaves_map _ (leaves_mono
      (hostBy_next c code _ C nm Mac F expandA dg _ x u.1) fun _ ⟨_, m⟩ => m.inv hu)) B inv_nil
theorem recent : Recent := by
  intro G κ Γ Yb _ _ L C nm Mac F expandA c code dg α B n h hn
  refine le_trans ?_ (Bind.recent G κ Yb L C nm Mac F expandA c flat α (strip c code dg B) n
    ((strip_starts c code dg (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)))
  rw [timed_eq c C nm Mac F expandA dg h, Bind.timed_eq, strip, serve_seq, keys_serve, bind_map_left, map_bind, map_bind]
  refine Prog.Below.pr (Prog.Below.right _ fun ks => ?_) _
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  let mid (x : Call G κ ⊕ Ask G κ Γ Yb) (u : (List (Kept κ) × Bind.Runs G κ Yb L) × List (List (Bind.Note κ))) :=
    (fun y => (y.1, y.2, u.1.2.map Bind.Run.note :: u.2)) <$> below c code C nm Mac F expandA dg ks x u.1
  refine Prog.Below.trans (p' := (fun y => Stale c y.2.2 (y.2.1.2.map Bind.Run.note)) <$> B.serve mid (([], []), [])) ?_ ?_
  · refine Bind.until_lost (h := tracedBy c code C nm Mac F expandA dg ks) (h' := mid) (I := fun u => Inv c u.1) (I' := fun _ => True)
      (Lost := fun u => ∃ j, Hit u.1 j) (Near := fun s u => u = ((s.1.map (keptOf c), s.1.map low), s.2.map (·.map level)))
      (E := fun _ s => ¬ Forged (s.1.map Run.note) ∧ Stale c s.2 (bases (s.1.map Run.note)))
      (E' := fun _ u => Stale c u.2 (u.1.2.map Bind.Run.note))
      (fun x s i => leaves_map _ (leaves_mono (hostBy_next c code _ C nm Mac F expandA dg _ x s.1) fun _ ⟨_, m⟩ =>
        ⟨m.inv i, fun ⟨j, a⟩ => ⟨j, m.hit a⟩⟩)) (fun _ _ _ => leaves_all (fun _ => trivial) _) (fun x s u i _ e => ?_)
      (fun _ _ _ l e => e.1 (forged_iff.2 l)) (fun _ s _ e w => by rw [e]; exact low_notes s.1 ▸ stale_level c w.2) B inv_nil trivial rfl
    by_cases f : ∃ j, Hit s.1 j
    · exact .inr (leaves_map _ (leaves_mono (hostBy_next c code _ C nm Mac F expandA dg _ x s.1) fun _ ⟨_, m⟩ => f.imp fun _ => m.hit))
    refine (step c C nm Mac F expandA dg ks h i (not_exists.1 f) x).imp (fun z => ?_) (leaves_map _)
    subst e
    simp only [mid, tracedBy, ← z, Functor.map_map]
    exact Lock.all _ fun y => ⟨rfl, by rw [low_notes]; rfl⟩
  · refine Bind.until_lost (h := mid) (I := fun _ => True) (I' := fun _ => True) (Lost := fun _ => False)
      (Near := fun s (u : List (Kept κ) × Bind.Trace G κ Yb L) => s.1 = (u.1, u.2.1) ∧ Bind.Inv c u.2.1 ∧
        ∀ M ∈ s.2, M ∈ u.2.2 ∨ M = u.2.1.map Bind.Run.note)
      (E := fun _ u => Stale c u.2 (u.1.2.map Bind.Run.note)) (E' := fun _ u => Stale c u.2.2 (u.2.1.map Bind.Run.note))
      (fun _ _ _ => leaves_all (fun _ => ⟨trivial, id⟩) _) (fun _ _ _ => leaves_all (fun _ => trivial) _) ?_ (fun _ _ _ => False.elim) ?_
      B trivial trivial ⟨rfl, nofun, nofun⟩
    · rintro x ⟨_, pm⟩ ⟨t, b, pr⟩ - - ⟨rfl, inv, old⟩
      refine .inl ?_
      simp only [mid, below, ← Bind.untrace c C nm Mac F expandA flat _ (b, pr), Functor.map_map]
      refine Lock.maps (leaves_serve (Inv := fun u : Bind.Trace G κ Yb L => Bind.Inv c u.1 ∧ (∀ M ∈ pr, M ∈ u.2) ∧
        (u.1 = b ∨ b.map Bind.Run.note ∈ u.2)) (fun z u hu => leaves_map _ (leaves_mono (Bind.host_next c C nm Mac F expandA flat
          (W := fun _ => True) (leaves_all (fun _ => trivial) _) z) fun _ m => ⟨m.inv hu.1, fun M a => List.mem_cons_of_mem _ (hu.2.1 M a),
            .inr (hu.2.2.elim (fun a => a ▸ List.mem_cons_self) (List.mem_cons_of_mem _))⟩)) _ ⟨inv, fun _ => id, .inl rfl⟩)
        fun y hy => ⟨rfl, rfl, hy.1, fun M hM => ?_⟩
      have now : b.map Bind.Run.note ∈ y.2.2 ∨ b.map Bind.Run.note = y.2.1.map Bind.Run.note :=
        hy.2.2.symm.imp_right fun a => congrArg (List.map Bind.Run.note) (Eq.symm a)
      rcases List.mem_cons.1 hM with rfl | hM
      exacts [now, (old M hM).elim (fun a => .inl (hy.2.1 M a)) fun a => a ▸ now]
    · rintro - ⟨_, pm⟩ ⟨t, b, pr⟩ ⟨rfl, inv, old⟩ ⟨k, i, a, hi, p, M, hM, q, f⟩
      refine ⟨k, i, a, hi, p, M, (old M hM).resolve_right fun e => ?_, q, f⟩
      obtain ⟨r, -, er, -, o, -⟩ := Bind.paired_fresh inv p
      simp [((e ▸ q) _ (Bind.at_note er)).1] at o
theorem replays : Replays := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α B n h hn
  refine (timed_le c C nm Mac F expandA dg h B (A₁ := fun _ _ N => Forged N ∨ Collides N)
    (A₂ := fun _ past N => ¬ Forged N ∧ Stale c past (bases N)) fun _ past s t ⟨k, i, m, a, e, pa, ol⟩ => ?_).trans
    (add_le_add ((same_game G κ Γ Yb L C nm Mac F expandA c code dg α (fun _ N => Forged N ∨ Collides N) B).trans_le
      (forged_le c C nm Mac F expandA dg h B)) (recent G κ Γ Yb L C nm Mac F expandA c code dg α B n h hn))
  by_cases f : Forged (s.map Run.note)
  · exact .inl (.inl f)
  have eb : bases (s.map Run.note) = (s.map Run.base).map Bind.Run.note := by simp only [bases, List.map_map]; rfl
  obtain ⟨hi, x⟩ := Bind.passed_cases (t.2 (not_exists.1 (mt forged_iff.2 f))) (eb ▸ e) pa
  exact x.imp (fun z => .inr (collides_of z)) fun z => ⟨f, k, i, a, hi, eb ▸ z, ol⟩
end Nunatak.Engine.Keygen.Signed
