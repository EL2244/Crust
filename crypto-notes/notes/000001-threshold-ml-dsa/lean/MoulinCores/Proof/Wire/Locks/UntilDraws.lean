import MoulinCores.Proof.Wire.Locks.UntilRel

/-! # Coupled reads of the tables, and states that stay bad -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Board R} {T : Tbl R} {S : St R} {K : Cells R}

theorem ro_pair {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T U : Tab V} {z : Z} (e : T z = U z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = update T z (some r.1) ∧ r'.2 = update U z (some r.1) ∧ ∀ y, T z = some y → r.1 = y) 1 0
      (ro ν z T) (ro ν z U) := by
  rcases h : T z with _ | y
  · rw [ro_none ν h, ro_none ν (e.symm.trans h)]
    exact coupled_maps _ fun _ _ => ⟨rfl, rfl, rfl, nofun⟩
  · rw [ro_some ν h, ro_some ν (e.symm.trans h)]
    exact Coupled.pure ⟨rfl, by simp [← h], by simp [← h, e], fun _ e => Option.some.inj e⟩
/-- A call of `Hash` at a point that is not sealed. -/
theorem Rel.look (r : Rel C C' (B, T) (S, K)) {h : Hash R} (hs : ¬ Sealed C' S K h) {log : List (Hash R)} (hl : S.log ⊆ log)
    (ho : ∀ o, ownerOf h = some o → h ∈ log ∨ ∃ J, S.B.jobs (rel (labOf h)) = some J ∧ o ≠ lone C' J) :
    Coupled (fun x x' => x.1 = x'.1 ∧ Rel C C' (B, x.2) ({ S with T := x'.2, log := log }, K)) 1 0
      (ro Table.law (.hash h) T) (ro Table.law (.hash h) S.T) := by
  refine (ro_pair Table.law (r.hash h hs)).mono (fun x x' ⟨e, e1, e2, e3⟩ => ⟨e, r.grow hl fun z => ?_⟩) le_rfl le_rfl
  by_cases c : z = .hash h
  · refine .inr ⟨h, c, hs, ?_, fun y hy => ?_, ho⟩
    · rw [e1, e2, update_self, update_self]
    · rw [e1, update_self, e3 y hy]
  · exact .inl ⟨by rw [e1, update_of_ne c], by rw [e2, update_of_ne c]⟩
theorem not_sealed_weights (a v) : ¬ Sealed C' S K (.weights a v) := fun ⟨_, ⟨_, _, _, h⟩, _⟩ => by cases h.owner
/-- The wrap and lock of another keeper. -/
theorem Rel.cover (r : Rel C C' (B, T) (S, K)) {a v} {J : Job R} (hJ : S.B.jobs (.release a v) = some J) {j : p.Party} (hj : j ≠ lone C' J)
    (s : R.Secrets) (m : Last R) :
    Coupled (fun x x' => x.1 = x'.1 ∧ Rel C C' (B, x.2) ({ S with T := x'.2 }, K)) 1 0
      (lawWith tab (cover C' J.setting s j (.release a v) m) T) (lawWith tab (cover C' J.setting s j (.release a v) m) S.T) := by
  have one {T S} (r : Rel C C' (B, T) (S, K)) (hJ : S.B.jobs (.release a v) = some J) {h : Hash R} (a1 : labOf h = (a, v))
      (a2 : ownerOf h = some j) := r.look (h := h) (fun ⟨J', ⟨b, _, _, c⟩, _⟩ => by
        rw [a1] at b; obtain rfl : J = J' := Option.some.inj (hJ.symm.trans b)
        exact hj (Option.some.inj (a2.symm.trans c.owner))) (List.Subset.refl _) fun o ho => .inr ⟨J, a1 ▸ hJ, by cases a2.symm.trans ho; exact hj⟩
  simp only [Wire.cover]
  split_ifs
  · generalize R.keys C' J.setting.crew s J.setting.marks _ = y
    erw [lawWith_seq, lawWith_seq, tab_look, tab_look]
    refine coupled_seq (one r hJ (h := wrapAt a v j y) rfl rfl) ?_
    rintro ⟨w, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, r⟩
    erw [lawWith_seq, lawWith_seq, tab_look, tab_look]
    refine coupled_seq (one r hJ (h := .lock a v j y) rfl rfl) ?_
    rintro ⟨w', T₂⟩ ⟨_, T₂'⟩ ⟨rfl, r⟩
    exact Coupled.pure ⟨rfl, r⟩
  · exact Coupled.pure ⟨rfl, r⟩

/-- The secrets and the weights of a Release. -/
theorem Rel.secrets (r : Rel C C' (B, T) (S, K)) {l : Lab} {J : Job R} (hJ : S.B.jobs (rel l) = none ∨ S.B.jobs (rel l) = some J) :
    Coupled (fun x x' => ∃ k β, x'.2 (.keys l) = some k ∧ x'.2 (.blinds l) = some β ∧
        x.1 = (merge (apart (R := R) C' J.setting.crew) x'.1.1.1 k β, x'.1.1.2) ∧
        Rel C C' (withJob B l J, x.2) ({ S with B := withJob S.B l J, T := x'.1.2 }, x'.2)) 1 0 (secP (rel l) T)
      ((ro (Cell.law R) (.keys l) K).bind fun k => (ro (Cell.law R) (.blinds l) k.2).bind fun β => (secP (rel l) S.T).map (·, β.2)) := by
  have tail {s s' : R.Secrets} {k β} {T U : Tbl R} {K : Cells R} (h1 : K (.keys l) = some k) (h2 : K (.blinds l) = some β)
      (e : s = merge (apart (R := R) C' J.setting.crew) s' k β) (r : Rel C C' (withJob B l J, T) ({ S with B := withJob S.B l J, T := U }, K)) :
      Coupled (fun x x' => ∃ k β, x'.2 (.keys l) = some k ∧ x'.2 (.blinds l) = some β ∧
        x.1 = (merge (apart (R := R) C' J.setting.crew) x'.1.1.1 k β, x'.1.1.2) ∧
        Rel C C' (withJob B l J, x.2) ({ S with B := withJob S.B l J, T := x'.1.2 }, x'.2)) 1 0
        ((ro Table.law (.hash (.weights l.1 l.2)) T).map fun r' => ((s, r'.1), r'.2))
        (((ro Table.law (.hash (.weights l.1 l.2)) U).map fun r' => ((s', r'.1), r'.2)).map (·, K)) := by
    rw [PMF.map_comp]
    exact Coupled.map ((r.look (not_sealed_weights _ _) (List.Subset.refl _) nofun).mono
      (fun x x' ⟨c, d⟩ => ⟨k, β, h1, h2, by rw [e, c]; rfl, d⟩) le_rfl le_rfl)
  simp only [secP_release, PMF.map_bind]
  rcases hJ with h | h
  · obtain ⟨-, f2, f3, f4, f5, -⟩ := r.fresh l h
    have f5' (k) : update K (.keys l) (some k) (.blinds l) = none := (update_of_ne (by nofun) ..).trans f5
    have left : ro Table.law (.secrets l.1 l.2) T = (unif (Four R)).bind fun k => (unif (Four R)).bind fun β => (unif R.Secrets).map fun s' =>
        (merge (apart (R := R) C' J.setting.crew) s' k β,
          update T (.secrets l.1 l.2) (some (merge (apart (R := R) C' J.setting.crew) s' k β))) := by
      rw [ro_none _ f2, show Table.law (R := R) (.secrets l.1 l.2) = _ from (unif_merge (apart (R := R) C' J.setting.crew)).symm]
      simp only [PMF.map_bind, PMF.map_comp]; rfl
    simp only [left, ro_none _ f3, ro_none _ f4, ro_none _ (f5' _), PMF.bind_bind, PMF.bind_map, comp_def]
    refine coupled_binds _ fun k _ => coupled_binds _ fun β _ => coupled_binds _ fun s' _ => ?_
    exact tail (by simp [update_of_ne]) (update_self (β := fun z : Cell => Option (z.Val R)) ..) rfl (r.begin h J s' k β)
  · obtain ⟨s', k, β, h1, h2, h3, h4, -⟩ := r.begun l J h
    simp only [ro_some _ h1, ro_some _ h2, ro_some _ h3, ro_some _ h4, PMF.pure_bind]
    refine tail h2 h3 rfl ?_
    rw [withJob_self h, withJob_self (r.jobs ▸ h :)]; exact r

/-! ## What a call keeps -/
theorem leaves_bind {Z α β : Type} {V : Z → Type} {P : β → Prop} (g : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (g >>= f) := by
  induction g with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
def Keeps (S S' : St R) : Prop := S'.shown = S.shown ∧ S.log ⊆ S'.log ∧ ∀ l J, S.B.jobs l = some J → S'.B.jobs l = some J
theorem bad_of_keeps {α : Type} {c : Code R (α × St R)} (h : Leaves (fun r => Keeps S r.2) c) (b : Bad C' (S, K)) :
    ∀ r ∈ (lawWith (ro (Cell.law R)) c K).support, Bad C' (r.1.2, r.2) := fun r hr => by
  obtain ⟨b1, z, hz, J, b2, k, b3, b4⟩ := b
  have k1 := lawWith_leaves h K r hr
  have k2 := lawWith_inv (h := ro (Cell.law R)) (Inv := fun K => K (.keys (labOf z)) = some k) (fun x K e y hy => by
    obtain ⟨e1, e2⟩ := mem_ro _ hy
    rw [e1]
    by_cases c : Cell.keys (labOf z) = x
    · subst c; rw [update_self, e2 k e]
    · rw [update_of_ne c]; exact e) c b3 r hr
  exact ⟨fun l => (congrFun k1.1 l).trans (b1 l), z, k1.2.1 hz, J, k1.2.2 _ _ b2, k, k2, b4⟩
theorem keeps_noted {j l J} (h : S.B.jobs l = none ∨ S.B.jobs l = some J) (m) (l' J') (e : S.B.jobs l' = some J') :
    (noted S.B j l J m).jobs l' = some J' := by
  by_cases c : l' = l
  · subst c; rcases h with h | h <;> simp_all [noted]
  · exact (update_of_ne c ..).trans e

/-- The code of a Release after its first draws. -/
def afterDraw (C C' : Finset p.Party) (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (T : Tbl R)
    (u : Last R) : Code R (Last R × St R) :=
  let l := Label.release a v
  if (crowd C J).erase j ⊆ S.B.who l then do
    let (s, shown) ← secretsAt C' .early S J sχ a v
    let rest : Last R := J.total C C' (s, sχ.2) l - theirs C C' J sχ a v
    let h ← if Mode.early = .early ∧ j ≠ lone C' J then
        (fun ι => hid (rest - ∑ i ∈ ((crowd C J).erase j).erase (lone C' J), S.B.sent l i) - ι) <$> cell (.inner (a, v))
      else pure (hid u)
    let m := put (rest - ∑ i ∈ (crowd C J).erase j, S.B.sent l i) h
    let (out, T) ← sample (covP C' J sχ.1 j a v m T)
    let B := noted S.B j l J m
    pure (out, { S with
      B := if J.True v then { B with toNotes := B.toNotes.unlock C C' J.setting (s, sχ.2) a v (J.verdict C v) } else B, T, shown })
  else do
    let (out, T) ← sample (covP C' J sχ.1 j a v u T)
    pure (out, { S with B := noted S.B j l J u, T })
theorem release_early (j a v J) : release C C' .early S j a v J =
    sample (secP (.release a v) S.T) >>= fun r => sample (unif (Last R)) >>= fun u => afterDraw C C' S j a v J r.1 r.2 u := rfl
theorem keeps_afterDraw {j a v J} (h : S.B.jobs (.release a v) = none ∨ S.B.jobs (.release a v) = some J) (sχ T u) :
    Leaves (fun r => Keeps S r.2) (afterDraw C C' S j a v J sχ T u) := by
  unfold afterDraw
  dsimp only
  split_ifs with c d
  all_goals first
    | (simp only [secretsAt, bind_assoc, pure_bind]
       refine leaves_bind _ fun _ => leaves_bind _ fun _ => ?_)
    | skip
  all_goals repeat refine leaves_bind _ fun _ => ?_
  all_goals refine ⟨rfl, (List.Subset.refl _), fun l' J' e => ?_⟩
  all_goals dsimp only; exact keeps_noted h _ _ _ e
theorem keeps_core (x : Post R) : Leaves (fun r => Keeps S r.2) (core C C' .early x S) := by
  have same : Keeps S S := ⟨rfl, (List.Subset.refl _), fun _ _ e => e⟩
  unfold core
  split_ifs with h
  · split
    · exact same
    · split
      · exact same
      · exact leaves_bind _ fun _ => ⟨rfl, List.subset_cons_self _ _, fun _ _ e => e⟩
    · rw [release_early]; exact leaves_bind _ fun _ => leaves_bind _ fun _ => keeps_afterDraw h.2.2.2.2 ..
    · exact leaves_bind _ fun _ => ⟨rfl, (List.Subset.refl _), keeps_noted h.2.2.2.2 _⟩
  · exact same
theorem bad_stays (x : Post R) (t : St R × Cells R) (b : Bad C' t) : ∀ r ∈ (host C C' [.secrets, .inner] .early x t).support, Bad C' r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact bad_of_keeps (leaves_bind _ fun _ => leaves_bind _ fun _ => keeps_core x) b y hy

end MoulinCores.Wire.Locks
