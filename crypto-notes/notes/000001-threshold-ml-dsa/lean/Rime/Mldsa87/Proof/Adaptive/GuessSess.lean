import Rime.Mldsa87.Proof.Adaptive.GuessSpec
import Rime.Proof.Adaptive.GuessList
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
def Ends (P : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun o : Option α => ∀ a ∈ o, P a) p.run
theorem ends_then {P : α → Prop} {P' : β → Prop} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Ends P p)
    (h' : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) :=
  leaves_bind (p := p.run) h fun | some a, e => h' a (e a rfl) | none, _ => fun _ e => nomatch e
theorem ends_true (p : OptionT (Prog Q R) α) : Ends (fun _ => True) p := by
  unfold Ends
  generalize p.run = q
  induction q with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact ih
  | ask y k ih => exact ih
theorem ends_bind {P' : β → Prop} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h' : ∀ a, Ends P' (f a)) :
    Ends P' (p >>= f) := ends_then (ends_true p) fun a _ => h' a
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends P (pure a : OptionT (Prog Q R) α) := fun _ e => by cases e; exact h
theorem leaves_via' {P : α → Prop} (h : (y : Q) → Prog Q' R' (R y)) {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw p k ih => exact fun b => ih b (l b)
  | ask y k ih => exact leaves_bind (p := h y) (leaves_true _) fun r _ => ih r (l r)
theorem leaves_support' {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (g : (y : Q) → R y) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact l
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (l b) a hb
  | ask z k ih => exact ih _ (l _)
end
theorem load_party {G : Setting} {T : Signer G} (P : Public G) (i : Party G) (secret : List Key) :
    Ends (fun a : Held G => a.i = i) (load (T := T) P i secret) := by
  unfold load
  refine ends_bind fun ⟨K, ks⟩ => ends_bind fun A => ends_bind fun _ => ?_
  dsimp only
  split <;> repeat first | exact ends_pure rfl | refine ends_bind fun _ => ?_
theorem recover_party {G : Setting} {T : Signer G} (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) :
    Ends (fun v : Group G × Held G => v.2.i = i) (recover (T := T) p seed i r) := by
  unfold recover
  exact ends_bind fun _ => ends_bind fun _ => ends_then (load_party _ _ _) fun a e => ends_pure e

namespace Sessions
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_drawn {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) : Leaves (fun r => P r.1) (drawn p) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => leaves_bind (p := drawn (k b)) (ih b (l b)) fun _ e => e
  | ask y k ih => exact fun r => ih r (l r)
theorem via_drawn (h : (y : Q) → Prog Q' R' (R y)) (f : α → β) (p : Prog Q R α) :
    f <$> p.via h = (fun r => f r.1) <$> (drawn p).via h := by
  rw [← Hop.via_map, map_drawn f p, Hop.via_map]
end
variable {s t : Model.State ρ W} {B : Side ρ} {k : Kept ρ W}
theorem noteIn (h : Rel (s, B) (k, t)) (j : Fin ρ.n) (c : List Bytes) : Rel (s, B.note j c) (k.note j c, t) := by
  refine { h with past := fun i hi => ?_ }
  show update k.past j (c ++ k.past j) i = update B.past j (c ++ B.past j) i
  have e : k.past i = B.past i := h.past i hi
  by_cases q : i = j
  · subst q; rw [update_self, update_self, e]
  · rw [update_of_ne q, update_of_ne q, e]
theorem noteOut (h : Rel (s, B) (k, t)) {j : Fin ρ.n} (hj : j ∉ W.C) (c : List Bytes) : Rel (s, B.note j c) (k, t) := by
  refine { h with past := fun i hi => ?_ }
  show k.past i = update B.past j (c ++ B.past j) i
  rw [update_of_ne fun q : i = j => hj (q ▸ hi)]
  exact h.past i hi
end Sessions
open Rime.Mldsa87.MaskedForm.Model.Adaptive.Sessions

theorem avg_keep {Z β γ δ : Type} {V : Z → Type} (g : (z : Z) → V z) (P : Prog Z V β) (L : Prog Z V (β × γ))
    (Rr : Prog Z V (β × δ)) (c : γ) (d : δ) (hL : L = (fun r => (r, c)) <$> P) (hR : Rr = (fun r => (r, d)) <$> P)
    (F : β × γ → ℝ≥0∞) (F' : β × δ → ℝ≥0∞) (h : ∀ r, F (r, c) ≤ F' (r, d)) : avg (fixed g L) F ≤ avg (fixed g Rr) F' := by
  subst hL hR
  exact avg_same g P _ _ F F' fun r _ => h r
theorem step_ack (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) (j : Fin ρ.n) (gid : Dig) :
    StepAt Φ tr x g (.inr (.move (.ack j gid))) := by
  rintro ⟨s, B⟩ ⟨k, t⟩ F F' hO hR hF h0
  have hB : B.1 ⊆ W.C := not_not.1 hO
  have hg : k.gone = B.1 := hR.gone
  have keep : ∀ r, F (r, s, B) ≤ F' (r, k, t) := fun r => hF r _ _ hO hR
  by_cases hj : j ∈ B.1
  · have eL : host Φ x (.inr (.move (.ack j gid))) (s, B) = pure (none, s, B) := by
      simp only [host, answer, hj, not_true_eq_false, if_false]; rfl
    have eR : joint tr x (.inr (.move (.ack j gid))) (k, t) = pure (none, k, t) := by
      simp only [joint, twice, reach, hg, hj, if_true]; rfl
    rw [eL, eR]
    exact avg_keep g (pure none) _ _ (s, B) (k, t) rfl rfl F F' keep
  have eL : host Φ x (.inr (.move (.ack j gid))) (s, B) =
      (fun o : Option W.identity.Sig × List Bytes => (o.1, (s, B.note j o.2))) <$>
        (drawn (sample (unif Key) >>= fun rnd => (identitySign (W := W) (s.seed j) "ack" gid rnd).run)).via Φ.text := by
    simp only [host, answer, hj, not_false_eq_true, if_true, Hop.via_map]
  by_cases hC : j ∈ W.C
  · have hs : k.seed j = s.seed j := hR.seedIn j hC
    have eR : joint tr x (.inr (.move (.ack j gid))) (k, t) =
        (fun o : Option W.identity.Sig × List Bytes => (o.1, (k.note j o.2, t))) <$>
          (drawn (sample (unif Key) >>= fun rnd => (identitySign (W := W) (s.seed j) "ack" gid rnd).run)).via Φ.text := by
      simp only [joint, twice, reach, hg, hj, hC, if_true, if_false, hs, serve_map, serve_here x htr, map_map']
    rw [eL, eR]
    exact avg_same g _ _ _ F F' fun o _ => hF _ _ _ hO (noteIn hR j o.2)
  · have hs : t.seed j = s.seed j := hR.seedOut j hC
    have eR : joint tr x (.inr (.move (.ack j gid))) (k, t) =
        (fun o : Option W.identity.Sig => (o, (k, t))) <$>
          (sample (unif Key) >>= fun rnd => (identitySign (W := W) (s.seed j) "ack" gid rnd).run).via Φ.text := by
      simp only [joint, twice, reach, hg, hj, hC, if_false, serve_map]
      rw [serve_below]
      simp only [Model.answer, hC, not_false_eq_true, if_true, Hop.via_bind, Hop.via_map, map_map', bind_map', hs]
    rw [via_drawn] at eR
    rw [eL, eR]
    exact avg_same g _ _ _ F F' fun o _ => hF _ _ _ hO (noteOut hR hC o.2)

theorem there_procs (l : List (Group (setting ρ W) × Held (setting ρ W))) (m : ℕ) :
    there (l.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none)) m = (l.take m).countP (·.2.i ∉ W.C) := by
  unfold there
  rw [← List.map_take, List.countP_map]
  exact congrArg (List.countP · _) (funext fun v => by by_cases h : v.2.i ∈ W.C <;> simp [h])
variable {s t : Model.State ρ W} {B : Side ρ} {k : Kept ρ W}
theorem lt_of_get {γ : Type} {l : List γ} {m : ℕ} {a : γ} (h : l[m]? = some a) : m < l.length :=
  (List.getElem?_eq_some_iff.1 h).1
theorem Rel.addIn (h : Rel (s, B) (k, t)) (v : Group (setting ρ W) × Held (setting ρ W)) (hv : v.2.i ∈ W.C) :
    Rel ({ s with processes := s.processes ++ [v] }, B) ({ k with procs := k.procs ++ [(v.2.i, some v)] }, t) := by
  have hp : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := h.procs
  have hl : k.procs.length = s.processes.length := by rw [hp, List.length_map]
  refine { h with procs := ?_, procsOut := ?_, keptIn := fun m e => ?_, keptOut := fun m w e hw => ?_, fresh := fun m e => ?_ }
  · show k.procs ++ _ = (s.processes ++ [v]).map _
    rw [List.map_append, ← hp]; simp [hv]
  · show t.processes = (s.processes ++ [v]).filter _
    rw [Model.Adaptive.Lists.filter_append_one, if_neg (by simpa using hv)]; exact h.procsOut
  · refine h.keptIn m fun w hw => e w ?_
    show (s.processes ++ [v])[m]? = some w
    rw [List.getElem?_append_left (lt_of_get hw)]; exact hw
  · change (s.processes ++ [v])[m]? = some w at e
    by_cases hm : m < s.processes.length
    · rw [List.getElem?_append_left hm] at e
      have := h.keptOut m w e hw
      show t.kept (there (k.procs ++ _) m) = s.kept m
      unfold there at this ⊢
      rw [List.take_append_of_le_length (hl ▸ hm.le)]; exact this
    · rw [List.getElem?_append_right (not_lt.1 hm)] at e
      obtain rfl : w = v := by simpa using List.mem_of_getElem? e
      exact absurd hv hw
  · refine h.fresh m (le_trans ?_ e)
    show s.processes.length ≤ (s.processes ++ [v]).length
    simp
theorem Rel.addOut (h : Rel (s, B) (k, t)) (v : Group (setting ρ W) × Held (setting ρ W)) (hv : v.2.i ∉ W.C) :
    Rel ({ s with processes := s.processes ++ [v] }, B)
      ({ k with procs := k.procs ++ [(v.2.i, none)] }, { t with processes := t.processes ++ [v] }) := by
  have hp : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := h.procs
  have ho : t.processes = s.processes.filter (·.2.i ∉ W.C) := h.procsOut
  have hl : k.procs.length = s.processes.length := by rw [hp, List.length_map]
  refine { h with procs := ?_, procsOut := ?_, keptIn := fun m e => ?_, keptOut := fun m w e hw => ?_,
                  fresh := fun m e => ?_, freshOut := fun m e => ?_ }
  · show k.procs ++ _ = (s.processes ++ [v]).map _
    rw [List.map_append, ← hp]; simp [hv]
  · show t.processes ++ [v] = (s.processes ++ [v]).filter _
    rw [Model.Adaptive.Lists.filter_append_one, if_pos (by simpa using hv), ho]
  · refine h.keptIn m fun w hw => e w ?_
    show (s.processes ++ [v])[m]? = some w
    rw [List.getElem?_append_left (lt_of_get hw)]; exact hw
  · change (s.processes ++ [v])[m]? = some w at e
    have le : m ≤ s.processes.length := by have := lt_of_get e; simp at this; omega
    show t.kept (there (k.procs ++ _) m) = s.kept m
    have same : there (k.procs ++ [(v.2.i, none)]) m = there k.procs m := by
      unfold there; rw [List.take_append_of_le_length (hl ▸ le)]
    rw [same]
    by_cases hm : m < s.processes.length
    · rw [List.getElem?_append_left hm] at e
      exact h.keptOut m w e hw
    · obtain rfl : m = s.processes.length := by omega
      rw [hp, there_procs, Model.Adaptive.Lists.countP_take_length, ← ho]
      exact (h.freshOut _ le_rfl).trans (h.fresh _ le_rfl).symm
  · refine h.fresh m (le_trans ?_ e)
    show s.processes.length ≤ (s.processes ++ [v]).length
    simp
  · refine h.freshOut m (le_trans ?_ e)
    show t.processes.length ≤ (t.processes ++ [v]).length
    simp
theorem step_recover (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) (j : Fin ρ.n) (r : RecoveryData (setting ρ W)) :
    StepAt Φ tr x g (.inr (.move (.recover j r))) := by
  rintro ⟨s, B⟩ ⟨k, t⟩ F F' hO hR hF h0
  have hB : B.1 ⊆ W.C := not_not.1 hO
  have hg : k.gone = B.1 := hR.gone
  have hp : k.params = s.description := hR.params
  have hq : t.description = s.description := hR.paramsOut
  have keep : ∀ r, F (r, s, B) ≤ F' (r, k, t) := fun r => hF r _ _ hO hR
  have party (p : Description (setting ρ W)) : ∀ o ∈ (fixed g ((drawn (recover (T := signer ρ W) p (s.seed j) j r).run).via Φ.text)).support,
      ∀ v ∈ o.1, v.2.i = j := leaves_support' (leaves_via' _ (leaves_drawn (recover_party p _ j r))) g
  cases e : s.description with
  | none =>
    have eL : host Φ x (.inr (.move (.recover j r))) (s, B) = pure (false, s, B) := by
      simp only [host, answer, e]; rfl
    have eR : joint tr x (.inr (.move (.recover j r))) (k, t) = pure (false, k, t) := by
      simp only [joint, twice, reach, hp.trans e]; rfl
    rw [eL, eR]
    exact avg_keep g (pure false) _ _ (s, B) (k, t) rfl rfl F F' keep
  | some p =>
    by_cases hj : j ∈ B.1
    · have eL : host Φ x (.inr (.move (.recover j r))) (s, B) = pure (false, s, B) := by
        simp only [host, answer, e, hj, not_true_eq_false, if_false]; rfl
      have eR : joint tr x (.inr (.move (.recover j r))) (k, t) = pure (false, k, t) := by
        simp only [joint, twice, reach, hp.trans e, hg, hj, if_true]; rfl
      rw [eL, eR]
      exact avg_keep g (pure false) _ _ (s, B) (k, t) rfl rfl F F' keep
    have eL : host Φ x (.inr (.move (.recover j r))) (s, B) =
        (fun o : Option (Group (setting ρ W) × Held (setting ρ W)) × List Bytes =>
          (o.1.isSome, ({ s with processes := s.processes ++ o.1.toList }, B.note j o.2))) <$>
          (drawn (recover (T := signer ρ W) p (s.seed j) j r).run).via Φ.text := by
      simp only [host, answer, e, hj, not_false_eq_true, if_true, Hop.via_map]
    by_cases hC : j ∈ W.C
    · have hs : k.seed j = s.seed j := hR.seedIn j hC
      have eR : joint tr x (.inr (.move (.recover j r))) (k, t) =
          (fun o : Option (Group (setting ρ W) × Held (setting ρ W)) × List Bytes =>
            (o.1.isSome, ({ k.note j o.2 with procs := k.procs ++ o.1.toList.map fun v => (j, some v) }, t))) <$>
            (drawn (recover (T := signer ρ W) p (s.seed j) j r).run).via Φ.text := by
        simp only [joint, twice, reach, hp.trans e, hg, hj, hC, if_true, if_false, hs, serve_map, serve_here x htr, map_map']
      rw [eL, eR]
      refine avg_same g _ _ _ F F' fun o ho => hF _ _ _ hO ?_
      rcases o with ⟨_ | v, c⟩
      · simp only [Option.toList_none, List.map_nil, List.append_nil]
        exact noteIn hR j c
      · obtain rfl := party p _ ho v rfl
        exact (noteIn hR _ c).addIn v hC
    · have hs : t.seed j = s.seed j := hR.seedOut j hC
      have eR : joint tr x (.inr (.move (.recover j r))) (k, t) =
          (fun o : Option (Group (setting ρ W) × Held (setting ρ W)) => (o.isSome,
            (if o.isSome then { k with procs := k.procs ++ [(j, none)] } else k, { t with processes := t.processes ++ o.toList }))) <$>
            (recover (T := signer ρ W) p (s.seed j) j r).run.via Φ.text := by
        simp only [joint, twice, reach, hp.trans e, hg, hj, hC, if_false, serve_map]
        rw [serve_below]
        simp only [Model.answer, hq.trans e, hC, not_false_eq_true, if_true, hs, Hop.via_bind, map_map', bind_map']
        rfl
      rw [via_drawn] at eR
      rw [eL, eR]
      refine avg_same g _ _ _ F F' fun o ho => hF _ _ _ hO ?_
      rcases o with ⟨_ | v, c⟩
      · simpa using noteOut hR hC c
      · obtain rfl := party p _ ho v rfl
        exact (noteOut hR hC c).addOut v hC

variable {m : ℕ} {v : Group (setting ρ W) × Held (setting ρ W)}
theorem Rel.place (h : Rel (s, B) (k, t)) (e : s.processes[m]? = some v) (hv : v.2.i ∉ W.C) :
    t.processes[there k.procs m]? = some v := by
  have hp : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := h.procs
  have ho : t.processes = s.processes.filter (·.2.i ∉ W.C) := h.procsOut
  rw [hp, there_procs, ho]
  exact Model.Adaptive.Lists.getElem?_filter _ _ _ _ e (by simpa using hv)
theorem Rel.askIn (h : Rel (s, B) (k, t)) (e : s.processes[m]? = some v) (hv : v.2.i ∈ W.C) (c : Store ρ W)
    (l : List (Note (setting ρ W))) :
    Rel ({ s with kept := update s.kept m c, log := l.map (v.1.gid, v.2.i, ·) ++ s.log }, B)
      ({ k with kept := update k.kept m c }, t) := by
  refine { h with keptIn := fun n f => ?_, keptOut := fun n w f hw => ?_, fresh := fun n f => ?_, log := ?_ }
  · show update k.kept m c n = update s.kept m c n
    by_cases hn : n = m
    · subst hn; simp
    · rw [update_of_ne hn, update_of_ne hn]; exact h.keptIn n f
  · show t.kept (there k.procs n) = update s.kept m c n
    have hn : n ≠ m := by
      rintro rfl
      obtain rfl : v = w := Option.some.inj (e.symm.trans f)
      exact hw hv
    rw [update_of_ne hn]; exact h.keptOut n w f hw
  · show update s.kept m c n = _
    have hn : n ≠ m := fun q => absurd (lt_of_get e) (not_lt.2 (q ▸ f))
    rw [update_of_ne hn]; exact h.fresh n f
  · show t.log = (l.map (v.1.gid, v.2.i, ·) ++ s.log).filter _
    rw [List.filter_append, List.filter_eq_nil_iff.2 (by simp [hv]), List.nil_append]
    exact h.log
theorem Rel.askOut (h : Rel (s, B) (k, t)) (e : s.processes[m]? = some v) (hv : v.2.i ∉ W.C) (c : Store ρ W)
    (l : List (Note (setting ρ W))) :
    Rel ({ s with kept := update s.kept m c, log := l.map (v.1.gid, v.2.i, ·) ++ s.log }, B)
      (k, { t with kept := update t.kept (there k.procs m) c, log := l.map (v.1.gid, v.2.i, ·) ++ t.log }) := by
  have hp : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := h.procs
  refine { h with keptIn := fun n f => ?_, keptOut := fun n w f hw => ?_, fresh := fun n f => ?_,
                  freshOut := fun n f => ?_, log := ?_ }
  · show k.kept n = update s.kept m c n
    have hn : n ≠ m := by rintro rfl; exact hv (f v e)
    rw [update_of_ne hn]; exact h.keptIn n f
  · show update t.kept (there k.procs m) c (there k.procs n) = update s.kept m c n
    by_cases hn : n = m
    · subst hn; simp
    · have apart : there k.procs n ≠ there k.procs m := by
        rw [hp, there_procs, there_procs]
        exact fun q => hn (Model.Adaptive.Lists.countP_take_inj _ _ n m w v f (by simpa using hw) e (by simpa using hv) q)
      rw [update_of_ne hn, update_of_ne apart]; exact h.keptOut n w f hw
  · show update s.kept m c n = _
    have hn : n ≠ m := fun q => absurd (lt_of_get e) (not_lt.2 (q ▸ f))
    rw [update_of_ne hn]; exact h.fresh n f
  · show update t.kept (there k.procs m) c n = _
    have hn : n ≠ there k.procs m := fun q => absurd (lt_of_get (h.place e hv)) (not_lt.2 (q ▸ f))
    rw [update_of_ne hn]; exact h.freshOut n f
  · show l.map (v.1.gid, v.2.i, ·) ++ t.log = (l.map (v.1.gid, v.2.i, ·) ++ s.log).filter _
    rw [List.filter_append, List.filter_eq_self.2 (by simp [hv])]
    exact congrArg _ h.log
theorem step_request (htr : ∀ z, (tr z).via Φ.shown = Φ.text z) (g : (z : Φ.Z) → Φ.V z) (m : ℕ) (y : Masked.Req ρ W) :
    StepAt Φ tr x g (.inr (.move (.request m y))) := by
  rintro ⟨s, B⟩ ⟨k, t⟩ F F' hO hR hF h0
  have hB : B.1 ⊆ W.C := not_not.1 hO
  have hg : k.gone = B.1 := hR.gone
  have hp : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := hR.procs
  have keep : ∀ r, F (r, s, B) ≤ F' (r, k, t) := fun r => hF r _ _ hO hR
  rcases e : s.processes[m]? with _ | ⟨G, a⟩
  · have e' : k.procs[m]? = none := by rw [hp, List.getElem?_map, e]; rfl
    have eL : host Φ x (.inr (.move (.request m y))) (s, B) = pure (none, s, B) := by
      simp only [host, answer, e]; rfl
    have eR : joint tr x (.inr (.move (.request m y))) (k, t) = pure (none, k, t) := by
      simp only [joint, twice, reach, e']; rfl
    rw [eL, eR]
    exact avg_keep g (pure none) _ _ (s, B) (k, t) rfl rfl F F' keep
  have e' : k.procs[m]? = some (a.i, if a.i ∈ W.C then some (G, a) else none) := by rw [hp, List.getElem?_map, e]; rfl
  by_cases hj : a.i ∈ B.1
  · rw [if_pos (hB hj)] at e'
    have eL : host Φ x (.inr (.move (.request m y))) (s, B) = pure (none, s, B) := by
      simp only [host, answer, e, hj, not_true_eq_false, if_false]; rfl
    have eR : joint tr x (.inr (.move (.request m y))) (k, t) = pure (none, k, t) := by
      simp only [joint, twice, reach, e', hg, hj, if_true]; rfl
    rw [eL, eR]
    exact avg_keep g (pure none) _ _ (s, B) (k, t) rfl rfl F F' keep
  have eL : host Φ x (.inr (.move (.request m y))) (s, B) =
      (fun r : (Option y.Rep × Store ρ W × List (Note (setting ρ W))) × List Bytes =>
        (r.1.1, ({ s with kept := update s.kept m r.1.2.1, log := r.1.2.2.map (G.gid, a.i, ·) ++ s.log },
          B.note a.i r.2))) <$>
        (drawn ((session G a.toShare y (s.kept m)).via (a.answer (T := signer ρ W)))).via Φ.text := by
    simp only [host, answer, e, hj, not_false_eq_true, if_true, Hop.via_map]
  by_cases hC : a.i ∈ W.C
  · rw [if_pos hC] at e'
    have hk : k.kept m = s.kept m := hR.keptIn m fun w q => by
      obtain rfl : (G, a) = w := Option.some.inj (e.symm.trans q)
      exact hC
    have eR : joint tr x (.inr (.move (.request m y))) (k, t) =
        (fun r : (Option y.Rep × Store ρ W × List (Note (setting ρ W))) × List Bytes =>
          (r.1.1, ({ k.note a.i r.2 with kept := update k.kept m r.1.2.1 }, t))) <$>
          (drawn ((session G a.toShare y (s.kept m)).via (a.answer (T := signer ρ W)))).via Φ.text := by
      simp only [joint, twice, reach, e', hg, hj, if_false, hk, serve_map, serve_here x htr, map_map']
    rw [eL, eR]
    exact avg_same g _ _ _ F F' fun r _ => hF _ _ _ hO ((noteIn hR a.i r.2).askIn e hC r.1.2.1 r.1.2.2)
  · rw [if_neg hC] at e'
    have hk : t.kept (there k.procs m) = s.kept m := hR.keptOut m _ e hC
    have ht : t.processes[there k.procs m]? = some (G, a) := hR.place e hC
    have eR : joint tr x (.inr (.move (.request m y))) (k, t) =
        (fun r : Option y.Rep × Store ρ W × List (Note (setting ρ W)) => (r.1, (k,
          { t with kept := update t.kept (there k.procs m) r.2.1, log := r.2.2.map (G.gid, a.i, ·) ++ t.log }))) <$>
          ((session G a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))).via Φ.text := by
      simp only [joint, twice, reach, e', serve_map]
      rw [serve_below]
      simp only [Model.answer, ht, hk, Hop.via_map, map_map']
    rw [via_drawn] at eR
    rw [eL, eR]
    exact avg_same g _ _ _ F F' fun r _ => hF _ _ _ hO ((noteOut hR hC r.2).askOut e hC r.1.2.1 r.1.2.2)
end Rime.Mldsa87.MaskedForm.Model.Adaptive
