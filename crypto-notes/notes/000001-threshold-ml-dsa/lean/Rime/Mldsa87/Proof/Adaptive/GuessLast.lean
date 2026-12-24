import Rime.Mldsa87.Proof.Adaptive.GuessSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

namespace Last
section
variable {Q Q' Z α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem leaves_via {P : α → Prop} (h : (y : Q) → Prog Q' R' (R y)) {p : Prog Q R α} (hp : Leaves P p) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (hp r)
theorem leaves_support (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
end

theorem joint_ora (o : Φ.O) (u : Kept ρ W × Model.State ρ W) :
    joint tr x (.inl o) u = (fun b => (b, u)) <$> Φ.shown o := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun b => (b, u.1)) <$> call (Sum.inl o)).serve (Model.host x Φ) u.2 = _
  rw [serve_map]
  show _ <$> (_ <$> (((fun b => (b, u.2)) <$> Φ.shown o) >>= fun r => pure (r.1, r.2))) = _
  simp only [map_bind', bind_map', map_map']
  rfl
theorem answer_grows (y : Act ρ W) (s : State ρ W) : Leaves (fun r => s.2.bad ⊆ r.2.2.bad) (answer x y s) := by
  obtain ⟨s, B⟩ := s
  have r : B.bad ⊆ B.bad := Subset.refl _
  rcases y with (p | j | ⟨m, e⟩ | ⟨j, e⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i
  · simp only [answer]
    show B.bad ⊆ (Prod.snd (ite _ _ _) : Side ρ).bad
    split <;> exact r
  · simp only [answer]
    split
    · split
      · exact leaves_map _ fun _ => r
      · exact r
    · exact r
  · simp only [answer]
    split
    · split
      · exact leaves_map _ fun _ => r
      · exact r
    · exact r
  · simp only [answer]
    split
    · split
      · exact leaves_map _ fun _ => r
      · exact r
    · exact r
  · simp only [answer]
    split
    · exact leaves_map _ fun _ => r
    · exact r
  · simp only [answer]
    split
    · split
      · exact leaves_map _ fun _ => r
      · exact r
    · exact r
  · exact subset_insert _ _
theorem fits_sub {k : Counts} {least : Prop} {weak : Bool} {C : Finset (Fin ρ.n)} {s : State ρ W} {gid : Dig} {msg : Bytes}
    (h : Fits k least weak C s gid msg) : s.2.bad ⊆ C := by
  unfold Fits at h
  split at h
  · exact subset_union_left.trans h.1
  · exact h.le
theorem filterMap_numbered {α β γ : Type} (l : List α) (f : α → β) (G : ℕ × β → Option γ) (G' : ℕ × α → Option γ)
    (h : ∀ m a, l[m]? = some a → G (m, f a) = G' (m, a)) :
    ((List.range (l.map f).length).zip (l.map f)).filterMap G = ((List.range l.length).zip l).filterMap G' := by
  rw [List.length_map, List.zip_map_right, List.filterMap_map]
  refine List.filterMap_congr fun y hy => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hy
  have hl : n < l.length := by simpa using hn
  simpa using h n l[n] (List.getElem?_eq_getElem hl)
theorem secret_eq {s : State ρ W} {u : Kept ρ W × Model.State ρ W} (e : Rel s u) {i : Fin ρ.n} (hi : i ∈ W.C) :
    u.1.secret i = secret s.1 (s.2.past i) i := by
  unfold Kept.secret secret
  rw [e.seedIn i hi, e.past i hi, e.runs, e.procs]
  congr 1
  · refine filterMap_numbered _ _ _ _ fun m a _ => ?_
    by_cases c : a.1 = i
    · simp [c, hi]
    · simp [c]
  · refine filterMap_numbered _ _ _ _ fun m a ha => ?_
    by_cases c : a.2.i = i
    · have k := e.keptIn m fun v hv => by
        rw [ha] at hv; obtain rfl := Option.some.inj hv; exact c ▸ hi
      simp [c, hi, k]
    · simp [c]
theorem fixed_bind_le {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V β) {f f' : β → Prog Z V Bool}
    (h : ∀ b, fixed g (f b) true ≤ fixed g (f' b) true) : fixed g (p >>= f) true ≤ fixed g (p >>= f') true := by
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  exact avg_le_avg fun b _ => h b
theorem fixed_pure_le {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {b b' : Bool} (h : b = true → b' = true) :
    fixed g (pure b : Prog Z V Bool) true ≤ fixed g (pure b' : Prog Z V Bool) true := by
  cases b
  · show PMF.pure false true ≤ _
    simp
  · rw [h rfl]
theorem under_sublist {l l' : Log ρ W} (h : l.Sublist l') (gid : Dig) :
    (under (G := setting ρ W) l gid).Sublist (under (G := setting ρ W) l' gid) := (h.filter _).map _
theorem contents_sub {l l' : List (Party (setting ρ W) × Note (setting ρ W))} (h : l.Sublist l') : sessionIds l ⊆ sessionIds l' :=
  fun _ c => List.mem_toFinset.2 ((h.filterMap _).subset (List.mem_toFinset.1 c))
theorem within_static {k : Counts} {least : Prop} {D : Finset (Fin ρ.n)} {s : State ρ W} {u : Kept ρ W × Model.State ρ W}
    (e : Rel s u) (w : Within k least D s.1) (b : ∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.1.runs.countP (·.1 = j) ≤ k.qG) :
    Model.Within k least u.2 := by
  obtain ⟨a, -, c, d⟩ := w
  have r : u.2.runs.Sublist s.1.runs := e.runsOut ▸ List.filter_sublist
  have l : u.2.log.Sublist s.1.log := e.log ▸ List.filter_sublist
  obtain ⟨j, hj, hl, hr⟩ := b
  exact ⟨r.length_le.trans a, ⟨j, hj, hl, (r.countP_le).trans hr⟩, (l.countP_le).trans c, fun gid =>
    ⟨((under_sublist l gid).countP_le).trans (d gid).1, (card_le_card (contents_sub (under_sublist l gid))).trans (d gid).2⟩⟩
theorem static_party {s : State ρ W} {u : Kept ρ W × Model.State ρ W} (e : Rel s u) {gid : Dig} {j : Fin ρ.n}
    {n : Note (setting ρ W)} (h : (j, n) ∈ under (G := setting ρ W) u.2.log gid) : j ∉ W.C := by
  obtain ⟨v, hv, q⟩ := List.mem_map.1 h
  have a := (List.mem_filter.1 hv).1
  rw [e.log] at a
  have b := of_decide_eq_true (List.mem_filter.1 a).2
  have e' : v.2.1 = j := congrArg Prod.fst q
  exact e' ▸ b
theorem wins_static {c : ℕ} {k : Counts} {least : Prop} {weak : Bool} {s : State ρ W} {u : Kept ρ W × Model.State ρ W}
    (e : Rel s u) {gid : Dig} {msg y : Bytes} (h : Wins c k least weak s gid msg y) (f : Fits k least weak W.C s gid msg) :
    (if weak then ∀ j S con, (j, Note.bind S con msg) ∉ under (G := setting ρ W) u.2.log gid
      else ¬ Model.Released (under (G := setting ρ W) u.2.log gid) y) ∧ Model.Within k least u.2 := by
  unfold Wins at h
  unfold Fits at f
  cases weak
  · simp only [Bool.false_eq_true, if_false] at f h ⊢
    obtain ⟨-, a, b⟩ := h
    rw [f] at a b
    refine ⟨?_, within_static e b b.2.1⟩
    rw [e.log]
    exact a
  · simp only [if_true] at f h ⊢
    have l : u.2.log.Sublist s.1.log := e.log ▸ List.filter_sublist
    exact ⟨fun j S con m => static_party e m
      (f.1 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, S, con, (under_sublist l gid).subset m⟩))), within_static e h.2 f.2⟩
end Last
open Rime.Mldsa87.MaskedForm.Model.Adaptive.Last

theorem step_ora (g : (z : Φ.Z) → Φ.V z) (o : Φ.O) : StepAt Φ tr x g (.inl o) := by
  intro s u F F' b e hF _
  rw [joint_ora]
  exact avg_same g (Φ.shown o) (·, s) (·, u) F F' fun r _ => hF r s u b e

theorem step_corrupt (g : (z : Φ.Z) → Φ.V z) (i : Fin ρ.n) : StepAt Φ tr x g (.inr (.corrupt i)) := by
  intro ⟨s, B⟩ ⟨k, t⟩ F F' b e hF zero
  have gone : k.gone = B.bad := e.gone
  have sub : B.bad ⊆ W.C := not_not.1 b
  show avg (PMF.pure (secret s (B.past i) i, (s, ({ B with bad := insert i B.bad } : Side ρ)))) F ≤
    avg (PMF.pure (k.secret i, (({ k with gone := insert i k.gone } : Kept ρ W), t))) F'
  rw [avg_pure, avg_pure]
  by_cases hi : i ∈ W.C
  · have q : k.secret i = secret s (B.past i) i := secret_eq e hi
    rw [q]
    exact hF _ _ _ (not_not.2 (insert_subset hi sub)) { e with gone := congrArg (insert i) gone }
  · rw [zero _ _ fun h => hi (h (mem_insert_self i _))]
    exact zero_le
theorem stays : Stays Φ x := by
  intro g y s h
  rcases y with o | y
  · exact leaves_support g (P := fun r : _ × State ρ W => Out r.2) (leaves_map _ fun _ => h)
  · exact fun r hr c => h ((leaves_support g (leaves_via Φ.text (answer_grows x y s)) r hr).trans c)
theorem lost (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : Lost Φ c k least weak := by
  intro g f s h
  have l : Leaves (· = false) (fitted c k least weak W.C f s) := by
    unfold fitted judge
    cases s.1.description with
    | none => rfl
    | some p =>
      refine leaves_bind (leaves_true _) fun o _ => ?_
      cases o with
      | none => rfl
      | some G => exact leaves_bind (leaves_true _) fun a _ =>
          @decide_eq_false _ (_) fun ⟨_, _, _, _, q⟩ => h (fits_sub q)
  by_contra n
  exact nomatch leaves_support g (leaves_via Φ.text l) true ((PMF.mem_support_iff _ _).2 n)
theorem last_at (g : (z : Φ.Z) → Φ.V z) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : LastAt Φ g c k least weak := by
  intro f s u _ e
  unfold final' Model.final fitted judge
  rw [e.paramsOut]
  cases s.1.description with
  | none => exact fixed_pure_le g nofun
  | some p =>
    simp only [Option.elim_some, Hop.via_bind]
    refine fixed_bind_le g _ fun o => ?_
    cases o with
    | none => exact fixed_pure_le g nofun
    | some G =>
      simp only [Option.elim_some, Hop.via_bind]
      refine fixed_bind_le g _ fun a => fixed_pure_le g fun h => ?_
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨q, y, hy, w, fit⟩ := h
      have v := wins_static e w fit
      exact ⟨q, ⟨y, hy, v.1⟩, v.2, Nat.zero_le _⟩
end Rime.Mldsa87.MaskedForm.Model.Adaptive
