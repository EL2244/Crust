import Bridge.Game
import Bridge.Proof.Dom
/-! One step on the world of a party and on the whole world. -/
namespace Bridge
open Threshold Threshold.Moulin Skel Function
variable {σ : Type} {μ : Machine XQ σ} {W : Moulin.Num → Com} {Q A α β γ : Type}

theorem par_map {T : Prog Q A α} (h : Whole T) {R : β → γ → Prop} {f : α → β} {g : α → γ} (k : ∀ a, R (f a) (g a)) :
    Par R (T.map f) (T.map g) := by
  induction T with
  | ret a => exact .ret (k a)
  | ask x _ ih => exact .ask fun y => ih y (h y)
  | coin d _ ih => exact .coin h.1 fun b => ih b (h.2 b)
theorem whole_par {T : Prog Q A α} (h : Whole T) : Par Eq T T := by
  induction T with
  | ret a => exact .ret rfl
  | ask x _ ih => exact .ask fun y => ih y (h y)
  | coin d _ ih => exact .coin h.1 fun b => ih b (h.2 b)
theorem mass_iid {d : Skel.Dist α} (h : d.mass = 1) : ∀ n, (iid d n).mass = 1
  | 0 => by simp [iid, Skel.Dist.mass]
  | n + 1 => by
    have := mass_iid h n
    simp only [iid, Skel.Dist.mass, Skel.Dist.E_bind, Skel.Dist.E_map] at *
    rw [this]; exact h
theorem mass_make : (iid (Skel.Dist.unif (MM.univ E2E.Y)) 2).mass = 1 := mass_iid (by
  have : 0 < (MM.univ E2E.Y).length := List.length_pos_of_mem (MM.mem_univ default)
  rw [Skel.Dist.mass, Skel.Dist.E_unif, lsum_const, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast this.ne')) 2

theorem stored_see (l : List (Ev σ)) : stored (l.map (see μ)) = (stored l).map μ.view := by
  rw [stored, stored, ← List.getLast?_map, List.filterMap_map, List.map_filterMap]
  congr 2; funext e; cases e <;> rfl
theorem replies_see (l : List (Ev σ)) : ((replies (l.map (see μ))).headD ([], [])).1 = ((replies l).headD ([], [])).1 := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> first | exact ih | rfl
theorem upd_eq {ι : Type} [DecidableEq ι] (g : ι → α) (i : ι) (a : α) : E2E.upd g i a = update g i a := by
  funext j; by_cases h : j = i <;> simp [E2E.upd, MM.upd, h]

/-- The move belongs to party i. -/
def Own (i : Id) : Cmd XQ → Prop | .call .. => True | .start p .. => p = i | c => Free i c
def isCall : Cmd XQ → Prop | .call .. => True | _ => False
/-- The world u of party i beside the whole world w, before the move c on the process g. -/
structure Near (W : Moulin.Num → Com) (i : Id) (c : Cmd XQ) (g : ℕ) (u w : World σ) : Prop where
  ek : u.ek = w.ek
  secret : u.secret i = w.secret i
  input : ∀ e d inp, u.input (plain W) i e d inp = w.input W i e d inp
  called : isCall c → u.procs = w.procs[g]?.toList ∧ ∀ P ∈ w.procs[g]?, P.who = i
  other : ¬ isCall c → u.procs = []
  begun : u.begun = []
def Procs (μ : Machine XQ σ) (i : Id) (g : ℕ) (w : World σ) (l : List (Ev σ)) (u' w' : World σ) : Cmd XQ → Prop
  | .make _ => w'.ek = update w.ek i (some ((replies (l.map (see μ))).headD ([], [])).1) ∧ u'.procs = [] ∧ w'.procs = w.procs
  | .start _ e _ a b _ co => w'.ek = w.ek ∧ ∃ P, u'.procs = [P] ∧ w'.procs = w.procs ++ [P] ∧ P.who = i ∧ P.task.e = e ∧
      P.task.coins = co.nat ∧ P.said = [] ∧ P.store = (stored l).getD (μ.blank a b)
  | .call .. => w'.ek = w.ek ∧ ∃ P P', w.procs[g]? = some P ∧ u'.procs = [P'] ∧ w'.procs = w.procs.set g P' ∧ P'.who = P.who ∧
      P'.task = P.task ∧ (P.said <+: P.calls → P'.said <+: P'.calls) ∧ P'.store = (stored l).getD P.store
  | _ => w'.ek = w.ek ∧ u'.procs = [] ∧ w'.procs = w.procs
structure Did (μ : Machine XQ σ) (i : Id) (c : Cmd XQ) (g : ℕ) (u w : World σ) (l : List (Ev σ)) (u' w' : World σ) : Prop where
  files : ∃ n : List (Bytes × Bytes), u'.files = n.map (i, ·) ++ u.files ∧ w'.files = n.map (i, ·) ++ w.files
  begun : w'.begun = u'.begun ++ w.begun
  only : ∀ y ∈ u'.begun, y.1 = i ∧ (i.2 ∈ y.2.1 → ∃ h a b, c = .call h .begin a b ∧ y.2.2.2 = b.nat)
  ek : u'.ek = w'.ek
  secret : u'.secret i = w'.secret i
  others : ∀ j ≠ i, w'.secret j = w.secret j
  procs : Procs μ i g w l u' w' c
def Effect (μ : Machine XQ σ) (i : Id) (c : Cmd XQ) (g : ℕ) (u w : World σ) (r r' : Ans × World σ) : Prop :=
  ∃ l : List (Ev σ), r.1 = .seen (l.map (see μ)) ∧ r'.1 = r.1 ∧
    (r'.2.flag = true ∨ l = [] ∧ r.2 = u ∧ r'.2 = w ∨ l ≠ [] ∧ Did μ i c g u w l r.2 r'.2)

variable {i : Id} {c : Cmd XQ} {g : ℕ} {u w : World σ}
theorem idle : Par (Q := XQ) (A := E2E.Y) (Effect μ i c g u w) (.ret (.seen [], u)) (.ret (.seen [], w)) :=
  .ret ⟨[], rfl, rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
theorem effect_of {l : List (Ev σ)} {u' w' : World σ} (f : l = [] → w'.flag = true)
    (h : Did μ i c g u w l u' w') : Effect μ i c g u w (.seen (l.map (see μ)), u') (.seen (l.map (see μ)), w') := by
  refine ⟨l, rfl, rfl, ?_⟩
  by_cases e : l = []
  exacts [.inl (f e), .inr (.inr ⟨e, h⟩)]
theorem files_eq (f : Bytes × Bytes → Bytes) (l : List (Bytes × Bytes)) :
    l.map (fun o => (i, f o, o.2)) = (l.map fun o => (f o, o.2)).map (i, ·) := by rw [List.map_map]; rfl

theorem effect (hμ : ∀ e s x, Whole (μ.exec e s x)) (bad : i.2 ∉ (W i.1).bad) (own : Own i c) (h : Near W i c g u w) :
    Par (Effect μ i c g u w) (step μ (plain W) u (aimed 0 c)) (step μ W w (aimed g c)) := by
  have hon : Honest (plain W) i ↔ Honest W i := by simp [Honest, plain, bad]
  cases c
  case xof => exact own.elim
  case claim => exact own.elim
  case copy => exact own.elim
  case make p =>
    obtain rfl : p = i := own
    simp only [aimed, step]
    by_cases k : Honest W p ∧ w.ek p = none
    · rw [if_pos k, if_pos (by rwa [hon, h.ek])]
      refine .coin mass_make fun ys => par_map (hμ ..) fun l => effect_of (by rintro rfl; simp [orderly]) ?_
      refine ⟨⟨[], rfl, rfl⟩, by simp [h.begun], by simp [h.begun], by simp only [h.ek], by simp [upd_eq], fun j hj => by simp [upd_eq, hj], ?_⟩
      exact ⟨by simp only [upd_eq, replies_see], h.other id, rfl⟩
    · rw [if_neg k, if_neg (by rwa [hon, h.ek])]; exact idle
  case start p e d a b inp co =>
    obtain rfl : p = i := own
    simp only [aimed, step, h.ek, h.input, h.secret]
    split
    · by_cases k : Honest W p
      · rw [if_pos k, if_pos (hon.2 k), World.run, World.run]
        refine par_map (hμ ..) fun l => effect_of (by rintro rfl; simp [orderly]) ?_
        refine ⟨⟨_, by dsimp only; rw [files_eq], by dsimp only; rw [files_eq]⟩, ?_, ?_, h.ek, h.secret, fun _ _ => rfl, ?_⟩
        · dsimp only; split <;> simp [h.begun]
        · dsimp only; split
          · rename_i k; obtain ⟨k1, k2, -⟩ := k; simp [k2] at k1
          · simp [h.begun]
        · exact ⟨rfl, _, by dsimp only; rw [h.other id]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [if_neg k, if_neg (mt hon.1 k)]; exact idle
    · exact idle
  case call n e inp msg =>
    obtain ⟨p1, p2⟩ := h.called trivial
    simp only [aimed, step, p1]
    cases hP : w.procs[g]? with
    | none => exact idle
    | some P =>
      obtain rfl := p2 P hP
      simp only [Option.toList, List.getElem?_cons_zero]
      split
      · rw [World.run, World.run]
        refine par_map (hμ ..) fun l => effect_of (by rintro rfl; simp [orderly]) ?_
        refine ⟨⟨_, by dsimp only; rw [files_eq], by dsimp only; rw [files_eq]⟩, ?_, ?_, h.ek, h.secret, fun _ _ => rfl, ?_⟩
        · dsimp only; split <;> simp [h.begun]
        · dsimp only; split
          · rename_i k
            simp only [h.begun, List.mem_singleton, forall_eq, true_and]
            intro mem
            refine ⟨n, inp, msg, ?_, rfl⟩
            first | rw [k.1] | (rcases k.1 with k | k; rw [k]; exact absurd mem k.2)
          · simp [h.begun]
        refine ⟨rfl, P, _, hP, rfl, rfl, ?_, ?_, ?_, ?_⟩
        all_goals try dsimp only
        all_goals repeat' split
        all_goals first | rfl | exact id | exact fun _ => List.prefix_refl _ | exact fun k => k.trans (List.prefix_append ..)
      · exact idle
  all_goals
    rename_i p inp
    obtain rfl : p = i := own
    simp only [aimed, step, h.input]
    split
    · refine par_map (hμ ..) fun l => effect_of (by rintro rfl; simp [orderly]) ?_
      exact ⟨⟨[], rfl, rfl⟩, by simp [h.begun], by simp [h.begun], h.ek, h.secret, fun _ _ => rfl, ⟨rfl, h.other id, rfl⟩⟩
    · exact idle

/-- A step keeps the flag. -/
theorem flagged (hμ : ∀ e s x, Whole (μ.exec e s x)) (f : w.flag = true) (c : Cmd XQ) :
    Par (fun r _ => r.2.flag = true) (step μ W w c) (step μ W w c) := by
  cases c <;> simp only [step, World.run]
  case xof => exact .ask fun _ => .ret f
  case claim => exact .ret (by split <;> exact f)
  case copy => exact .ret f
  case make => split; exacts [.coin mass_make fun _ => par_map (hμ ..) fun _ => by simp [f], .ret f]
  all_goals repeat' split
  all_goals first | exact .ret f | exact par_map (hμ ..) fun _ => by simp [f]

end Bridge
