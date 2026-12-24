import Frm.LssTagDef
namespace Frm.Tag
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Z I M Ky T H B A C N D α σ τ Q X Q₂ X₂ : Type} [CommRing K] [Mod K T]

def Comm (pre : σ → Dist σ) (st : Step σ Q X) : Prop :=
  ∀ s q G, (pre s).E (fun s' => (st s' q).E G) = (st s q).E fun r => (pre r.2).E fun s' => G (r.1, s')
def preR (pre : σ → Dist σ) (s : τ × σ) : Dist (τ × σ) := (pre s.2).map (s.1, ·)
section comm
variable {pre : σ → Dist σ} {st : Step σ Q X}
theorem Comm.run (h : Comm pre st) (P : Prog Q X α) : ∀ s G,
    (pre s).E (fun s' => (P.run st s').E G) = (P.run st s).E fun r => (pre r.2).E fun s' => G (r.1, s') := by
  induction P with
  | ret x => intro s G; simp only [E_ret]
  | ask q k ih => intro s G; simp only [E_ask]; rw [h]; exact E_congr _ fun r => ih _ _ _
  | coin e k ih => intro s G; simp only [E_coin]; rw [E_comm]; exact E_congr _ fun b => ih _ _ _
theorem Comm.both (h : Comm pre st) (a : Step τ Q₂ X₂) : Comm (preR pre) (both a st) := fun s q G => by
  cases q with
  | inl q => simp only [preR, Lss.both, E_map]; exact E_comm _ _ _
  | inr q => simp only [preR, Lss.both, E_map]; exact h _ _ _
theorem Comm.wrap (h : Comm pre st) (impl : τ → Q₂ → Prog Q X (X₂ × τ)) : Comm (preR pre) (wrap impl st) := fun s q G => by
  simp only [preR, Prog.wrap, E_map]; exact h.run _ _ _
theorem Comm.onAdv (h : Comm pre st) {ad : Step σ A C} (h' : Comm pre ad) (net : τ → N → Prog Q X (D × τ)) :
    Comm (preR pre) (onAdv net st ad) := fun s q G => by
  cases q with
  | inl q => simp only [Lss.onAdv, E_map]; exact h.wrap net s q _
  | inr q => simp only [preR, Lss.onAdv, E_map]; exact h' _ _ _
theorem Comm.two (h : Comm pre st) {ad : Step σ A C} (h' : Comm pre ad) : Comm pre (two st ad) := fun s q G => by
  cases q with
  | inl q => simp only [Lss.two, E_map]; exact h _ _ _
  | inr q => simp only [Lss.two, E_map]; exact h' _ _ _
end comm

variable {c : Code Z I M Ky T} {cor : Pt → Bool} {d : Dist T}
theorem draw_read (b : Tab Pt I T) (p p' : Ix Pt I) (F : T → Tab Pt I T → Rat) :
    (draw d b p').E (fun b1 => (draw d b1 p).E fun b2 => F (Tab.at K b2 p) b2) =
      (draw d b p).E fun b1 => (draw d b1 p').E fun b2 => F (Tab.at K b1 p) b2 := by
  rw [draw_swap]
  refine E_congr_supp fun b1 h1 => E_congr_supp fun b2 h2 => ?_
  unfold Tab.at
  rw [(draw_supp h2).1 p ((draw_supp h1).2.1 p (List.mem_singleton.2 rfl))]
noncomputable def preM (d : Dist T) (p : Ix Pt I) (s : MS Pt Z I Ky T) : Dist (MS Pt Z I Ky T) :=
  (draw d s.2.1 p).map fun b => (s.1, b, s.2.2)
theorem comm_mH (p : Ix Pt I) : Comm (preM d p) (mH K c d) := fun s q G => by
  cases q with
  | send i x => simp only [preM, mH, E_map, E_pure]
  | verify k j x n t =>
    simp only [preM, mH, E_map]
    exact draw_read s.2.1 _ p fun y b => G (decide (t = c.mac (s.1 j k) (c.ms x) + y), s.1, b, s.2.2)
theorem comm_mA (p : Ix Pt I) : Comm (preM d p) (mA K c cor d) := fun s q G => by
  cases q with
  | log => simp only [preM, mA, E_map, E_pure]
  | tag j k n =>
    simp only [preM, mA, E_map]
    cases nth s.2.2 j n with
    | none => simp only [E_pure]
    | some x => simp only [E_map]; exact draw_read s.2.1 _ p fun y b => G (.tag (some (c.mac (s.1 j k) (c.ms x) + y)), s.1, b, s.2.2)
  | key q =>
    simp only [preM, mA, E_map]
    split
    · simp only [E_map]; exact draw_read s.2.1 _ p fun y b => G (.key (some (s.1 q.1 q.2.1, y)), s.1, b, s.2.2)
    · simp only [E_pure]

theorem nth_lt {l : List (Pt × Z)} {i n x} (h : nth l i n = some x) : n < cnt l i ∧ (i, x) ∈ l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    unfold nth at h; unfold cnt
    split at h
    · rename_i y; cases h; obtain ⟨rfl, rfl⟩ := y; exact ⟨by simp, List.mem_cons_self ..⟩
    · exact ⟨by have := (ih h).1; split <;> omega, List.mem_cons_of_mem _ (ih h).2⟩
def Keeps (l l' : List (Pt × Z)) : Prop := (∀ j n x, nth l j n = some x → nth l' j n = some x) ∧ l ⊆ l'
theorem Keeps.cons (l : List (Pt × Z)) (e) : Keeps l (e :: l) :=
  ⟨fun j n x h => by rw [nth, if_neg fun y => by have := (nth_lt h).1; omega]; exact h, List.subset_cons_self _ _⟩
theorem Keeps.trans {l l' l'' : List (Pt × Z)} (h : Keeps l l') (h' : Keeps l' l'') : Keeps l l'' :=
  ⟨fun _ _ _ x => h'.1 _ _ _ (h.1 _ _ _ x), fun _ x => h'.2 (h.2 x)⟩
theorem pass_run (st : Step σ H B) (a : Keys Pt Ky) (b : Tab Pt I T) {ok : H ⊕ TgH Pt Z → Prop} {l₀ : List (Pt × Z)}
    (hok : ∀ j x, ok (.inr (.check j x)) → cor j = true ∨ (j, x) ∈ l₀) (P : Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) α) (hP : Asks ok P) :
    ∀ (y : σ) (l : List (Pt × Z)), l₀ ⊆ l → ∀ G, ((pass P).run (both st (mH K c d)) (y, (a, b, l))).E G =
      (P.run (both st (tgH cor)) (y, l)).E fun r => G (r.1, (r.2.1, (a, b, r.2.2))) := by
  induction P with
  | ret x => intro y l _ G; simp only [pass, E_ret]
  | coin e k ih => intro y l s G; simp only [pass, E_coin]; exact E_congr _ fun x => ih x (hP x) y l s G
  | ask q k ih =>
    intro y l s G
    rcases q with q | (⟨i, x⟩ | ⟨j, x⟩)
    · simp only [pass, E_ask, both, E_map]; exact E_congr _ fun r => ih _ (hP.2 _) _ l s G
    · simp only [pass, E_ask, both, E_map, mH, tgH_send, E_pure]; exact ih _ (hP.2 _) _ _ (fun _ m => List.mem_cons_of_mem _ (s m)) G
    · have : cor j = true ∨ (j, x) ∈ l := (hok j x hP.1).imp id fun m => s m
      simp only [pass, E_ask, both, E_map, tgH_check, E_pure, this, decide_true]; exact ih _ (hP.2 _) _ l s G
theorem keeps_run (st : Step σ H B) (P : Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) α) : ∀ (y : σ) (l : List (Pt × Z)) (G G' : _ → Rat),
    (∀ r : α × σ × List (Pt × Z), Keeps l r.2.2 → G r ≤ G' r) →
      (P.run (both st (tgH cor)) (y, l)).E G ≤ (P.run (both st (tgH cor)) (y, l)).E G' := by
  induction P with
  | ret x => intro y l G G' h; simp only [E_ret]; exact h _ ⟨fun _ _ _ x => x, fun _ x => x⟩
  | coin e k ih => intro y l G G' h; simp only [E_coin]; exact E_mono _ fun x => ih x y l G G' h
  | ask q k ih =>
    intro y l G G' h
    rcases q with q | (⟨i, x⟩ | ⟨j, x⟩)
    · simp only [E_ask, both, E_map]; exact E_mono _ fun r => ih _ _ l G G' h
    · simp only [E_ask, both, E_map, tgH_send, E_pure]; exact ih _ _ _ G G' fun r k => h r ((Keeps.cons l _).trans k)
    · simp only [E_ask, both, E_map, tgH_check, E_pure]; exact ih _ _ l G G' h

/-- The table of values that gives the shown tags under the keys ω. -/
noncomputable def lift (K : Type) [CommRing K] [Mod K T] (c : Code Z I M Ky T) (cor : Pt → Bool) (ω : Keys Pt Ky) (l : List (Pt × Z))
    (v : Tab Pt I T) : Tab Pt I T := fun p => if cor p.1 = true ∨ cor p.2.1 = true then v p else
  (v p).bind fun t => (nth l p.1 p.2.2.2).map fun x => t + neg K (c.mac (ω p.1 p.2.1) (c.ms x))
def Shown (c : Code Z I M Ky T) (cor : Pt → Bool) (l : List (Pt × Z)) (v : Tab Pt I T) : Prop :=
  ∀ p, ¬ (cor p.1 = true ∨ cor p.2.1 = true) → v p ≠ none → ∃ x, nth l p.1 p.2.2.2 = some x ∧ c.ix x = p.2.2.1
variable {l l' : List (Pt × Z)} {v : Tab Pt I T} {ω : Keys Pt Ky}
theorem Shown.keeps (h : Shown c cor l v) (k : Keeps l l') : Shown c cor l' v ∧ ∀ ω, lift K c cor ω l' v = lift K c cor ω l v := by
  refine ⟨fun p a b => let ⟨x, e, f⟩ := h p a b; ⟨x, k.1 _ _ _ e, f⟩, fun ω => funext fun p => ?_⟩
  unfold lift; split
  · rfl
  · rename_i a
    cases e : v p with
    | none => rfl
    | some t => obtain ⟨x, e', -⟩ := h p a (by rw [e]; nofun); rw [e', k.1 _ _ _ e']
theorem lift_put_cor {p : Ix Pt I} (hp : cor p.1 = true ∨ cor p.2.1 = true) (y : T) :
    put (lift K c cor ω l v) p (some y) = lift K c cor ω l (put v p (some y)) := funext fun q => by
  by_cases e : q = p
  · subst e; simp only [lift, hp, if_true, put_self]
  · simp only [lift, put_ne _ _ e]
theorem Shown.put_cor (h : Shown c cor l v) {p : Ix Pt I} (hp : cor p.1 = true ∨ cor p.2.1 = true) (y : T) :
    Shown c cor l (put v p (some y)) := fun q a b => h q a (by rwa [put_ne _ _ fun e : q = p => a (e ▸ hp)] at b)
theorem draw_cor (h : Shown c cor l v) {p : Ix Pt I} (hp : cor p.1 = true ∨ cor p.2.1 = true) (F : T → Tab Pt I T → Rat) :
    (draw d (lift K c cor ω l v) p).E (fun b => F (Tab.at K b p) b) =
      (draw d v p).E (fun v' => F (Tab.at K v' p) (lift K c cor ω l v')) ∧ ∀ v', (draw d v p).Supp v' → Shown c cor l v' := by
  have e : lift K c cor ω l v p = v p := if_pos hp
  refine ⟨?_, fun v' s => ?_⟩
  · by_cases x : v p = none
    · rw [E_draw_none (e.trans x), E_draw_none x]
      exact E_congr _ fun y => by simp only [Tab.at, put_self, lift_put_cor hp]
    · rw [E_draw_some (e ▸ x), E_draw_some x]; simp only [Tab.at, e]
  · unfold draw at s; split at s
    · obtain ⟨y, -, rfl⟩ := supp_map s; exact h.put_cor hp y
    · rw [supp_pure s]; exact h
theorem neg_add_cancel' (m t : T) : m + (t + neg K m) = t := by
  rw [Mod.add_comm (K := K) t, ← Mod.add_assoc (K := K), neg, add_neg, Mod.zero_add (K := K)]
theorem draw_hon (hd : Flat K d) (h : Shown c cor l v) {j k n x} (hp : ¬ (cor j = true ∨ cor k = true)) (hx : nth l j n = some x)
    (F : T → Tab Pt I T → Rat) :
    (draw d (lift K c cor ω l v) (j, k, c.ix x, n)).E (fun b => F (c.mac (ω j k) (c.ms x) + Tab.at K b (j, k, c.ix x, n)) b) =
      (draw d v (j, k, c.ix x, n)).E (fun v' => F (Tab.at K v' (j, k, c.ix x, n)) (lift K c cor ω l v')) ∧
    ∀ v', (draw d v (j, k, c.ix x, n)).Supp v' → Shown c cor l v' := by
  have e : ∀ v : Tab Pt I T, lift K c cor ω l v (j, k, c.ix x, n) =
      (v (j, k, c.ix x, n)).map fun t => t + neg K (c.mac (ω j k) (c.ms x)) := fun v => by
    simp only [lift, hp, if_false, hx]; cases v (j, k, c.ix x, n) <;> rfl
  refine ⟨?_, fun v' s => ?_⟩
  · cases y : v (j, k, c.ix x, n) with
    | none =>
      rw [E_draw_none (by rw [e, y]; rfl), E_draw_none y, ← hd.shift (neg K (c.mac (ω j k) (c.ms x)))]
      refine E_congr _ fun t => ?_
      have : put (lift K c cor ω l v) (j, k, c.ix x, n) (some (neg K (c.mac (ω j k) (c.ms x)) + t)) =
          lift K c cor ω l (put v (j, k, c.ix x, n) (some t)) := funext fun q => by
        by_cases z : q = (j, k, c.ix x, n)
        · rw [z, put_self, e, put_self, Mod.add_comm (K := K)]; rfl
        · simp only [lift, put_ne _ _ z]
      rw [← this]; simp only [Tab.at, put_self, Option.getD_some]
      rw [Mod.add_comm (K := K) _ t, neg_add_cancel']
    | some t =>
      rw [E_draw_some (by rw [e, y]; nofun), E_draw_some (by rw [y]; nofun)]
      simp only [Tab.at, e, y, Option.map_some, Option.getD_some, neg_add_cancel']
  · unfold draw at s; split at s
    · obtain ⟨y, -, rfl⟩ := supp_map s
      intro q a b
      by_cases z : q = (j, k, c.ix x, n)
      · subst z; exact ⟨x, hx, rfl⟩
      · exact h q a (by rwa [put_ne _ _ z] at b)
    · rw [supp_pure s]; exact h

end Frm.Tag
