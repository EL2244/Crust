import Model.AK.CcaDef
import Model.SK.Plant
import Model.SB.DHist
/-! The game for one ciphertext, and the union over all. -/
namespace E2E.AK.Cca
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1}

def isWon : OA K → Bool | .won => true | _ => false
/-- D up to the first answer won. -/
def cut : Prog (OQ K) (OA K) Unit → Prog (OQ K) (OA K) Bool
  | .ret _ => .ret false
  | .coin d f => .coin d fun b => cut (f b)
  | .ask q f => .ask q fun a => if isWon a then .ret true else cut (f a)
structure HS (K : Kem1) where
  k : KS K
  shut : List (Made K)
  corrupted : List Party
  tests : List (K.CT × Bytes)
  tgt : Option (Made K)
noncomputable def encH (t : Nat) (s : HS K) (p : Party) (y : KS K) (x : K.EK × K.DK) (m : Ky) : OA K × HS K :=
  let e : Made K := ⟨p, (K.encI x.1 m).1, m, (K.encI x.1 m).2⟩
  (if (y.2 = some p ∧ y.1.cnt p = t) ∧ (K.dec x.2 e.ct ≠ e.k ∨ (p ∉ s.corrupted ∧ (e.ct, bytesOf e.k) ∈ s.tests)) then .won
    else .ct x.1 e.ct (if p ∈ s.corrupted then some e else none),
   { s with k := (bump y.1 p, y.2), shut := if p ∈ s.corrupted then s.shut else e :: s.shut
            tgt := if y.2 = some p ∧ y.1.cnt p = t then (if p ∈ s.corrupted then none else some e) else s.tgt })
def who : OQ K → Option Party | .ek p | .enc p | .dec p _ | .corruption p _ => some p | .test .. => none
/-- The step once the key is there. -/
noncomputable def after (d : Dist Ky) (bad : Option K.CT) (cm t : Nat) (s : HS K) (y : KS K) (x : K.EK × K.DK) : OQ K → Dist (OA K × HS K)
  | .enc p => if cm ≤ y.1.cnt p then .zero else (if y.2 = some p ∧ y.1.cnt p = t then d else unifT Ky).map (encH t s p y x)
  | .dec p c => if y.2 = some p ∧ y.1.cnt p ≤ t ∧ bad = some c then .zero
      else .pure (if ∃ e ∈ s.shut, e.p = p ∧ e.ct = c then .ok else .key (K.dec x.2 c), { s with k := y })
  | .corruption p cs => let z := s.shut.partition fun e => e.p = p ∨ e.ct ∈ cs
      .pure (.opened x.1 x.2 z.1, { s with k := y, shut := z.2, corrupted := p :: s.corrupted, tgt := s.tgt.filter fun e => ¬ (e.p = p ∨ e.ct ∈ cs) })
  | _ => .pure (.ek x.1, { s with k := y })
noncomputable def one (g : Dist (K.EK × K.DK)) (d : Dist Ky) (bad : Option K.CT) (nk cm u t : Nat) : Step (HS K) (OQ K) (OA K) := fun s q =>
  match q with
  | .test c v => .pure (if ∃ e, s.tgt = some e ∧ bytesOf e.k = v then .won else .ok, { s with tests := (c, v) :: s.tests })
  | q => (keyAt g nk u s.k ((who q).getD (0, 0))).bind fun r => after d bad cm t s r.1 r.2 q
theorem one_key {g d bad nk cm u t} {s : HS K} {q p} (h : who q = some p) (G) :
    (one g d bad nk cm u t s q).E G = (keyAt g nk u s.k p).E fun r => (after d bad cm t s r.1 r.2 q).E G := by
  cases q <;> cases h <;> exact E_bind ..
noncomputable def W {σ : Type} (st : Step σ (OQ K) (OA K)) (D : Prog (OQ K) (OA K) Unit) (s : σ) : Rat := ((cut D).run st s).E fun z => ind z.1
noncomputable def nx {σ : Type} (st : Step σ (OQ K) (OA K)) (f : OA K → Prog (OQ K) (OA K) Unit) (r : OA K × σ) : Rat :=
  if isWon r.1 then 1 else W st (f r.1) r.2
section
variable {σ : Type} (st : Step σ (OQ K) (OA K))
theorem W_nn (D s) : 0 ≤ W st D s := E_nonneg _ fun _ => ind_nonneg _
theorem W_le (D s) : W st D s ≤ 1 := E_le_const _ (by decide) fun _ _ => ind_le_one _
theorem nx_nn (f r) : 0 ≤ nx st f r := by unfold nx; split; decide; exact W_nn ..
theorem nx_le (f r) : nx st f r ≤ 1 := by unfold nx; split; decide; exact W_le ..
theorem W_ret (s) : W st (.ret ()) s = 0 := by simp [W, cut, Prog.run]
theorem W_coin {β : Type} (d : Dist β) (f s) : W st (.coin d f) s = d.E fun b => W st (f b) s := by simp only [W, cut, Prog.run, E_bind]
theorem W_ask (q f s) : W st (.ask q f) s = (st s q).E (nx st f) := by
  simp only [W, cut, Prog.run, E_bind]
  exact E_congr _ fun r => by unfold nx; split <;> simp [Prog.run, W]
end
variable {nk cm : Nat}
noncomputable def ko (K : Kem1) (nk cm : Nat) : Step (OSt K) (OQ K) (OA K) := (kemO K nk cm).step
theorem E_key {α : Type} (s : RO.KSt K.toKem) (p) (f : RO.KSt K.toKem → K.EK × K.DK → Dist α) (G : α → Rat) : (withKey K.toKem nk s p f).E G =
    match s.keys p with | some x => (f s x).E G | none => if nk ≤ s.nk then 0 else K.gen.E fun x => (f (newKey s p x) x).E G := by
  unfold withKey; split
  · rename_i h; simp only [h]
  · rename_i h; simp only [h]; split <;> simp [newKey]
theorem key_mono {α : Type} (s : RO.KSt K.toKem) (p) (f : RO.KSt K.toKem → K.EK × K.DK → Dist α) {G G' : α → Rat}
    (h : ∀ y x, (f y x).E G ≤ (f y x).E G') : (withKey K.toKem nk s p f).E G ≤ (withKey K.toKem nk s p f).E G' := by
  rw [E_key, E_key]; split
  · exact h ..
  · split
    · exact Rat.le_refl
    · exact E_mono _ fun _ => h ..
theorem first_won (D : Prog (OQ K) (OA K) Unit) : ∀ s : OSt K, s.won = false → ((D.run (ko K nk cm) s).E fun r => ind r.2.won) ≤ W (ko K nk cm) D s := by
  induction D with
  | ret x => intro s h; rw [W_ret]; simp [Prog.run, h]
  | coin d f ih => intro s h; rw [W_coin]; simp only [Prog.run, E_bind]; exact E_mono _ fun b => ih b s h
  | ask q f ih =>
    intro s h
    rw [W_ask]; simp only [Prog.run, E_bind]
    have a : ∀ r : OA K × OSt K, isWon r.1 = true ∨ r.2.won = false → (((f r.1).run (ko K nk cm) r.2).E fun r => ind r.2.won) ≤ nx (ko K nk cm) f r :=
      fun r y => by
        unfold nx; split
        · exact E_le_const _ (by decide) fun _ _ => ind_le_one _
        · exact ih _ _ (y.resolve_left ‹_›)
    suffices ∀ G G' : OA K × OSt K → Rat, (∀ r, isWon r.1 = true ∨ r.2.won = false → G r ≤ G' r) →
      (ko K nk cm s q).E G ≤ (ko K nk cm s q).E G' from this _ _ a
    intro G G' a
    cases q <;> dsimp only [ko, kemO]
    case test =>
      rw [E_pure, E_pure]; refine a _ ?_; split
      · exact .inl rfl
      · exact .inr h
    all_goals refine key_mono _ _ _ fun y x => ?_
    · rw [E_pure, E_pure]; exact a _ (.inr h)
    · split
      · simp
      · rw [E_map, E_map]
        refine E_mono _ fun m => a _ ?_
        split
        · exact .inl rfl
        · split <;> exact .inr h
    · rw [E_pure, E_pure]; exact a _ (.inr h)
    · rw [E_pure, E_pure]; exact a _ (.inr h)

def S2 (nk cm : Nat) (f : Nat → Nat → Rat) : Rat := Skel.lsum (List.range nk) fun u => Skel.lsum (List.range cm) (f u)
theorem S2_le {f g : Nat → Nat → Rat} (h : ∀ u t, f u t ≤ g u t) : S2 nk cm f ≤ S2 nk cm g := lsum_le fun u _ => lsum_le fun t _ => h u t
theorem S2_nn {f : Nat → Nat → Rat} (h : ∀ u t, 0 ≤ f u t) : 0 ≤ S2 nk cm f := lsum_nonneg fun u _ => lsum_nonneg fun t _ => h u t
theorem S2_ge {f : Nat → Nat → Rat} (h : ∀ u t, 0 ≤ f u t) {u t} (a : u < nk) (b : t < cm) : f u t ≤ S2 nk cm f :=
  Rat.le_trans (le_lsum_of_mem (fun t _ => h u t) (List.mem_range.2 b))
    (le_lsum_of_mem (f := fun u => Skel.lsum (List.range cm) (f u)) (fun u _ => lsum_nonneg fun t _ => h u t) (List.mem_range.2 a))
theorem S2_E {β : Type} (d : Dist β) (f : Nat → Nat → β → Rat) : S2 nk cm (fun u t => d.E (f u t)) = d.E fun b => S2 nk cm fun u t => f u t b := by
  unfold S2; rw [E_lsum]; exact lsum_congr fun u _ => (E_lsum d _ _).symm
def hs (s : OSt K) (a : Option Party) (b : Option (Made K)) : HS K := ⟨(s.k, a), s.shut, s.corrupted, s.tests, b⟩
def Keys (nk : Nat) (k : RO.KSt K.toKem) (st : Nat → Option Party) : Prop :=
  (∀ p, k.keys p ≠ none → ∃ u, u < nk ∧ st u = some p) ∧ ∀ u, k.nk ≤ u → st u = none
def Tags (nk cm : Nat) (cnt : Party → Nat) (l : List (Made K)) (st : Nat → Option Party) (tg : Nat → Nat → Option (Made K)) : Prop :=
  ∀ e ∈ l, ∃ u t, u < nk ∧ t < cm ∧ tg u t = some e ∧ st u = some e.p ∧ t < cnt e.p
theorem key_union {α : Type} {k : RO.KSt K.toKem} {st} (h : Keys nk k st) (p) (f : RO.KSt K.toKem → K.EK × K.DK → Dist α) (G : α → Rat)
    (Z : Nat → Nat → KS K × (K.EK × K.DK) → Rat) (h0 : ∀ u t r, 0 ≤ Z u t r)
    (hz : ∀ y x st', Keys nk y st' → y.cnt = k.cnt → (∀ u q, st u = some q → st' u = some q) → y.keys p ≠ none →
      (f y x).E G ≤ S2 nk cm fun u t => Z u t ((y, st' u), x)) :
    (withKey K.toKem nk k p f).E G ≤ S2 nk cm fun u t => (keyAt K.gen nk u (k, st u) p).E (Z u t) := by
  rw [E_key]; unfold keyAt; dsimp only
  cases e : k.keys p with
  | some x => simp only [E_pure]; exact hz k x st h rfl (fun _ _ a => a) (by rw [e]; nofun)
  | none =>
    dsimp only; split
    · exact S2_nn fun _ _ => E_nonneg _ (h0 _ _)
    · rename_i c
      refine Rat.le_trans (E_mono _ fun x => hz _ x (fun u => if st u = none ∧ k.nk = u then some p else st u) ⟨fun q a => ?_, fun u a => ?_⟩ rfl
        (fun u q a => by simp [a]) (by simp [newKey, upd])) (le_of_eq' ?_)
      · by_cases b : q = p
        · exact ⟨k.nk, by omega, by simp [h.2 _ (Nat.le_refl _), b]⟩
        · obtain ⟨u, c1, c2⟩ := h.1 q (by simpa [newKey, upd, b] using a)
          exact ⟨u, c1, by simp [c2]⟩
      · have : k.nk + 1 ≤ u := a
        exact (if_neg fun z => by omega).trans (h.2 u (by omega))
      · rw [← S2_E]; congr 1; funext u t; split <;> rw [E_map]
theorem union (D : Prog (OQ K) (OA K) Unit) : ∀ (s : OSt K) st tg, Keys nk s.k st → Tags nk cm s.k.cnt s.shut st tg →
    W (ko K nk cm) D s ≤ S2 nk cm fun u t => W (one K.gen (unifT Ky) none nk cm u t) D (hs s (st u) (tg u t)) := by
  induction D with
  | ret x => intro s st tg _ _; rw [W_ret]; exact S2_nn fun _ _ => W_nn ..
  | coin d f ih => intro s st tg a b; simp only [W_coin]; rw [S2_E]; exact E_mono _ fun y => ih y s st tg a b
  | ask q f ih =>
    intro s st tg hk ht
    simp only [W_ask]
    have go : ∀ (r : OA K × OSt K) (r' : Nat → Nat → OA K × HS K) st tg, isWon r.1 = false → Keys nk r.2.k st → Tags nk cm r.2.k.cnt r.2.shut st tg →
        (∀ u t, isWon (r' u t).1 = true ∨ r' u t = (r.1, hs r.2 (st u) (tg u t))) →
        nx (ko K nk cm) f r ≤ S2 nk cm fun u t => nx (one K.gen (unifT Ky) none nk cm u t) f (r' u t) := fun r r' st tg a b c d => by
      unfold nx; rw [if_neg (by simp [a])]
      refine Rat.le_trans (ih _ _ st tg b c) (S2_le fun u t => ?_)
      rcases d u t with e | e
      · rw [if_pos e]; exact W_le ..
      · rw [e, if_neg (by simp [a])]; exact Rat.le_refl
    have hit : ∀ (r : OA K × OSt K) (r' : Nat → Nat → OA K × HS K) u t, u < nk → t < cm → isWon (r' u t).1 = true →
        nx (ko K nk cm) f r ≤ S2 nk cm fun u t => nx (one K.gen (unifT Ky) none nk cm u t) f (r' u t) := fun r r' u t a b c =>
      Rat.le_trans (nx_le ..) (Rat.le_trans (by unfold nx; rw [if_pos c]; exact Rat.le_refl) (S2_ge (fun _ _ => nx_nn ..) a b))
    have mono : ∀ {y : RO.KSt K.toKem} {st' : Nat → Option Party}, y.cnt = s.k.cnt → (∀ u q, st u = some q → st' u = some q) →
        Tags nk cm y.cnt s.shut st' tg := fun a b e he => let ⟨u, t, c1, c2, c3, c4, c5⟩ := ht e he; ⟨u, t, c1, c2, c3, b _ _ c4, a ▸ c5⟩
    generalize nx (ko K nk cm) f = G at go hit ⊢
    cases q <;> dsimp only [ko, kemO]
    case test =>
      dsimp only [one]
      simp only [E_pure]; split
      · rename_i w
        obtain ⟨e, w1, _, w3⟩ := w
        obtain ⟨u, t, c1, c2, c3, _⟩ := ht e w1
        exact hit _ _ u t c1 c2 (by dsimp only; rw [if_pos ⟨e, c3, w3⟩]; rfl)
      · refine go _ _ st tg rfl hk ht fun u t => ?_
        dsimp only; split
        · exact .inl rfl
        · exact .inr rfl
    all_goals
      refine Rat.le_trans ?_ (S2_le fun u t => le_of_eq' (one_key rfl _).symm)
      refine key_union hk _ _ _ _ (fun _ _ _ => E_nonneg _ fun _ => nx_nn ..) fun y x st' a b c d => ?_
      dsimp only [after]
    · simp only [E_pure]; exact go _ _ st' tg rfl a (mono b c) fun _ _ => .inr rfl
    · rename_i p
      split
      · simp only [E_zero_dist]; exact S2_nn fun _ _ => Rat.le_refl
      · rename_i cc
        simp only [ite_self, E_map]; rw [S2_E]
        refine E_mono _ fun m => ?_
        obtain ⟨u, u1, u2⟩ := a.1 p d
        have tg' : ∀ v, Tags nk cm (upd y.cnt p (y.cnt p + 1)) s.shut st' fun u t => if st' u = some p ∧ y.cnt p = t then v else tg u t := fun v e he => by
          obtain ⟨u, t, c1, c2, c3, c4, c5⟩ := mono b c e he
          refine ⟨u, t, c1, c2, (if_neg fun z => ?_).trans c3, c4, ?_⟩
          · rw [c4] at z; rw [Option.some.inj z.1] at c5; omega
          · unfold upd; split
            · rename_i z; rw [z] at c5; omega
            · exact c5
        split
        · rename_i w
          exact hit _ _ u (y.cnt p) u1 (by omega) (by simp only [encH]; rw [if_pos ⟨⟨u2, trivial⟩, w⟩]; rfl)
        · rename_i w
          split
          · rename_i z
            refine go _ _ st' _ rfl a (tg' none) fun u t => .inr ?_
            simp only [encH, hs, bump, z, if_true]; rw [if_neg fun v => w (by simpa [z] using v.2)]
          · rename_i z
            refine go _ _ st' (fun u t => if st' u = some p ∧ y.cnt p = t then some ⟨p, (K.encI x.1 m).1, m, (K.encI x.1 m).2⟩ else tg u t) rfl a
              (fun e he => (List.mem_cons.1 he).elim (fun v => ?_) (tg' _ e)) fun u t => .inr ?_
            · subst v; exact ⟨u, y.cnt p, u1, by omega, if_pos ⟨u2, rfl⟩, u2, by simp [upd]⟩
            · simp only [encH, hs, bump, z, if_false]; rw [if_neg fun v => w (by simpa [z] using v.2)]
    · simp only [reduceCtorEq, and_false, if_false, E_pure]
      exact go _ _ st' tg (by dsimp only; split <;> rfl) a (mono b c) fun _ _ => .inr rfl
    · rename_i p cs
      simp only [E_pure]
      refine go _ _ st' (fun u t => (tg u t).filter fun e => ¬ (e.p = p ∨ e.ct ∈ cs)) rfl a (fun e he => ?_) fun _ _ => .inr rfl
      simp only [List.partition_eq_filter_filter, List.mem_filter] at he
      obtain ⟨u, t, c1, c2, c3, c4⟩ := mono b c e he.1
      exact ⟨u, t, c1, c2, by simpa [c3, Option.filter] using he.2, c4⟩

end E2E.AK.Cca
