import Frm.LssTagRun
namespace Frm.Tag
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Z I M Ky T H B A C H' B' N D α σ τ : Type} [CommRing K] [Mod K T]
variable {c : Code Z I M Ky T} {cor : Pt → Bool} {d : Dist T} {Ω : Dist (Keys Pt Ky)} {ε : Rat}

theorem move_left {t m y : T} (h : t = m + y) : y = t + neg K m := by
  rw [h, Mod.add_comm (K := K) m, Mod.add_assoc (K := K), neg, add_neg, madd_zero]
theorem forged_le (hs : Sound K c cor d Ω ε) (hε : 0 ≤ ε) {l v} (h : Shown c cor l v) {j k n x} {t : T} (hp : ¬ (cor j = true ∨ cor k = true))
    (no : ¬ (nth l j n = some x ∧ v (j, k, c.ix x, n) = some t)) :
    Ω.E (fun ω => (draw d (lift K c cor ω l v) (j, k, c.ix x, n)).E fun b =>
      ind (decide (t = c.mac (ω j k) (c.ms x) + Tab.at K b (j, k, c.ix x, n)))) ≤ ε := by
  cases y : v (j, k, c.ix x, n) with
  | none =>
    refine E_le_const _ hε fun ω _ => ?_
    rw [E_draw_none (by simp only [lift, hp, if_false, y]; rfl)]
    simp only [Tab.at, put_self, Option.getD_some]
    exact Rat.le_trans (E_mono _ fun b => Mac.ind_imp (move_left (K := K))) (hs.point _)
  | some t₀ =>
    obtain ⟨x₀, e, f⟩ := h _ hp (by rw [y]; nofun)
    have lf : ∀ ω, lift K c cor ω l v (j, k, c.ix x, n) = some (t₀ + neg K (c.mac (ω j k) (c.ms x₀))) := fun ω => by
      simp only [lift, hp, if_false, y]; dsimp only at e; rw [e]; rfl
    rw [E_congr _ fun ω => E_draw_some (by rw [lf]; nofun) _]
    simp only [Tab.at, lf, Option.getD_some]
    by_cases m : c.ms x₀ = c.ms x
    · obtain rfl := hs.inj _ _ f m
      refine E_le_const _ hε fun ω _ => ?_
      rw [neg_add_cancel', decide_eq_false fun z : t = t₀ => no (And.intro e (z ▸ y))]; exact hε
    · refine Rat.le_trans (E_mono _ fun ω => Mac.ind_imp fun z => ?_) (hs.other j k _ _ (t + neg K t₀) m)
      refine move_left (K := K) ?_
      rw [z, ← Mod.add_assoc (K := K), ← Mod.add_assoc (K := K), Mod.add_comm (K := K) t₀]

theorem verify_le (hs : Sound K c cor d Ω ε) (hε : 0 ≤ ε) (a : Keys Pt Ky) {l : List (Pt × Z)} {k : Pt} (hk : ¬ cor k = true) (x : Pt → Z)
    (tg : Pt → Nat × T) (F : Keys Pt Ky → Bool × MS Pt Z I Ky T → Rat) (F' : Bool × Tab Pt I T → Rat) (h1 : ∀ ω, Test (F ω))
    (pre : ∀ ω b p, (draw d b p).E (fun b' => F ω (false, mixK cor a ω, b', l)) = F ω (false, mixK cor a ω, b, l)) (js : List Pt) :
    ∀ v, Shown c cor l v → (∀ r v', Shown c cor l v' → (r = true → ∀ j ∈ js, cor j = true ∨ (j, x j) ∈ l) →
      Ω.E (fun ω => F ω (r, mixK cor a ω, lift K c cor ω l v', l)) ≤ F' (r, v')) →
    Ω.E (fun ω => ((verifyEach k x tg js).run (mH K c d) (mixK cor a ω, lift K c cor ω l v, l)).E (F ω)) ≤
      (test K c cor d a l k x tg js v).E F' + ε := by
  induction js with
  | nil =>
    intro v h hF
    simp only [verifyEach, test, E_ret, E_pure]
    have := hF true v h fun _ => nofun
    grind
  | cons j js ih =>
    intro v h hF
    simp only [verifyEach, test, E_ask, mH, E_map]
    by_cases hj : cor j = true
    · have dc := fun ω => draw_cor (K := K) (d := d) (ω := ω) h (p := (j, k, c.ix (x j), (tg j).1)) (.inl hj)
      have mk : ∀ ω, mixK cor a ω j k = a j k := fun ω => if_pos (.inl hj)
      simp only [hj, if_true, E_bind, mk]
      rw [E_congr Ω fun ω => (dc ω fun y b => ((if decide ((tg j).2 = c.mac (a j k) (c.ms (x j)) + y) then verifyEach k x tg js
        else .ret false).run (mH K c d) (mixK cor a ω, b, l)).E (F ω)).1, E_comm]
      refine Rat.le_trans (E_mono_supp (g := fun v' => Dist.E _ F' + ε) fun v' s => ?_) (by
        rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ hε fun _ _ => Rat.le_refl))
      have h' := (dc a fun _ _ => 0).2 v' s
      by_cases ok : (tg j).2 = c.mac (a j k) (c.ms (x j)) + Tab.at K v' (j, k, c.ix (x j), (tg j).1)
      · simp only [eq_true ok, decide_true, if_true]
        exact ih v' h' fun r w a b => hF r w a fun e => List.forall_mem_cons.2 ⟨.inl hj, b e⟩
      · simp only [eq_false ok, decide_false, if_false, Bool.false_eq_true, E_ret, E_pure]
        have := hF false v' h' nofun
        grind
    · have hp : ¬ (cor j = true ∨ cor k = true) := fun z => z.elim hj hk
      have mk : ∀ ω, mixK cor a ω j k = ω j k := fun ω => if_neg hp
      simp only [hj, if_false, mk, Bool.false_eq_true]
      split
      · rename_i ok
        have lf : ∀ ω, lift K c cor ω l v (j, k, c.ix (x j), (tg j).1) = some ((tg j).2 + neg K (c.mac (ω j k) (c.ms (x j)))) := fun ω => by
          simp only [lift, hp, if_false, ok.1, ok.2]; rfl
        rw [E_congr _ fun ω => E_draw_some (by rw [lf]; nofun) _]
        simp only [Tab.at, lf, Option.getD_some, neg_add_cancel', decide_true, if_true]
        exact ih v h fun r w a b => hF r w a fun e => List.forall_mem_cons.2 ⟨.inr (nth_lt ok.1).2, b e⟩
      · rename_i no
        refine Rat.le_trans (E_mono _ fun ω => E_mono _ (g := fun b => F ω (false, mixK cor a ω, b, l) +
          ind (decide ((tg j).2 = c.mac (ω j k) (c.ms (x j)) + Tab.at K b (j, k, c.ix (x j), (tg j).1)))) fun b => ?_) ?_
        · have f := h1 ω (false, mixK cor a ω, b, l)
          split
          · rename_i y
            have := E_test_le_one ((verifyEach k x tg js).run (mH K c d) (mixK cor a ω, b, l)) (h1 ω)
            rw [y, ind_true]; grind
          · have := ind_nonneg (decide ((tg j).2 = c.mac (ω j k) (c.ms (x j)) + Tab.at K b (j, k, c.ix (x j), (tg j).1)))
            rw [E_ret]; grind
        · simp only [E_add, pre, E_pure]
          have := hF false v h nofun
          have := forged_le hs hε h hp no
          grind

theorem answer_le (hs : Sound K c cor d Ω ε) (a : Keys Pt Ky) {l v} (h : Shown c cor l v) (q : MA Pt I)
    (F : Keys Pt Ky → MC Pt Z Ky T × MS Pt Z I Ky T → Rat) (F' : MC Pt Z Ky T × Tab Pt I T → Rat) {δ : Rat} (hδ : 0 ≤ δ)
    (hF : ∀ r v', Shown c cor l v' → Ω.E (fun ω => F ω (r, mixK cor a ω, lift K c cor ω l v', l)) ≤ F' (r, v') + δ) :
    Ω.E (fun ω => (mA K c cor d (mixK cor a ω, lift K c cor ω l v, l) q).E (F ω)) ≤ (answer K c cor d a l v q).E F' + δ := by
  have fin : ∀ (e : Dist (Tab Pt I T)) (r : Tab Pt I T → MC Pt Z Ky T), (∀ v', e.Supp v' → Shown c cor l v') →
      Ω.E (fun ω => e.E fun v' => F ω (r v', mixK cor a ω, lift K c cor ω l v', l)) ≤ e.E (fun v' => F' (r v', v')) + δ := fun e r s => by
    rw [E_comm]
    exact Rat.le_trans (E_mono_supp fun v' x => hF _ v' (s v' x)) (by
      rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ hδ fun _ _ => Rat.le_refl))
  cases q with
  | log => simp only [mA, answer, E_map, E_pure]; exact hF _ _ h
  | key p =>
    simp only [mA, answer, E_map]
    split
    · rename_i hp
      have dc := fun ω => draw_cor (K := K) (d := d) (ω := ω) h hp
      have mk : ∀ ω, mixK cor a ω p.1 p.2.1 = a p.1 p.2.1 := fun ω => if_pos hp
      simp only [E_map, mk]
      rw [E_congr Ω fun ω => (dc ω fun y b => F ω (.key (some (a p.1 p.2.1, y)), mixK cor a ω, b, l)).1]
      exact fin _ _ (dc a fun _ _ => 0).2
    · simp only [E_pure]; exact hF _ _ h
  | tag j k n =>
    simp only [mA, answer]
    cases e : nth l j n with
    | none => dsimp only; split <;> simp only [E_map, E_pure] <;> exact hF _ _ h
    | some x =>
      dsimp only
      split
      · rename_i hp
        have dc := fun ω => draw_cor (K := K) (d := d) (ω := ω) h (p := (j, k, c.ix x, n)) hp
        have mk : ∀ ω, mixK cor a ω j k = a j k := fun ω => if_pos hp
        simp only [E_map, mk]
        rw [E_congr Ω fun ω => (dc ω fun y b => F ω (.tag (some (c.mac (a j k) (c.ms x) + y)), mixK cor a ω, b, l)).1]
        exact fin _ _ (dc a fun _ _ => 0).2
      · rename_i hp
        have dh := fun ω => draw_hon (ω := ω) hs.flat h hp e
        have mk : ∀ ω, mixK cor a ω j k = ω j k := fun ω => if_neg hp
        simp only [E_map, mk]
        rw [E_congr Ω fun ω => (dh ω fun y b => F ω (.tag (some y), mixK cor a ω, b, l)).1]
        exact fin _ _ (dh a fun _ _ => 0).2

section main
variable (s : Shape Pt Z N D) (hn : τ → H' → Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) (B' × τ)) (nt : τ → N → Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) (D × τ))
  (st : Step σ H B) (ad : Step σ A C)
noncomputable def realSt (K : Type) [CommRing K] [Mod K T] (c : Code Z I M Ky T) (cor : Pt → Bool) (d : Dist T) :
    Step (τ × σ × MS Pt Z I Ky T) (H' ⊕ ((N × (Pt → Nat × T)) ⊕ (A ⊕ MA Pt I))) (B' ⊕ (D ⊕ (C ⊕ MC Pt Z Ky T))) :=
  two (wrap (fun t q => pass (hn t q)) (both st (mH K c d))) (onAdv (fun t q => match s.rcv q.1 with
    | none => pass (nt t q.1)
    | some k => if cor k then .ret (s.no, t) else
      (inR (verifyEach k (s.pay q.1) q.2 (s.snd q.1))).bind fun b => if b then pass (nt t q.1) else .ret (s.no, t))
    (both st (mH K c d)) (both ad (mA K c cor d)))
noncomputable def idealSt (K : Type) [CommRing K] [Mod K T] (c : Code Z I M Ky T) (cor : Pt → Bool) (d : Dist T) :=
  simSys (step K c cor d s A C) (wrap hn (both st (tgH cor))) (onAdv nt (both st (tgH cor)) (both ad tgA))
theorem presample (hd : d.mass = 1) (P : Prog _ _ α) (g : α → Rat) (t : τ) (y : σ) (a b l p) :
    (draw d b p).E (fun b' => (P.run (realSt s hn nt st ad K c cor d) (t, y, a, b', l)).E fun r => g r.1) =
      (P.run (realSt s hn nt st ad K c cor d) (t, y, a, b, l)).E fun r => g r.1 := by
  have h : Comm (preR (preR (preM d p))) (realSt s hn nt st ad K c cor d) :=
    (((comm_mH p).both st).wrap _).two (((comm_mH p).both st).onAdv ((comm_mA p).both ad) _)
  have := h.run P (t, y, a, b, l) fun r => g r.1
  simp only [preR, preM, E_map] at this
  rw [this]
  refine E_congr _ fun r => (E_const _ _).trans ?_
  have : (draw d r.2.2.2.2.1 p).mass = 1 := by
    unfold draw; split
    · exact (Unif.map_mass _ _).trans hd
    · exact mass_pure _
  rw [this, Rat.one_mul]
theorem chain (hs : Sound K c cor d Ω ε) (hε : 0 ≤ ε) (h1 : ∀ t q, Asks (fun y => ∀ j x, y ≠ .inr (.check j x)) (hn t q))
    (h2 : ∀ t q, Asks (fun y => ∀ j x, y = .inr (.check j x) → s.rcv q ≠ none ∧ j ∈ s.snd q ∧ x = s.pay q j) (nt t q)) (a : Keys Pt Ky)
    {g : α → Rat} (hg : Test g) (P : Prog _ _ α) : ∀ (n : Nat) t y l v, Budget (advCost H' (s.cost (T := T) _)) P n →
      Shown c cor l v →
      Ω.E (fun ω => (P.run (realSt s hn nt st ad K c cor d) (t, y, mixK cor a ω, lift K c cor ω l v, l)).E fun r => g r.1) ≤
        (P.run (idealSt s hn nt st ad K c cor d) ((a, v), t, y, l)).E (fun r => g r.1) + n * ε := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have out : ∀ {β : Type} (e : Dist β) (f : β → Rat) (m : Nat), e.E (fun x => f x + m * ε) ≤ e.E f + m * ε := fun e f m => by
    rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ (hΦ m) fun _ _ => Rat.le_refl)
  induction P with
  | ret x =>
    intro n t y l v _ _
    simp only [E_ret]
    have := Ω.E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl
    have := hΦ n
    grind
  | coin e k ih =>
    intro n t y l v b h
    simp only [E_coin]; rw [E_comm]
    exact Rat.le_trans (E_mono_supp fun x hx => ih x n t y l v (b x hx) h) (out _ _ _)
  | ask q k ih =>
    intro n t y l v b h
    simp only [E_ask]
    rcases q with q | ⟨q, tg⟩ | q | q
    · simp only [realSt, idealSt, simSys, two, wrap, E_map]
      rw [E_congr Ω fun ω => pass_run (cor := cor) (l₀ := []) st _ _ (fun j x z => absurd rfl (z j x)) _ (h1 t q) y l nofun _, E_comm]
      refine Rat.le_trans (keeps_run st _ y l _ _ fun r kp => ?_) (out _ _ n)
      have := ih (.inl r.1.1) _ r.1.2 r.2.1 r.2.2 v (b.2 _) (h.keeps (K := K) kp).1
      simp only [(h.keeps (K := K) kp).2] at this
      exact this
    · rcases hr : s.rcv q with _ | i
      · simp only [realSt, idealSt, simSys, two, wrap, onAdv, step, E_map, hr, E_run_map, inL, call, E_ask, E_ret]
        rw [E_congr Ω fun ω => pass_run (cor := cor) (l₀ := []) st _ _ (fun j x z => absurd hr (z j x rfl).1) _ (h2 t q) y l nofun _, E_comm]
        refine Rat.le_trans (keeps_run st _ y l _ _ fun r kp => ?_) (out _ _ n)
        have := ih (.inr (.inl r.1.1)) _ r.1.2 r.2.1 r.2.2 v ((b.2 _).mono (Nat.sub_le _ _)) (h.keeps (K := K) kp).1
        simp only [(h.keeps (K := K) kp).2] at this
        exact this
      have one : advCost H' (s.cost (T := T) (A ⊕ MA Pt I)) (.inr (.inl (q, tg))) = 1 := if_pos (by rw [hr]; rfl)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := b.1; omega⟩
      have bm : ∀ z, Budget (advCost H' (s.cost (T := T) _)) (k z) m := fun z => by have := b.2 z; rwa [one] at this
      have cast : ((m + 1 : Nat) : Rat) * ε = m * ε + ε := by rw [Rat.natCast_add]; grind
      by_cases hk : cor i = true
      · simp only [realSt, idealSt, simSys, two, wrap, onAdv, step, E_map, hr, hk, if_true, E_ret]
        refine Rat.le_trans (ih (.inr (.inl s.no)) m t y l v (bm _) h) (Rat.add_le_add_left.2 ?_)
        rw [cast]; grind
      · let R := fun z u => ((k z).run (realSt s hn nt st ad K c cor d) u).E fun r => g r.1
        let J := fun z u => ((k z).run (idealSt s hn nt st ad K c cor d) u).E fun r => g r.1
        have key := verify_le hs hε a hk (s.pay q) tg
          (fun ω r => ((if r.1 then pass (nt t q) else .ret (s.no, t)).run (both st (mH K c d)) (y, r.2)).E
            fun x => R (.inr (.inl x.1.1)) (x.1.2, x.2))
          (fun r => (if r.1 then ((nt t q).run (both st (tgH cor)) (y, l)).E fun x => J (.inr (.inl x.1.1)) ((a, r.2), x.1.2, x.2)
            else J (.inr (.inl s.no)) ((a, r.2), t, y, l)) + m * ε)
          (fun ω r => ⟨E_nonneg _ fun _ => E_nonneg _ fun _ => (hg _).1,
            E_test_le_one _ fun _ => ⟨E_nonneg _ fun _ => (hg _).1, E_test_le_one _ fun _ => hg _⟩⟩)
          (fun ω b p => by
            simp only [Bool.false_eq_true, if_false, E_ret]
            exact presample s hn nt st ad hs.flat.mass _ g t y _ b l p) (s.snd q) v h fun r v' h' ok => by
            cases r with
            | false => simp only [Bool.false_eq_true, if_false, E_ret]; exact ih _ m t y l v' (bm _) h'
            | true =>
              simp only [if_true]
              rw [E_congr Ω fun ω => pass_run (cor := cor) (l₀ := l) st _ _
                (fun j x z => by obtain ⟨-, u, rfl⟩ := z j x rfl; exact ok rfl j u) _ (h2 t q) y l (fun _ x => x) _, E_comm]
              refine Rat.le_trans (keeps_run st _ y l _ _ fun r kp => ?_) (out _ _ m)
              have := ih (.inr (.inl r.1.1)) _ r.1.2 r.2.1 r.2.2 v' (bm _) (h'.keeps (K := K) kp).1
              simp only [(h'.keeps (K := K) kp).2] at this
              exact this
        have e1 : ∀ ω, (realSt s hn nt st ad K c cor d (t, y, mixK cor a ω, lift K c cor ω l v, l) (.inr (.inl (q, tg)))).E
            (fun r => R r.1 r.2) = _ := fun ω => by
          simp only [realSt, two, onAdv, wrap, E_map, hr, hk, if_false, Bool.false_eq_true, E_run_bind, E_bothR]; rfl
        have e2 : (idealSt s hn nt st ad K c cor d ((a, v), t, y, l) (.inr (.inl (q, tg)))).E (fun r => J r.1 r.2) =
            (test K c cor d a l i (s.pay q) tg (s.snd q) v).E fun r =>
              if r.1 then ((nt t q).run (both st (tgH cor)) (y, l)).E fun x => J (.inr (.inl x.1.1)) ((a, r.2), x.1.2, x.2)
              else J (.inr (.inl s.no)) ((a, r.2), t, y, l) := by
          simp only [idealSt, simSys, two, wrap, step, E_map, hr, hk, if_false, Bool.false_eq_true, E_run_bind, E_onAdvR, E_bothR, E_call, tgA,
            E_pure, E_coin]
          refine E_congr _ fun r => ?_
          split
          · simp only [E_run_map, inL, call, E_ask, onAdv, wrap, E_map, E_ret]
          · simp only [E_ret]
        refine Rat.le_trans (le_of_eq' (E_congr Ω e1)) (Rat.le_trans key ?_)
        have := out (test K c cor d a l i (s.pay q) tg (s.snd q) v) (fun r =>
          if r.1 then ((nt t q).run (both st (tgH cor)) (y, l)).E fun x => J (.inr (.inl x.1.1)) ((a, r.2), x.1.2, x.2)
          else J (.inr (.inl s.no)) ((a, r.2), t, y, l)) m
        rw [← e2] at this
        rw [cast, ← Rat.add_assoc]
        exact Rat.add_le_add_right.2 this
    · simp only [realSt, idealSt, simSys, two, wrap, step, E_map, E_run_map, E_onAdvR, E_bothL, E_call]
      simp only [onAdv, both, E_map]
      rw [E_comm]
      exact Rat.le_trans (E_mono _ fun r => ih (.inr (.inr (.inl r.1))) _ t r.2 l v (b.2 _) h) (out _ _ n)
    · simp only [realSt, idealSt, simSys, two, wrap, step, E_map, E_run_bind, E_onAdvR, E_bothR, E_call, tgA, E_pure, E_coin, E_ret]
      simp only [onAdv, both, E_map]
      exact answer_le hs a h q _ _ (hΦ n) fun r v' h' => ih (.inr (.inr (.inr r))) _ t y l v' (b.2 _) h'
end main

/-- **Tags from dealt keys replace ideal tags**, with error n ε against each distinguisher that makes at most n deliveries. -/
theorem macs_le (hs : Sound K c cor d Ω ε) (hε : 0 ≤ ε) {π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)} {s : Shape Pt Z N D}
    (hπ : Fits π s) (Y : Res H B A C) (n : Nat) :
    LeB (s.cost (T := T) _) n (n * ε) ((withMacs cor π s).on (Y.par (macs K c cor d Ω)))
      ((sim K c cor d Ω s A C).on (π.on (Y.par (tags cor Z)))) := by
  intro α P b g hg
  have hΦ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  have e1 : ((withMacs cor π s).on (Y.par (macs K c cor d Ω))).sys.step = realSt s π.hon π.net Y.hon Y.adv K c cor d := by
    funext x q; rcases q with q | q | q | q <;> rfl
  have e2 : ((sim K c cor d Ω s A C).on (π.on (Y.par (tags cor Z)))).sys.step = simSys (drawStep (step K c cor d s A C)
      (Ω.map fun a => (a, fun _ => none))) (wrap π.hon (both Y.hon (tgH cor))) (onAdv π.net (both Y.hon (tgH cor)) (both Y.adv tgA)) := by
    rw [← show (π.on (Y.par (tags cor Z))).adv = onAdv π.net (both Y.hon (tgH cor)) (both Y.adv tgA) from by
      rw [on_adv, par_hon, par_adv]; rfl]
    funext x q; rcases q with q | q <;> rfl
  rw [E_out, E_out, e1, e2]
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_bind Y.init (fun y => (macs K c cor d Ω).init.map fun t => (y, t)) _))) ?_
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (le_of_eq' ((E_map _ _ _).trans ((E_map _ _ _).trans
    (E_bind Y.init (fun y => (tags cor Z).init.map fun t => (y, t)) _))).symm))
  refine Rat.le_trans (E_mono _ (g := fun y => _ + n * ε) fun y => ?_) (by
    rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ hΦ fun _ _ => Rat.le_refl))
  have lf : ∀ ω, lift K c cor ω [] (fun _ => none) = fun _ => none := fun ω => funext fun p => by unfold lift; split <;> rfl
  have h1 := E_mono Ω fun a => chain s π.hon π.net Y.hon Y.adv hs hε hπ.hon hπ.net a hg P n π.t0 y [] (fun _ => none) b
    fun _ _ x => absurd rfl x
  have h2 := before_draw (step K c cor d s A C) (Ω.map fun a => (a, fun _ => none)) (wrap π.hon (both Y.hon (tgH cor)))
    (onAdv π.net (both Y.hon (tgH cor)) (both Y.adv tgA)) P (π.t0, y, []) g fun x => (hg x).1
  simp only [lf, E_add] at h1
  rw [E_map] at h2
  have h3 := Ω.E_le_const (f := fun _ => (n : Rat) * ε) hΦ fun _ _ => Rat.le_refl
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((E_map (fun a => (a, fun _ => none, [])) Ω fun x : MS Pt Z I Ky T =>
    (P.run (realSt s π.hon π.net Y.hon Y.adv K c cor d) (π.t0, y, x)).E fun r => g r.1).trans (hs.split _)))) (Rat.le_trans h1 ?_)
  refine Rat.le_trans (Rat.add_le_add_left.2 h3) (Rat.add_le_add_right.2 (Rat.le_trans h2 (le_of_eq' ?_)))
  rw [E_map]; symm; exact E_pure _ _

end Frm.Tag
