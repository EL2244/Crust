import Faest.Proof.IdealSwapA
/-! Independent permutations are dominated by the one cipher, as long as no two owners clash. -/
namespace Faest.Ideal.Swap
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α β σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n : Nat}

theorem step_le {m : Nat} {T : Tab κ m} (hT : WF T) (c : CipherQ κ m) {u : List (BitVec m)} (hu : u.Nodup)
    (h1 : u.length < 2 ^ m) (h2 : u.length ≤ cnt c.key T) {W : BitVec m → Rat} {F : BitVec m → Cipher κ m → Rat}
    (hF : ∀ a E, 0 ≤ F a E)
    (good : ∀ a ∉ u, find c T = none → a ∉ used c T → W a ≤ cexp (mk c a :: T) (F a))
    (bad : ∀ a ∉ u, find c T ≠ none ∨ a ∈ used c T → W a ≤ 0) :
    (permStep m u).expect W ≤ cexp T fun E => F (E.answer c) E := by
  by_cases hc : find c T = none
  · rw [cexp_step hT, expect_lazyE_fresh hT hc, expect_permStep_eq hu h1]
    have hs : lsum (unusedG m u) W ≤ lsum (unusedG m (used c T)) fun a => cexp (mk c a :: T) (F a) := by
      refine Rat.le_trans (lsum_mono (g := fun a => if decide (a ∉ used c T) then cexp (mk c a :: T) (F a) else 0)
        fun a ha => ?_) ?_
      · have ha := mem_unusedG.1 ha
        by_cases h : a ∈ used c T
        · simpa [h] using bad a ha (.inr h)
        · simpa [h] using good a ha hc h
      · rw [← lsum_filter]
        refine lsum_le_of_subset ((nodup_unusedG m u).filter _) (fun a ha => mem_unusedG.2 ?_)
          fun a _ => cexp_nonneg (hF a)
        simpa using (List.mem_filter.1 ha).2
    have hn : 0 ≤ lsum (unusedG m (used c T)) fun a => cexp (mk c a :: T) (F a) :=
      lsum_nonneg fun a _ => cexp_nonneg (hF a)
    have c1 : (cnt c.key T : Rat) < 2 ^ m := by
      have := Rat.natCast_lt_natCast.2 (cnt_lt_of_none hT hc); rwa [Rat.natCast_pow] at this
    have c2 : (u.length : Rat) ≤ cnt c.key T := Rat.natCast_le_natCast.2 h2
    refine Rat.le_trans (div_le_div_right' (by grind) hs) ?_
    generalize lsum (unusedG m (used c T)) _ = A at *
    have a : 0 < (2 : Rat) ^ m - cnt c.key T := by grind
    have a' : 0 < (2 : Rat) ^ m - u.length := by grind
    have ea := Rat.mul_inv_cancel _ (Rat.ne_of_gt a)
    have eb := Rat.mul_inv_cancel _ (Rat.ne_of_gt a')
    have : ((2 : Rat) ^ m - u.length)⁻¹ ≤ ((2 : Rat) ^ m - cnt c.key T)⁻¹ := by
      apply Rat.le_of_mul_le_mul_left (c := (2 : Rat) ^ m - cnt c.key T) _ a
      rw [ea, ← eb]; exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (Rat.inv_pos.2 a'))
    exact Rat.mul_le_mul_of_nonneg_left this hn
  · exact Rat.le_trans (expect_le_on (all_permStep h1) fun a ha => bad a ha (.inl hc)) (cexp_nonneg fun E => hF _ E)

/-- The entries of a challenge, last first. -/
def ents (k : BitVec κ) : List Block → List Block → Tab κ 128
  | x :: xs, y :: ys => ents k xs ys ++ [⟨true, k, x, y⟩]
  | _, _ => []

theorem mem_ents {k : BitVec κ} {xs ys e} (h : e ∈ ents k xs ys) : e.k = k ∧ e.x ∈ xs ∧ e.y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [ents] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [ents] at h
    | cons y ys =>
      rcases List.mem_append.1 h with h | h
      · have := ih h; simp [this]
      · obtain rfl := List.mem_singleton.1 h; simp

theorem wf_ents (k : BitVec κ) {xs ys : List Block} (hx : xs.Nodup) (hy : ys.Nodup) : WF (ents k xs ys) := by
  induction xs generalizing ys with
  | nil => exact WF.nil
  | cons x xs ih =>
    cases ys with
    | nil => exact WF.nil
    | cons y ys =>
      have ⟨a, a'⟩ := List.nodup_cons.1 hx
      have ⟨c, c'⟩ := List.nodup_cons.1 hy
      refine List.pairwise_append.2 ⟨ih a' c', List.pairwise_singleton _ _, fun e he e' he' h => ?_⟩
      obtain rfl := List.mem_singleton.1 he'
      have := mem_ents he
      rcases h.2 with h | h
      · exact a ((show e.x = x from h) ▸ this.2.1)
      · exact c ((show e.y = y from h) ▸ this.2.2)

abbrev asks (xs : List Block) (l : List (Block × Block)) := (mapList (ask (S := PrpSig)) xs).simulate lazyPerm l

theorem asks_cons (x xs l) : asks (x :: xs) l =
    (lazyPerm x l).bind fun r => (asks xs r.2).bind fun r' => .pure (r.1 :: r'.1, r'.2) := by
  simp only [asks, mapList, simulate_bind, simulate_ask (S := PrpSig) lazyPerm, simulate_pure]

theorem fresh_of {x : Block} {xs} {l : List (Block × Block)} (h : (x :: xs ++ l.map (·.1)).Nodup) :
    l.lookup x = none ∧ l.length < 2 ^ 128 ∧ ∀ a, (xs ++ ((x, a) :: l).map (·.1)).Nodup := by
  have h' : (xs ++ x :: l.map (·.1)).Nodup := List.perm_middle.nodup_iff.2 h
  have h2 := (List.nodup_append.1 h').2.1
  refine ⟨?_, ?_, fun _ => h'⟩
  · rw [List.lookup_eq_none_iff]
    intro p hp
    have : x ≠ p.1 := fun e => (List.nodup_cons.1 h2).1 (e ▸ List.mem_map_of_mem hp)
    simpa using this
  · have := length_le_card h2
    simp only [card_bitVec, List.length_cons, List.length_map] at this; omega

theorem all_asks (xs l) (h : (xs ++ l.map (·.1)).Nodup) (hy : (l.map (·.2)).Nodup) :
    All (fun r => (r.1 ++ l.map (·.2)).Nodup ∧ r.1.length = xs.length) (asks xs l) := by
  induction xs generalizing l with
  | nil => exact ⟨hy, rfl⟩
  | cons x xs ih =>
    have ⟨f1, f2, f3⟩ := fresh_of h
    rw [asks_cons]
    refine (all_lazyPerm_fresh f1 f2).bind fun r ⟨r1, r2⟩ => ?_
    rw [r2]
    exact (ih _ (f3 _) (List.nodup_cons.2 ⟨r1, hy⟩)).bind fun r' hr =>
      ⟨List.perm_middle.nodup_iff.1 hr.1, congrArg (· + 1) hr.2⟩

theorem not_wf_mk {m : Nat} {T : Tab κ m} {c : CipherQ κ m} {a} (h : find c T ≠ none ∨ a ∈ used c T) :
    ∃ e ∈ T, Clash (mk c a) e ∧ (find c T ≠ none ∧ (if c.fwd then e.x else e.y) = c.blk ∨ (if c.fwd then e.y else e.x) = a) := by
  rcases h with h | h
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨e, he, h1, h2, -⟩ := find_some hz
    refine ⟨e, he, ?_, .inl ⟨h, h2⟩⟩
    unfold mk Clash; split <;> simp_all
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    have ⟨he, h1⟩ := List.mem_filter.1 he
    refine ⟨e, he, ?_, .inr rfl⟩
    unfold mk Clash; split <;> simp_all

theorem asks_le (k : BitVec κ) (xs l) (T : Tab κ 128) (hT : WF T) (h : (xs ++ l.map (·.1)).Nodup) (hy : (l.map (·.2)).Nodup)
    (hl : l.length ≤ cnt k T) {W : List Block → Rat} {F : List Block → Cipher κ 128 → Rat} (hF : ∀ a E, 0 ≤ F a E)
    (good : ∀ ys, WF (ents k xs ys ++ T) → W ys ≤ cexp (ents k xs ys ++ T) (F ys))
    (bad : ∀ ys, ys.Nodup → ¬WF (ents k xs ys ++ T) → W ys ≤ 0) :
    (asks xs l).expect (fun r => W r.1) ≤ cexp T fun E => F (xs.map (E.enc k)) E := by
  induction xs generalizing l T W F with
  | nil => exact good [] hT
  | cons x xs ih =>
    have ⟨f1, f2, f3⟩ := fresh_of h
    rw [asks_cons, lazyPerm_fresh f1]
    simp only [expect_bind, expect_pure]
    have e (a ys) : ents k (x :: xs) (a :: ys) ++ T = ents k xs ys ++ mk ⟨true, k, x⟩ a :: T := by simp [ents, mk]
    refine step_le hT ⟨true, k, x⟩ hy (by simpa using f2) (by simpa using hl)
      (F := fun a E => F (a :: xs.map (E.enc k)) E) (fun _ _ => hF _ _) (fun a ha h1 h2 => ?_) fun a ha h1 => ?_
    · have ny := List.nodup_cons.2 ⟨ha, hy⟩
      refine Rat.le_trans (expect_mono_on (g := fun r => ind ((r.1 ++ a :: l.map (·.2)).Nodup) * W (a :: r.1))
        (all_asks xs ((x, a) :: l) (f3 a) ny) fun r hr => by
          rw [ind_true (p := (r.1 ++ a :: l.map (·.2)).Nodup) hr.1, Rat.one_mul]; exact Rat.le_refl) ?_
      refine ih ((x, a) :: l) _ (wf_mk hT h1 h2) (f3 a) ny (by simp [cnt, mk] at hl ⊢; exact hl)
        (W := fun ys => ind ((ys ++ a :: l.map (·.2)).Nodup) * W (a :: ys)) (F := fun ys => F (a :: ys))
        (fun _ _ => hF _ _) (fun ys hw => ?_) fun ys _ hw => ?_
      all_goals by_cases hn : (ys ++ a :: l.map (·.2)).Nodup
      · rw [ind_true hn, Rat.one_mul, ← e]; exact good _ (e .. ▸ hw)
      · rw [ind_false hn, Rat.zero_mul]; exact cexp_nonneg (hF _)
      · rw [ind_true hn, Rat.one_mul]
        exact bad _ (List.nodup_append.1 (List.perm_middle.nodup_iff.1 hn : (a :: ys ++ _).Nodup)).1 (e .. ▸ hw)
      · rw [ind_false hn, Rat.zero_mul]; exact Rat.le_refl
    · refine expect_le_on (all_asks xs ((x, a) :: l) (f3 a) (List.nodup_cons.2 ⟨ha, hy⟩)) fun r hr => bad _
        (List.nodup_append.1 (List.perm_middle.nodup_iff.1 hr.1 : (a :: r.1 ++ _).Nodup)).1 fun hw => ?_
      rw [e] at hw
      obtain ⟨e', he, hc, -⟩ := not_wf_mk h1
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hw).2.1).1 e' he hc

/-- `T` merges the adversary's table and the challenges. -/
structure Rel (T t : Tab κ 128) (cs : List (Chal κ)) : Prop where
  wf : WF T
  sub : t.Sublist T
  mem : ∀ e ∈ T, e ∈ t ∨ ∃ c ∈ cs, e.k = c.k ∧ e.x ∈ c.ins ∧ e.y ∈ c.outs

theorem chal_le {T t : Tab κ 128} {cs} (h : Rel T t cs) (k : BitVec κ) {xs : List Block} (hx : xs.Nodup)
    {W : List Block → Rat} {F : List Block → Cipher κ 128 → Rat} (hF : ∀ a E, 0 ≤ F a E)
    (good : ∀ ys T', Rel T' t (⟨k, xs, ys⟩ :: cs) → W ys ≤ cexp T' (F ys))
    (bad : ∀ ys, Bad t (⟨k, xs, ys⟩ :: cs) → W ys ≤ 0) :
    (drawPerm xs).expect W ≤ cexp T fun E => F (xs.map (E.enc k)) E := by
  simp only [drawPerm, expect_bind, expect_pure]
  refine asks_le k xs [] T h.wf (by simpa using hx) List.nodup_nil (Nat.zero_le _) hF (fun ys hw => good ys _
    ⟨hw, h.sub.trans (List.sublist_append_right _ _), fun e he => ?_⟩) fun ys hy hw => bad ys ?_
  · rcases List.mem_append.1 he with he | he
    · exact .inr ⟨_, .head _, mem_ents he⟩
    · exact (h.mem e he).imp id fun ⟨c, hc, h⟩ => ⟨c, .tail _ hc, h⟩
  · refine Classical.byContradiction fun hb => hw (List.pairwise_append.2 ⟨wf_ents k hx hy, h.wf, fun e he e' he' hc => hb ?_⟩)
    have ⟨m1, m2, m3⟩ := mem_ents he
    rcases h.mem e' he' with h' | ⟨c, hc', n1, n2, n3⟩
    · exact .inl ⟨e', h', _, .head _, hc.1 ▸ m1,
        hc.2.imp (fun (h : e.x = e'.x) => h ▸ m2) fun (h : e.y = e'.y) => h ▸ m3⟩
    · refine .inr fun hp => (List.pairwise_cons.1 hp).1 c hc' ⟨?_, 
        hc.2.imp (fun (h : e.x = e'.x) => ⟨_, m2, h ▸ n2⟩) fun (h : e.y = e'.y) => ⟨_, m3, h ▸ n3⟩⟩
      exact m1.symm.trans (hc.1.trans n1)

theorem Bad.mono {t t' : Tab κ 128} {cs cs' : List (Chal κ)} (h : Bad t cs) (ht : t.Sublist t') (hc : cs.Sublist cs') :
    Bad t' cs' :=
  h.imp (fun ⟨e, he, c, h1, h2⟩ => ⟨e, ht.subset he, c, hc.subset h1, h2⟩) fun h hp => h (hp.sublist hc)

theorem call_good (P : Prog (ChalSig κ) β) (hP : Small n P) {t : Tab κ 128} {cs} (l T) (h : Rel T t (l ++ cs))
    {W : β × List (Chal κ) → Rat} {F : β → Cipher κ 128 → Rat} (hF : ∀ a E, 0 ≤ F a E)
    (good : ∀ r T', Rel T' t (r.2 ++ cs) → W r ≤ cexp T' (F r.1)) (bad : ∀ r, Bad t (r.2 ++ cs) → W r ≤ 0) :
    (P.simulate (logged drawPerm) l).expect W ≤
      cexp T fun E => (P.lift (S := ChalSig κ) fun c => .pure (c.2.map (E.enc c.1))).expect fun a => F a E := by
  induction P generalizing l T with
  | pure a => exact good (a, l) T h
  | unif m k ih =>
    simp only [simulate_unif, lift_unif, expect_unif, cexp_avg]
    exact avg_mono fun i => ih i (hP i) l T h
  | query q k ih =>
    have ⟨h1, _, h3⟩ := small_query hP
    simp only [simulate_query, lift_query, logged, expect_bind, expect_pure]
    refine chal_le h q.1 h1 (F := fun ys E => ((k ys).lift (S := ChalSig κ) fun c => .pure (c.2.map (E.enc c.1))).expect
      fun a => F a E) (fun _ _ => expect_nonneg _ fun _ => hF _ _) (fun ys T' h' => ih ys (h3 ys) _ T' h') fun ys hb => ?_
    exact expect_le_on (all_simulate (I := fun l' => Bad t (l' ++ cs)) (fun q s hs => all_bind.2 (all_of_forall
      (fun _ => Bad.mono hs (.refl _) (List.sublist_cons_self _ _)) _)) (k ys) hb) bad

theorem lazyE_sub {m : Nat} (c : CipherQ κ m) (t : Tab κ m) : All (fun r => t.Sublist r.2) (lazyE c t) := by
  unfold lazyE; split
  · exact .refl _
  · exact all_bind.2 (all_of_forall (fun _ => List.sublist_cons_self _ _) _)

theorem bad_stays (D : Draw) (B : Prog (S.cipher κ 128) α) {s t cs} (h : Bad t cs) :
    All (fun r => Bad r.2.2.1 r.2.2.2) (B.simulate (world H D) (s, t, cs)) :=
  all_simulate (h := world H D) (I := fun z => Bad z.2.1 z.2.2) (fun q ⟨s, t, cs⟩ hs => by
    cases q with
    | inl q =>
      rw [world, all_bind]
      exact all_of_forall (fun _ => Bad.mono hs (.refl _) (List.sublist_append_right _ _)) _
    | inr c =>
      rw [world, all_bind]
      exact (lazyE_sub c t).mono fun _ hr => Bad.mono hs hr (.refl _)) B h

theorem world_good (h : Sized H I wrong isCall ν b n) (B : Prog (S.cipher κ 128) α) (hB : B.Asks wrong 0) (s T t cs)
    (hs : I s) (hR : Rel T t cs) {f : α → Rat} (hf : ∀ a, 0 ≤ f a) :
    (B.simulate (world H drawPerm) (s, t, cs)).expect (fun r => ind (¬Bad r.2.2.1 r.2.2.2) * f r.1) ≤
      cexp T fun E => ((B.given E).simulate (real H E) s).expect fun r => f r.1 := by
  have zero (B : Prog (S.cipher κ 128) α) {s t cs} (hb : Bad t cs) :
      (B.simulate (world H drawPerm) (s, t, cs)).expect (fun r => ind (¬Bad r.2.2.1 r.2.2.2) * f r.1) ≤ 0 :=
    expect_le_on (bad_stays _ B hb) fun r hr => by rw [ind_false (not_not_intro hr), Rat.zero_mul]; exact Rat.le_refl
  induction B generalizing s T t cs with
  | pure a =>
    show ind _ * f a ≤ cexp T fun _ => f a
    rw [cexp_const hR.wf]
    have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (¬Bad t cs)) (hf a)
    rwa [Rat.one_mul] at this
  | unif m k ih =>
    simp only [given, simulate_unif, lift_unif, expect_unif, cexp_avg]
    exact avg_mono fun i => ih i (hB i) s T t cs hs hR
  | query q k ih =>
    cases q with
    | inl q =>
      have ⟨w, hB'⟩ := asks_zero hB
      simp only [given, simulate_query, lift_query, simulate_bind, simulate_ask, world, expect_bind, expect_pure]
      refine Rat.le_trans (expect_mono_on (g := fun r => ind (I r.1.2) * ((k r.1.1).simulate (world H drawPerm)
        (r.1.2, t, r.2 ++ cs)).expect (fun r => ind (¬Bad r.2.2.1 r.2.2.2) * f r.1)) (h.all drawPerm q s w hs)
        fun r hr => by rw [ind_true hr.1, Rat.one_mul]; exact Rat.le_refl) ?_
      refine call_good (H q s) (h.small q s w hs) [] T hR
        (F := fun a E => (((k a.1).given E).simulate (real H E) a.2).expect fun r => f r.1)
        (fun _ _ => expect_nonneg _ fun _ => hf _) (fun r T' h' => ?_) fun r hb => ?_
      all_goals by_cases hI : I r.1.2
      · rw [ind_true hI, Rat.one_mul]; exact ih _ (hB' _) _ _ _ _ hI h'
      · rw [ind_false hI, Rat.zero_mul]; exact cexp_nonneg fun _ => expect_nonneg _ fun _ => hf _
      · rw [ind_true hI, Rat.one_mul]; exact zero _ hb
      · rw [ind_false hI, Rat.zero_mul]; exact Rat.le_refl
    | inr c =>
      have wt : WF t := hR.wf.sublist hR.sub
      simp only [given, simulate_query, lift_query, pure_bind', world, expect_bind, expect_pure]
      cases hc : find c t with
      | some a =>
        rw [lazyE_hit hc, expect_pure]
        refine Rat.le_trans (ih a (asks_inr hB a) s T t cs hs hR) (cexp_mono fun E hE hA => ?_)
        rw [answer_of_find hE (fun e he => hA e (hR.sub.subset he)) hc]; exact Rat.le_refl
      | none =>
        simp only [lazyE, hc, expect_bind, expect_pure]
        refine step_le hR.wf c (used_nodup wt c) (used_length c t ▸ cnt_lt_of_none wt hc)
          (used_length c t ▸ hR.sub.countP_le)
          (F := fun a E => (((k a).given E).simulate (real H E) s).expect fun r => f r.1)
          (fun _ _ => expect_nonneg _ fun _ => hf _) (fun a _ h1 h2 => ih a (asks_inr hB a) s _ _ cs hs
            ⟨wf_mk hR.wf h1 h2, hR.sub.cons_cons _, fun e he => ?_⟩) fun a ha h1 => zero _ ?_
        · rcases List.mem_cons.1 he with rfl | he
          · exact .inl (.head _)
          · exact (hR.mem e he).imp (.tail _) id
        · obtain ⟨e, he, h2, h3⟩ := not_wf_mk h1
          have hk : (mk c a).k = c.key := by unfold mk; split <;> rfl
          rcases hR.mem e he with h' | ⟨c', hc', n1, n2, n3⟩
          · rcases h3 with h3 | h3
            · exact absurd h3.2 (find_none.1 hc e h' (h2.1 ▸ hk))
            · exact absurd (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨h', by simpa using h2.1 ▸ hk⟩, h3⟩) ha
          · exact .inl ⟨_, .head _, c', hc', h2.1.trans n1, 
              h2.2.imp (fun (h : (mk c a).x = e.x) => h ▸ n2) fun (h : (mk c a).y = e.y) => h ▸ n3⟩

end Faest.Ideal.Swap
