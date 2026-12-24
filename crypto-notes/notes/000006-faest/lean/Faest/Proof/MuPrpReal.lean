import Faest.Proof.TreeMuDefs
/-! The real side of the key hybrids, and their two ends. -/
namespace Faest
open Prog hiding pure bind

section generic
variable {S S' : Sig} {α β κ σ : Type}

theorem pr_simulate_embed (h : Handler S Sig.empty σ) (p : Prog Sig.empty α) (s : σ) :
    (p.embed : Prog S α).simulate h s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem pr_lift_embed (g : (q : S.Q) → Prog Sig.empty (S.R q)) (p : Prog Sig.empty α) :
    (p.embed : Prog S α).lift g = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem pr_atMost_embed {P : S.Q → Bool} (p : Prog Sig.empty α) : AtMost P (p.embed : Prog S α) 0 :=
  atMost_lift_zero (fun (e : Empty) => nomatch e) p

theorem pr_mapList_congr {f g : α → Prog S β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    mapList f l = mapList g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem pr_mapList_pure (f : α → β) (l : List α) :
    mapList (fun a => (Prog.pure (f a) : Prog S β)) l = .pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, ih]; rfl

theorem pr_mapList_zipIdx (f : α → Prog S β) (l : List α) (i : Nat) :
    mapList (fun a : α × Nat => f a.1) (l.zipIdx i) = mapList f l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [List.zipIdx_cons, mapList, ih]

theorem pr_avg_mapList_once [Enum κ] [Nonempty κ] {φ : κ → α → Prog Sig.empty β}
    {ψ : α → Prog Sig.empty β} {P : α → Prop} (h1 : ∀ k a, ¬P a → φ k a = ψ a)
    (h2 : ∀ a, P a → ∀ G, avg (fun k => (φ k a).expect G) = (ψ a).expect G) {l : List α}
    (hl : l.Pairwise fun a b => ¬(P a ∧ P b)) (G) :
    avg (fun k => (mapList (φ k) l).expect G) = (mapList ψ l).expect G := by
  induction l generalizing G with
  | nil => exact avg_const _
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    simp only [mapList, expect_bind]
    by_cases hp : P a
    · have : ∀ k, mapList (φ k) l = mapList ψ l := fun k =>
        pr_mapList_congr fun b hb => h1 k b fun hb' => ha b hb ⟨hp, hb'⟩
      simp only [this]; exact h2 a hp _
    · simp only [fun k => h1 k a hp]
      rw [← expect_avg_comm]
      exact congrArg _ (funext fun b => ih hl _)

theorem pr_atMost_mapList_once {p : S.Q → Bool} {f : α → Prog S β} {P : α → Prop} {n : Nat}
    {l : List α} (h1 : ∀ a ∈ l, ¬P a → AtMost p (f a) 0) (h2 : ∀ a ∈ l, AtMost p (f a) n)
    (hl : l.Pairwise fun a b => ¬(P a ∧ P b)) : AtMost p (mapList f l) n := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    by_cases hp : P a
    · have : AtMost p (mapList f l) 0 := by
        simpa using atMost_mapList (n := 0) fun b hb =>
          h1 b (by simp [hb]) fun hb' => ha b hb ⟨hp, hb'⟩
      exact (h2 a (by simp)).bind (m := 0) fun b => this.map _
    · have := (h1 a (by simp) hp).bind fun b =>
        (ih (fun b hb => h1 b (by simp [hb])) (fun b hb => h2 b (by simp [hb])) hl).map (b :: ·)
      simpa [mapList] using this

theorem pr_zipIdx_once (l : List α) (c : Nat) :
    l.zipIdx.Pairwise fun a b => ¬(a.2 = c ∧ b.2 = c) := by
  have : (l.zipIdx.map (·.2)).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  rw [List.Nodup, List.pairwise_map] at this
  exact this.imp fun h e => h (e.1.trans e.2.symm)
end generic

namespace Ctx
variable {C : Ctx}

/-- `prpHandler` with the oracle `E k`. -/
def realHyb (C : Ctx) (J : Nat) (k : C.Key) :
    (q : MuQ C) → Cache C.P.M × Nat → Prog Sig.empty (C.MuSig.R q × (Cache C.P.M × Nat))
  | .ro q, (c, n) => (lazyRO q c).bind fun r => .pure (r.1, (r.2, n))
  | .new mu sets, (c, n) => (bits 128).bind fun ivpre =>
      ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c).bind fun r =>
        (mapList (fun (sc : List (Nat × Nat) × Nat) =>
          if n * C.P.tau + sc.2 < J then unifSet sc.1
          else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then
            .pure (sc.1.map fun tj => C.E k (ivAdd r.1 tj.1 tj.2))
          else C.encSet r.1 sc.1) sets.zipIdx).bind
            fun blocks => .pure ((ivpre, blocks), (r.2, n + 1))

theorem lift_prpHandler (J : Nat) (k : C.Key) (q s) :
    (C.prpHandler J q s).lift (S := PrpSig) (S' := Sig.empty) (fun x => .pure (C.E k x)) =
      C.realHyb J k q s := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => simp only [prpHandler, realHyb, lift_bind, Prog.noOracle_eq, pr_lift_embed, lift_pure]
  | new mu sets =>
    simp only [prpHandler, realHyb, Bind.bind, Pure.pure, lift_bind, Prog.noOracle_eq,
      pr_lift_embed, lift_pure, lift_bits, lift_mapList]
    congr 1; funext ivpre; congr 1; funext r; congr 2; funext sc
    split
    · exact lift_unifSet _ _
    · split
      · rw [lift_mapList]; exact pr_mapList_pure _ _
      · rfl

/-- Call number `n` does not contain key `J`. -/
def NoSlot (C : Ctx) (J n : Nat) : Prop := ∀ c, c < C.P.tau → n * C.P.tau + c ≠ J
def Past (C : Ctx) (J n : Nat) : Prop := ∀ n', n ≤ n' → C.NoSlot J n'

theorem past_succ {J n : Nat} (h : ¬C.NoSlot J n) : C.Past J (n + 1) := by
  intro n' hn c hc e
  apply h; intro c' hc' e'
  have := Nat.mul_le_mul_right C.P.tau hn
  rw [Nat.succ_mul] at this; omega

theorem realHyb_noSlot {J : Nat} (k : C.Key) (q) {s : Cache C.P.M × Nat} (h : C.NoSlot J s.2) :
    C.realHyb J k q s = C.keyHyb J q s := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => rfl
  | new mu sets =>
    simp only [realHyb, keyHyb]
    congr 1; funext ivpre; congr 1; funext r; congr 2; funext sc
    rw [ite_eq_right fun e : _ ∧ _ => h _ e.2 e.1]

theorem all_realHyb (J : Nat) (k : C.Key) (q) (s : Cache C.P.M × Nat) :
    All (fun r => r.2.2 = s.2 + if C.isNew q then 1 else 0) (C.realHyb J k q s) := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => exact all_bind.2 (all_of_forall (fun _ => rfl) _)
  | new mu sets =>
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
      all_bind.2 (all_of_forall (fun _ => rfl) _)) _)) _)

theorem sim_realHyb_past {α : Type} {J : Nat} (k : C.Key) (p : Prog C.MuSig α) {s : Cache C.P.M × Nat}
    (h : C.Past J s.2) (f) :
    (p.simulate (C.realHyb J k) s).expect f = (p.simulate (C.keyHyb J) s).expect f :=
  expect_simulate_congr (I := fun s => C.Past J s.2)
    (fun q s hs => (all_realHyb J k q s).mono fun r hr n' hn => hs n' (by omega))
    (fun q s f hs => by rw [realHyb_noSlot k q (hs _ (Nat.le_refl _))]) p h f

theorem avg_realHyb (J : Nat) (q) (s : Cache C.P.M × Nat) (G) :
    avg (fun k => (C.realHyb J k q s).expect G) = (C.keyHyb J q s).expect G := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => exact avg_const (α := C.Key) ((C.keyHyb J (.ro q) (c, n)).expect G)
  | new mu sets =>
    simp only [realHyb, keyHyb, expect_bind]
    rw [← expect_avg_comm]; refine congrArg _ (funext fun ivpre => ?_)
    rw [← expect_avg_comm]; refine congrArg _ (funext fun r => ?_)
    refine pr_avg_mapList_once (κ := C.Key) (P := fun sc => sc.2 = J - n * C.P.tau) (fun k sc hp => ?_)
      (fun sc _ G => ?_) (pr_zipIdx_once _ _) _
    · rw [ite_eq_right fun e : _ ∧ _ => hp (by omega)]
    · split
      · exact avg_const _
      · split
        · simp only [encSet, expect_bind, expect_bits]
        · exact avg_const _

theorem avg_sim_realHyb {α : Type} (J : Nat) (p : Prog C.MuSig α) (s : Cache C.P.M × Nat) (f) :
    avg (fun k => (p.simulate (C.realHyb J k) s).expect f) = (p.simulate (C.keyHyb J) s).expect f := by
  induction p generalizing s with
  | pure a => exact avg_const _
  | unif n k ih =>
    simp only [simulate_unif, expect_unif]
    rw [avg_comm]; exact avg_congr fun i => ih i s
  | query q kont ih =>
    simp only [simulate_query, expect_bind]
    by_cases h : C.NoSlot J s.2
    · simp only [fun k => realHyb_noSlot k q h]
      rw [← expect_avg_comm]; exact congrArg _ (funext fun r => ih _ _)
    · cases q with
      | ro q =>
        have : ∀ k, C.realHyb J k (.ro q) s = C.keyHyb J (.ro q) s := fun _ => rfl
        simp only [this]
        rw [← expect_avg_comm]; exact congrArg _ (funext fun r => ih _ _)
      | new mu sets =>
        rw [← avg_realHyb]
        refine avg_congr fun k => expect_congr_on (all_realHyb J k _ s) fun r hr => ?_
        exact sim_realHyb_past k _ (by rw [hr]; exact past_succ h) f

theorem prpReal_prpAdv (B : Prog C.MuSig Bool) (J : Nat) : C.prpReal (C.prpAdv B J) = C.keyProb B J := by
  simp only [prpReal, prob_eq, expect_bind, expect_bits, prpAdv, lift_bind, lift_pure, lift_simulate,
    expect_pure, keyProb]
  rw [← avg_sim_realHyb J B]
  refine avg_congr fun k => ?_
  rw [← funext fun q => funext fun s => lift_prpHandler (C := C) J k q s]

/-! ### The ends -/

theorem keyHyb_eq {J : Nat} {b : Bool} (q : MuQ C) (c : Cache C.P.M) (n : Nat)
    (h : ∀ mu sets, q = .new mu sets → ∀ i, i < sets.length → (n * C.P.tau + i < J ↔ b = false)) :
    C.keyHyb J q (c, n) = ((C.muOracle b q).simulate lazyRO c).bind fun r =>
      .pure (r.1, (r.2, n + if C.isNew q then 1 else 0)) := by
  cases q with
  | ro q => exact congrArg (Prog.bind · _) (run_ask q c).symm
  | new mu sets =>
    have e : ∀ iv, (mapList (fun s => if b = true then C.encSet iv s else unifSet s) sets : Prog C.O _) =
        (mapList (fun s => if b = true then C.encSet iv s else unifSet s) sets).embed := fun iv => by
      refine Eq.trans ?_ (lift_mapList (S := Sig.empty) _ _ _).symm
      congr 1; funext s
      split
      · rfl
      · exact (lift_unifSet (S := Sig.empty) _ _).symm
    simp only [keyHyb, muOracle, Bind.bind, Pure.pure, simulate_bind, simulate_bits, e,
      pr_simulate_embed, simulate_pure, Prog.bind_assoc', Prog.pure_bind', isNew, ite_true]
    congr 1; funext ivpre; congr 1; funext r; congr 1
    rw [← pr_mapList_zipIdx _ sets 0]
    refine pr_mapList_congr fun sc hsc => ?_
    have := h mu sets rfl sc.2 (by simpa using List.snd_lt_of_mem_zipIdx hsc)
    cases b
    · rw [ite_eq_left (this.2 rfl)]; rfl
    · rw [ite_eq_right fun e => nomatch this.1 e]; rfl

theorem sim_keyHyb_zero {α : Type} (p : Prog C.MuSig α) (c n) (f : α → Rat) :
    (p.simulate (C.keyHyb 0) (c, n)).expect (fun r => f r.1) =
      wp (p.lift (C.muOracle true)) c fun r => f r.1 := by
  induction p generalizing c n with
  | pure a => rfl
  | unif j k ih => simp only [simulate_unif, expect_unif, lift_unif, wp_unif]; exact avg_congr fun i => ih i c n
  | query q k ih =>
    rw [simulate_query, keyHyb_eq (b := true) q c n (by simp), lift_query, wp_bind]
    simp only [expect_bind, expect_pure, ih]; rfl

theorem keyProb_zero (B : Prog C.MuSig Bool) : C.keyProb B 0 = probROM (B.lift (C.muOracle true)) := by
  rw [probROM_eq]; exact sim_keyHyb_zero B [] 0 fun b => ind (b = true)

theorem length_le_of_ok {m mu sets} (h : C.badNew m (.new mu sets) = false) :
    sets.length ≤ C.P.tau ∧ ∀ s ∈ sets, s.length ≤ m := by
  simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem atMost_bad_query {α : Type} {m} {q} {k : C.MuSig.R q → Prog C.MuSig α}
    (h : AtMost (C.badNew m) (.query q k) 0) : C.badNew m q = false ∧ ∀ r, AtMost (C.badNew m) (k r) 0 := by
  unfold AtMost at h
  split at h
  · omega
  · exact ⟨Bool.eq_false_iff.2 ‹_›, h⟩

theorem sim_keyHyb_last {α : Type} {qs m : Nat} (p : Prog C.MuSig α) (c n) {left : Nat}
    (h1 : p.AtMost C.isNew left) (h2 : p.AtMost (C.badNew m) 0) (hn : n + left ≤ qs) (f : α → Rat) :
    (p.simulate (C.keyHyb (C.P.tau * qs)) (c, n)).expect (fun r => f r.1) =
      wp (p.lift (C.muOracle false)) c fun r => f r.1 := by
  induction p generalizing c n left with
  | pure a => rfl
  | unif j k ih =>
    simp only [simulate_unif, expect_unif, lift_unif, wp_unif]
    exact avg_congr fun i => ih i c n (h1 i) (h2 i) hn
  | query q k ih =>
    have ⟨hb, h2⟩ := atMost_bad_query h2
    unfold AtMost at h1
    rw [simulate_query, keyHyb_eq (b := false) q c n ?_, lift_query, wp_bind]
    · simp only [expect_bind, expect_pure]
      refine congrArg _ (funext fun r => ?_)
      split at h1
      · rename_i hq; rw [ite_eq_left hq]; exact ih _ _ _ (h1.2 _) (h2 _) (by omega)
      · rename_i hq; rw [ite_eq_right hq]; exact ih _ _ _ (h1 _) (h2 _) (by omega)
    · rintro mu sets rfl i hi
      have := (length_le_of_ok hb).1
      have h3 : n + 1 ≤ qs := by simp only [isNew, ite_true] at h1; omega
      have := Nat.mul_le_mul_right C.P.tau h3
      rw [Nat.succ_mul, Nat.mul_comm qs] at this
      simp; omega

theorem keyProb_last {B : Prog C.MuSig Bool} {qs n} (hB : C.MuBounded B qs n) :
    C.keyProb B (C.P.tau * qs) = probROM (B.lift (C.muOracle false)) := by
  rw [probROM_eq]; exact sim_keyHyb_last B [] 0 hB.1 hB.2 (by omega) fun b => ind (b = true)

/-! ### Number of PRP queries -/

theorem all_prpHandler (J : Nat) (q) (s : Cache C.P.M × Nat) :
    All (fun r => r.2.2 = s.2 + if C.isNew q then 1 else 0) (C.prpHandler J q s) := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => exact all_bind.2 (all_of_forall (fun _ => rfl) _)
  | new mu sets =>
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
      all_bind.2 (all_of_forall (fun _ => rfl) _)) _)) _)

theorem atMost_unifSet {S : Sig} {p : S.Q → Bool} (s) : AtMost p (unifSet s : Prog S _) 0 := by
  simpa [unifSet] using atMost_mapList (p := p) (l := s) (n := 0) fun _ _ => atMost_bits 128 0

theorem atMost_prpHandler (J : Nat) (q) (s : Cache C.P.M × Nat) {m : Nat}
    (h : (C.isNew q = true → C.NoSlot J s.2) ∨ C.badNew m q = false) :
    (C.prpHandler J q s).AtMost (fun _ => true) m := by
  obtain ⟨c, n⟩ := s
  cases q with
  | ro q => exact ((pr_atMost_embed _).map _).mono (Nat.zero_le _)
  | new mu sets =>
    have : ∀ iv, AtMost (fun _ => true) (mapList (fun (sc : List (Nat × Nat) × Nat) =>
        if n * C.P.tau + sc.2 < J then unifSet sc.1
        else if n * C.P.tau + sc.2 = J ∧ sc.2 < C.P.tau then
          mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) sc.1
        else C.encSet iv sc.1) sets.zipIdx) m := fun iv => by
      refine pr_atMost_mapList_once (P := fun sc => sc.2 = J - n * C.P.tau) (fun sc _ hp => ?_)
        (fun sc hsc => ?_) (pr_zipIdx_once _ _)
      · rw [ite_eq_right fun e : _ ∧ _ => hp (by omega)]
        split
        · exact atMost_unifSet _
        · exact fun _ => trivial
      · split
        · exact (atMost_unifSet _).mono (Nat.zero_le _)
        · split
          · rename_i e
            rcases h with h | h
            · exact absurd e.1 (h rfl _ e.2)
            · refine (atMost_mapList (n := 1) fun tj _ => atMost_ask _).mono ?_
              simpa using (length_le_of_ok h).2 _ (List.fst_mem_of_mem_zipIdx hsc)
          · exact fun _ => trivial
    have := (atMost_bits (S := PrpSig) (p := fun _ => true) 128 0).bind fun ivpre =>
      (pr_atMost_embed ((C.hash .H4 (C.zH4 ivpre mu) 128).simulate lazyRO c)).bind fun r =>
        (this r.1).map fun blocks => ((ivpre, blocks), (r.2, n + 1))
    rw [Nat.zero_add, Nat.zero_add] at this
    exact this

theorem atMost_sim_past {α : Type} {J : Nat} (p : Prog C.MuSig α) {s : Cache C.P.M × Nat}
    (h : C.Past J s.2) : (p.simulate (C.prpHandler J) s).AtMost (fun _ => true) 0 := by
  induction p generalizing s with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i h
  | query q k ih =>
    exact (atMost_prpHandler J q s (m := 0) (.inl fun _ => h _ (Nat.le_refl _))).bind_on (m := 0)
      (all_prpHandler J q s) fun r hr => ih _ fun n' hn => h n' (by omega)

theorem atMost_sim_prp {α : Type} {m : Nat} (J : Nat) (p : Prog C.MuSig α) (s : Cache C.P.M × Nat)
    (h : p.AtMost (C.badNew m) 0) : (p.simulate (C.prpHandler J) s).AtMost (fun _ => true) m := by
  induction p generalizing s with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i s (h i)
  | query q k ih =>
    have ⟨hb, h2⟩ := atMost_bad_query h
    by_cases hs : C.isNew q = true → C.NoSlot J s.2
    · simpa using (atMost_prpHandler J q s (m := 0) (.inl hs)).bind fun r => ih r.1 r.2 (h2 _)
    · have ⟨hq, hs⟩ := Classical.not_imp.1 hs
      exact (atMost_prpHandler J q s (.inr hb)).bind_on (m := 0) (all_prpHandler J q s) fun r hr =>
        atMost_sim_past _ (by rw [hr, ite_eq_left hq]; exact past_succ hs)

theorem prpAdv_atMost {B : Prog C.MuSig Bool} {n} (hB : B.AtMost (C.badNew n) 0) (J : Nat) :
    (C.prpAdv B J).AtMost (fun _ => true) n := (atMost_sim_prp J B _ hB).map _

end Ctx
end Faest
