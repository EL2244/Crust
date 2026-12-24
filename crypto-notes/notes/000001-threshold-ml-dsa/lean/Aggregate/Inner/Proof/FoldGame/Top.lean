import Aggregate.Inner.Statement.FoldGame
import Aggregate.Outer.Proof.ClaimFold.Stack
import Aggregate.Outer.Proof.Fold.Samples
import Aggregate.Outer.Proof.MessageClaim.Top
import Aggregate.Outer.Proof.Oracle.Unique
open Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.FoldGame

variable {T : Sorts} {E : Type} [Field E] [Fintype E] {F : Reader T E} {G : Game T}
  {D : DB (Cell T) T.Val}

theorem linked_iff : ∀ {ch : Chain T}, (foldGame F G).Linked D ch ↔ G.Linked D ch
  | .first _ => Iff.rfl
  | .next ch _ _ => and_congr (linked_iff (ch := ch)) Iff.rfl

theorem resolves_inner {st : Start T} (h : G.inner st) {p dg ws} :
    (foldGame F G).Resolves D st p dg ws ↔ G.Resolves D st p dg ws := by
  simp [Game.Resolves, foldGame, h]

theorem points_inner {ch : Chain T} (h : G.inner ch.start) {p dg} :
    (foldGame F G).Points D ch p dg ↔ G.Points D ch p dg := by
  have caps : ∀ pre ∈ ch.prefixes, (foldGame F G).caps pre = G.caps pre := fun pre hp => by
    simp [foldGame, Chain.start_of_mem_prefixes hp, h]
  constructor
  · intro hp
    induction hp with
    | cap hpre he => exact .cap hpre (caps _ hpre ▸ he)
    | kid _ hr hk ih => exact .kid ih ((resolves_inner h).1 hr) hk
  · intro hp
    induction hp with
    | cap hpre he => exact .cap hpre ((caps _ hpre).symm ▸ he)
    | kid _ hr hk ih => exact .kid ih ((resolves_inner h).2 hr) hk

theorem words_inner {ch : Chain T} (h : G.inner ch.start) :
    (foldGame F G).words D ch = G.words D ch := by
  funext p; ext ws
  simp only [Game.words, Set.mem_ofPred_eq, points_inner h, resolves_inner h]

theorem fit_inner {st : Start T} (h : G.inner st) {ρ} : (foldGame F G).Fit st ρ ↔ G.Fit st ρ := by
  simp [Game.Fit, foldGame, h]

theorem msgLists_inner {st : Start T} (h : G.inner st) : (foldGame F G).msgLists D st = G.msgLists D st := by
  funext i; ext ρ
  simp only [Game.msgLists, Set.mem_ofPred_eq, fit_inner h]
  simp [foldGame, h]

theorem view_inner {ch : Chain T} (h : G.inner ch.start) :
    (foldGame F G).view D ch = G.view D ch := by
  simp only [Game.view, words_inner h, msgLists_inner h]

theorem comIs_inner {st : Start T} (h : G.inner st) {com} :
    (foldGame F G).ComIs D st com ↔ G.ComIs D st com := by
  simp only [Game.ComIs, words_inner (ch := .first st) h]
  rfl

theorem ready_inner {ch : Chain T} (h : G.inner ch.start) :
    (foldGame F G).Ready D ch ↔ G.Ready D ch := by
  simp only [Game.Ready, linked_iff, msgLists_inner h, comIs_inner h]
  simp [foldGame, h]

theorem named_inner {st : Start T} (h : G.inner st) {l} :
    (foldGame F G).Named D st l ↔ G.Named D st l := by
  simp only [Game.Named, msgLists_inner h]
  simp [foldGame, h]

omit [Field E] [Fintype E] in
theorem admits_of_fold {st : Start T} {f} (h : f ∈ F.fold st) : F.Admits st f := by
  unfold Reader.fold at h
  split_ifs at h with he
  · cases h; exact he.choose_spec
  · cases h

omit [Field E] [Fintype E] in
theorem admits_unique (keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s')
    {st : Start T} {f f'} (h : F.Admits st f) (h' : F.Admits st f') : f = f' := by
  have e := h.2.2.1.symm.trans h'.2.2.1
  simp only [Option.some.injEq, Opening.mk.injEq] at e
  have hs := keys _ h.2.1 _ h'.2.1 e.2.1
  cases f; cases f'
  simp only at hs e
  rw [hs, e.2.2.1, e.2.2.2]

omit [Field E] [Fintype E] in
theorem fold_of_admits (keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s')
    {st : Start T} {f} (h : F.Admits st f) : f ∈ F.fold st := by
  have he : ∃ f, F.Admits st f := ⟨f, h⟩
  unfold Reader.fold
  rw [dif_pos he, admits_unique keys he.choose_spec h]
  rfl

omit [Fintype E] in
theorem g_congr (f : Fold T E) {R R' : ℕ → MsgList} (h : ∀ c < f.k, R c = R' c) : f.g R = f.g R' := by
  have : mtEntries (E := E) f.ln f.k (fun c => word (R c)) =
      mtEntries f.ln f.k fun c => word (R' c) := by
    unfold mtEntries
    refine List.flatMap_congr fun c hc => ?_
    simp only [h c (List.mem_range.1 hc)]
  funext x
  simp only [Fold.g, table, this]

theorem chance_draw [Fintype T.Val]
    (hu : ∀ e, chance {u | F.draw u = e} = 1 / Fintype.card E) (B : Set E) (n : ℕ)
    (hB : Pr (PMF.uniformOfFintype E) B ≤ line E n) :
    chance {u | F.draw u ∈ B} ≤ (n : ℚ) / Fintype.card E := by
  have hn : B.toFinset.card ≤ n := by
    unfold Pr line at hB
    rw [PMF.toOuterMeasure_uniformOfFintype_apply,
      ENNReal.div_le_iff_le_mul (by simp) (by simp),
      ENNReal.div_mul_cancel (by simp) (by simp)] at hB
    rw [Set.toFinset_card]
    convert (Nat.cast_le (α := ENNReal)).1 hB
  refine (chance_le_card_mul B.toFinset (fun e => {u | F.draw u = e}) (p := 1 / Fintype.card E)
    (fun u hu => ⟨_, Set.mem_toFinset.2 hu, rfl⟩) fun e _ => (hu e).le).trans ?_
  rw [mul_one_div]
  gcongr

section Rules
variable [Fintype T.Val] {N : Nums}

theorem code_fold (hF : F.Ok G N) {st : Start T} (h : ¬ G.inner st) {ρ ρ'}
    (h1 : (foldGame F G).Fit st ρ) (h2 : (foldGame F G).Fit st ρ') (he : G.code ρ = G.code ρ') :
    ρ = ρ' := by
  simp only [Game.Fit, foldGame, h, if_false] at h1 h2
  cases hf : F.fold st with
  | none => rw [hf] at h1; simp only [Option.elim] at h1; omega
  | some f =>
    rw [hf] at h1 h2
    simp only [Option.elim] at h1 h2
    obtain ⟨ok, -, -, hc⟩ := hF.systems _ (admits_of_fold hf).2.1
    have small := ok.2.2.2.2.2.2
    have fits : ∀ l : List T.Txt, l.length ≤ 2 ^ f.ln - 16 → Fits (l.map F.bytes) := fun l hl =>
      ⟨by rw [List.length_map]; exact lt_of_le_of_lt hl small, fun m hm => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm; exact hF.bytes.2 t⟩
    have e := message_code _ _ (fits ρ h1.2.1) (fits ρ' h2.2.1)
      (by rw [← hc ρ h1.2.1, ← hc ρ' h2.2.1, he])
    exact List.map_injective_iff.2 hF.bytes.1 e

theorem g_named (hF : F.Ok G N) (hst : ¬ (foldGame F G).system.ST D) {ch : Chain T}
    (h : ¬ G.inner ch.start) {f} (hf : f ∈ F.fold ch.start) {l}
    (hl : (foldGame F G).Named D ch.start l) :
    f.g (defined F ((foldGame F G).view D ch)) = f.g (named F l) := by
  refine g_congr f fun c hc => ?_
  have hf' : F.fold ch.start = some f := hf
  have len : l.length = f.k := by
    have := hl.1
    simp only [foldGame, h, if_false, hf', Option.elim] at this
    rw [this, (admits_of_fold hf).2.2.2]
  have hc' : c < l.length := len ▸ hc
  have mem := hl.2 c l[c] (List.getElem?_eq_getElem hc')
  have ne : (((foldGame F G).view D ch).msgLists c).Nonempty := ⟨_, mem⟩
  have e : ne.some = l[c] :=
    code_fold hF h ne.some_mem.1 mem.1 (Game.msgList_cell_unique hst ne.some_mem mem)
  simp only [defined, dif_pos ne, e, named, List.getD_eq_getElem _ _ hc']

variable [CharP E 2]

omit [Fintype T.Val] in
theorem lines_of_false {f : Fold T E} (ok : f.toPinned.Ok) (R : ℕ → MsgList)
    (h : ∃ j, ¬ Holds (f.g R) (f.P j, f.v j)) :
    Lines (6 * f.k) (f.g R) (afterGamma f.S (zOf f.MU f.M f.Cz) (order f.MU f.M f.Cz) f.P f.v) := by
  obtain ⟨hk, hln, hCz, hM, hkey, hS, -⟩ := ok
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have held : ∀ j : Fin (6 * f.k), Held (zOf f.MU f.M f.Cz) (f.P j) := fun j =>
    (message_claim E f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key (fun c => word (R c)) (j / 6)
      (f.inners (j / 6)) hk4 (by have := j.isLt; omega) hln hCz hM hkey).2.2 (j % 6)
      (Nat.mod_lt _ (by norm_num))
  exact ((many_many E f.MU f.M f.Cz (6 * f.k) f.key (mtEntries f.ln f.k fun c => word (R c)) f.S
    f.P f.v hCz hM hS held).2 h).1

theorem rules_fold (hG : Rules G N) (hF : F.Ok G N) : Rules (foldGame F G) N where
  digs := hG.digs
  cvs := hG.cvs
  code st ρ ρ' h1 h2 he := by
    by_cases h : G.inner st
    · exact hG.code st ρ ρ' ((fit_inner h).1 h1) ((fit_inner h).1 h2) he
    · exact code_fold hF h h1 h2 he
  apart st p lab l hs := by
    by_cases h : G.inner st
    · exact hG.apart st p lab l (by simpa [foldGame, h] using hs)
    · simp [foldGame, h] at hs
  fields := ⟨fun ch => by
    by_cases h : G.inner ch.start
    · simpa [foldGame, h] using hG.fields.1 ch
    · simp [foldGame, h], hG.fields.2⟩
  rounds ch hr := by
    by_cases h : G.inner ch.start
    · have := hG.rounds ch (by simpa [foldGame, h] using hr)
      exact ⟨this.1, fun pre hp => by
        simpa [foldGame, Chain.start_of_mem_prefixes hp, h] using this.2 pre hp⟩
    · simp only [foldGame, h, if_false] at hr
      obtain ⟨f, hf, hlen⟩ := hr
      obtain ⟨ok, -, hR, -⟩ := hF.systems _ (admits_of_fold hf).2.1
      have hl := order_length (MU := f.MU) (M := f.M) (Cz := f.Cz) ok.2.2.1 ok.2.2.2.1
      refine ⟨by omega, fun pre hp => ?_⟩
      have hs := Chain.start_of_mem_prefixes hp
      simp only [foldGame, hs, h, if_false]
      exact ⟨f, hf, (Chain.round_le_of_mem_prefixes hp).trans hlen⟩
  places ch hr := by
    by_cases h : G.inner ch.start
    · have := hG.places ch (by simpa [foldGame, h] using hr)
      simpa [foldGame, h] using And.intro this.1 (this.2.1 h)
    · simp only [foldGame, h, if_false] at hr
      obtain ⟨f, hf, -⟩ := hr
      have hf' : F.fold ch.start = some f := hf
      have hk := (hF.systems _ (admits_of_fold hf).2.1).1.1
      have hd := (admits_of_fold hf).2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      simp [foldGame, h, hf']
      omega
  comFirst := hG.comFirst
  doomFirst D st hst hr hx := by
    by_cases h : G.inner st
    · rw [view_inner (ch := .first st) h] at hx ⊢
      have := hG.doomFirst D st hst ((ready_inner (ch := .first st) h).1 hr)
        (by simpa [foldGame, Game.view, Chain.start, h] using hx)
      simpa [foldGame, Game.view, Chain.start, h] using this
    · have hrun := hr.2.1
      simp only [foldGame, Chain.start, h, if_false] at hrun
      obtain ⟨f, hf, -⟩ := hrun
      have hx' : ∃ j, ¬ Holds (f.g (defined F ((foldGame F G).view D (.first st))))
          (f.P j, f.v j) := by
        by_contra hn
        exact hx ((if_neg h).mpr ⟨f, hf, fun j => not_not.1 fun hj => hn ⟨j, hj⟩⟩)
      exact (if_neg h).mpr ⟨f, hf, (lines_of_false (hF.systems _ (admits_of_fold hf).2.1).1 _ hx').1⟩
  doomKeeps D ch k m u hst hr hu ha := by
    by_cases h : G.inner ch.start
    · rw [view_inner h] at ha
      rw [view_inner (ch := .next ch k m) h]
      have := hG.doomKeeps D ch k m u hst ((ready_inner (ch := .next ch k m) h).1 hr) hu
        ((if_pos h).mp ha)
      exact (if_pos h).mpr this
    · obtain ⟨f, hf, hd⟩ := (if_neg h).mp ha
      refine (if_neg h).mpr ⟨f, hf, ?_⟩
      have hd' : Doomed (line E 2) (Holds (f.g (defined F ((foldGame F G).view D ch))))
          (rounds f.S (state F f ch (ch.vals D) (F.draw u)).γ f.P
            (state F f ch (ch.vals D) (F.draw u)).todo (state F f ch (ch.vals D) (F.draw u)).Q
            (state F f ch (ch.vals D) (F.draw u)).claim) := hd
      have hdef : defined F ((foldGame F G).view D (.next ch k m)) =
          defined F ((foldGame F G).view D ch) := rfl
      simp only [doomedAfter, hdef]
      simp only [Game.view, state, Chain.vals, List.tail_cons, List.headD_cons, hu, Option.elim,
        roots] at hd' ⊢
      generalize state F f ch (ch.vals D) (F.draw u) = s at hd' ⊢
      obtain ⟨γ, todo, Q, c⟩ := s
      cases todo with
      | nil => simp only at hd' ⊢; simp [hd', Pr]
      | cons x xs =>
        have step := hd' (F.pair m)
        simp only [chalE, doomed_chal] at step
        dsimp only
        convert step
  doomRefuses D r u hst hr hl ho ha hacc := by
    by_cases h : G.inner r.chain.start
    · rw [view_inner h] at ha
      rw [words_inner h] at ho
      exact hG.doomRefuses D r u hst ((ready_inner h).1 hr) ((named_inner h).1 hl) ho
        ((if_pos h).mp ha) ((if_pos h).mp hacc)
    · obtain ⟨f, hf, hd⟩ := (if_neg h).mp ha
      obtain ⟨f', hf', ht, v, hv, htrue⟩ := (if_neg h).mp hacc
      cases admits_unique hF.keys (admits_of_fold hf) hf'
      have hd' : Doomed (line E 2) (Holds (f.g (defined F ((foldGame F G).view D r.chain))))
          (rounds f.S (state F f r.chain (r.chain.vals D) (F.draw u)).γ f.P
            (state F f r.chain (r.chain.vals D) (F.draw u)).todo
            (state F f r.chain (r.chain.vals D) (F.draw u)).Q
            (state F f r.chain (r.chain.vals D) (F.draw u)).claim) := hd
      rw [ht, g_named hF hst h hf hl] at hd'
      exact doomed_check.1 (hd' v) hv htrue
  doomLine D ch hst hr hb hx := by
    by_cases h : G.inner ch.start
    · rw [view_inner h] at hb ⊢
      rw [view_inner (ch := .first ch.start) h] at hx
      have := hG.doomLine D ch hst ((ready_inner h).1 hr) ((if_pos h).mp hb)
        fun hh => hx ((if_pos h).mpr hh)
      simpa [foldGame, Game.view, h] using this
    · obtain ⟨f, hf, hp⟩ := (if_neg h).mp hb
      have hf' : F.fold ch.start = some f := hf
      have hline : (foldGame F G).line ch = (roots f ch : ℚ) / Fintype.card E := by
        simp [foldGame, h, hf']
      rw [hline]
      refine (chance_mono fun u hu => ?_).trans (chance_draw hF.uniform _ _ hp)
      exact fun hd => hu ((if_neg h).mpr ⟨f, hf, hd⟩)
  lines ch := by
    by_cases h : G.inner ch.start
    · simpa [foldGame, h] using hG.lines ch
    · simp only [foldGame, h, if_false]
      refine ⟨by cases F.fold ch.start <;> simp only [Option.elim] <;> positivity, ?_⟩
      rintro ⟨f, hf, -⟩
      have hf' : F.fold ch.start = some f := hf
      obtain ⟨ok, hκ, -⟩ := hF.systems _ (admits_of_fold hf).2.1
      have hk := ok.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      have : roots f ch ≤ 6 * f.k - 1 := by cases ch <;> simp only [roots] <;> omega
      rw [hf']
      refine le_trans ?_ hκ
      simp only [Option.elim]
      gcongr
  extGives D st com l hst hr hc hl hx := by
    by_cases h : G.inner st
    · rw [view_inner (ch := .first st) h] at hx
      exact (if_pos h).mpr (hG.extGives D st com l hst ((ready_inner (ch := .first st) h).1 hr)
        ((comIs_inner h).1 hc) ((named_inner h).1 hl) ((if_pos h).mp hx))
    · obtain ⟨f, hf, ht⟩ := (if_neg h).mp hx
      rw [g_named (ch := .first st) hF hst h hf hl] at ht
      exact (if_neg h).mpr ⟨f, hf, ht⟩

theorem miss_of_miss (hF : F.Ok G N) (h : Miss F G D) : (foldGame F G).Miss D := by
  rcases h with h | ⟨r, hacc, h⟩
  · exact Or.inl h
  refine Or.inr ⟨r, hacc, fun hh => ?_⟩
  by_cases hl : G.inner r.chain.start
  · exact (if_pos hl).mp h ((if_pos hl).mp hh)
  obtain ⟨f, hf, c, hc, hbad⟩ := (if_neg hl).mp h
  obtain ⟨f', hf', htrue⟩ := (if_neg hl).mp hh
  cases admits_unique hF.keys hf (admits_of_fold hf')
  obtain ⟨hk, hln, hCz, hM, hkey, -⟩ := (hF.systems _ hf.2.1).1
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have six := message_claim E f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key
    (fun c => word (named F r.named c)) c (f.inners c) hk4 hc hln hCz hM hkey
  rcases hbad with hb | ⟨i, hi, hb⟩
  · refine hb (six.1.1 ?_)
    simpa only [Fold.g, Fold.P, Fold.v, show (6 * c + 5) / 6 = c by omega,
      show (6 * c + 5) % 6 = 5 by omega] using htrue ⟨6 * c + 5, by omega⟩
  · refine hb ((six.2.1 i hi).1 ?_)
    simpa only [Fold.g, Fold.P, Fold.v, show (6 * c + i) / 6 = c by omega,
      show (6 * c + i) % 6 = i by omega] using htrue ⟨6 * c + i, by omega⟩

end Rules

section Bounds
variable {C V Mem : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype Mem] [AddCommGroup V]

theorem score_mono (h : C → V) {a a' : DB C V → ℝ} (c : DB C V → C → ℝ) (ha : ∀ D, a D ≤ a' D) :
    ∀ (P : Prog C V Mem K) ψ D, P.score h a c ψ D ≤ P.score h a' c ψ D
  | .stop, ψ, D => mul_le_mul_of_nonneg_right (ha D) (by unfold mass; positivity)
  | .call x nx, ψ, D => add_le_add le_rfl (score_mono h c ha (nx (h x)) ψ _)
  | .layer _ nx, _, D => score_mono h c ha nx _ D
  | .act _ _ nx, _, D => Finset.sum_le_sum fun o _ => score_mono h c ha (nx o) _ D

theorem prob_mono (P : Prog C V Mem K) (ψ : Reg C V Mem K → ℂ) {A B : DB C V → Prop}
    (hAB : ∀ D, A D → B D) : P.prob ψ A ≤ P.prob ψ B := by
  unfold Prog.prob Prog.mean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => score_mono h _ (fun D => ?_) P ψ _)
    (by positivity)
  by_cases hA : A D
  · simp [hA, hAB D hA]
  · simp only [hA, if_false]; split_ifs <;> norm_num

end Bounds

theorem bounds_of (def_ : DefineStmt) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val]
    [CharP E 2] {N : Nums} (hR : Rules (foldGame F G) N) (hF : F.Ok G N) (hN : N.Ok) :
    Bounds F G N := by
  intro Mem _ K luck P ψ q d n hc hcap hm
  have := def_ T Mem K (foldGame F G) N luck P ψ q d n hR hN hc hcap hm
  have le := prob_mono P ψ fun D (h : Miss F G D) => miss_of_miss hF h
  exact ⟨fun hl a e ha he => le.trans (this.1 hl a e ha he), fun hq => le.trans (this.2 hq)⟩

def idle (G : Game T) : Game T :=
  { noLeaves G with
    runs := fun _ => False, room := fun _ => 0, shape := fun _ _ => none, caps := fun _ => [],
    line := fun _ => 0 }

theorem rules_idle [Fintype T.Val] {N : Nums} (hd : ∀ d, chance {u | G.dig u = d} ≤ N.r2)
    (hc : ∀ k, chance {u | G.cv u = k} ≤ N.cc) : Rules (idle G) N where
  digs := hd
  cvs := hc
  code _ ρ _ h1 _ _ := by have a := h1.1; have b : ρ.length ≤ 0 := h1.2.1; omega
  apart _ _ _ _ h := by cases h
  fields := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  rounds _ h := h.elim
  places _ h := h.elim
  comFirst _ _ h := h.elim
  doomFirst _ _ _ h := h.2.1.elim
  doomKeeps _ _ _ _ _ _ h := h.2.1.elim
  doomRefuses _ _ _ _ h := h.2.1.elim
  doomLine _ _ _ h := h.2.1.elim
  lines _ := ⟨le_rfl, fun h => h.elim⟩
  extGives _ _ _ _ _ h := h.2.1.elim

theorem foldGame_idle : foldGame F (idle G) = foldGame F (noLeaves G) := by
  simp [foldGame, idle, noLeaves]

theorem rules_alone [Fintype T.Val] [CharP E 2] {N : Nums}
    (hd : ∀ d, chance {u | G.dig u = d} ≤ N.r2) (hc : ∀ k, chance {u | G.cv u = k} ≤ N.cc)
    (hF : F.Ok G N) : Rules (foldGame F (noLeaves G)) N :=
  foldGame_idle (F := F) (G := G) ▸
    rules_fold (rules_idle hd hc) ⟨hF.uniform, hF.bytes, hF.keys, hF.systems⟩

theorem fold_rules : FoldRulesStmt := fun _ _ _ _ _ _ _ _ _ hG hF => rules_fold hG hF

theorem fold_define_of (def_ : DefineStmt) : FoldDefineStmt :=
  fun _ _ _ _ _ _ _ _ _ _ _ hG hF hN => bounds_of def_ (rules_fold hG hF) hF hN

theorem fold_alone_of (def_ : DefineStmt) : FoldAloneStmt :=
  fun _ _ _ _ _ _ _ _ _ _ _ hd hc hF hN =>
    ⟨rules_alone hd hc hF, bounds_of def_ (rules_alone hd hc hF)
      ⟨hF.uniform, hF.bytes, hF.keys, hF.systems⟩ hN⟩

theorem fold_pins : FoldPinsStmt := by
  refine ⟨fun n0 h => ⟨by simp only [tableOne]; positivity, by simp only [tableOne]; positivity,
    by
      simp only [tableOne]
      rw [show (2 : ℚ) ^ 507 = 2 ^ 448 * 2 ^ 59 by rw [← pow_add], mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      gcongr
      norm_num,
    by simp only [tableOne]; norm_num, h⟩, ?_⟩
  intro MU M Cz ln mu sl cut n0 h
  obtain ⟨-, hC, hM, -⟩ := message_pins MU M Cz ln mu sl cut h
  refine ⟨by rw [order_length hC hM], ?_, ?_, ?_⟩
  · simp only [pins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢; omega
  · simp only [pins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, tableOne] at h ⊢
    omega
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp only [tableOne] <;> norm_num

end Aggregate.Iop.FoldGame
