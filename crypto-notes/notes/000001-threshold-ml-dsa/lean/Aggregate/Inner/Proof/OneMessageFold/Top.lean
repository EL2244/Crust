import Aggregate.Inner.Statement.OneMessageFold
import Aggregate.Outer.Proof.Oracle.End
open Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageFold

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
  have e := h.2.2.symm.trans h'.2.2
  simp only [Option.some.injEq, Opening.mk.injEq] at e
  have hs := keys _ h.2.1 _ h'.2.1 e.2.1
  cases f; cases f'
  simp only at hs e
  rw [hs, e.2.2]

omit [Field E] [Fintype E] in
theorem fold_of_admits (keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s')
    {st : Start T} {f} (h : F.Admits st f) : f ∈ F.fold st := by
  have he : ∃ f, F.Admits st f := ⟨f, h⟩
  unfold Reader.fold
  rw [dif_pos he, admits_unique keys he.choose_spec h]
  rfl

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

variable [CharP E 2]

omit [Fintype E] [CharP E 2] in
theorem held_five (MU M Cz ln c : ℕ) (L : InnerClaims E) {i : ℕ} (hi : i < 5) :
    Held (zOf MU M Cz) (claim MU M Cz ln c L i).1 := by
  interval_cases i <;> simp only [claim] <;> norm_num <;> apply held_point <;>
    first | omega | (simp [bits, bit]; try decide)

omit [Fintype T.Val] in
theorem lines_of_false {f : Fold T E} (ok : f.toPinned.Ok) (h : ∃ j, ¬ Holds f.g (f.P j, f.v j)) :
    Lines (5 * f.k) f.g (afterGamma f.S (zOf f.MU f.M f.Cz) (order f.MU f.M f.Cz) f.P f.v) := by
  obtain ⟨-, hCz, hM, hS⟩ := ok
  have e : (fun x => entrySum f.MU f.M f.key x + entrySum f.MU f.M [] x) = f.g := by
    funext x; simp [Fold.g, entrySum]
  have := (many_many E f.MU f.M f.Cz (5 * f.k) f.key [] f.S f.P f.v hCz hM hS
    fun j => held_five _ _ _ _ _ _ (Nat.mod_lt _ (by norm_num))).2
  rw [e] at this
  exact (this h).1

theorem rules_fold (hG : Rules G N) (hF : F.Ok N) : Rules (foldGame F G) N where
  digs := hG.digs
  cvs := hG.cvs
  code st ρ ρ' h1 h2 he := by
    by_cases h : G.inner st
    · exact hG.code st ρ ρ' ((fit_inner h).1 h1) ((fit_inner h).1 h2) he
    · have a := h1.1
      have b : ρ.length ≤ 0 := by simpa [foldGame, h] using h1.2.1
      omega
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
      obtain ⟨ok, -, hR⟩ := hF.systems _ (admits_of_fold hf).2.1
      have hl := order_length (MU := f.MU) (M := f.M) (Cz := f.Cz) ok.2.1 ok.2.2.1
      refine ⟨by omega, fun pre hp => ?_⟩
      have hs := Chain.start_of_mem_prefixes hp
      simp only [foldGame, hs, h, if_false]
      exact ⟨f, hf, (Chain.round_le_of_mem_prefixes hp).trans hlen⟩
  places ch hr := by
    by_cases h : G.inner ch.start
    · have := hG.places ch (by simpa [foldGame, h] using hr)
      simpa [foldGame, h] using And.intro this.1 (this.2.1 h)
    · simp [foldGame, h]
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
      have hx' : ∃ j, ¬ Holds f.g (f.P j, f.v j) := by
        by_contra hn
        exact hx ((if_neg h).mpr ⟨f, hf, fun j => not_not.1 fun hj => hn ⟨j, hj⟩⟩)
      exact (if_neg h).mpr ⟨f, hf, (lines_of_false (hF.systems _ (admits_of_fold hf).2.1).1 hx').1⟩
  doomKeeps D ch k m u hst hr hu ha := by
    by_cases h : G.inner ch.start
    · rw [view_inner h] at ha
      rw [view_inner (ch := .next ch k m) h]
      have := hG.doomKeeps D ch k m u hst ((ready_inner (ch := .next ch k m) h).1 hr) hu
        ((if_pos h).mp ha)
      exact (if_pos h).mpr this
    · obtain ⟨f, hf, hd⟩ := (if_neg h).mp ha
      refine (if_neg h).mpr ⟨f, hf, ?_⟩
      have hd' : Doomed (line E 2) (Holds f.g)
          (rounds f.S (state F f ch (ch.vals D) (F.draw u)).γ f.P
            (state F f ch (ch.vals D) (F.draw u)).todo (state F f ch (ch.vals D) (F.draw u)).Q
            (state F f ch (ch.vals D) (F.draw u)).claim) := hd
      simp only [doomedAfter]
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
      have hd' : Doomed (line E 2) (Holds f.g)
          (rounds f.S (state F f r.chain (r.chain.vals D) (F.draw u)).γ f.P
            (state F f r.chain (r.chain.vals D) (F.draw u)).todo
            (state F f r.chain (r.chain.vals D) (F.draw u)).Q
            (state F f r.chain (r.chain.vals D) (F.draw u)).claim) := hd
      rw [ht] at hd'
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
      have : roots f ch ≤ 5 * f.k - 1 := by cases ch <;> simp only [roots] <;> omega
      rw [hf']
      refine le_trans ?_ hκ
      simp only [Option.elim]
      gcongr
  extGives D st com l hst hr hc hl hx := by
    by_cases h : G.inner st
    · rw [view_inner (ch := .first st) h] at hx
      exact (if_pos h).mpr (hG.extGives D st com l hst ((ready_inner (ch := .first st) h).1 hr)
        ((comIs_inner h).1 hc) ((named_inner h).1 hl) ((if_pos h).mp hx))
    · exact (if_neg h).mpr ((if_neg h).mp hx)

omit [CharP E 2] in
theorem miss_of_miss (hF : F.Ok N) (h : Miss F G D) : (foldGame F G).Miss D := by
  rcases h with h | ⟨r, hacc, h⟩
  · exact Or.inl h
  refine Or.inr ⟨r, hacc, fun hh => ?_⟩
  by_cases hl : G.inner r.chain.start
  · exact (if_pos hl).mp h ((if_pos hl).mp hh)
  obtain ⟨f, hf, c, hc, i, hi, hb⟩ := (if_neg hl).mp h
  obtain ⟨f', hf', htrue⟩ := (if_neg hl).mp hh
  cases admits_unique hF.keys hf (admits_of_fold hf')
  refine hb ?_
  simpa only [Fold.g, Fold.P, Fold.v, show (5 * c + i) / 5 = c by omega,
    show (5 * c + i) % 5 = i by omega] using htrue ⟨5 * c + i, by omega⟩

end Rules

theorem fold5_rules : FoldRulesStmt := fun _ _ _ _ _ _ _ _ _ hG hF => rules_fold hG hF

theorem fold5_define : FoldDefineStmt := by
  intro T _ _ _ E _ _ _ G F N hG hF hN Mem _ K luck P ψ q d n hc hcap hm
  have hR := rules_fold hG hF
  have le := FoldGame.prob_mono P ψ fun D (h : Miss F G D) => miss_of_miss hF h
  exact ⟨fun a e ha he => le.trans (OracleEnd.define_whole T Mem K _ N luck P ψ q d n a e hR hN hc
      hcap hm ha he),
    fun hq => le.trans ((define_define T Mem K _ N luck P ψ q d n hR hN hc hcap hm).2 hq)⟩

end Aggregate.Iop.OneMessageFold
