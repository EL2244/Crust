import Aggregate.Unregistered.Proof.Games.Message
import Aggregate.Unregistered.Proof.Key.Order
import Aggregate.Unregistered.Proof.KeyTable.DefineMain
import Aggregate.Unregistered.Statement.Games.Fold
open Aggregate.Circuit Aggregate.Circuit.Unregistered Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (GameK ViewK RunK RulesK yK)
open Aggregate.Circuit.Unregistered.Gm (claimK)

namespace Aggregate.Iop.FoldGame.Any

theorem lists_unique {T : Sorts} {K : GameK T} {D : DB (Cell T) T.Val} (hst : ¬ K.system.ST D) {st : Start T}
    (code : ∀ ρ ρ', K.frame.Fit st ρ → K.frame.Fit st ρ' → K.frame.code ρ = K.frame.code ρ' → ρ = ρ') (i : ℕ) :
    (K.lists D st i).Subsingleton := by
  rintro L ⟨hρ, hx⟩ L' ⟨hρ', hx'⟩
  have he := code _ _ hρ.1 hρ'.1 (Game.msgList_cell_unique (G := K.frame) hst hρ hρ')
  clear hρ hρ'
  induction L generalizing L' with
  | nil => simpa using he.symm
  | cons x L ih =>
    cases L' with
    | nil => simp at he
    | cons x' L' =>
      simp only [List.map_cons, List.cons.injEq] at he
      have h1 := hx x (by simp)
      have h2 := hx' x' (by simp)
      rw [← he.1] at h2
      rw [Prod.ext (GameK.keys_unique hst st _ h1 h2) he.1,
        ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun y hy => hx' y (List.mem_cons_of_mem _ hy)) he.2]

theorem muWords_length (mu : List Octet) : (muWords mu).length = 8 := by
  simp [muWords, rowWords]

theorem muWords_eq (pk mu : List Octet) : (rowWords pk mu).drop 244 = muWords mu := by
  refine List.ext_getElem (by simp [muWords, rowWords]) fun i h1 h2 => ?_
  simp [muWords, rowWords, rowOf]

theorem muWords_inj {mu mu' : List Octet} (h : mu.length = 64) (h' : mu'.length = 64)
    (he : muWords mu = muWords mu') : mu = mu' := by
  have c := fun m (hm : m.length = 64) => order_all.2.2.1 (List.replicate 1952 0) (List.replicate 1952 0) m mu'
    (List.length_replicate ..) (List.length_replicate ..) hm h'
  refine ((c mu h).2 ?_).2
  rw [← List.take_append_drop 244 (rowWords _ mu), ← List.take_append_drop 244 (rowWords _ mu'),
    (c mu h).1, (c mu' h').1, muWords_eq, muWords_eq, he]

theorem Reader.Coded.inj {T : Sorts} {E : Type} {F : Reader T E} {G : GameK T} {W : ℕ} (h : F.Coded G W)
    {ρ ρ' : List T.Txt} (hρ : ρ.length ≤ W) (hρ' : ρ'.length ≤ W) (he : G.frame.code ρ = G.frame.code ρ') :
    ρ = ρ' := h.2 ρ ρ' hρ hρ' he

variable {T : Sorts} {E : Type} [Field E] [Fintype E] {F : Reader T E} {D : DB (Cell T) T.Val}

section Frame
variable {G : Game T}

theorem linked_iff : ∀ {ch : Chain T}, (foldFrame F G).Linked D ch ↔ G.Linked D ch
  | .first _ => Iff.rfl
  | .next ch _ _ => and_congr (linked_iff (ch := ch)) Iff.rfl

theorem resolves_inner {st : Start T} (h : G.inner st) {p dg ws} :
    (foldFrame F G).Resolves D st p dg ws ↔ G.Resolves D st p dg ws := by
  simp [Game.Resolves, foldFrame, h]

theorem points_inner {ch : Chain T} (h : G.inner ch.start) {p dg} :
    (foldFrame F G).Points D ch p dg ↔ G.Points D ch p dg := by
  have caps : ∀ pre ∈ ch.prefixes, (foldFrame F G).caps pre = G.caps pre := fun pre hp => by
    simp [foldFrame, Chain.start_of_mem_prefixes hp, h]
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
    (foldFrame F G).words D ch = G.words D ch := by
  funext p; ext ws
  simp only [Game.words, Set.mem_ofPred_eq, points_inner h, resolves_inner h]

theorem fit_inner {st : Start T} (h : G.inner st) {ρ} : (foldFrame F G).Fit st ρ ↔ G.Fit st ρ := by
  simp [Game.Fit, foldFrame, h]

theorem msgLists_inner {st : Start T} (h : G.inner st) : (foldFrame F G).msgLists D st = G.msgLists D st := by
  funext i; ext ρ
  simp only [Game.msgLists, Set.mem_ofPred_eq, fit_inner h]
  simp [foldFrame, h]

theorem comIs_inner {st : Start T} (h : G.inner st) {com} :
    (foldFrame F G).ComIs D st com ↔ G.ComIs D st com := by
  simp only [Game.ComIs, words_inner (ch := .first st) h]
  rfl

theorem ready_frame {ch : Chain T} (h : G.inner ch.start) :
    (foldFrame F G).Ready D ch ↔ G.Ready D ch := by
  simp only [Game.Ready, linked_iff, msgLists_inner h, comIs_inner h]
  simp [foldFrame, h]

end Frame

variable {G : GameK T}

theorem lists_inner {st : Start T} (h : G.frame.inner st) : (foldGame F G).lists D st = G.lists D st := by
  funext i
  exact congrArg (fun R : ℕ → Set (List T.Txt) => {L : List (KDefine.Entry T) |
    L.map Prod.snd ∈ R i ∧ ∀ x ∈ L, x.1 ∈ G.keys D st (G.kd x.2)}) (msgLists_inner (F := F) h)

theorem view_inner {ch : Chain T} (h : G.frame.inner ch.start) : (foldGame F G).view D ch = G.view D ch := by
  simp only [GameK.view, lists_inner h]
  exact congrArg (fun w => ViewK.mk ch (ch.vals D) w (G.lists D ch.start)) (words_inner h)

theorem ptrs_inner {st : Start T} (h : G.frame.inner st) : (foldGame F G).frame.msgPtrs st = G.frame.msgPtrs st :=
  if_pos h

theorem ready_inner {ch : Chain T} (h : G.frame.inner ch.start) : (foldGame F G).Ready D ch ↔ G.Ready D ch := by
  simp only [GameK.Ready, lists_inner h, ptrs_inner h]
  exact and_congr (ready_frame h) Iff.rfl

theorem named_inner {st : Start T} (h : G.frame.inner st) {l} : (foldGame F G).Named D st l ↔ G.Named D st l := by
  simp only [GameK.Named, lists_inner h, ptrs_inner h]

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
variable [Fintype T.Val] {N : Nums} {W : ℕ}

theorem room_le (hr : Rooms G W) (_hF : F.Ok G N W) (st : Start T) : (foldGame F G).frame.room st ≤ W := by
  by_cases h : G.frame.inner st
  · exact (if_pos h).le.trans (hr st h)
  · exact (if_neg h).le.trans (Nat.zero_le _)

theorem code_fold (hr : Rooms G W) (hF : F.Ok G N W) {st st' : Start T} {ρ ρ'}
    (h1 : (foldGame F G).frame.Fit st ρ) (h2 : (foldGame F G).frame.Fit st' ρ')
    (he : G.frame.code ρ = G.frame.code ρ') : ρ = ρ' :=
  hF.coded.inj (h1.2.1.trans (room_le hr hF st)) (h2.2.1.trans (room_le hr hF st')) he

variable [CharP E 2]

omit [Fintype T.Val] in
theorem lines_of_false {f : Fold T E} (ok : Tested f.toPinned) (h : ∃ j, ¬ ClaimFold.Holds f.g (f.P j, f.v j)) :
    Lines (6 * f.k) f.g (afterGamma f.S (zOf f.MU f.M f.Cz) (order f.MU f.M f.Cz) f.P f.v) := by
  obtain ⟨hk, hln, h20, hCz, hM, hkey, hS⟩ := ok
  have held : ∀ j : Fin (6 * f.k), Held (zOf f.MU f.M f.Cz) (f.P j) := fun j => by
    have := (Gm.message_k E 0 f.MU f.M f.Cz f.ln 1 f.mu f.sl f.cut f.key (fun _ => []) 0
      (f.leaves (j / 6)) (by norm_num) (by norm_num) hln h20 hCz hM hkey).2.2 (j % 6)
      ((Nat.mod_lt _ (by norm_num)).trans (by norm_num))
    have h6 : j.val % 6 < 6 := Nat.mod_lt _ (by norm_num)
    simpa only [Fold.P, claimK, h6, if_true] using this
  have e : (fun x => entrySum f.MU f.M f.key x + entrySum f.MU f.M [] x) = f.g := by
    funext x; simp [Fold.g, entrySum]
  have := (many_many E f.MU f.M f.Cz (6 * f.k) f.key [] f.S f.P f.v hCz hM hS held).2
  simp only [e] at this
  exact (this h).1

theorem rules_fold (hG : RulesK G N W) (hW : Rooms G W) (hF : F.Ok G N W) : RulesK (foldGame F G) N W where
  digs := hG.digs
  cvs := hG.cvs
  code _ _ _ _ h1 h2 he := code_fold hW hF h1 h2 he
  apart := ⟨hG.apart.1, fun st p lab l hs => by
    by_cases h : G.frame.inner st
    · exact hG.apart.2 st p lab l ((if_pos h).symm.trans hs)
    · cases (if_neg h).symm.trans hs⟩
  fields := ⟨fun ch => by
    by_cases h : G.frame.inner ch.start
    · simpa [foldGame, foldFrame, h] using hG.fields.1 ch
    · simp [foldGame, foldFrame, h], hG.fields.2⟩
  rounds ch hr := by
    by_cases h : G.frame.inner ch.start
    · have := hG.rounds ch (by simpa [foldGame, foldFrame, h] using hr)
      exact ⟨this.1, fun pre hp => by
        simpa [foldGame, foldFrame, Chain.start_of_mem_prefixes hp, h] using this.2 pre hp⟩
    · simp only [foldGame, foldFrame, h, if_false] at hr
      obtain ⟨f, hf, hlen⟩ := hr
      obtain ⟨ok, -, hR, -⟩ := hF.systems _ (admits_of_fold hf).2.1
      have hl := order_length (MU := f.MU) (M := f.M) (Cz := f.Cz) ok.2.2.2.1 ok.2.2.2.2.1
      refine ⟨by omega, fun pre hp => ?_⟩
      have hs := Chain.start_of_mem_prefixes hp
      simp only [foldGame, foldFrame, hs, h, if_false]
      exact ⟨f, hf, (Chain.round_le_of_mem_prefixes hp).trans hlen⟩
  places ch hr := by
    by_cases h : G.frame.inner ch.start
    · have := hG.places ch (by simpa [foldGame, foldFrame, h] using hr)
      refine ⟨?_, room_le hW hF _, ?_⟩
      · simpa [foldGame, foldFrame, h] using this.1
      · simpa [foldGame, foldFrame, h] using this.2.2.1 h
    · have hroom := room_le hW hF ch.start
      refine ⟨by simp [foldGame, foldFrame, h], hroom, fun hl => absurd hl h, fun _ => ⟨?_, fun _ => if_neg h⟩⟩
      simp [foldGame, foldFrame, h]
  comFirst := hG.comFirst
  doomFirst D st hst hr hx := by
    by_cases h : G.frame.inner st
    · rw [view_inner (ch := .first st) h] at hx ⊢
      have := hG.doomFirst D st hst ((ready_inner (ch := .first st) h).1 hr)
        (by simpa [foldGame, foldFrame, GameK.view, Chain.start, h] using hx)
      simpa [foldGame, foldFrame, GameK.view, Chain.start, h] using this
    · have hrun := hr.1.2.1
      simp only [foldGame, foldFrame, Chain.start, h, if_false] at hrun
      obtain ⟨f, hf, -⟩ := hrun
      have hx' : ∃ j, ¬ ClaimFold.Holds f.g (f.P j, f.v j) := by
        by_contra hn
        exact hx ((if_neg h).mpr ⟨f, hf, fun j => not_not.1 fun hj => hn ⟨j, hj⟩⟩)
      exact (if_neg h).mpr ⟨f, hf, (lines_of_false (hF.systems _ (admits_of_fold hf).2.1).1 hx').1⟩
  doomKeeps D ch k m u hst hr hu ha := by
    by_cases h : G.frame.inner ch.start
    · rw [view_inner h] at ha
      rw [view_inner (ch := .next ch k m) h]
      have := hG.doomKeeps D ch k m u hst ((ready_inner (ch := .next ch k m) h).1 hr) hu
        ((if_pos h).mp ha)
      exact (if_pos h).mpr this
    · obtain ⟨f, hf, hd⟩ := (if_neg h).mp ha
      refine (if_neg h).mpr ⟨f, hf, ?_⟩
      have hd' : Doomed (line E 2) (ClaimFold.Holds f.g)
          (rounds f.S (state F f ch (ch.vals D) (F.draw u)).γ f.P
            (state F f ch (ch.vals D) (F.draw u)).todo (state F f ch (ch.vals D) (F.draw u)).Q
            (state F f ch (ch.vals D) (F.draw u)).claim) := hd
      simp only [doomedAfter]
      simp only [GameK.view, state, Chain.vals, List.tail_cons, List.headD_cons, hu, Option.elim,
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
    by_cases h : G.frame.inner r.chain.start
    · rw [view_inner h] at ha
      have ho' : ∀ p ws, r.opened p = some ws → ws ∈ G.frame.words D r.chain p := fun p ws hp =>
        words_inner (F := F) h ▸ ho p ws hp
      exact hG.doomRefuses D r u hst ((ready_inner h).1 hr) ((named_inner h).1 hl) ho'
        ((if_pos h).mp ha) ((if_pos h).mp hacc)
    · obtain ⟨f, hf, hd⟩ := (if_neg h).mp ha
      obtain ⟨f', hf', ht, v, hv, htrue⟩ := (if_neg h).mp hacc
      cases admits_unique hF.keys (admits_of_fold hf) hf'
      have hd' : Doomed (line E 2) (ClaimFold.Holds f.g)
          (rounds f.S (state F f r.chain (r.chain.vals D) (F.draw u)).γ f.P
            (state F f r.chain (r.chain.vals D) (F.draw u)).todo
            (state F f r.chain (r.chain.vals D) (F.draw u)).Q
            (state F f r.chain (r.chain.vals D) (F.draw u)).claim) := hd
      rw [ht] at hd'
      exact doomed_check.1 (hd' v) hv htrue
  doomLine D ch hst hr hb hx := by
    by_cases h : G.frame.inner ch.start
    · rw [view_inner h] at hb ⊢
      rw [view_inner (ch := .first ch.start) h] at hx
      have := hG.doomLine D ch hst ((ready_inner h).1 hr) ((if_pos h).mp hb)
        fun hh => hx ((if_pos h).mpr hh)
      simpa [foldGame, foldFrame, GameK.view, h] using this
    · obtain ⟨f, hf, hp⟩ := (if_neg h).mp hb
      have hf' : F.fold ch.start = some f := hf
      have hline : (foldGame F G).frame.line ch = (roots f ch : ℚ) / Fintype.card E := by
        simp [foldGame, foldFrame, h, hf']
      rw [hline]
      refine (chance_mono fun u hu => ?_).trans (chance_draw hF.uniform _ _ hp)
      exact fun hd => hu ((if_neg h).mpr ⟨f, hf, hd⟩)
  lines ch := by
    by_cases h : G.frame.inner ch.start
    · simpa [foldGame, foldFrame, h] using hG.lines ch
    · simp only [foldGame, foldFrame, h, if_false]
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
    by_cases h : G.frame.inner st
    · rw [view_inner (ch := .first st) h] at hx
      exact (if_pos h).mpr (hG.extGives D st com l hst ((ready_inner (ch := .first st) h).1 hr)
        ((comIs_inner h).1 hc) ((named_inner h).1 hl) ((if_pos h).mp hx))
    · obtain ⟨f, hf, ht⟩ := (if_neg h).mp hx
      exact (if_neg h).mpr ⟨f, hf, ht⟩

theorem miss_of_miss (hF : F.Ok G N W) (h : Miss F G D) : (foldGame F G).Miss D := by
  rcases h with h | ⟨r, hacc, h⟩
  · exact Or.inl h
  refine Or.inr ⟨r, hacc, fun hh => ?_⟩
  by_cases hl : G.frame.inner r.chain.start
  · exact (if_pos hl).mp h ((if_pos hl).mp hh)
  obtain ⟨f, hf, j, hbad⟩ := (if_neg hl).mp h
  obtain ⟨f', hf', htrue⟩ := (if_neg hl).mp hh
  cases admits_unique hF.keys hf (admits_of_fold hf')
  exact hbad (htrue j)

end Rules

theorem bounds_of [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] [CharP E 2] {N : Nums} {W : ℕ}
    (hR : RulesK (foldGame F G) N W) (hF : F.Ok G N W) (hN : KDefine.Ok N W) : Bounds F G N W := by
  intro Mem _ slots luck P ψ q d n hc hcap hm
  have := KDefine.define_k.2.2.2 T Mem slots (foldGame F G) N W luck P ψ q d n hR hN hc hcap hm
  have le := prob_mono P ψ fun D (h : Miss F G D) => miss_of_miss hF h
  exact ⟨fun a e ha he => ⟨le.trans (this.1 a e ha he).1, (this.1 a e ha he).2⟩, fun hq => le.trans (this.2 hq)⟩

theorem fold_rules : FoldRulesStmt := fun _ _ _ _ _ _ _ _ _ _ hG hW hF => rules_fold hG hW hF

theorem fold_define : FoldDefineStmt :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hG hW hF hN => bounds_of (rules_fold hG hW hF) hF hN

theorem caps_ok : KDefine.Ok caps 1008 :=
  ⟨⟨by simp only [caps]; positivity, by simp only [caps]; positivity,
    by
      simp only [caps]
      rw [show (2 : ℚ) ^ 507 = 2 ^ 448 * 2 ^ 59 by rw [← pow_add], mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      gcongr
      norm_num,
    by simp only [caps]; norm_num, by simp only [caps]; norm_num⟩, by simp only [caps]; norm_num⟩

end Aggregate.Iop.FoldGame.Any
