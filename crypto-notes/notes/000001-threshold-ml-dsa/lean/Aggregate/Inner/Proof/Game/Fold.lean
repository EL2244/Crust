import Aggregate.Inner.Statement.Game
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Oracle.End
open Aggregate.Iop.Mod.Scheme Compressed


open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.FoldGame (Fold state defined named roots admits_of_fold admits_unique chance_draw prob_mono)

namespace Aggregate.Iop.Mod.InnerGame.FoldProof

variable {T : Sorts} {E : Type} [Field E] [Fintype E] {F : FoldGame.Reader T E} {G : Game T}
  {D : DB (Cell T) T.Val}

theorem linked_iff : ∀ {ch : Chain T}, (foldGame F G).Linked D ch ↔ G.Linked D ch
  | .first _ => Iff.rfl
  | .next ch _ _ => and_congr (linked_iff (ch := ch)) Iff.rfl

theorem resolves_inner {st : Start T} (h : G.inner st) {p dg ws} :
    (foldGame F G).Resolves D st p dg ws ↔ G.Resolves D st p dg ws := by
  simp [Game.Resolves, foldGame, FoldGame.foldGame, h]

theorem points_inner {ch : Chain T} (h : G.inner ch.start) {p dg} :
    (foldGame F G).Points D ch p dg ↔ G.Points D ch p dg := by
  have caps : ∀ pre ∈ ch.prefixes, (foldGame F G).caps pre = G.caps pre := fun pre hp => by
    simp [foldGame, FoldGame.foldGame, Chain.start_of_mem_prefixes hp, h]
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
  simp [Game.Fit, foldGame, FoldGame.foldGame, h]

theorem msgLists_inner {st : Start T} (h : G.inner st) : (foldGame F G).msgLists D st = G.msgLists D st := by
  funext i; ext ρ
  simp only [Game.msgLists, Set.mem_ofPred_eq, fit_inner h]
  simp [foldGame, FoldGame.foldGame, h]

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
  simp [foldGame, FoldGame.foldGame, h]

theorem named_inner {st : Start T} (h : G.inner st) {l} :
    (foldGame F G).Named D st l ↔ G.Named D st l := by
  simp only [Game.Named, msgLists_inner h]
  simp [foldGame, FoldGame.foldGame, h]

omit [Fintype E] in
theorem g_congr (f : Fold T E) {R R' : ℕ → MsgList} (h : ∀ c < f.k, R c = R' c) : foldTable f R = foldTable f R' := by
  have : mtEntries (E := E) f.ln f.k (fun c => Scheme.word (R c)) =
      mtEntries f.ln f.k fun c => Scheme.word (R' c) := by
    unfold mtEntries
    refine List.flatMap_congr fun c hc => ?_
    simp only [h c (List.mem_range.1 hc)]
  funext x
  simp only [foldTable, MessageClaim.table, this]

section Rules
variable [Fintype T.Val] {N : Nums}

theorem code_fold (hF : F.Ok G N) {st : Start T} (h : ¬ G.inner st) {ρ ρ'}
    (h1 : (foldGame F G).Fit st ρ) (h2 : (foldGame F G).Fit st ρ') (he : G.code ρ = G.code ρ') :
    ρ = ρ' := by
  simp only [Game.Fit, foldGame, FoldGame.foldGame, h, if_false] at h1 h2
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
    have up : 2 ^ f.ln - 64 ≤ 2 ^ f.ln - 16 := Nat.sub_le_sub_left (by norm_num) _
    have e := message_code _ _ (fits ρ (h1.2.1.trans up)) (fits ρ' (h2.2.1.trans up))
      (by rw [← hc ρ (h1.2.1.trans up), ← hc ρ' (h2.2.1.trans up), he])
    exact List.map_injective_iff.2 hF.bytes.1 e

theorem g_named (hF : F.Ok G N) (hst : ¬ (foldGame F G).system.ST D) {ch : Chain T}
    (h : ¬ G.inner ch.start) {f} (hf : f ∈ F.fold ch.start) {l}
    (hl : (foldGame F G).Named D ch.start l) :
    foldTable f (defined F ((foldGame F G).view D ch)) = foldTable f (named F l) := by
  refine g_congr f fun c hc => ?_
  have hf' : F.fold ch.start = some f := hf
  have len : l.length = f.k := by
    have := hl.1
    simp only [foldGame, FoldGame.foldGame, h, if_false, hf', Option.elim] at this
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
    (h : ∃ j, ¬ ClaimFold.Holds (foldTable f R) (f.P j, f.v j)) :
    ClaimFold.Lines (6 * f.k) (foldTable f R) (afterGamma f.S (zOf f.MU f.M f.Cz) (order f.MU f.M f.Cz) f.P f.v) := by
  obtain ⟨hk, hln, hCz, hM, hkey, hS, -⟩ := ok
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have held : ∀ j : Fin (6 * f.k), Held (zOf f.MU f.M f.Cz) (f.P j) := fun j =>
    (message_claim E f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key (fun c => Scheme.word (R c)) (j / 6)
      (f.inners (j / 6)) hk4 (by have := j.isLt; omega) hln hCz hM hkey).2.2 (j % 6)
      (Nat.mod_lt _ (by norm_num))
  exact ((many_many E f.MU f.M f.Cz (6 * f.k) f.key (mtEntries f.ln f.k fun c => Scheme.word (R c)) f.S
    f.P f.v hCz hM hS held).2 h).1

theorem rules_fold (hG : Rules G N) (hF : F.Ok G N) : Rules (foldGame F G) N where
  digs := hG.digs
  cvs := hG.cvs
  code st ρ ρ' h1 h2 he := by
    by_cases h : G.inner st
    · exact hG.code st ρ ρ' ((fit_inner h).1 h1) ((fit_inner h).1 h2) he
    · exact code_fold hF h h1 h2 he
  apart := (FoldGame.rules_fold hG hF).apart
  fields := (FoldGame.rules_fold hG hF).fields
  rounds := (FoldGame.rules_fold hG hF).rounds
  places := (FoldGame.rules_fold hG hF).places
  comFirst := hG.comFirst
  doomFirst D st hst hr hx := by
    by_cases h : G.inner st
    · rw [view_inner (ch := .first st) h] at hx ⊢
      exact (if_pos h).mpr (hG.doomFirst D st hst ((ready_inner (ch := .first st) h).1 hr)
        fun hh => hx ((if_pos h).mpr hh))
    · obtain ⟨f, hf, -⟩ := (if_neg h).mp hr.2.1
      have hx' : ∃ j, ¬ ClaimFold.Holds (foldTable f (defined F ((foldGame F G).view D (.first st))))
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
      have hd' : Doomed (line E 2) (ClaimFold.Holds (foldTable f (defined F ((foldGame F G).view D ch))))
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
      have hd' : Doomed (line E 2) (ClaimFold.Holds (foldTable f (defined F ((foldGame F G).view D r.chain))))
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
      refine le_of_le_of_eq (le_of_eq_of_le ?_ this) (if_pos h).symm
      exact congrArg chance (Set.ext fun u => not_congr (iff_of_eq (if_pos h)))
    · obtain ⟨f, hf, hp⟩ := (if_neg h).mp hb
      have hf' : F.fold ch.start = some f := hf
      have hline : (foldGame F G).line ch = (roots f ch : ℚ) / Fintype.card E :=
        (if_neg h).trans (by rw [hf']; rfl)
      rw [hline]
      refine (chance_mono fun u hu => ?_).trans (chance_draw hF.uniform _ _ hp)
      exact fun hd => hu ((if_neg h).mpr ⟨f, hf, hd⟩)
  lines := (FoldGame.rules_fold hG hF).lines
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
    (fun c => Scheme.word (named F r.named c)) c (f.inners c) hk4 hc hln hCz hM hkey
  rcases hbad with hb | ⟨i, hi, hb⟩
  · refine hb (six.1.1 ?_)
    simpa only [foldTable, Fold.P, Fold.v, show (6 * c + 5) / 6 = c by omega,
      show (6 * c + 5) % 6 = 5 by omega] using htrue ⟨6 * c + 5, by omega⟩
  · refine hb ((six.2.1 i hi).1 ?_)
    simpa only [foldTable, Fold.P, Fold.v, show (6 * c + i) / 6 = c by omega,
      show (6 * c + i) % 6 = i by omega] using htrue ⟨6 * c + i, by omega⟩

end Rules

theorem bounds [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] [CharP E 2] {N : Nums}
    (hG : Rules G N) (hF : F.Ok G N) (hN : N.Ok) {Mem : Type} [Fintype Mem] {k : ℕ}
    (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem k)
    (ψ : Reg (Cell T) T.Val Mem k → ℂ) (q d n : ℕ) (hc : Charges (foldGame F G) luck)
    (hP : P.Caps q d n) (hψ : mass ψ = 1) :
    (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ (Miss F G) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2) ∧
      (q = 0 → P.prob ψ (Miss F G) ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2) := by
  have hR := rules_fold hG hF
  have le := prob_mono P ψ fun D (h : Miss F G D) => miss_of_miss hF h
  exact ⟨fun a e ha he => le.trans (OracleEnd.define_whole T Mem k _ N luck P ψ q d n a e hR hN hc
      hP hψ ha he),
    fun hq => le.trans ((define_define T Mem k _ N luck P ψ q d n hR hN hc hP hψ).2 hq)⟩

end Aggregate.Iop.Mod.InnerGame.FoldProof
