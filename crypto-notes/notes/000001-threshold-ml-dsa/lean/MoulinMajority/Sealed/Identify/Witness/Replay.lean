import MoulinMajority.Sealed.Identify.Witness.BesideTop
import MoulinMajority.Sealed.Identify.Witness.ReplayOpen
import MoulinMajority.Witness.Runs.HandNfZ
/-! # The replay names a cheater, or no party -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via)
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf Mac)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {t : Task G}
  {c : Config (layered D)} {a : Answer G} {S : Finset (Party G)} {key : KeyInfo} {n : ℕ} {i j₀ : Party G} {dec : Bytes → Inner G}

theorem wants_last (hK : Seen.Keyed K st) (l v s m) : ∃ hs : List Dig, hs.length = (others s i).length ∧
    Word.sealed (wants o i (st i) (.close l v s true m)) = sealedAt o K l v s i hs m := by
  obtain ⟨hs, e⟩ := wants_close (o := o) (i := i) hK l v s true m
  have : (wants o i (st i) (.close l v s true m)).2.1.length = (others s i).length := by
    unfold wants Want.real; simp only [eval_bind, if_true, eval_pure, eval_mapM, List.length_map, List.length_zip, min_self]
  rw [e] at this
  exact ⟨hs, this, congrArg _ e⟩
variable (o st t) in
/-- The true seeds and run keys of party i. -/
def toldThen (i : Party G) : Bytes := disclosure ((places t i).map (seedsAt o st t i)) ((partners t i).map (keyAt o st t i))
theorem stop_at (hK : Seen.Keyed K st) (y) : ∃ hs : List Dig, hs.length = (others t.parties i).length ∧
    eval (wants o i (st i)) ((sealer o st t y i).take i D (st i).1 [] .stop) =
      some (sealedAt o K .failed (ridAt o st t) t.parties i hs (toldThen o st t i), { sealer o st t y i with live := false }) := by
  obtain ⟨hs, ln, e⟩ := wants_last (o := o) (i := i) hK .failed (ridAt o st t) t.parties (toldThen o st t i)
  refine ⟨hs, ln, ?_⟩
  rw [← e]
  unfold Proc.take
  rw [if_neg (by simp [sealer, dealer, Seen.fresh])]
  dsimp only
  rw [if_pos (by rfl), Proc.stop, if_neg (by simp [sealer, commits, thirdStep])]
  simp only [eval_bind, Proc.drop, eval_pure]
  rw [eval_mapM]
  rfl
theorem keyAt_swap (hK : Seen.Keyed K st) (i j) : keyAt o st t i j = keyAt o st t j i := by
  show o (.inr (.keyed ((st i).2.1 j) (.run _ (pairOf i j)))) = o (.inr (.keyed ((st j).2.1 i) (.run _ (pairOf j i))))
  rw [hK, hK, Seen.swap]
variable (o st t) in
/-- The deal and the hashes that party j would send if it were honest. -/
def fairAt (j : Party G) : Message G × List Bind × List Bind := (dealAt o st t j, bindsAt o st t j)
theorem deals_fair (j) : dealsAt o st t (fairAt o st t) j = fairAt o st t j := ite_self _
/-- On the disclosed values the replay gives the deal and the true message of round 3. -/
theorem rebuilt_true (hG : G.Ok) (ok : (Task.batch S key n : Task G).Ok) (m : i ∈ S) {r : Record G} {y y₁ y₃} : let t : Task G := .batch S key n
    r.rid = ridAt o st t → r.salt = 0 → r.log.rounds = [y₁, (msgsAt o st t y, viewAt o st t y), y₃] →
    (dealStep t i).body (rebuilt o t r (seedsAt o st t) (keyAt o st t) i) = dealAt o st t i ∧
      (thirdStep t i).body (rebuilt o t r (seedsAt o st t) (keyAt o st t) i) = thirdAt o st t y i := by
  intro t e₁ e₂ e₃
  have hb : t.Batch := ⟨ok, _, _, _, rfl⟩
  rw [rebuilt, if_pos (show i ∈ t.parties from m)]
  have plain (κ u d) : (dealStep t i).body ⟨κ, u, d⟩ = (dealStep t i).body ⟨κ, 0, 0⟩ := rfl
  refine ⟨(plain ..).trans (ByteBlame.Road.blind_keys (i := i) (γ := [({}, 0)]) hG ok (by rw [party_plain]; rfl)
    (fun j hj u _ => by simp only [if_pos (Sure.partners_of hb hj), streamsAt, and_self]) rfl fun _ _ _ => rfl),
    ByteBlame.Road.blind_keys (i := i) (γ := [({}, 0), ({}, 0)]) hG ok (by rw [party_plain]; exact engine_third t i)
    (fun j hj u _ => by simp only [if_pos (Sure.partners_of hb hj), ownAt, streamsAt, and_self]) (by rw [e₃]; rfl) fun x hx hr => ?_⟩
  have lt : x < 64 := hx.trans_le (Sure.cands_le hb)
  rw [ownAt, if_pos hr, e₁, e₂]
  simp only [nth, dif_pos lt, if_pos (Sure.mem_places.2 ⟨hr, hx⟩ : (⟨x, lt⟩ : Fin 64) ∈ places t i)]
variable (o st t j₀) in
/-- The message of round 3 of party j₀, with a sum that cancels the others at place 0 and is off by 1 at place 1. -/
def lieAt : Message G := let b := thirdAt o st t (fairAt o st t)
  { b j₀ with sum := fun k => if k = 0 then (-∑ j ∈ t.dealers.toFinset.erase j₀, ((b j).sum 0).1, 0) else if k = 1 then (b j₀).sum 1 + (1, 0) else (b j₀).sum k }
theorem lie_narrow (u : Narrow (thirdAt o st t (fairAt o st t) j₀)) : Narrow (lieAt o st t j₀) := by
  obtain ⟨h₁, h₂⟩ := narrow_iff.1 u
  refine narrow_iff.2 ⟨fun k => ⟨fun v => ?_, fun v => ?_⟩, h₂⟩
  · have : 2 ≤ k := le_trans (by norm_num) v
    simp only [lieAt, if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega)]; exact (h₁ k).1 v
  · simp only [lieAt]; split_ifs
    exacts [rfl, by rw [Prod.snd_add, (h₁ 1).2 (Nat.zero_le _), add_zero], (h₁ k).2 v]
theorem lie_ne : thirdAt o st t (fairAt o st t) j₀ ≠ lieAt o st t j₀ := fun e => by
  have := congrArg (fun b => (b.sum 1).1) e
  simp [lieAt] at this
theorem third_zero (z : ∀ k i j, o (.inr (.streams k i j)) = 0) (j) : ((thirdAt o st t (fairAt o st t) j).sum 0).1 = 0 := by
  have s (i) : streamsAt o st t i = fun _ => (0, 0) := funext fun j => Prod.ext (z ..) (z ..)
  have e : (ownAt o st t (fairAt o st t) j).streams = fun _ => (0, 0) := s j
  have p := Witness.points_zeroK t t.plan j (ownAt o st t (fairAt o st t) j) e (fun b i => by
    simp only [ownAt, viewAt, replyTo, msgsAt, deals_fair, Bool.false_eq_true, if_false]
    split_ifs
    exacts [Witness.entry_zeroK t t.plan i j _ (s i) b, rfl]) false
  simp [thirdAt, thirdStep, PartyState.padded, e, Witness.padOver_zeroK, Plan.eval, MoulinMajority.cell, p, cut, ofP]
theorem finds_wrapped {B : Cheaters D} (r : Record G) (s m v) : ∃ th x, Finds o B (r.wrap s m v) ({ r with th := th, log.rounds := r.log.rounds ++ [(fun j => (m j).1.1, v)] }, x) :=
  ⟨_, _, (Finds.each (v := fun j => if j ∈ s then o (.inr (.hash (.part (v.priv j).received (fun i => (m i).1.2.2 j) (m j).2))) else 0) fun j => by
    split_ifs; exacts [.point _, .pure _]).bind ((Finds.point _).bind (.pure _))⟩
theorem signs_pos (u : n ≠ 0) : 0 < (Task.batch S key n : Task G).plan.signs := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero u)
attribute [local irreducible] Goes Plan.party Plan.engine Task.plan afterThird
theorem replay_run (hG : G.Ok) (hn : G.n ≤ 128) (hK : Seen.Keyed K st) (hW : D.wire.Undoes dec) (hm : a.mute = ∅) (ok : (Task.batch S key n : Task G).Ok) (hc : G.corrupt = {j₀})
    (b₀ : Message G) : let t : Task G := .batch S key n; let b := thirdAt o st t (fairAt o st t)
    (Narrow (b j₀) → Narrow b₀) → b₀.seeds = (fun _ => none) → (b₀.sum 0).1 + ∑ j ∈ t.dealers.toFinset.erase j₀, ((b j).sum 0).1 = 0 →
    j₀ ∈ t.dealers → j₀ ∈ S → Seat c st t (dealer o st t) → ∃ (W : Words G) (c' : Config (layered D)) (p : _), (W.deal = fun j => .deal (fairAt o st t j).1 (fairAt o st t j).2.1 (fairAt o st t j).2.2) ∧
      c'.log.pub = c.log.pub ∧ Seat c' st t p ∧ ∀ i no h, ∃ h', Goes o (beside D a W) (early (fun _ _ _ m => some (dec m)) t key (fun _ => 0) (t.plan.engine t i)
        (recordAt o st t (fairAt o st t) no) (replyAt o st t (fairAt o st t))) h ((), c) (.inl { blamed := if b j₀ = b₀ then [] else [j₀] }) h' ((), c') ∧ h'.missed = h.missed ∧
        ∃ x ∈ h'.shown, x.t = t ∧ ∃ u v r, x.h.log.rounds = [u, v, r] ∧ (r.2.broadcast.sum 0).1 = 0 := by
  intro t b' nb sb zb dl m₀ seat
  let y := fairAt o st t
  have n0 : n ≠ 0 := by have : 4 ≤ n := ok.2.2.2.1; omega
  obtain ⟨c₃, g₃, p₃, s₃⟩ := seat.give hm (s := t.parties) subset_rfl (replyAt o st t y) (fun j => sealedAt o K .view (secondAt o st t y) S j [] (bytesAt D o K st t y j)) _
    fun j m => ⟨third hK n0 m y, rfl, Nat.succ_ne_zero _⟩
  have s₃' : Seat c₃ st t (sealer o st t y) := ⟨s₃.bad, fun j m => by have := s₃.state j m; rwa [if_pos (mem_sdiff.1 m).1] at this, s₃.marks,
    fun j m rid => by have := s₃.line j m rid; rwa [if_pos (mem_sdiff.1 m).1] at this⟩
  choose hs ln es using fun j => stop_at (D := D) (o := o) (t := t) (i := j) hK y
  obtain ⟨c₄, g₄, p₄, s₄⟩ := s₃'.give hm (s := t.parties) subset_rfl (fun _ => .stop) _ _ fun j _ => ⟨es j, rfl, Nat.succ_ne_zero _⟩
  let b (j) := if j = j₀ then b₀ else thirdAt o st t y j
  let m (j) : Bytes := List.ofFn (D.wire.code t j [(viewAt o st t y).broadcast] (b j, fun _ => none, echoesAt o K st t y j))
  let W : Words G := ⟨fun j => .deal (y j).1 (y j).2.1 (y j).2.2, fun j => sealedAt o K .view (secondAt o st t y) S j [] (m j), fun _ => .nothing,
    fun j => sealedAt o K .failed (ridAt o st t) t.parties j (hs j) (toldThen o st t j)⟩
  refine ⟨W, c₄, _, rfl, p₄.trans p₃, s₄, fun i no h => ?_⟩
  have nar (j) : Narrow (thirdAt o st t y j) := by
    have := ((decodes G hG hn).2 S key n j ok).1
    rw [engine_third] at this; exact this.1 _
  obtain ⟨l, g⟩ := opens_round (o := o) (B := beside D a W) (K := K) (t := t) (s := t.parties) (dec := dec) (r := recordAt o st t y no) (c := fun _ => 0)
    (last := fun j => j ∉ t.signers ∧ (thirdStep t i).step matches .commit) (fun j u v => v.1 u) (m := m) (b := b) (y := echoesAt o K st t y)
    (w := fun j => if j ∈ G.corrupt then W.say ({ given := fun j => if j ∈ t.parties then some (replyAt o st t y j) else none } : Seen G V) j
      else if j ∈ t.parties then sealedAt o K .view (secondAt o st t y) S j [] (bytesAt D o K st t y j) else .nothing) (fun j u => by
      split_ifs with v
      · simp only [Words.say, if_pos u, replyAt]; rfl
      · simp only [m, b, if_neg (show j ≠ j₀ from fun e => v (hc ▸ mem_singleton.2 e))]; rfl)
    (fun j _ => hW _ _ _ _ (by simp only [b]; split_ifs; exacts [nb (nar _), nar _]) (by simp only [b]; split_ifs; exacts [sb, rfl])) h ((), c₃)
  generalize hM : (fun j => (if j ∈ t.parties then ({ b j with seeds := fun _ => none }, fun _ => none, echoesAt o K st t y j) else ({}, fun _ => none, 0), _) :
    Party G → Inner G × Option Mark) = M at g
  have eM (j) (u : j ∈ t.parties) : (M j).1.1 = b j := by rw [← hM]; simp only [if_pos u, b]; split_ifs; exacts [by rw [← sb], rfl]
  let P : PMF (Broadcast G) := do
    let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
    let g ← unif (Fin 40 → Fin 90112 → Bool)
    pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
  obtain ⟨r₀, hr⟩ := P.support_nonempty
  let v := replyTo t false (fun j => (M j).1.1) r₀
  have s0 : t.slots = 0 := rfl
  have zero : (v.broadcast.sum 0).1 = 0 := by
    have sub : ∀ j ∈ t.dealers.toFinset, j ∈ t.parties := fun j u => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 u))
    simp only [v, replyTo, if_pos s0, Finset.sum_apply, Prod.fst_sum]
    rw [← add_sum_erase _ _ (List.mem_toFinset.2 dl), eM _ m₀, sum_congr (g := fun j => ((thirdAt o st t y j).sum 0).1) rfl fun j u => by
      simp only [eM j (sub j (mem_of_mem_erase u)), b, if_neg (mem_erase.1 u).1]]
    simp only [b, if_true]
    exact zb
  obtain ⟨th, x, gw⟩ := finds_wrapped (o := o) (B := beside D a W) (recordAt o st t y no) t.parties M v
  obtain ⟨l', sd, ky, gd⟩ := replays (K := K) (r := { recordAt o st t y no with th := th, log.rounds := (recordAt o st t y no).log.rounds ++ [(fun j => (M j).1.1, v)] })
    (hs := hs) (sd := seedsAt o st t) (ky := keyAt o st t) (g₄ W { h with read := l }) (fun j u => by
      split_ifs
      · simp only [Words.say, if_pos u]; rfl
      · rfl) (fun j _ => ln j) (keyAt_swap hK)
    (fun j u => by
      simp only [recordAt, y, deals_fair, fairAt, bindsAt]
      rw [if_pos u, show only t.parties (nonceAt o st t) j = nonceAt o st t j from if_pos u]) fun j u => by simp only [recordAt, if_pos u, y, deals_fair, fairAt, bindsAt]
  generalize hR : ({ recordAt o st t y no with th := th, log.rounds := (recordAt o st t y no).log.rounds ++ [(fun j => (M j).1.1, v)] } : Record G) = R at gw gd
  have er : R.log.rounds = [(fun _ => {}, {}), (msgsAt o st t y, viewAt o st t y), (fun j => (M j).1.1, v)] := by rw [← hR]; rfl
  have dif (j) (u : j ∈ t.parties) : Sure.differs t R (rebuilt o t R (seedsAt o st t) (keyAt o st t) j) j = if j = j₀ ∧ b' j₀ ≠ b₀ then 1 else 2 := by
    obtain ⟨q₁, q₂⟩ := rebuilt_true (o := o) (st := st) hG ok u (r := R) (by rw [← hR]; rfl) (by rw [← hR]; rfl) er
    rw [differs_three er (party_plain j) rfl (engine_third t j) (q₁.trans (show _ = msgsAt o st t y j by rw [msgsAt, if_pos u, deals_fair]; rfl)), q₂]
    simp only [eM j u, b]
    by_cases e : j = j₀
    · subst e
      by_cases e : b' j = b₀
      · rw [if_pos rfl, if_pos e, if_neg fun v => v.2 e]
      · rw [if_pos rfl, if_neg e, if_pos ⟨rfl, e⟩]
    · rw [if_neg e, if_pos rfl, if_neg fun v => e v.1]
  have one : (t.sortedParties.filter fun i => decide (Sure.differs t R (rebuilt o t R (seedsAt o st t) (keyAt o st t) i) i + 1 < R.log.rounds.length ∧
      ∀ j ∈ t.parties, Sure.differs t R (rebuilt o t R (seedsAt o st t) (keyAt o st t) i) i ≤ Sure.differs t R (rebuilt o t R (seedsAt o st t) (keyAt o st t) j) j)) =
      if b' j₀ = b₀ then [] else [j₀] := by
    refine (List.filter_congr (q := fun i => decide (i = j₀ ∧ b' j₀ ≠ b₀)) fun i u => decide_eq_decide.2 ?_).trans ?_
    · rw [dif i ((mem_sort _).1 u), er]
      refine ⟨fun v => by_contra fun e => by rw [if_neg e] at v; exact lt_irrefl _ v.1, fun e => ?_⟩
      rw [if_pos e]
      exact ⟨by simp, fun j u => by rw [dif j u]; split_ifs <;> omega⟩
    split_ifs with e
    · simp [e]
    · simp only [ne_eq, e, not_false_eq_true, and_true]
      rw [List.filter_eq, List.count_eq_one_of_mem (l := t.sortedParties) (sort_nodup ..) ((mem_sort _).2 m₀)]; rfl
  rw [one] at gd
  refine ⟨{ h with read := l', shown := ⟨t, R, sd, ky⟩ :: h.shown }, ?_, ?_, ⟨t, R, sd, ky⟩, .head _, rfl, _, _, (_, v), er, zero⟩
  · rw [engine_third, early]
    have two : (recordAt o st t y no).log.rounds.length = 2 := rfl
    simp only [show fairAt o st t = y from rfl, two, show taggers t 2 = t.parties from if_neg (by omega)]
    refine (g₃ W h).bind ?_
    rw [if_neg (by omega)]
    refine (g.map _).bind ?_
    dsimp only [Sum.map_inr]
    rw [if_neg fun v => v.1 s0, if_neg fun v => v.1 s0]
    refine (Goes.drawn hr).bind ?_
    rw [if_neg (by omega)]
    refine (Goes.pure _).bind ?_
    rw [if_neg (by simp), if_pos s0]
    refine (gw _ _).bind ?_
    dsimp only
    rw [afterThird_fails (k := 0) (signs_pos n0) zero]
    have : Goes o (beside D a W) (Sum.inl <$> R.disclose t fun _ => 0 : Coordinator D (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V))) _ _ _ _ _ := gd.map Sum.inl
    generalize (if b' j₀ = b₀ then [] else [j₀]) = named at this ⊢
    split_ifs
    · exact this
    · rw [early]
      exacts [this, nofun, nofun]
  · rfl
theorem replays_of {T named} (b₀ : ∀ (_ : Tables four) (_ : Party four → Store four), Task four → Message four)
    (u : ∀ o st t, T four o → let b := thirdAt o st t (fairAt o st t)
      (Narrow (b liar) → Narrow (b₀ o st t)) ∧ (b₀ o st t).seeds = (fun _ => none) ∧ ((b₀ o st t).sum 0).1 + ∑ j ∈ t.dealers.toFinset.erase liar, ((b j).sum 0).1 = 0 ∧
      (if b liar = b₀ o st t then [] else [liar]) = named four liar) (one : named four liar = [] ∨ named four liar = [liar])
    (hT : ∀ o : Tables four, (∀ k i j, o (.inr (.streams k i j)) = 0) → T four o) : Replays T named := by
  obtain ⟨key, D, dec, st, pub, g, home, hW, pre, kept, zero, adm, top⟩ := beside_logs
  let a : Answer four := ⟨fun _ => .nothing, ∅, fun _ => 0, fun _ => (0, 0), key, 4, none, false, textSearch, 0⟩
  refine ⟨four, D, _, a, g, liar, chosen, rfl, rfl, by decide, .head _, pre a, ⟨fun
    | .inl z => g z | .inr (.streams ..) => 0 | .inr x => x.law.support_nonempty.some, fun _ => rfl, hT _ fun _ _ _ => rfl⟩, fun o ho hT => ?_⟩
  let t : Task four := .batch chosen.toFinset key (4 : ℕ)
  have hK : Seen.Keyed (fun _ => 0) st := fun i j => by rw [zero]
  have ml : left ∈ chosen.toFinset \ four.corrupt := by decide
  obtain ⟨c₂, p₂, s₂, go⟩ := opening_rounds (D := D) (o := o) (a := a) rfl rfl rfl rfl adm (fairAt o st t) (fun j _ => by simp [fairAt, bindsAt, t]) pub
  have dl : liar ∈ t.dealers := by
    show liar ∈ (chosen.toFinset.sort (· ≤ ·)).take (2 * four.f key.committee + 1)
    rw [List.take_of_length_le (by rw [length_sort]; show _ ≤ 2 * ((3 - 1) / 2) + 1; decide), mem_sort]; decide
  obtain ⟨u₁, u₂, u₃, u₄⟩ := u o st t hT
  obtain ⟨W, c', p, eW, p', s', run⟩ := replay_run (j₀ := liar) (a := a) four_ok (by decide) hK hW rfl (adm _ ml).1 rfl (b₀ o st t) u₁ u₂ u₃ dl
    (List.mem_toFinset.2 (.head _)) s₂
  obtain ⟨h₂, sub, go⟩ := go W eW (fun _ _ _ m => some (dec m)) pub.1 liar 0 {}
  obtain ⟨h', g', ms, shown⟩ := run liar 0 h₂
  replace g' := Eq.mp (congrArg (fun l => Goes o (beside D a W) _ _ _ (Sum.inl ({ blamed := l } : Finding four)) _ _) u₄) g'
  refine ⟨W, _, top o (funext ho) a W rfl rfl _ h' c' (go _ _ _ g'), by rw [p', p₂]; exact kept, s'.budget (mem_sdiff.1 ml).1 ml, rfl, ?_, by rw [ms]; exact sub.trans (empty_union _).le, shown⟩
  simp only [Selector.note, List.foldl_nil, List.countP_nil, Nat.not_lt_zero, decide_false, List.filter_false, List.append_nil, List.toFinset_nil,
    sdiff_empty, List.nil_append, Option.elim_none]
  rcases one with e | e <;> rw [e]
  · exact sort_empty _
  · exact (congrArg (Finset.sort · (· ≤ ·)) (show [liar].toFinset = {liar} by decide)).trans (sort_singleton ..)
theorem replayed : Replayed := replays_of (fun o st t => lieAt o st t liar)
  (fun _ _ _ _ => ⟨lie_narrow, rfl, by simp only [lieAt, if_true]; exact neg_add_cancel _, if_neg lie_ne⟩) (.inr rfl) fun _ _ => trivial
theorem unnamed : Unnamed := replays_of (fun o st t => thirdAt o st t (fairAt o st t) liar)
  (fun _ _ _ z => ⟨id, rfl, by simp only [third_zero z, sum_const_zero, add_zero], if_pos rfl⟩) (.inl rfl) fun _ z => z
end MoulinMajority.Sealed.Identify
