import Refine.Seed.Witness.PlayBatchRun

/-! # The end of the run, and its chance -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Common Finset Refine.Seed.Batch Refine.Seed.BatchTop Refine.Seed.BatchTop.Proof
open Refine.Seed.BatchTop.Proof.Cells hiding stepAt
open _root_.Seed.Phase (Low Member Step Post Part Slot Ctx Got parts view context colAt slices)
open Session (parties present rising following packF unpackF)
open SessionTop (Block Posts Vk Msg ofBlock ctBytes ringOf tabled)
open Session.Proof (setup_sizes parties_length cast_val val_cast)
open Batch.Proof (mem_committee' committee_eq)
open Goes (stepAt)
attribute [local irreducible] rising

variable {st : setup.Setup} {G : BatchTop.Given st}
open SessionTop.Proof.Wrap (ev ev_bind ev_call ev_map ev_pure Plain law_ev)
open SessionTop.Proof (calls_bind calls_map calls_mono calls_call calls_pure)
variable {z : CDraws G} {bs : List (List ℕ)}

theorem chunk {f : ℕ → List ℕ} {c : ℕ} : ∀ {t : ℕ}, (∀ i < t, (f i).length = c) → ∀ k < t,
    ∃ r, ((List.range t).flatMap f).drop (c * k) = f k ++ r
  | t + 1, h, k, hk => by
    have l : ((List.range t).flatMap f).length = c * t := by
      rw [Session.Proof.flatMap_const _ _ c fun i hi => h i (by have := List.mem_range.1 hi; omega), List.length_range]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    obtain rfl | lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk)
    · exact ⟨[], (List.drop_left' l).trans (List.append_nil _).symm⟩
    · obtain ⟨r, e⟩ := chunk (fun i hi => h i (by omega)) k lt
      exact ⟨r ++ f t, by rw [List.drop_append_of_le_length (l ▸ Nat.mul_le_mul_left c lt.le), e, List.append_assoc]⟩

/-- The call fix reads a root of keys through rootOf alone. -/
theorem fix_root (ok : Ok G) (W : World G) (k k' b) (h : rootOf G k = rootOf G k') :
    step z W (.fix k b) = step z W (.fix k' b) := by
  have c := (code_is_machine st G ok z []).2.2
  simp only [step, BatchTop.moved, c, h]
theorem keys_like {H H' : Batch.Calls} (h1 : H.S.node = H'.S.node) (h2 : H.keyLeaf = H'.keyLeaf) {γ}
    {m m' : Member F (types st)} (a : m.squares = m'.squares) (b : m.digits = m'.digits) (c : m.opened = m'.opened) {k}
    (e : KeysAre H st γ m k) : KeysAre H' st γ m' k := by
  unfold KeysAre keyLeaves at *
  rw [← a, ← b, ← c, ← h1, ← h2]; exact e

variable (ok : Ok G) (hp : Passes G)
include ok hp
/-- The last replies sign the root. -/
theorem Wrote.last (g : Wrote z.1 z.2.2.1 z.2.2.2 z.2.1 9 bs) {a : ℕ} (ha : a < st.n.val) : ∃ s, s.length = 3309 ∧
    bs.getD a [] = [50, 0, 0, 0, 27, 0] ++ (Log.bytesOf (goes z.1).root ++ ([237, 12, 0, 0] ++ s)) ∧
    Log.signedBy (testing G z.2.2.1).S.toCalls (lastingRing st (keysOf G z.2.1)) (a + 1) Log.context (Log.bytesOf
      (Log.idOf (testing G z.2.2.1).S.toCalls (dig st.sid) (a + 1) 27 (Log.bytesOf (goes z.1).root) [])) s := by
  have hn := ok.2.1.2.1
  have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
  have hi : ((a + 1 : ℕ) : F) ∈ committee st := (mem_committee' hn).2 (by omega)
  obtain ⟨s, hs, e⟩ := g.reply _ hi
  rw [signAt_eq (by omega), decide_eq_true rfl] at hs
  obtain ⟨l, sg⟩ := lasting_signed (T := z.2.2.1) ok hp hi hs
  have hd : head z.1 z.2.2.1 9 ((a + 1 : ℕ) : F) = [27, 0] ++ Log.bytesOf (goes z.1).root := rfl
  refine ⟨s, l, ?_, ?_⟩
  · rw [ev, Nat.add_sub_cancel] at e
    rw [List.getD_eq_getElem?_getD, e, hd]
    show Log.frame _ ++ Log.frame s ++ [] = _
    simp [Log.frame, l, Log.Proof.bytesOf_length]
  · have id : idAt z.1 z.2.2.1 z.2.2.2 9 ((a + 1 : ℕ) : F) =
        Log.idOf (testing G z.2.2.1).S.toCalls (dig st.sid) (a + 1) 27 (Log.bytesOf (goes z.1).root) [] := by
      rw [idAt, hd, ev, Log.idOf, Nat.mod_eq_of_lt (by omega)]
      show ((postIn z.1.2.2.1 (σ z.1 9) (dig st.sid) (a + 1) ([27, 0] ++ Log.bytesOf (goes z.1).root)).map
        z.1.2.2.1).getD _ = _
      rw [postIn, if_neg fun c => nomatch c.2]
      rfl
    rw [id, ev] at sg
    exact sg

theorem Wrote.proof (g : Wrote z.1 z.2.2.1 z.2.2.2 z.2.1 9 bs) : rootOf G (rootIn G bs) = (goes z.1).root ∧
    Proof G z.2.2.1 (keysOf G z.2.1) (goes z.1).root (sliceOf (proofIn st bs)) := by
  obtain ⟨hn, -, -, -, tn, -⟩ := setup_sizes ok.2.1
  have n4 := ok.2.1.1
  choose! s h1 h2 h3 using fun a ha => g.last ok hp (a := a) ha
  have cut : ∀ a < st.t.val, ((bs.getD a []).drop 58).take 3309 = s a := fun a ha => by
    rw [h2 a (by omega), ← List.append_assoc, ← List.append_assoc,
      List.drop_left' (by simp [Log.Proof.bytesOf_length]), List.take_of_length_le (h1 a (by omega)).le]
  have len : ∀ a < st.t.val, ((a + 1) :: ((bs.getD a []).drop 58).take 3309).length = 3310 := fun a ha => by
    rw [cut a ha, List.length_cons, h1 a (by omega)]
  have all : (proofIn st bs).length = 3310 * st.t.val := by
    rw [proofIn, Session.Proof.flatMap_const _ _ 3310 fun i hi => len i (List.mem_range.1 hi), List.length_range]
  have at' : ∀ k < st.t.val, (proofIn st bs).getD (3310 * k) 0 = k + 1 ∧
      ((proofIn st bs).drop (3310 * k + 1)).take 3309 = s k := fun k hk => by
    obtain ⟨r, e⟩ := chunk len k hk
    rw [cut k hk] at e
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (3310 * k), ← List.getElem?_drop, proofIn, e]; rfl
    · rw [← List.drop_drop, proofIn, e]
      exact List.take_left' (h1 k (by omega))
  refine ⟨?_, ?_⟩
  · have e : Session.digIn (bs.getD 0 []) 6 = (goes z.1).root := by
      rw [h2 0 (by omega)]
      exact Session.Proof.Params.digIn_of fun i => by
        rw [List.getElem?_append_right (by simp), show ([50, 0, 0, 0, 27, 0] : List ℕ).length = 6 from rfl, Nat.add_sub_cancel_left]
        exact Session.Proof.Params.ofFn_at (fun i => ((goes z.1).root i).val) _ i
    rw [rootIn, e]
    exact epsilon_spec (p := fun k => rootOf G k = (goes z.1).root) ⟨_, rfl⟩
  · rw [Proof, nats_sliceOf (fun x hx => ?_) (all ▸ le_trans (by omega) ok.1)]
    · refine ⟨all.trans (Nat.mul_comm ..), ?_, fun k hk => ?_⟩
      · rw [List.map_congr_left fun k hk => (at' k (List.mem_range.1 hk)).1, ← List.range_succ_eq_map]
        exact List.pairwise_lt_range.isChain
      · rw [(at' k hk).1, (at' k hk).2]
        exact h3 k (lt_of_lt_of_le hk tn)
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
      have := List.mem_range.1 ha
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have lt : a < bs.length := by rw [g.length]; omega
        rw [List.getD_eq_getElem _ _ lt] at hx
        exact g.bytes _ (List.getElem_mem lt) x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- On each draw on which nothing fails and no inputs meet, the keys are out when the adversary ends. No signature is
forged in this run. -/
theorem reaches (h0 : G.first = ∅) (h1 : committee st ⊆ G.holds) (luck : Lucky z)
    (hm : ¬ (worldOf z (ev (code z) (deliverer G) []).2).ghost.met) :
    Out (ev (code z) (deliverer G) []).1 z (worldOf z (ev (code z) (deliverer G) []).2) := by
  rw [deliverer, ev_bind, ev_map, ev_call] at hm ⊢
  have m1 : ¬ (gOn z (ev (code z) (turns G 10) []).2).met := fun a => hm (by rw [ghost_eq ok]; exact met_later (List.suffix_cons ..) a)
  obtain ⟨a, b⟩ := turns_spec ok h0 h1 hp luck 10 le_rfl m1
  obtain ⟨p1, p2⟩ := Wrote.proof ok hp b
  generalize (ev (code z) (turns G 10) []).1 = bs at *
  generalize (ev (code z) (turns G 10) []).2 = cs at *
  have e : (worldOf z (.fix (rootIn G bs) (sliceOf (proofIn st bs)) :: cs)).ghost.σ = { (gOn z cs).σ with
      fixed := ((goes z.1).root, true) :: (gOn z cs).σ.fixed } := by
    rw [ghost_eq ok, gOn, gAfter_cons, ← gOn]
    generalize gOn z cs = g at a
    show (if Proof G _ _ (rootOf G _) _ then _ else _) = _
    rw [p1, if_pos p2, decide_eq_true fun l => by rw [a.out l, h0, a.clean.1]; simp]
  have nf : ¬ (worldOf z (.fix (rootIn G bs) (sliceOf (proofIn st bs)) :: cs)).ghost.forged := by
    rw [ghost_eq ok]; exact a.unforged
  have one : (1 : F) ∈ committee st := (mem_committee' ok.2.1.2.1).2 (by have := ok.2.1.1; rw [ZMod.val_one]; omega)
  refine ⟨by rw [e]; exact List.mem_cons_self, by rw [e]; exact a.secret.trans (if_pos ⟨1, one, by norm_num⟩), luck.some,
    fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨s, h1, h2, h3⟩ := b.last ok hp hi
    show Log.signedBy _ _ _ _ _ (((bs.getD i []).drop 58).take 3309) = true
    rw [h2, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [Log.Proof.bytesOf_length]),
      List.take_of_length_le h1.le]
    exact h3
  obtain ⟨c1, c2⟩ := (code_is_machine st G ok z _).2.1 hm nf j (by rwa [h0, sdiff_empty])
  have hl : ((worldOf z (.fix (rootIn G bs) (sliceOf (proofIn st bs)) :: cs)).ghost.σ.mem j).last = some .show := by
    rw [e]; exact (a.has j hj).last
  rcases w : (worldOf z (.fix (rootIn G bs) (sliceOf (proofIn st bs)) :: cs)).code j with _ | r
  · cases hl.symm.trans (congrArg (·.last) (c2 w).1).symm
  · refine ⟨r, rfl, ?_, ?_⟩
    · have n : stepNumber r.last = 27 := (c1 r w).2.1.trans (congrArg (fun s => (s.map number).getD 0) hl)
      revert n
      rcases r.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact fun _ => rfl | nofun
    · have has : (goes z.1).Has 10 j
          ((worldOf z (.fix (rootIn G bs) (sliceOf (proofIn st bs)) :: cs)).ghost.σ.mem j) := by rw [e]; exact a.has j hj
      have := (c1 r w).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨k, hk, e⟩ := (if_pos (show _ = 27 from congrArg (fun s => (s.map number).getD 0) hl)).mp this
      exact ⟨k, hk, keys_like rfl rfl (has.squares (by norm_num)) (has.digits (by norm_num)) (has.opened le_rfl) e⟩
omit ok hp

/-! ## Calls -/

theorem plain_turn (bs) : ∀ l, Plain (turn G bs l)
  | [] => trivial
  | _ :: l => fun _ => (plain_turn bs l).bind fun _ => trivial
theorem plain_turns : ∀ k, Plain (turns G k)
  | 0 => trivial
  | k + 1 => (plain_turns k).bind fun _ => plain_turn _ _
theorem calls_turn (o : CCall G → Bool) (bs) : ∀ l, (turn G bs l).Calls o l.length
  | [] => trivial
  | _ :: l => calls_mono (calls_bind (calls_call _ (Bool.toNat_le _)) fun _ =>
      calls_bind (calls_turn o bs l) fun _ => calls_pure _ 0) (by simp [Nat.add_comm])
theorem calls_turns (o : CCall G → Bool) : ∀ k, (turns G k).Calls o (k * st.n.val)
  | 0 => trivial
  | k + 1 => calls_mono (calls_bind (calls_turns o k) fun _ => calls_turn o _ _) (by rw [parties_length, Nat.succ_mul])

/-- At most n replies of bytes. -/
def Fine (n : ℕ) (bs : List (List ℕ)) : Prop := bs.length ≤ n ∧ ∀ b ∈ bs, ∀ x ∈ b, x < 256
theorem bytesIn_lt (o) : ∀ x ∈ bytesIn o, x < 256 := by
  unfold bytesIn
  split
  · split
    · assumption
    · nofun
  · nofun
def big : CCall G → Bool
  | .round _ b => decide (st.n.val < ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length) | _ => false
theorem few (hn : st.n.val ≤ 128) (h : Fine st.n.val bs) (j : F) :
    big (CCall.round (G := G) j (sliceOf (Log.delivered bs j.val))) = false := by
  obtain ⟨a, es, e, l⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) h.1 h.2 rfl
  refine decide_eq_false (not_lt.2 ?_)
  by_cases c : (Log.delivered bs j.val).length ≤ Usize.max
  · rw [nats_sliceOf a c, show Log.entriesFrom _ 0 = some es from e, Option.getD_some, ← List.length_map, l]
    exact (List.length_filterMap_le ..).trans (by rw [List.length_zipIdx]; exact h.1)
  · rw [sliceOf, dif_neg c, Slice.from_val, show Rust.nats ([] : List U8) = [] from rfl, Log.entriesFrom]
    simp
theorem big_turn {β : Type} (hn : st.n.val ≤ 128) (h : Fine st.n.val bs) : ∀ (l : List F) (f : List (List ℕ) → Adversary G β),
    (∀ r, Fine l.length r → (f r).Calls big 0) → (turn G bs l >>= f).Calls big 0
  | [], _, hf => hf [] ⟨le_rfl, nofun⟩
  | j :: l, f, hf => ⟨by rw [few hn h]; rfl, fun o => by
      have := big_turn hn h l (fun r => f (bytesIn o :: r)) fun r a =>
        hf _ ⟨Nat.succ_le_succ a.1, List.forall_mem_cons.2 ⟨bytesIn_lt o, a.2⟩⟩
      show ((turn G bs l >>= fun r => pure (bytesIn o :: r)) >>= f).Calls big (0 - _)
      rw [bind_assoc, Nat.zero_sub]
      simpa only [pure_bind] using this⟩
theorem big_turns {β : Type} (hn : st.n.val ≤ 128) : ∀ (k : ℕ) (f : List (List ℕ) → Adversary G β),
    (∀ r, Fine st.n.val r → (f r).Calls big 0) → (turns G k >>= f).Calls big 0
  | 0, _, hf => hf [] ⟨Nat.zero_le _, nofun⟩
  | k + 1, f, hf => by
    rw [turns, bind_assoc]
    exact big_turns hn k _ fun r a => big_turn hn a _ f fun r a => hf r (parties_length (st := st) ▸ a)
/-- The adversary makes 10n + 1 calls, 10n of them rounds, on deliveries of n entries at most. -/
theorem counted (hn : st.n.val ≤ 128) : Counted (deliverer G) (10 * st.n.val + 1) (10 * st.n.val) st.n.val :=
  ⟨calls_bind (calls_turns _ 10) fun _ => calls_map _ (calls_call _ le_rfl),
    calls_bind (n := 0) (calls_turns _ 10) fun _ => calls_map _ (calls_call _ le_rfl),
    big_turns hn 10 _ fun _ _ => calls_map _ (calls_call _ le_rfl)⟩

/-- The chance of an event in the game of a program that draws nothing. -/
theorem play_plain {α : Type} {𝒜 : Adversary G α} (h : Plain 𝒜) (E : α → CDraws G → World G → Prop) : cPlay 𝒜 E =
    _root_.Seed.share fun z => E (ev (code z) 𝒜 []).1 z (worldOf z (ev (code z) 𝒜 []).2) := by
  rw [← _root_.Seed.Session.Real.prob_share (fun z cs c => BatchTop.reply z (worldOf z cs) c) 𝒜,
    ← _root_.Seed.Tree.chance_list]
  unfold cPlay _root_.Seed.chance
  simp only [show ∀ z, lawWith (fun c cs => PMF.pure (BatchTop.reply z (worldOf z cs) c, c :: cs)) 𝒜 [] = _ from
    fun z => law_ev (code z) h [], PMF.pure_map]

theorem share_or {Ω : Type} [Fintype Ω] {D E E' : Ω → Prop} (h : ∀ ω, D ω → E ω ∨ E' ω) :
    _root_.Seed.share D ≤ _root_.Seed.share E + _root_.Seed.share E' := by
  unfold _root_.Seed.share
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card fun ω a => by simpa using h ω (by simpa using a)).trans (card_union_le ..)
theorem share_rest {Ω : Type} [Fintype Ω] [Nonempty Ω] {E L M : Ω → Prop} (h : ∀ ω, L ω → ¬ M ω → E ω) :
    1 - _root_.Seed.share (fun ω => ¬ L ω) - _root_.Seed.share M ≤ _root_.Seed.share E := by
  have a : _root_.Seed.share (fun _ : Ω => True) = 1 := by simp [_root_.Seed.share]
  have b := share_or (D := fun _ => True) (E := E) fun ω _ => _root_.em (E ω)
  have c := share_or (D := fun ω => ¬ E ω) (E := fun ω => ¬ L ω) (E' := M) fun ω k =>
    by_contra fun c => k (h ω (not_not.1 fun a => c (.inl a)) fun a => c (.inr a))
  linarith

/-- The keys come out but for the chance that something fails, and for the terms rare and twins. -/
theorem keys_out (ok : Ok G) (hp : Passes G) (h0 : G.first = ∅) (h1 : committee st ⊆ G.holds) {δ : ℝ} (hδ : Scattered G δ) :
    1 - _root_.Seed.share (fun z : CDraws G => ¬ Lucky z) -
      (rare st.n.val (10 * st.n.val + 1) (10 * st.n.val) st.n.val + twins st.n.val (10 * st.n.val + 1) (10 * st.n.val) δ) ≤
        cPlay (deliverer G) Out := by
  have pl : Plain (deliverer G) := (plain_turns 10).bind fun _ _ => trivial
  have R := (play_plain pl Met).symm.trans_le (rare_bound _ st G δ ok hδ _ _ _ _ (counted ok.2.1.2.1))
  exact (sub_le_sub_left R _).trans ((share_rest fun z => reaches ok hp h0 h1).trans (play_plain pl Out).ge)

end Refine.Seed.Witness.PlayBatch
