import Refine.Glaze.Proof.Recoded.Steps
/-! # Prove and Answer with proofs in the crate's bytes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Answer Argument
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {V : Hash → Input → Bytes → Option Bool} {pub : Public × Pair}
  {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {s : Hosted Y} {t c}

theorem Yields.unique {α : Type} {p : Above₅ Y α} {a b} (h : Yields g p a) (h' : Yields g p b) : a = b := by
  induction p with
  | ret x => exact h.symm.trans h'
  | draw => exact h.elim
  | ask x k ih =>
    rcases x with z | m
    · exact ih _ h h'
    · exact h.elim
theorem foldlM_same {α β : Type} {u v : β → α → Run β} : ∀ (l : List α), (∀ a ∈ l, ∀ b, u b a = v b a) → ∀ {b}, l.foldlM u b = l.foldlM v b
  | [], _, _ => rfl
  | a :: l, h, b => by
    rw [List.foldlM_cons, List.foldlM_cons, h a List.mem_cons_self]
    exact congrArg _ (funext fun _ => foldlM_same l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem err_bind₇ {α β : Type} (e : Abort) (u : α → Run β) : (liftM (Except.error e : Except Abort α) >>= u) = liftM (Except.error e : Except Abort β) := rfl
theorem respond_recode (X : Outer) (φ V dl f) (p : Pool) (Γ κ ct k c y) :
    p.respond (programsFor (X.recode φ V) dl i S f) Γ κ ct k c y = p.respond (programsFor X dl i S f) Γ κ ct k c y := by
  unfold Pool.respond Pool.masks; rfl

theorem prove_both (hg : Y.Drawn g) (h : Sim g pub dealt s t c) (hi : HasSigner i S) {p a : Pool} (hp : p ∈ (s.signers i S).pool) (sh : Shadows a p)
    (m seed f) : p.prove (programsFor ((K.X g 0).recode K.φ V) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m seed =
      (p.prove (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m seed).map
        fun r => (r.1.map (shownOut (Y := Y) K.φ a (.prove m)), r.2) := by
  obtain ⟨id, hd, r, M, z, -, sz, big⟩ := h.living hi hp
  unfold Pool.prove
  rcases ec : p.called (Y.numbers (K.X g 0) (dealt i).1) m with e | ⟨b, k, sent, drawn, bd⟩
  · rfl
  obtain ⟨-, -, hb, hk, hs, ne⟩ := called_ok ec
  dsimp only
  rcases open_both (X := K.X g 0) (φ := K.φ) (V := V) (dl := dealt i) (i := i) (S := S) (f := f) p (keyFor (K.X g 0) (dealt i) i S)
    (Y.numbers (K.X g 0) (dealt i).1) b k drawn[k]!.1.rho bd sent seed with ⟨e, no⟩ | ⟨lam, values, π, lf, e, e'⟩
  · rw [Run.keep, Run.keep, ExceptT.run_bind, ExceptT.run_bind, e]
    revert no
    rcases (p.openLeaf (programsFor (K.X g 0) (dealt i) i S f) _ _ b k drawn[k]!.1.rho bd sent seed).run with _ | _ | x <;> intro no
    exacts [rfl, rfl, (no x rfl).elim]
  rw [Run.keep, Run.keep, ExceptT.run_bind, ExceptT.run_bind, e, e']
  have st := z.stages b hb
  rw [hs] at st
  obtain ⟨ct, stored, hct⟩ : ∃ ct : Dig, Stored g i (Y.Δ.shape (Y.Δ.rest (c.state i).1.1.1.2.2.key S i)) p id r (c.state i).2 M b ∧ str ct = bd.content := by
    revert st
    cases hd.stage b <;> intro u <;>
      first | exact (show False from u).elim | exact ⟨_, u.1, u.2.2.2.1⟩ | exact (ne (show _ ∧ _ ∧ _ ∧ _ from u).2.2.1).elim
  have kK : k < Y.ρ.K := hk
  have lt : b * Y.ρ.K + k < p.blocks * Y.ρ.K := by nlinarith
  have bB : p.blocks ≤ p.blocks * Y.ρ.K := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨⟨sd, fr, s1, -, -, s4, -⟩, s6⟩ := stored
  obtain ⟨co, sa, en, d, -, eκ, -, val, fx, -⟩ := s6 k kK
  have be : (keyFor (K.X g 0) (dealt i) i S).before p.fixed[b * Y.ρ.K + k]! p.coins[b * Y.ρ.K + k]! = before (M.values (b * Y.ρ.K + k)) := by
    rw [fx, ← co, val, Key.before, show (keyFor (K.X g 0) (dealt i) i S).kappa.toList.take 128 = _ from kappa_take _, ← (h.keys i).2.2.1, ← eκ]
    simp only [before, coin]
  have lv : values.length = 1035 := by
    have := (K.reads g 0 hg).opens (id, i, b) sd (M.values (b * Y.ρ.K + k)) (by show b < _; omega)
    rw [show (Y.numbers (K.X g 0) (dealt i).1).perBlock = Y.ρ.K from rfl, be, z.named.1, s1] at lf
    have := lf.symm.trans this
    split at this <;> cases this
    exact leaf_length _
  have pl (n) (hn : n < p.blocks + p.blocks * Y.ρ.K) : (path p.tree n).flatten.length = 64 * Glaze.Game.depth Y.G p.blocks := by
    obtain ⟨e1, e2⟩ := z.paths n (by rw [sz, ← z.named.2.2.2]; exact hn)
    rw [e1, Honest.flatten_length (w := 64) _ (by simp), List.length_map, List.length_reverse, e2, z.named.2.2.2, Nat.mul_comm]
  refine congrArg (fun o => some (Except.ok o, _)) ?_
  generalize hh : Pool.view bd.content k bd.scores[k]! ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ = head
  have lh : head.length = 6394 + 128 * Glaze.Game.depth Y.G a.blocks := by
    rw [← hh, sh.named.2.2.2]
    simp only [List.length_append, show (Y.numbers (K.X g 0) (dealt i).1).perBlock = Y.ρ.K from rfl, Honest.view_length (hct ▸ str_length ct),
      Reader.putF_len, List.length_ofFn, lv, sa, s4, str_length, pl _ (show p.blocks + (b * Y.ρ.K + k) < _ by omega), pl b (by omega)]
    omega
  simp only [shownOut]
  rw [List.drop_left' (by rw [List.length_append, lh, le_length]), List.append_assoc head (le 4 π.length), List.take_left' lh]

theorem erase_flatten (w : Party Y.ρ → Bytes) :
    (across (G := Y.G) (S.erase i) w).flatten = (across (G := Y.G) S fun j => if j = i then [] else w j).flatten := by
  unfold across
  generalize List.finRange _ = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases b : x = i
    · rw [List.filter_cons_of_neg (by simp [b]), ih]
      by_cases a : x ∈ S
      · rw [List.filter_cons_of_pos (by simpa using a), List.map_cons, List.flatten_cons, if_pos b, List.nil_append]
      · rw [List.filter_cons_of_neg (by simpa using a)]
    by_cases a : x ∈ S
    · rw [List.filter_cons_of_pos (by simp [a, b]), List.filter_cons_of_pos (by simpa using a), List.map_cons, List.map_cons, List.flatten_cons,
        List.flatten_cons, ih, if_neg b]
    · rw [List.filter_cons_of_neg (by simp [a]), List.filter_cons_of_neg (by simpa using a), ih]

theorem answer_both (hg : Y.Drawn g) (hV : Vets g (V (K.X g 0).H)) (h : Sim g pub dealt s t c) (hi : HasSigner i S) {p a : Pool} (hp : p ∈ (s.signers i S).pool)
    (sh : Shadows a p) (m : Bytes) : ∃ m', Yields g (passedIn K.φ S i a (.answer m)) (.answer m') ∧ m'.take 32 = m.take 32 ∧ blockIn m' = blockIn m ∧
      ∀ f, p.answer (programsFor ((K.X g 0).recode K.φ V) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m =
        p.answer (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) (keyFor (K.X g 0) (dealt i) i S) m' := by
  obtain ⟨id, hd, r, md, z, rs, sz, big⟩ := h.living hi hp
  have sb := sh.state.2 (blockIn m)
  have ta := sh.toss
  have rp : a.replies = p.replies := by rw [Pool.replies, Pool.replies, sh.named.2.1, sh.named.2.2.1]
  have bi (x : Bytes) : number ((x.drop 32).take 2) = blockIn x := rfl
  rw [passedIn, rp]
  by_cases pr : p.state[blockIn m]! matches .proved ..
  swap
  · refine ⟨m, ?_, rfl, rfl, fun f => ?_⟩
    · revert sb pr
      cases a.state[blockIn m]! <;> cases p.state[blockIn m]! <;> intro sb pr <;> first | exact sb.elim | exact (pr rfl).elim | exact Yields.pure _
    · simp only [Pool.answer, bi]
      revert pr
      cases p.state[blockIn m]! <;> intro pr <;> first | exact (pr rfl).elim | rfl
  revert sb pr
  rcases a.state[blockIn m]! with _ | _ | _ | ⟨_, _, bd', k', sent'⟩ | _ <;>
    rcases hs : p.state[blockIn m]! with _ | _ | _ | ⟨ys, links, bd, k, sent⟩ | _ <;> intro sb pr <;> first | exact sb.elim | cases pr
  obtain ⟨sb, rfl, rfl⟩ := sb
  have hb : blockIn m < p.blocks := by
    by_contra n
    rw [getElem!_neg p.state _ (by rwa [z.lengths.2.2.2.2])] at hs; cases hs
  have sg := z.stages _ hb
  rw [hs] at sg
  obtain ⟨ct, kk, cc, os, rfl, hct, ⟨pick, p1, ce⟩, rfl⟩ : ∃ ct : Dig, ∃ kk : Fin Y.ρ.K, ∃ cc : Chal, ∃ os : Party Y.ρ → Score,
      k' = kk.val ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k']!, x.c = chal cc) ∧ sent' = across (G := Y.G) S (fun j => field (os j)) := by
    revert sg; cases hd.stage (blockIn m) <;> simp only [AtStage, false_imp_iff]
    exact fun a => ⟨_, _, _, _, a.1, a.2.1, a.2.2.1, rs ▸ a.2.2.2.1⟩
  obtain ⟨tt, ht⟩ : ∃ tt, p.toss = some tt := Option.ne_none_iff_exists'.1 fun w => by rw [z.early w _ hb] at hs; cases hs
  have lk := z.link
  rw [z.tag.2.1.1 (by rw [ht]; rfl)] at lk
  have op := lk.2 tt ht
  rw [ht] at ta
  obtain ⟨t', ht', st⟩ : ∃ t', a.toss = some t' ∧ SameToss t' tt := by revert ta; cases a.toss <;> intro ta <;> cases ta; exact ⟨_, rfl, ‹_›⟩
  rw [ht']
  rcases er : p.replies.all (m.drop 34) with x' | raw
  · refine ⟨m, Yields.pure _, rfl, rfl, fun f => ?_⟩
    simp only [Pool.answer, bi, hs, Pool.release, er, err_bind₇]
  by_cases c1 : m.length < 34
  · exact ⟨m, by simp only [if_pos c1]; exact Yields.pure _, rfl, rfl, fun f => by simp only [Pool.answer, if_pos c1]⟩
  have pl {l j} (w : At (G := Y.G) S l j) : a.set.idxOf j.val = l := by
    rw [sh.named.2.1, z.named.2.1, ← w.get (·.val), getElem!_pos (across (G := Y.G) S (·.val)) l (by simpa using w.lt)]
    exact ((members_nodup (G := Y.G) (S := S)).map Fin.val_injective).idxOf_getElem ..
  have pc : (bd'.picks[kk.val]!.elim default (·.c) : Fips204.R) = chal cc := by
    have := sb.picks kk
    rw [show bd.picks[kk.val]! = _ from p1] at this
    revert this
    cases bd'.picks[kk.val]! <;> intro this
    · cases this
    · exact (Option.some.inj this).trans ce
  have short (l : ℕ) : (raw[l]!).length < 2 ^ 32 := by
    by_cases w : l < raw.length
    · rw [getElem!_pos raw l w]; exact replies_short _ _ (Parse.all_ok.1 er) _ (List.getElem_mem _)
    · rw [getElem!_neg raw l w]; exact Nat.two_pow_pos _
  have one (j : Party Y.ρ) : ∃ u : Bytes, u.length < 2 ^ 32 ∧ (j ∈ S → ∀ l, At (G := Y.G) S l j → Yields g (rewritten K.φ a t' (blockIn m) kk bd'.content
      (bd'.picks[kk.val]!.elim default (·.c)) (placeIn a (across (G := Y.G) S fun j => field (os j)) j) (placeIn a raw j) j) u ∧ ∀ f,
      (p.checkReply (programsFor ((K.X g 0).recode K.φ V) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) tt (blockIn m) kk bd.content pick l
        (across (G := Y.G) S fun j => field (os j))[l]! raw[l]!).run =
      (p.checkReply (programsFor (K.X g 0) (dealt i) i S f) (Y.numbers (K.X g 0) (dealt i).1) tt (blockIn m) kk bd.content pick l
        (across (G := Y.G) S fun j => field (os j))[l]! u).run) := by
    by_cases hj : j ∈ S
    swap; · exact ⟨[], Nat.two_pow_pos _, fun w => (hj w).elim⟩
    obtain ⟨l, w⟩ := at_of_mem (G := Y.G) hj
    have all (f) := reply_both hg (K.reads g 0 hg) hV (dl := dealt i) (i := i) (S := S) (f := f) (l := l) (c := cc) (j := j) (v := (ct, kk, os j))
      z.named.1 hb big (by rw [z.named.2.1, w.get]) op.1.1.symm op.1.2.symm sh st raw[l]! (short l) ce
    obtain ⟨u, y1, y2, -⟩ := all fun _ => 0
    refine ⟨u, y2, fun _ l' w' => ?_⟩
    obtain rfl : l = l' := (pl w).symm.trans (pl w')
    rw [pc, sb.1, ← hct, placeIn, placeIn, pl w, w.get]
    refine ⟨y1, fun f => ?_⟩
    obtain ⟨u', y1', -, y3⟩ := all f
    rw [y1.unique y1']; exact y3
  choose u hl hu using one
  have own := z.at hi.2.1
  have l34 : (m.take 34).length = 34 := by rw [List.length_take]; omega
  let x (l : ℕ) : Bytes := (across (G := Y.G) S u)[l]!
  have xl (l) : (x l).length < 2 ^ 32 := by
    by_cases w : l < S.card
    · obtain ⟨j, w⟩ := at_of_lt (G := Y.G) w
      simp only [x, w.get]; exact hl j
    · simp only [x]; rw [getElem!_neg _ l (by rwa [across_length])]; exact Nat.two_pow_pos _
  have form : (across (G := Y.G) (S.erase i) fun j => le 4 (u j).length ++ u j).flatten =
      ((List.range p.set.length).map fun l => if l = p.place then [] else le 4 (x l).length ++ x l).flatten := by
    rw [erase_flatten, z.card]
    refine congrArg _ (range_across (G := Y.G) (S := S) fun l j w => ?_).symm
    simp only [x, w.get]
    exact if_congr ⟨fun e => Option.some.inj (w.symm.trans (e ▸ own)), fun e => (pl w).symm.trans (by rw [e]; exact pl own)⟩ rfl rfl
  have t32 : (m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (u j).length ++ u j).flatten).take 32 = m.take 32 := by
    rw [List.take_append_of_le_length (by omega), List.take_take]; rfl
  have b2 : blockIn (m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (u j).length ++ u j).flatten) = blockIn m := by
    rw [blockIn, blockIn, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take,
      List.take_take]; rfl
  refine ⟨_, ?_, t32, b2, fun f => ?_⟩
  · simp only [if_neg c1]
    refine Yields.over _ (Yields.members u fun j hj => ?_) (congrArg (fun v => Request.answer (_ ++ List.flatten v)) (across_congr fun j hj => by
      simp only [if_pos hj]))
    obtain ⟨l, w⟩ := at_of_mem (G := Y.G) (Finset.mem_of_mem_erase hj)
    exact (hu j w.mem l w).1
  have er' : p.replies.all ((m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (u j).length ++ u j).flatten).drop 34) =
      .ok ((List.range p.set.length).map fun l => if l = p.place then [] else x l) := by
    rw [List.drop_left' l34, form, Parse.all_ok, Pool.replies]
    simpa only [List.append_nil] using replies_app p.place x xl p.set.length []
  have c2 : ¬ (m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (u j).length ++ u j).flatten).length < 34 := by
    rw [List.length_append]; omega
  simp only [Pool.answer, bi, t32, b2, hs, if_neg c1, if_neg c2]
  split
  swap; · rfl
  refine congrArg (fun u : Run Bytes => u.run.map (·, p.put (blockIn m) .used)) ?_
  simp only [Pool.release, er, er', ht, show bd.picks[kk.val]! = _ from p1, orElse, Option.elim_some, ok_bind, respond_recode]
  refine congrArg (fun u : Run Four => u >>= _) (foldlM_same _ fun l hl' sum => ?_)
  split
  · rfl
  rename_i n
  obtain ⟨j, w⟩ := at_of_lt (G := Y.G) (z.card ▸ List.mem_range.1 hl')
  have : ((List.range p.set.length).map fun l => if l = p.place then [] else x l)[l]! = u j := by
    rw [getElem!_pos _ l (by simpa using hl'), List.getElem_map, List.getElem_range, if_neg n]
    exact w.get u
  rw [this]
  exact congrArg _ ((hu j w.mem l w).2 f)

end Refine.Glaze.Play
