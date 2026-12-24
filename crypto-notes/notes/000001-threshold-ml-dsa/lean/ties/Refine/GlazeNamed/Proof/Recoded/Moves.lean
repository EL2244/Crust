import Refine.GlazeNamed.Proof.Recoded.Steps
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Answer Argument
variable {Y : Setup} {X : Outer} {φ : Form} {B : Order Y.G} {dl : Public × Ledger Y.G × Vault Y.G} {g : Y.Tables} {V : Input → Bytes → Option Bool}
  {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {t : Notes Y}

theorem foldlM_same {α β : Type} {u v : β → α → Run β} : ∀ (l : List α), (∀ a ∈ l, ∀ b, u b a = v b a) → ∀ {b}, l.foldlM u b = l.foldlM v b
  | [], _, _ => rfl
  | a :: l, h, b => by
    rw [List.foldlM_cons, List.foldlM_cons, h a List.mem_cons_self]
    exact congrArg _ (funext fun _ => foldlM_same l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem err_bind₇ {α β : Type} (e : Abort) (u : α → Run β) : (liftM (Except.error e : Except Abort α) >>= u) = liftM (Except.error e : Except Abort β) := rfl
theorem respond_recode (X : Outer) (φ V dl B f) (p : Pool) (Γ κ ct k c y) :
    p.respond (programsFor (X.recode φ V) dl i S B f) Γ κ ct k c y = p.respond (programsFor X dl i S B f) Γ κ ct k c y := by
  unfold Pool.respond Pool.masks; rfl

theorem prove_both (hX : ReadsAll X g φ (idle B)) {H st id hd r M} {p a : Pool} (z : Live g H i S B t st id hd r M p) (big : B.size < 2 ^ 16) (key : st.1.1.1.1.2.2.key = dl.2.2.key) (sh : Shadows a p)
    (m seed f) : p.prove (programsFor (X.recode φ V) dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (keyFor X dl i S (idle B)) m seed =
      (p.prove (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (keyFor X dl i S (idle B)) m seed).map
        fun r => (r.1.map (shownOut φ (idle B) a (.prove m)), r.2) := by
  have hB := z.named.2.2.2
  have big : p.blocks * B.K < 2 ^ 16 := hB ▸ big
  unfold Pool.prove
  rcases ec : p.called (Y.numbers X dl.1 (idle B)) m with e | ⟨b, k, sent, drawn, bd⟩
  · rfl
  obtain ⟨-, -, hb, hk, hs, -⟩ := called_ok ec
  dsimp only
  rcases open_both (X := X) (φ := φ) (V := V) (dl := dl) (i := i) (S := S) (f := f) (B := idle B) p (keyFor X dl i S (idle B))
    (Y.numbers X dl.1 (idle B)) b k drawn[k]!.1.rho bd sent seed with ⟨e, no⟩ | ⟨lam, values, π, hv, l64, lf, e, e'⟩
  · rw [Run.keep, Run.keep, ExceptT.run_bind, ExceptT.run_bind, e]
    revert no
    rcases (p.openLeaf (programsFor X dl i S (idle B) f) _ _ b k drawn[k]!.1.rho bd sent seed).run with _ | _ | x <;> intro no
    exacts [rfl, rfl, (no x rfl).elim]
  rw [Run.keep, Run.keep, ExceptT.run_bind, ExceptT.run_bind, e, e']
  have sg := z.stages b hb
  rw [hs] at sg
  obtain ⟨ct, stored, hct⟩ : ∃ ct : Dig, Stored g i B (Y.Δ.shape B.row (Y.Δ.rest st.1.1.1.1.2.2.key S i)) p id r st.1.2 M b ∧ str ct = bd.content := by
    revert sg
    cases hd.stage b <;> intro u <;>
      first | exact (show False from u).elim | exact ⟨_, u.1, u.2.2.2.1⟩
  have kK : k < B.K := hk
  have lt : b * B.K + k < p.blocks * B.K := by nlinarith
  have bB : p.blocks ≤ p.blocks * B.K := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨⟨sd, fr, s1, -, -, s4, -⟩, s6⟩ := stored
  obtain ⟨co, sa, en, d, -, eκ, -, val, fx, -⟩ := s6 k kK
  have be : (keyFor X dl i S (idle B)).before p.fixed[b * B.K + k]! p.coins[b * B.K + k]! = before (M.values (b * B.K + k)) := by
    rw [fx, ← co, val, Key.before, show (keyFor X dl i S (idle B)).kappa.toList.take 128 = _ from kappa_take _, ← key, ← eκ]
    simp only [before, coin]
  have lv : values.length = 1035 := by
    have := hX.opens (id, i, b) sd (M.values (b * B.K + k)) (by show b < _; omega)
    rw [show (Y.numbers X dl.1 (idle B)).perBlock = B.K from rfl, be, z.named.1, s1] at lf
    have := lf.symm.trans this
    split at this <;> cases this
    exact leaf_length _
  have pl (n) (hn : n < p.blocks + p.blocks * B.K) : (path p.tree n).flatten.length = 64 * Glaze.Game.depth ⟨p.blocks, B.K⟩ := by
    obtain ⟨e1, e2⟩ := z.paths n (by rw [hB] at hn; exact hn)
    rw [e1, Honest.flatten_length (w := 64) _ (by simp), List.length_map, List.length_reverse, e2, z.named.2.2.2, Nat.mul_comm]
  refine congrArg (fun o => some (Except.ok o, _)) ?_
  generalize hh : Pool.view hv k bd.scores[k]! ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ = head
  have lh : head.length = 6394 + 128 * Glaze.Game.depth ⟨a.blocks, B.K⟩ := by
    rw [← hh, sh.named.2.2.2]
    simp only [List.length_append, show (Y.numbers X dl.1 (idle B)).perBlock = B.K from rfl, Honest.view_length (l64 (hct ▸ str_length ct)),
      Reader.putF_len, List.length_ofFn, lv, sa, s4, str_length, pl _ (show p.blocks + (b * B.K + k) < _ by omega), pl b (by omega)]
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

theorem yields_rewritten (g : Y.Tables) (φ : Form) (B : Order Y.G) (p t b a ct c sent raw j) : ∃ u, Yields g (rewritten φ B p t b a ct c sent raw j) u := by
  unfold rewritten
  cases partsOf B p raw with
  | none => exact ⟨_, rfl⟩
  | some r =>
    obtain ⟨o, eo, -⟩ := brief_leaves (rebuilt_shape (Y := Y) _ _ _ _ r.proof) (argued g)
    exact ⟨_, Yields.next _ (Yields.look _) (Yields.next o (Yields.argued (rebuilt_shape ..).cheap.1 eo) (Yields.pure _))⟩
theorem head_kept {m : Bytes} (c : ¬ m.length < 34) (x : Bytes) :
    (m.take 34 ++ x).take 32 = m.take 32 ∧ blockIn (m.take 34 ++ x) = blockIn m ∧ ¬ (m.take 34 ++ x).length < 34 := by
  have l34 : (m.take 34).length = 34 := by rw [List.length_take]; omega
  refine ⟨by rw [List.take_append_of_le_length (by omega), List.take_take]; rfl, ?_, by rw [List.length_append]; omega⟩
  rw [blockIn, blockIn, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take,
    List.take_take]; rfl
/-- For each shadow, the rewritten request names the same pool and block. -/
theorem passed_keeps (g : Y.Tables) (φ : Form) (B : Order Y.G) (a : Pool) (S i) (m : Bytes) : ∃ m', Yields g (passedIn φ B a S i (.answer m)) (.answer m') ∧
    m'.take 32 = m.take 32 ∧ blockIn m' = blockIn m ∧ (m'.length < 34) = (m.length < 34) := by
  rw [passedIn]
  (repeat' split) <;> first | exact ⟨m, rfl, rfl, rfl, rfl⟩ | skip
  rename_i c
  choose u hu using yields_rewritten g φ B a
  exact ⟨_, Yields.over _ (Yields.members _ fun j _ => hu ..) rfl, (head_kept c _).1, (head_kept c _).2.1, propext (iff_of_false (head_kept c _).2.2 c)⟩

theorem answer_both (hg : Y.Drawn g) (hX : ReadsAll X g φ (idle B)) (hV : Vets g (idle B) V) {H st id hd r M} {p a : Pool} (z : Live g H i S B t st id hd r M p) (big : B.size < 2 ^ 16) (rs : r.set = S) (hi : i ∈ S)
    (sh : Shadows a p) (m : Bytes) : ∃ m', Yields g (passedIn φ (idle B) a S i (.answer m)) (.answer m') ∧ m'.take 32 = m.take 32 ∧ blockIn m' = blockIn m ∧
      ∀ f, p.answer (programsFor (X.recode φ V) dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (keyFor X dl i S (idle B)) m =
        p.answer (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (keyFor X dl i S (idle B)) m' := by
  have hB := z.named.2.2.2
  have big : p.blocks * B.K < 2 ^ 16 := hB ▸ big
  have sb := sh.state.2 (blockIn m)
  have ta := sh.toss
  have rp : a.replies = p.replies := by rw [Pool.replies, Pool.replies, sh.named.2.1, sh.named.2.2.1]
  have bi (x : Bytes) : number ((x.drop 32).take 2) = blockIn x := rfl
  by_cases pr : p.state[blockIn m]! matches .proved ..
  swap
  · obtain ⟨m', y, e1, e2, e3⟩ := passed_keeps g φ (idle B) a S i m
    refine ⟨m', y, e1, e2, fun f => ?_⟩
    simp only [Pool.answer, bi, e1, e2, e3]
    revert pr
    cases p.state[blockIn m]! <;> intro pr <;> first | exact (pr rfl).elim | rfl
  rw [passedIn, rp]
  revert sb pr
  rcases a.state[blockIn m]! with _ | _ | _ | ⟨_, _, bd', k', sent'⟩ | _ <;>
    rcases hs : p.state[blockIn m]! with _ | _ | _ | ⟨ys, links, bd, k, sent⟩ | _ <;> intro sb pr <;> first | exact sb.elim | cases pr
  obtain ⟨sb, rfl, rfl⟩ := sb
  have hb : blockIn m < p.blocks := by
    by_contra n
    rw [getElem!_neg p.state _ (by rwa [z.lengths.2.2.2.2])] at hs; cases hs
  have sg := z.stages _ hb
  rw [hs] at sg
  obtain ⟨ct, cc, os, kK, hct, ⟨pick, p1, ce⟩, rfl⟩ : ∃ ct : Dig, ∃ cc : Chal, ∃ os : Party Y.ρ → Score,
      k' < B.K ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k']!, x.c = chal cc) ∧ sent' = across (G := Y.G) S (fun j => field (os j)) := by
    revert sg; cases hd.stage (blockIn m) <;> simp only [AtStage, false_imp_iff]
    exact fun a => ⟨_, _, _, a.2.1, a.2.2.1, a.2.2.2.1.imp fun _ u => ⟨u.1, u.2.1⟩, rs ▸ a.2.2.2.2.1⟩
  obtain ⟨tt, ht⟩ : ∃ tt, p.toss = some tt := Option.ne_none_iff_exists'.1 fun w => by rw [z.early w _ hb] at hs; cases hs
  have lk := z.link
  rw [z.tag.2.1.1 (by rw [ht]; rfl)] at lk
  have op := lk.2 tt ht
  obtain ⟨t', ht', st'⟩ := ta tt ht
  rw [show a.toss = _ from ht']
  rcases er : p.replies.all (m.drop 34) with x' | raw
  · refine ⟨m, Yields.pure _, rfl, rfl, fun f => ?_⟩
    simp only [Pool.answer, bi, hs, Pool.release, er, err_bind₇]
  by_cases c1 : m.length < 34
  · exact ⟨m, by simp only [if_pos c1]; exact Yields.pure _, rfl, rfl, fun f => by simp only [Pool.answer, if_pos c1]⟩
  have pl {l j} (w : At (G := Y.G) S l j) : a.set.idxOf j.val = l := by
    rw [sh.named.2.1, z.named.2.1, ← w.get (·.val), getElem!_pos (across (G := Y.G) S (·.val)) l (by simpa using w.lt)]
    exact ((members_nodup (G := Y.G) (S := S)).map Fin.val_injective).idxOf_getElem ..
  have pc : (bd'.picks[k']!.elim default (·.c) : Fips204.R) = chal cc := by
    have := sb.picks k'
    rw [show bd.picks[k']! = _ from p1] at this
    revert this
    cases bd'.picks[k']! <;> intro this
    · cases this
    · exact (Option.some.inj this).trans ce
  have short (l : ℕ) : (raw[l]!).length < 2 ^ 32 := by
    by_cases w : l < raw.length
    · rw [getElem!_pos raw l w]; exact replies_short _ _ (Parse.all_ok.1 er) _ (List.getElem_mem _)
    · rw [getElem!_neg raw l w]; exact Nat.two_pow_pos _
  have one (j : Party Y.ρ) : ∃ u : Bytes, u.length < 2 ^ 32 ∧ (j ∈ S → ∀ l, At (G := Y.G) S l j → Yields g (rewritten φ (idle B) a t' (blockIn m) k' bd'.content
      (bd'.picks[k']!.elim default (·.c)) (placeIn a (across (G := Y.G) S fun j => field (os j)) j) (placeIn a raw j) j) u ∧ ∀ f,
      (p.checkReply (programsFor (X.recode φ V) dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) tt (blockIn m) k' bd.content pick l
        (across (G := Y.G) S fun j => field (os j))[l]! raw[l]!).run =
      (p.checkReply (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) tt (blockIn m) k' bd.content pick l
        (across (G := Y.G) S fun j => field (os j))[l]! u).run) := by
    by_cases hj : j ∈ S
    swap; · exact ⟨[], Nat.two_pow_pos _, fun w => (hj w).elim⟩
    obtain ⟨l, w⟩ := at_of_mem (G := Y.G) hj
    have all (f) := reply_both hg hX hV (dl := dl) (i := i) (S := S) (f := f) (l := l) (c := cc) (j := j) (v := (ct, k', os j))
      kK z.named.1 hb big (by rw [z.named.2.1, w.get]) op.1.1.symm op.1.2.symm sh st' raw[l]! (short l) ce
    obtain ⟨u, y1, y2, -⟩ := all fun _ => 0
    refine ⟨u, y2, fun _ l' w' => ?_⟩
    obtain rfl : l = l' := (pl w).symm.trans (pl w')
    rw [pc, sb.1, ← hct, placeIn, placeIn, pl w, w.get]
    refine ⟨y1, fun f => ?_⟩
    obtain ⟨u', y1', -, y3⟩ := all f
    rw [y1.unique y1']; exact y3
  choose u hl hu using one
  have own := z.at hi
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
  simp only [Pool.release, er, er', ht, show bd.picks[k']! = _ from p1, orElse, Option.elim_some, ok_bind, respond_recode]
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
