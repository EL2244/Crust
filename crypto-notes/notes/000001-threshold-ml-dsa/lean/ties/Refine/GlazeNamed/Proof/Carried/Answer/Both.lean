import Refine.GlazeNamed.Proof.Carried.Answer.Release
/-! # Answer on a proved block, in the text and in the game -/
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
namespace Answer
open Late (placeOf placeOf_lt across_placeOf placeOf_eq across_place sum_places)
variable {Y : Setup} {g : Y.Tables} {φ : Form} {X : Outer} {dl : Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ}
  {S : Finset (Party Y.ρ)} {f : Flow}

/-- What the front reads from the request past its first 34 bytes. -/
def got (φ : Form) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (B : Order Y.G) (rest : Bytes) (j : Party Y.ρ) : Option (Heard Y) :=
  (anyOf fun raw : Party Y.ρ → Bytes => (∀ j, (raw j).length < 2 ^ 32) ∧
    rest = (across (G := Y.G) (S.erase i) fun j => le 4 (raw j).length ++ raw j).flatten).bind fun raw => heard φ B (raw j)
section
variable (g i S) (id : B32) (B : Order Y.G) (r : Round Y.G) (n : ℕ) (ct hd : Dig) (k : ℕ) (c : Chal) (os : Party Y.ρ → Score)
def Good (x : Party Y.ρ → Option (Heard Y)) : Prop :=
  (∀ j ∈ S.erase i, ∃ y ∈ x j, Takes g id B (r.lines j).1 r.seed r.lam n ct c j (hd, k, os j) y) ∧
    (r.coins n).link r.lam + ∑ j ∈ S.erase i, (x j).elim 0 (·.1.2) = r.links n
def maskAt (key : B32) : Response := g (.inl (.inl (.inr (.inl (.inl (.mask key ct n))))))
def response (y share : Pair) (pair : Party Y.ρ → B32) : Response :=
  Common.modq y.1 + timesShare (Γ := Y.G) c share + ∑ l ∈ S.erase i, if i < l then maskAt g n ct (pair l) else -maskAt g n ct (pair l)
end

theorem polys_get (x : Pair) (a : Fin (5 * 256)) : x.1 a = ((polys x)[a.val / 256]!)[a.val % 256]! := by
  have h : a.val / 256 < 11 := by omega
  have e1 : (polys x)[a.val / 256]! = .ofFn (Spec.poly (Spec.flat x) ⟨_, h⟩) := by
    rw [polys, getElem!_pos _ _ (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]
  have e : (finProdFinEquiv ((⟨_, h⟩ : Fin 11), (⟨a.val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256))).val = a.val := Nat.mod_add_div _ _
  rw [e1, getElem!_pos (_ : R) (a.val % 256) (Nat.mod_lt _ (by norm_num)), Vector.getElem_ofFn, Spec.poly, Spec.flat,
    dif_pos (by rw [e]; exact a.isLt)]
  exact congrArg _ (Fin.ext e.symm)

theorem respond_eq {B} (hX : ReadsAll X g φ B) {p : Pool} (hs : p.set = across (G := Y.G) S (·.val)) (hi : i ∈ S) {n} (hn : n < 2 ^ 64) (ct c)
    {y d} (hy : Flat y d) : p.respond (programsFor X dl i S B f) (Y.numbers X dl.1 B) (keyFor X dl i S B) (str ct) n (chal c) y =
      pack 23 (List.ofFn fun x => (response g i S n ct c d (dl.2.2.key.share S i) dl.2.2.pair x).val) := by
  rw [Pool.respond, show (Y.numbers X dl.1 B).l = 5 from rfl, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  rw [Function.comp_apply]
  refine congrArg (fun v : Fq => v.val) ?_
  rw [response, Pi.add_apply, Late.bare_eq (G := Y.G) (κ := keyFor X dl i S B) c hy rfl (polys_get _) x]
  congr 1
  rw [Pool.masks, hs, across_map, across_sum, ← Finset.add_sum_erase _ _ hi, Finset.sum_apply]
  simp only [show (keyFor X dl i S B).id = i.val from rfl, lt_irrefl, if_false, zero_add]
  refine Finset.sum_congr rfl fun l hl => ?_
  have mk : maskAt g n ct (dl.2.2.pair l) x = mask (programsFor X dl i S B f).H (keyFor X dl i S B).pairs[l.val]! (str ct) n x := by
    rw [mask, stream, own_H (by decide), show (keyFor X dl i S B).pairs[l.val]! = str (dl.2.2.pair l) by simp [keyFor]]
    exact hX.gives (.inl (.inr (.inl (.inl (.mask _ ct n))))) hn x
  by_cases c : i < l
  · rw [if_pos (show i.val < l.val from c), if_pos c]; exact mk.symm
  · rw [if_neg (show ¬ i.val < l.val from c), if_neg c, if_pos (by
      have := Finset.ne_of_mem_erase hl; rw [Fin.ne_iff_vne] at this; rw [Fin.lt_def] at c; omega)]
    exact congrArg _ mk.symm

theorem release_run {B : Order Y.G} (hX : ReadsAll X g φ (idle B)) {p : Pool} {t : Toss} {id : B32} {b k : ℕ} {r : Round Y.G} {ct hd c os y bd pick d}
    (kK : k < B.K) (hid : p.id = str id) (hB : p.blocks = B.blocks) (hb : b < B.blocks) (big : B.size < 2 ^ 16)
    (hs : p.set = across (G := Y.G) S (·.val)) (hi : i ∈ S) (two : 2 ≤ S.card) (hp : p.place = placeOf (G := Y.G) S i)
    (hr : p.roots = across (G := Y.G) S fun j => str (r.lines j).1) (ht : p.toss = some t) (op : Opened r t) (size : r.order = B)
    (hct : str ct = bd.content) (hk : bd.picks[k]! = some pick) (hc : pick.c = chal c)
    (hh : Pool.head (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (str ct) pick = str hd) (hy : Flat y d) (rest : Bytes) :
    let n := b * B.K + k
    let run := (p.release (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (keyFor X dl i S (idle B)) b k y (four ((r.coins n).link r.lam)) bd
      (across (G := Y.G) S fun j => field (os j)) rest).run
    let G := Good g i S id B r n ct hd k c os (got φ i S B rest)
    G ∧ run = some (.ok (pack 23 (List.ofFn fun x => (response g i S n ct c d (dl.2.2.key.share S i) dl.2.2.pair x).val))) ∨
      ¬ G ∧ ∃ e, run = some (.error e) := by
  intro n run G
  have big' : B.blocks * B.K < 2 ^ 16 := big
  have lt : n < B.blocks * B.K := calc
    n < (b + 1) * B.K := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hb
  have card : p.set.length = S.card := by rw [hs, across_length]
  have ok {α β} (x : α) (k : α → Run β) : ((liftM (Except.ok x : Except Abort α) : Run α) >>= k).run = (k x).run := rfl
  have flat (x : ℕ → Bytes) : ((List.range S.card).map fun l => if l = p.place then [] else le 4 (x l).length ++ x l).flatten =
      (across (G := Y.G) (S.erase i) fun j => le 4 (x (placeOf (G := Y.G) S j)).length ++ x (placeOf (G := Y.G) S j)).flatten := by
    rw [Late.across_erase, Late.range_places (G := Y.G)]
    refine congrArg _ (across_congr fun j hj => ?_)
    by_cases e : j = i
    · rw [if_pos e, if_pos (e ▸ hp.symm)]
    · rw [if_neg e, if_neg fun z => e (Fin.ext (by rw [← across_placeOf (G := Y.G) hj (·.val), z, hp, across_placeOf hi]))]
  unfold G got anyOf
  split
  swap
  · rename_i no
    obtain ⟨j, hj⟩ : (S.erase i).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
    refine .inr ⟨fun h => by simpa using h.1 j hj, ?_⟩
    rcases er : p.replies.all rest with e | rs
    · exact ⟨e, by simp only [run, Pool.release, er]; rfl⟩
    have a := Parse.all_ok.1 er
    obtain ⟨len, e⟩ := Late.replies_eq p.place _ a
    refine (no ⟨fun j => rs[placeOf (G := Y.G) S j]!, fun j => ?_, by rw [e, List.append_nil, card, flat fun l => rs[l]!]⟩).elim
    beta_reduce
    by_cases z : placeOf (G := Y.G) S j < rs.length
    · rw [getElem!_pos rs _ z]; exact replies_short _ _ a _ (List.getElem_mem z)
    · rw [getElem!_neg rs _ z]; decide
  rename_i h
  obtain ⟨short, e⟩ := h.choose_spec
  generalize h.choose = raw at short e
  let x (l : ℕ) : Bytes := (across (G := Y.G) S raw)[l]!
  have xs (l) : (x l).length < 2 ^ 32 := by
    by_cases z : l < S.card
    · obtain ⟨j, -, e⟩ := across_place (G := Y.G) z
      rw [show x l = _ from e raw]; exact short j
    · rw [show x l = _ from getElem!_neg _ _ (by rwa [across_length])]; decide
  have er : p.replies.all rest = .ok ((List.range S.card).map fun l => if l = p.place then [] else x l) := by
    have := replies_app p.place x xs S.card []
    rw [List.append_nil, flat, across_congr (g := fun j => le 4 (raw j).length ++ raw j) fun j hj => by
      rw [show x _ = _ from across_placeOf (Finset.mem_of_mem_erase hj) raw], ← e] at this
    exact Parse.all_ok.2 (by rw [Pool.replies, card]; exact this)
  let A (j : Party Y.ρ) := ∃ y ∈ heard φ B (raw j), Takes g id B (r.lines j).1 r.seed r.lam n ct c j (hd, k, os j) y
  let a (j : Party Y.ρ) : Four := four ((heard (Y := Y) φ B (raw j)).elim 0 (·.1.2))
  have fold := fold_run p.place (fun l => p.checkReply (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) t b k bd.content pick l
    (across (G := Y.G) S fun j => field (os j))[l]! ((List.range S.card).map fun l => if l = p.place then [] else x l)[l]!)
    (fun l => ∀ j ∈ S, placeOf (G := Y.G) S j = l → A j) (fun l => (across (G := Y.G) S a)[l]!) (four ((r.coins n).link r.lam)) S.card fun l hl hp' => by
      obtain ⟨j, hj, e⟩ := across_place (G := Y.G) hl
      have pl := (placeOf_eq hl (e (·.val))).2
      have := reply_run (dl := dl) (i := i) (S := S) (f := f) (t := t) (l := l) (c := c) (j := j) (v := (hd, k, os j)) hX kK hid hB hb big (by rw [hs, e])
        (by rw [hr, e]) op.1.1.symm op.1.2.symm hc hh (raw j)
      rw [e, e, getElem!_pos _ l (by simpa using hl), List.getElem_map, List.getElem_range, if_neg hp', show x l = _ from e raw, ← hct]
      have one (j') (hj' : j' ∈ S) (z : placeOf (G := Y.G) S j' = l) : j' = j :=
        Fin.ext (by rw [← across_placeOf (G := Y.G) hj' (·.val), z, e])
      rcases this with ⟨y, h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl ⟨fun j' hj' z => one j' hj' z ▸ ⟨y, h1, h2⟩, by rw [h3]; simp only [a, show heard φ B (raw j) = _ from h1, Option.elim_some]⟩
      · exact .inr ⟨fun z => h1 (z j hj pl), h2⟩
  have all : (∀ l < S.card, l ≠ p.place → ∀ j ∈ S, placeOf (G := Y.G) S j = l → A j) ↔ ∀ j ∈ S.erase i, A j := by
    refine ⟨fun z j hj => z _ (placeOf_lt (Finset.mem_of_mem_erase hj)) (fun w => Finset.ne_of_mem_erase hj (Fin.ext ?_)) j
      (Finset.mem_of_mem_erase hj) rfl, fun z l _ w j hj e => z j (Finset.mem_erase.2 ⟨fun v => w (by rw [← e, v, hp]), hj⟩)⟩
    rw [← across_placeOf (G := Y.G) (Finset.mem_of_mem_erase hj) (·.val), w, hp, across_placeOf hi]
  simp only [all] at fold
  simp only [run, Pool.release, er, ht, hk, orElse, Option.elim_some, ok, card, Good, Option.bind_some]
  rw [ExceptT.run_bind]
  rcases fold with ⟨h1, h2⟩ | ⟨h1, z, h2⟩
  swap; · exact .inr ⟨fun w => h1 w.1, z, by rw [h2]; rfl⟩
  have sum : (four ((r.coins n).link r.lam) + ∑ l ∈ Finset.range S.card, if l = p.place then 0 else (across (G := Y.G) S a)[l]!) =
      four ((r.coins n).link r.lam + ∑ j ∈ S.erase i, (heard (Y := Y) φ B (raw j)).elim 0 (·.1.2)) := by
    rw [sum_places (G := Y.G), ← Finset.add_sum_erase _ _ hi, if_pos hp.symm, zero_add, Finset.sum_congr rfl (g := a) fun j hj => by
      rw [if_neg, across_placeOf (Finset.mem_of_mem_erase hj)]
      exact fun w => Finset.ne_of_mem_erase hj (Fin.ext (by
        rw [← across_placeOf (G := Y.G) (Finset.mem_of_mem_erase hj) (·.val), w, hp, across_placeOf hi]))]
    funext j; simp [four, a, Finset.sum_apply]
  have tl : t.links[b * (Y.numbers X dl.1 (idle B)).perBlock + k]! = four (r.links n) := by
    rw [op.2, getElem!_pos _ _ (by rw [List.length_map, List.length_range, Round.size, size]; exact lt), List.getElem_map, List.getElem_range]; rfl
  have inj {u v : Glaze.Game.Four} : four u = four v ↔ u = v :=
    ⟨fun e => funext fun j => field.injective (congrFun e j), congrArg four⟩
  rw [h2, sum]
  by_cases w : (r.coins n).link r.lam + ∑ j ∈ S.erase i, (heard (Y := Y) φ B (raw j)).elim 0 (·.1.2) = r.links n
  · refine .inl ⟨⟨h1, w⟩, ?_⟩
    rw [← respond_eq (dl := dl) (f := f) hX hs hi (by omega) ct c hy, hct, ← hc]
    show ExceptT.run ((liftM (need _ _) : Run Unit) >>= _) = _
    rw [need, if_pos (by rw [tl, w])]; rfl
  · refine .inr ⟨fun v => w v.2, .nobody, ?_⟩
    show ExceptT.run ((liftM (need _ _) : Run Unit) >>= _) = _
    rw [need, if_neg (by rw [tl, inj]; exact w)]; rfl

/-- The replies rep are those of x that begin with hd, now with the content ct. -/
def Shelved (ct hd : Dig) (x : Party Y.ρ → Option (Heard Y)) (rep : Party Y.ρ → Option ((Dig × ℕ × Score) × Glaze.Game.Four)) : Prop :=
  ∀ j, (∀ z ∈ rep j, z.1.1 = ct → ∃ y ∈ x j, y.1.1 = (hd, z.1.2) ∧ y.1.2 = z.2) ∧ ∀ y ∈ x j, y.1.1.1 = hd → rep j = some ((ct, y.1.1.2), y.1.2)
/-- Answer in the game, on a proved block. -/
theorem game_proved {s : Y.S.State} {id : B32} {b : ℕ} {B : Order Y.G} {h : Glaze.Game.Held Y.G} {r : Round Y.G} {ct hd k c os d}
    {x : Party Y.ρ → Option (Heard Y)} {rep} (sh : Shelved ct hd x rep)
    (h1 : s.1.1.1.1.2.1.pools id = some h) (h2 : s.1.1.1.2 id = some r) (h3 : s.1.1.2.1 id = B.shape) (h4 : h.set = S) (h5 : r.set = S)
    (h6 : h.order = B) (h7 : r.order = B)
    (ne : (S.erase i).Nonempty) (st : h.stage b = .proved ct k c os) (hdr : s.1.2.drawn (id, b * B.K + k) = some d) (seed z) :
    gameStep g i 0 (.answer id b rep, fun j => (x j).map (·.2)) seed s z = .pure
      ((((.inner (if Good g i S id B r (b * B.K + k) ct hd k c os x then
        .response (response g i S (b * B.K + k) ct c d.2 (s.1.1.1.1.2.2.key.share S i) s.1.1.1.1.2.2.pair) else .refused),
        ((s.1.1.1.1.1, s.1.1.1.1.2.1.staged id h b .used, s.1.1.1.1.2.2), s.1.1.1.2)), s.1.2), s.1.1.2, none), z) := by
  obtain ⟨s, shelf⟩ := s
  dsimp only at h1 h2 h3 hdr ⊢
  have hS := h4
  let V := (∀ m ∈ S.erase i, ∃ y ∈ rep m, y.1 = (ct, k, os m)) ∧
    (r.coins (b * B.K + k)).link r.lam + ∑ m ∈ S.erase i, (rep m).elim 0 (·.2) = r.links (b * B.K + k)
  have rc (l) : received i s.1.1 id b rep l = if V then (rep l).map (·.2) else none := by
    simp only [received, h1, h2, st, h5, h7, Option.bind_eq_bind, Option.bind_some]; rfl
  have both (v : V) (m) (hm : m ∈ S.erase i) : ∃ y, x m = some y ∧ y.1.1 = (hd, k, os m) ∧ rep m = some ((ct, k, os m), y.1.2) := by
    obtain ⟨w, w1, w2⟩ := v.1 m hm
    obtain ⟨y, y1, y2, y3⟩ := (sh m).1 w w1 (congrArg (·.1) w2)
    exact ⟨y, y1, by rw [y2, w2], by rw [show rep m = _ from w1, y3, ← w2]⟩
  let ok (j : Party Y.ρ) : Bool := decide (V ∧ ∃ y ∈ x j, Checks g y.2 (id, j, (r.lines j).1) B.shape (FullClaim.shown (Γ := Y.G)
    ⟨b * B.K + k, ct, c, twistAt g r.seed j (b * B.K + k), r.lam, os j, y.1.2, B.row⟩))
  have good : (∀ j, (if j ∈ S.erase i then ok j else true) = true) ↔ Good g i S id B r (b * B.K + k) ct hd k c os x := by
    refine ⟨fun a => ?_, fun a j => ?_⟩
    · have a (j) (hj : j ∈ S.erase i) := of_decide_eq_true ((if_pos hj).symm.trans (a j))
      obtain ⟨j, hj⟩ := ne
      have v := (a j hj).1
      refine ⟨fun m hm => ?_, (congrArg _ (Finset.sum_congr rfl fun m hm => ?_)).trans v.2⟩
      · obtain ⟨-, y, y1, y2⟩ := a m hm
        obtain ⟨w, w1, w2, -⟩ := both v m hm
        obtain rfl := Option.some.inj (w1.symm.trans y1)
        exact ⟨_, y1, w2, y2⟩
      · obtain ⟨w, w1, -, w3⟩ := both v m hm
        rw [w1, w3]; rfl
    · have re (m) (hm : m ∈ S.erase i) : ∃ y, x m = some y ∧ rep m = some ((ct, k, os m), y.1.2) := by
        obtain ⟨y, y1, y2, -⟩ := a.1 m hm
        exact ⟨y, y1, by rw [(sh m).2 y y1 (congrArg (·.1) y2), y2]⟩
      split
      · rename_i hj
        obtain ⟨y, y1, y2, y3⟩ := a.1 j hj
        refine decide_eq_true ⟨⟨fun m hm => ?_, (congrArg _ (Finset.sum_congr rfl fun m hm => ?_)).trans a.2⟩, y, y1, y3⟩
        · obtain ⟨y, -, e⟩ := re m hm
          exact ⟨_, e, rfl⟩
        · obtain ⟨y, e, e'⟩ := re m hm
          rw [e, e']; rfl
      · rfl
  have num : h.order.number b k = b * B.K + k := by rw [h6]; rfl
  have row : r.order.row = B.row := by rw [h7]
  simp only [gameStep, innerStep, Sum.map_inr, Sum.elim_inr, id_eq]
  rw [step₂_answer, ev₂_map, ev₂_inner]
  simp only [Glaze.Game.control, h1, st, hS]
  rw [num]
  rw [ev₀_bind, forMembers, ev₀_each (v := fun j => if j ∈ S.erase i then ok j else true), PMF.pure_bind]
  · dsimp only
    by_cases a : Good g i S id B r (b * B.K + k) ct hd k c os x
    · rw [if_pos (good.2 a), if_pos a, ev₀_bind, ev₀_op]
      simp only [Streams.operate, Draws.operate, masks, hS]
      rw [ev₁_map, ev₁_bind, ev₁_bind, forMembers, ev₁_each (v := fun l => if l ∈ S.erase i then
        maskAt g (b * B.K + k) ct (s.1.1.1.2.2.pair l) else 0)]
      · simp only [PMF.pure_bind, ev₁_pure, PMF.pure_map, ev₀_pure, response, hdr, Option.elim_some]
        rw [Finset.sum_congr (s₁ := S.erase i) rfl (g := fun l => if i < l then maskAt g (b * B.K + k) ct (s.1.1.1.2.2.pair l) else
          -maskAt g (b * B.K + k) ct (s.1.1.1.2.2.pair l)) fun l hl => by simp only [if_pos hl]]
      · intro l
        by_cases w : l ∈ S.erase i
        · simp only [if_pos w]; rfl
        · simp only [if_neg w]; rfl
    · rw [if_neg fun w => a (good.1 w), if_neg a, ev₀_pure, PMF.pure_map, PMF.pure_map]
  · intro j
    by_cases w : j ∈ S.erase i
    swap; · simp only [if_neg w]; rfl
    simp only [if_pos w]
    rw [ev₀_op]
    simp only [Streams.operate, Draws.operate, operate]
    rw [ev₁_map, ev₁_map, ev₁_map, ev₁_ask]
    simp only [adapt, Glaze.Game.Ask.pool, h2, rc]
    have no (e : ok j = false) (u) : PMF.map (fun r => ((((r.1.1.1.1, r.1.1.1.2, 0), r.1.1.2), r.1.2), r.2))
        (PMF.map (fun r => ((((r.1.1.1.1, r.1.1.1.2, s.2), r.1.1.2), r.1.2), r.2))
        (PMF.map (fun r => ((((r.1.1.1, s.1.1.1.2.2), r.1.1.2), r.1.2), r.2)) (ev₂ g i u (fun j => (x j).map (·.2))
          (pure (false, s.1.1.2)) (s.1.2, none) z))) = .pure ((((ok j, (s.1.1.1.2.2, s.2), 0), s.1.1.2), s.1.2, none), z) := by
      rw [e, ev₂_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    by_cases v : V
    swap; · rw [if_neg v]; exact no (decide_eq_false fun a => v a.1) _
    rw [if_pos v]
    obtain ⟨y, e, -, e'⟩ := both v j w
    · simp only [e', Option.map_some, Option.elim_some]
      rw [feed_still _ _ (by exact fun _ _ => trivial), ev₂_bind, ev₂_ora₂, PMF.pure_bind, ev₂_map, ev₂_verify]
      simp only [PMF.pure_map, ok, v, e, h3, row, true_and, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      rfl
/-- Answer in the game, on a block that is not proved. -/
theorem game_other {s : Y.S.State} {id : B32} {b : ℕ} {h : Glaze.Game.Held Y.G} (x os) (h1 : s.1.1.1.1.2.1.pools id = some h)
    (st : ¬ (h.stage b matches .proved ..)) (seed z) :
    gameStep g i 0 (.answer id b x, os) seed s z = .pure ((((.inner .refused, s.1.1.1), s.1.2), s.1.1.2, none), z) := by
  simp only [gameStep, innerStep, Sum.map_inr, Sum.elim_inr, id_eq]
  rw [step₂_answer, ev₂_map, ev₂_inner]
  simp only [Glaze.Game.control, h1]
  revert st
  cases h.stage b <;> intro st <;> first | exact (st rfl).elim | (rw [ev₀_pure, PMF.pure_map, PMF.pure_map])
end Answer

end Refine.Glaze.Play
