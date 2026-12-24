import Refine.GlazeNamed.Proof.Carried.RoundA
/-! # Pool3 and Pool5 -/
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
variable {Y : Setup} {g : Y.Tables} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G} (K : Calls Y) {i : Party Y.ρ} {S : Finset (Party Y.ρ)}
  {B : Order Y.G}

/-- The test of the members' secrets, on a list of strings. -/
theorem secrets_at {O : Outside} {p : Pool} {l : String} (card : p.set.length = S.card) (vals : p.set = across (G := Y.G) S (·.val))
    (f : Party Y.ρ → B32) (made want : Party Y.ρ → Dig) (hm : ∀ j, str (made j) = digest O.H l [p.id, two j, str (f j)]) :
    ((∀ j ∈ S, made j = want j) → p.secrets O l (across (G := Y.G) S fun j => str (want j)) (across (G := Y.G) S fun j => str (f j)).flatten =
      .ok (across (G := Y.G) S fun j => str (f j))) ∧
    ∀ x, p.secrets O l (across (G := Y.G) S fun j => str (want j)) (across (G := Y.G) S fun j => str (f j)).flatten = .ok x → ∀ j ∈ S, made j = want j := by
  have e : (List.range p.set.length).map (fun k => digest O.H l [p.id, two p.set[k]!, (across (G := Y.G) S fun j => str (f j))[k]!]) =
      across (G := Y.G) S fun j => str (made j) := by
    rw [card]; exact range_across (G := Y.G) (S := S) fun k j a => by rw [vals, a.get, a.get, hm]
  simp only [Pool.secrets, strs_parse f card, bind, Except.bind, e]
  refine ⟨fun h => by rw [Honest.opens_ok p fun k hk => by obtain ⟨j, a⟩ := at_of_lt (G := Y.G) (card ▸ hk); rw [a.get, a.get, h j a.mem]]; rfl,
    fun x h j hj => ?_⟩
  split at h
  · cases h
  · rename_i u w
    obtain ⟨k, a⟩ := at_of_mem (G := Y.G) hj
    have := opens_all w k (card ▸ a.lt)
    rwa [a.get, a.get, str_inj] at this
theorem run_err {α β : Type} {x : Except Abort α} {f : α → Run β} (h : ∀ a, x ≠ .ok a) : ∃ e, ((x : Run α) >>= f).run = some (.error e) := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact (h a rfl).elim

theorem ok_bind {α β : Type} (a : α) (f : α → Run β) : (liftM (Except.ok a : Except Abort α) >>= f) = f a := rfl
theorem some_bind {α β : Type} (a : α) (f : α → Run β) : (liftM (some a) >>= f) = f a := rfl

theorem round_toss (hg : Y.Drawn g) (m : Bytes) : RoundStep K g dealt i S B (.toss m) fun _ p =>
    p.tossed (programsFor (K.X g (unsized B)) (dealt i) i S (unsized B) fun _ => 0) (Y.numbers (K.X g (unsized B)) (dealt i).1 (unsized B)) m := by
  have R := K.reads g (unsized B) hg
  refine ⟨fun _ _ => rfl, fun t s id h r mm seed z pk _ rs sz _ => ⟨fun e p L => ?_, fun y e => ?_⟩⟩
  · beta_reduce
    unfold Pool.tossed
    split
    · refine run_err fun x w => ?_
      obtain ⟨⟨n, wl, rfl⟩, -⟩ := secrets_told w
      obtain ⟨f, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans L.card) wl
      exact carried_none rfl e (.pool3 id f) ⟨⟨rfl, rfl⟩, trivial⟩
    · exact ⟨_, rfl⟩
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨c, -⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact c.elim
  obtain ⟨rfl, rfl⟩ := c
  rename_i id f
  subst sz
  let made (j : Party Y.ρ) : Dig := g (.inl (.inl (.inr (.inl (.inr (.tossCommit id j (f j)))))))
  let zs : Ora₂ Y.G := .toss (trAt g s.1.1.1.1.1) r.order.sn id (onSet r.set fun l => ((r.lines l).1, (r.lines l).2.1, f l))
  let sd : Dig := g (.inl (.inl (.inr (.inl (.inr zs)))))
  let lam : Glaze.Game.Four := g (.inl (.inl (.inr (.inl (.inr (.link sd))))))
  refine ⟨Bool.false_ne_true, rfl, if r.step = 2 ∧ ∀ l ∈ S, made l = (r.lines l).2.1 then
    some (.links ((List.range r.size).map fun n => (r.coins n).link lam), { r with step := 3, seed := sd, lam := lam }) else none, ?_,
    fun z => if_neg (by simp [z]), fun p L => ?_⟩
  · rw [Round.next, feed_after _ _ (noDraw_members _ _ _ (by exact fun _ _ => trivial)), ev₂_bind,
      ev₂_members _ _ _ _ _ _ _ made _ _ fun j _ => ev₂_ora₂ .., PMF.pure_bind]
    have : (∀ l ∈ r.set, (if l ∈ r.set then made l else 0) = (r.lines l).2.1) ↔ ∀ l ∈ S, made l = (r.lines l).2.1 := by
      rw [rs]; exact forall₂_congr fun l hl => by rw [if_pos hl]
    simp only [this]
    split <;> rfl
  have st := L.step
  have sec := secrets_at (O := programsFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order) fun _ => 0) (l := "glaze/toss-commit") L.card L.named.2.1 f made
    (fun j => (r.lines j).2.1) fun j => by rw [prog_digest _ _ _ _ _ _ (by decide), L.named.1]; exact R.gives (.inl (.inr (.inl (.inr (.tossCommit ..)))))
  split
  · rename_i w
    beta_reduce
    unfold Pool.tossed
    split
    · rename_i hl
      rw [hl] at st
      refine run_err fun x w' => ?_
      rw [(L.lines (by simp [hl])).2.1] at w'
      rw [if_pos ⟨st, sec.2 x w'⟩] at w; cases w
    · exact ⟨_, rfl⟩
  · rename_i w
    split at w <;> cases w
    rename_i c
    cases hl : p.link <;> rw [hl] at st <;> dsimp only at st <;> try omega
    obtain ⟨l1, l2, l3⟩ := L.lines (by simp [hl])
    have es : digest (programsFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order) fun _ => 0).H "glaze/toss" ((Y.numbers (K.X g (unsized r.order)) (dealt i).1 (unsized r.order)).tr ::
        (Y.numbers (K.X g (unsized r.order)) (dealt i).1 (unsized r.order)).tag.toList ++ [p.id] ++
        (List.range p.set.length).flatMap fun k => [two p.set[k]!, p.roots[k]!, p.tossCommits[k]!, (across (G := Y.G) S fun j => str (f j))[k]!]) = str sd := by
      have : str sd = _ := R.gives (.inl (.inr (.inl (.inr zs)))) (by rw [trAt, Common.take, List.length_take, List.length_ofFn]; rfl) rfl
      rw [this, prog_digest _ _ _ _ _ _ (by decide), trAt_eq R, pk, L.named.1, given_onSet, List.flatMap_def, List.flatMap_def, across_map, L.card, rs,
        range_across (G := Y.G) (S := S) fun l j a => by rw [L.named.2.1, l1, l2, a.get, a.get, a.get, a.get]]
      rfl
    have el : linkChallenge (programsFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order) fun _ => 0).H (str sd) = some (four lam) := by
      unfold linkChallenge stream
      rw [prog_H _ _ _ _ _ _ (by decide)]
      exact R.gives (.inl (.inr (.inl (.inr (.link sd)))))
    have tl : p.coins.map (·.link (four lam)) = ((List.range r.size).map fun n => (r.coins n).link lam).map four := by
      refine List.ext_getElem (by simp [L.lengths.1]) fun n h1 h2 => ?_
      have := L.coins (L.early' (by simp [hl])) n (by simpa using h2)
      rw [getElem!_pos p.coins n (by simpa using h1)] at this
      simp only [List.getElem_map, List.getElem_range, ← this, coin_link]
    refine ⟨_, { p with link := .tossed ⟨str sd, four lam, p.coins.map (·.link (four lam))⟩ }, ?_, congrArg (some ∘ putFours) tl.symm, rs, rfl, fun w =>
      by refine L.next (L.early' (by simp [hl])) _ _ _ _ ?_ ?_ ?_ ?_ ?_; exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨l1, l2, l3⟩, ⟨rfl, rfl, rfl⟩, fun x e => by cases e; simp [L.lengths.1], nofun]⟩
    have := sec.1 c.2
    rw [← l2] at this
    beta_reduce
    rw [Pool.tossed, hl]
    simp only [this, ok_bind, es, el, some_bind]
    rfl

theorem checkPad_total {H : Hash} {pairs : List Bytes} {me : ℕ} {pool view : Bytes} (v : ℕ → F3) : ∀ {set : List ℕ} (a : F3),
    (∀ j ∈ set, j ≠ me → pairPad H pairs[j]! pool view me j = some (v j)) →
    set.foldlM (fun pad other => if other = me then some pad else
      (pairPad H pairs[other]! pool view me other).map fun x => if me < other then pad + x else pad - x) a =
      some (a + (set.map fun j => if j = me then 0 else if me < j then v j else -v j).sum)
  | [], a, _ => by simp
  | j :: set, a, h => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    have rest (b) := checkPad_total v b fun l hl => h l (List.mem_cons_of_mem _ hl)
    by_cases c : j = me
    · simp only [c, if_true, Option.bind_eq_bind, Option.bind_some, rest, zero_add]
    · rw [if_neg c, if_neg c, h j List.mem_cons_self c]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, rest]
      split <;> congr 1 <;> ring

theorem round_check (hg : Y.Drawn g) (hi : i ∈ S) (m : Bytes) : RoundStep K g dealt i S B (.check m) fun seed p =>
    p.check (programsFor (K.X g (unsized B)) (dealt i) i S (unsized B) fun _ => 0) (keyFor (K.X g (unsized B)) (dealt i) i S (unsized B)) m (str seed) := by
  have R := K.reads g (unsized B) hg
  refine ⟨fun _ _ => rfl, fun t s id h r mm seed z pk pr rs sz sm => ⟨fun e p L => ?_, fun y e => ?_⟩⟩
  · beta_reduce
    unfold Pool.check
    split
    · refine run_err fun x w => ?_
      obtain ⟨⟨n, wl, rfl⟩, -⟩ := secrets_told w
      obtain ⟨f, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans L.card) wl
      exact carried_none rfl e (.pool5 id f) ⟨⟨rfl, rfl⟩, trivial⟩
    · exact ⟨_, rfl⟩
  obtain ⟨y, os⟩ := y
  obtain ⟨⟨c, -⟩, rfl⟩ := carried_some rfl e
  cases y <;> try exact c.elim
  obtain ⟨rfl, rfl⟩ := c
  rename_i id f
  subst sz
  let made (j : Party Y.ρ) : Dig := g (.inl (.inl (.inr (.inl (.inr (.checkCommit id j (f j)))))))
  let zs : Ora₂ Y.G := .checkSeed id r.seed (onSet r.set fun l => ((r.lines l).2.2, f l))
  let cs : Dig := g (.inl (.inl (.inr (.inl (.inr zs)))))
  let w (n : Fin r.size) : Fin 4 → Glaze.Game.Ext := g (.inl (.inl (.inr (.inl (.inr (.weights cs n))))))
  let zv : Ora₂ Y.G := .view r.seed cs ((List.range r.size).map r.links)
  let vw : Dig := g (.inl (.inl (.inr (.inl (.inr zv)))))
  let pd (l : Party Y.ρ) : Glaze.Game.Ext := g (.inl (.inl (.inr (.inl (.inr (.checkPad (s.1.1.1.1.2.2.pair l) id vw (min i l) (max i l)))))))
  let share : Glaze.Game.Ext := ∑ n : Fin r.size, (r.coins n).check r.lam (r.links n) (w n) +
    signed (Γ := Y.G) r.set i fun l => if l ∈ r.set.erase i then pd l else 0
  let salt : B32 := g (.inl (.inr (.salt seed id i)))
  let cm : Dig := g (.inl (.inl (.inr (.inl (.inr (.shareCommit id i share salt))))))
  refine ⟨Bool.false_ne_true, rfl, if r.step = 4 ∧ ∀ l ∈ S, made l = (r.lines l).2.2 then
    some (.commit cm, { r with step := 5, share := share, salt := salt, commit := cm }) else none, ?_, fun z => if_neg (by simp [z]), fun p L => ?_⟩
  · rw [Round.next, feed_after _ _ (noDraw_members _ _ _ (by exact fun _ _ => trivial)), ev₂_bind,
      ev₂_members _ _ _ _ _ _ _ made _ _ fun j _ => ev₂_ora₂ .., PMF.pure_bind]
    have : (∀ l ∈ r.set, (if l ∈ r.set then made l else 0) = (r.lines l).2.2) ↔ ∀ l ∈ S, made l = (r.lines l).2.2 := by
      rw [rs]; exact forall₂_congr fun l hl => by rw [if_pos hl]
    simp only [this]
    split
    swap; · rfl
    rw [feed_after _ _ (by exact fun _ => trivial), ev₂_bind, ev₂_ora₂, PMF.pure_bind,
      feed_after _ _ (noDraw_each _ _ (by exact fun _ _ => trivial)), ev₂_bind, ev₂_each _ _ _ _ _ _ _ _ w fun j => ev₂_ora₂ .., PMF.pure_bind,
      feed_after _ _ (by exact fun _ => trivial), ev₂_bind, ev₂_ora₂, PMF.pure_bind,
      feed_after _ _ (noDraw_members _ _ _ (by exact fun _ _ => trivial)), ev₂_bind, ev₂_members _ _ _ _ _ _ _ pd _ _ fun j _ => ev₂_ora₂ ..,
      PMF.pure_bind, feed_draw]
    rfl
  have st := L.step
  have lk := L.link
  have sec := secrets_at (O := programsFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order) fun _ => 0) (l := "glaze/check-toss-commit") L.card L.named.2.1 f made
    (fun j => (r.lines j).2.2) fun j => by rw [prog_digest _ _ _ _ _ _ (by decide), L.named.1]; exact R.gives (.inl (.inr (.inl (.inr (.checkCommit ..)))))
  split
  · rename_i w
    beta_reduce
    unfold Pool.check
    split
    · rename_i hl
      rw [hl] at st
      refine run_err fun x w' => ?_
      rw [(L.lines (by simp [hl])).2.2] at w'
      rw [if_pos ⟨st, sec.2 x w'⟩] at w; cases w
    · exact ⟨_, rfl⟩
  rename_i w'
  split at w' <;> cases w'
  rename_i c
  cases hl : p.link <;> rw [hl] at st lk <;> dsimp only at st <;> try omega
  rename_i x
  obtain ⟨-, ⟨t1, t2⟩, t3⟩ := lk
  obtain ⟨l1, l2, l3⟩ := L.lines (by simp [hl])
  set O := programsFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order) fun _ => 0
  have es : digest O.H "glaze/check" ([p.id, x.seed] ++ (List.range p.set.length).flatMap fun k =>
      [two p.set[k]!, p.checkCommits[k]!, (across (G := Y.G) S fun j => str (f j))[k]!]) = str cs := by
    have : str cs = _ := R.gives (.inl (.inr (.inl (.inr zs))))
    rw [this, prog_digest _ _ _ _ _ _ (by decide), L.named.1, t1, given_onSet, List.flatMap_def, List.flatMap_def, across_map, L.card, rs,
      range_across (G := Y.G) (S := S) fun l j a => by rw [L.named.2.1, l3, a.get, a.get, a.get]]
  have tl : x.links.length = r.size := by rw [t3]; simp
  have co : coefficients O.H (str cs) r.size = coefficients (K.X g (unsized r.order)).H (str cs) r.size := by
    unfold coefficients stream; rw [prog_H _ _ _ _ _ _ (by decide)]
  obtain ⟨rho, hrho, hw⟩ : ∃ rho, coefficients O.H (str cs) r.size = some rho ∧ ∀ (n : Fin r.size) j, ext (w n j) = rho[4 * n.val + j.val]! := by
    rw [co]
    rcases Nat.eq_zero_or_pos r.size with z | z
    · exact ⟨_, by rw [z]; rfl, fun n => (z ▸ n).elim0⟩
    obtain ⟨rho, a, -⟩ := R.gives (.inl (.inr (.inl (.inr (.weights cs 0))))) r.size z sm.le
    refine ⟨rho, a, fun n j => ?_⟩
    obtain ⟨rho', a', b⟩ := R.gives (.inl (.inr (.inl (.inr (.weights cs n))))) r.size n.isLt sm.le
    rw [Option.mem_unique a a']; exact b j
  have ev : digest O.H "glaze/check-view" [x.seed, str cs, putFours x.links] = str vw := by
    have : str vw = _ := R.gives (.inl (.inr (.inl (.inr zv)))) (by simpa using sm)
    rw [this, prog_digest _ _ _ _ _ _ (by decide), t1, t3, List.map_map]; rfl
  have hp : checkPad O.H (keyFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order)).pairs i p.set p.id (str vw) =
      some (ext (signed (Γ := Y.G) r.set i fun l => if l ∈ r.set.erase i then pd l else 0)) := by
    rw [checkPad, checkPad_total (fun j => if h : j < Y.ρ.N then ext (pd ⟨j, h⟩) else 0), zero_add, L.named.2.1, across_map, across_sum, signed,
      ext_eq, map_sum, rs, ← Finset.sum_erase (s := S) (a := i) (by simp)]
    · refine congrArg some (Finset.sum_congr rfl fun l hl => ?_)
      have ne : l.val ≠ i.val := fun e => (Finset.mem_erase.1 hl).1 (Fin.ext e)
      rw [if_neg ne, if_pos hl, dif_pos l.isLt]
      by_cases c : i < l
      · rw [if_pos c, if_pos (Fin.lt_def.1 c)]; rfl
      · rw [if_neg c, if_neg (fun e => c (Fin.lt_def.2 e)), map_neg]; rfl
    · intro j hj ne
      rw [L.named.2.1] at hj
      obtain ⟨l, -, rfl⟩ := mem_across.1 hj
      have lt : min i l < max i l := min_lt_max.2 fun e => ne (by rw [e])
      have := R.gives (.inl (.inr (.inl (.inr (.checkPad (s.1.1.1.1.2.2.pair l) id vw (min i l) (max i l)))))) lt
      rw [dif_pos l.isLt, ← show pairPad _ _ _ _ _ _ = some (ext (pd l)) from this, L.named.1, pr]
      unfold pairPad stream
      rw [prog_H _ _ _ _ _ _ (by decide)]
      rcases le_total i l with c | c <;> simp [keyFor, c, Fin.le_def.1 c]
  have esh : checkShare p.coins x.lambda x.links rho + ext (signed (Γ := Y.G) r.set i fun l => if l ∈ r.set.erase i then pd l else 0) = ext share := by
    rw [ext_eq share, map_add, map_sum, checkShare, L.lengths.1, Finset.sum_range]
    refine congrArg₂ _ (Finset.sum_congr rfl fun n _ => ?_) rfl
    rw [← ext_eq, coin_check, L.coins (L.early' (by simp [hl])) n n.isLt, t2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw n j, t3]
    simp
  have hs : read (stream O.H "glaze/check-salt" [str seed, p.id, two i]) 0 32 = str salt := by
    unfold stream; rw [prog_H _ _ _ _ _ _ (by decide), L.named.1]; exact (R.gives (.inr (.salt seed id i))).symm
  have ec : checkCommit O.H p.id i (ext share) (str salt) = str cm := by
    rw [checkCommit, prog_digest _ _ _ _ _ _ (by decide), L.named.1]; exact (R.gives (.inl (.inr (.inl (.inr (.shareCommit id i share salt)))))).symm
  refine ⟨str cm, { p with link := .committed x (ext share) (str salt) (str cm) }, ?_, rfl, rs, rfl, fun w =>
    by refine L.next (L.early' (by simp [hl])) _ _ _ _ ?_ ?_ ?_ ?_ ?_; exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨l1, l2, l3⟩, ⟨rfl, ⟨⟨t1, t2⟩, t3⟩, rfl, rfl, rfl⟩, nofun, nofun]⟩
  have := sec.1 c.2
  rw [← l3] at this
  beta_reduce
  rw [Pool.check, hl]
  have ki : (keyFor (K.X g (unsized r.order)) (dealt i) i S (unsized r.order)).id = i := rfl
  simp only [this, ok_bind, es, tl, hrho, some_bind, ev, ki, hp, esh, hs, ec]
  rfl

end Refine.Glaze.Play
